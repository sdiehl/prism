//! Heap-backed depth-first traversal. Schedule children in reverse order
//! after a reduction task to consume their results in source order.

use std::cell::Cell;
use std::convert::Infallible;
use std::fmt;
use std::future::Future;
use std::marker::PhantomData;
use std::pin::pin;
use std::task::{Context, Poll, Waker};

/// The token a walk passes down to reach its work stack.
///
/// It stays on the thread whose native budget the walk is measured against.
#[derive(Debug)]
pub struct Stk(PhantomData<*mut ()>);

/// Native stack one walk may use below its entry before the rest of it
/// continues on a heap stack. Frames of a shallow walk never leave the native
/// stack, so the common walk pays for no heap frame.
const NATIVE_STACK_BYTES: usize = 48 * 1024;

thread_local! {
    /// Address of the entry frame of the walk now running natively on this
    /// thread, or zero while frames go to a heap stack.
    static NATIVE_BASE: Cell<usize> = const { Cell::new(0) };
}

/// Restores the native base when a walk leaves, on return and on unwind.
struct Base(usize);

impl Base {
    fn replace(base: usize) -> Self {
        Self(NATIVE_BASE.replace(base))
    }
}

impl Drop for Base {
    fn drop(&mut self) {
        NATIVE_BASE.set(self.0);
    }
}

/// Address of a local in the caller's frame, or just below it.
#[allow(clippy::inline_always)] // The address must come from the frame that asks.
#[inline(always)]
fn frame_address() -> usize {
    let marker = 0_u8;
    (&raw const marker).addr()
}

/// A work stack for walks whose depth follows their input.
///
/// A walk starts on the native stack and moves to heap frames once it has
/// used [`NATIVE_STACK_BYTES`], so its native depth is bounded whatever the
/// input.
#[derive(Debug)]
pub struct Stack(Stk);

impl Default for Stack {
    fn default() -> Self {
        Self(Stk(PhantomData))
    }
}

impl Stack {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Prepare a walk. It runs when the returned runner is finished.
    pub fn enter<'a, F, Fut>(&'a mut self, walk: F) -> Runner<Fut>
    where
        F: FnOnce(&'a mut Stk) -> Fut,
        Fut: Future + 'a,
    {
        Runner(walk(&mut self.0))
    }
}

/// A prepared walk.
pub struct Runner<Fut>(Fut);

impl<Fut> fmt::Debug for Runner<Fut> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Runner").finish_non_exhaustive()
    }
}

impl<Fut: Future> Runner<Fut> {
    /// Run the walk to completion, starting in this frame. A walk entered
    /// from heap frames or from outside any walk gets a fresh native budget;
    /// one entered from a native walk shares that walk's budget.
    pub fn finish(self) -> Fut::Output {
        let outer = NATIVE_BASE.get();
        let _base = Base::replace(if outer == 0 { frame_address() } else { outer });
        run_native(self.0)
    }
}

/// Whether a destructor running here may leave its fields to drop in place:
/// true inside a native walk or an enclosing [`drops_rooted`] with budget to spare.
#[must_use]
pub fn drops_in_place() -> bool {
    let base = NATIVE_BASE.get();
    base != 0 && frame_address().abs_diff(base) < NATIVE_STACK_BYTES
}

/// Destroy what `take` moves out of `node` under a fresh native budget.
///
/// For a destructor that asks [`drops_in_place`] at every level. False, with
/// `node` untouched, when a budget is already running: it is spent, and the
/// caller takes the node apart on a work list.
pub fn drops_rooted<T>(node: &mut T, take: impl FnOnce(&mut T) -> T) -> bool {
    if NATIVE_BASE.get() != 0 {
        return false;
    }
    let _base = Base::replace(frame_address());
    drop(take(node));
    true
}

/// Descent into one child of a walk.
pub trait Descend {
    /// Run `child` one level deeper: in place while native stack remains,
    /// otherwise as a task on a heap stack. The steps and their order are the
    /// same either way.
    fn descend<'a, F, Fut, R>(&'a mut self, child: F) -> impl Future<Output = R>
    where
        F: FnOnce(&'a mut Stk) -> Fut,
        Fut: Future<Output = R> + 'a;
}

impl Descend for Stk {
    #[allow(clippy::inline_always)] // One call per node of every walk; a call here is measurable.
    #[inline(always)]
    #[allow(clippy::future_not_send)] // A walk never leaves the thread that measures it.
    async fn descend<'a, F, Fut, R>(&'a mut self, child: F) -> R
    where
        F: FnOnce(&'a mut Self) -> Fut,
        Fut: Future<Output = R> + 'a,
    {
        let base = NATIVE_BASE.get();
        if base == 0 {
            return reblessive::Stk::enter_run(move |_| child(self)).await;
        }
        if frame_address().abs_diff(base) < NATIVE_STACK_BYTES {
            return run_native(child(self));
        }
        // The native budget is spent: the rest of this subtree runs on its own
        // heap stack, driven from this frame.
        let _base = Base::replace(0);
        reblessive::Stack::new().enter(|_| child(self)).finish()
    }
}

/// Finish a walk running on the native stack. Such a walk never suspends:
/// every level either completes in place or drives a heap stack to completion.
#[allow(clippy::inline_always)] // One call per node of every walk; a call here is measurable.
#[inline(always)]
fn run_native<R>(walk: impl Future<Output = R>) -> R {
    match pin!(walk).poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(out) => out,
        Poll::Pending => unreachable!("a native walk completes in place"),
    }
}

/// Run one task at a time until the work stack is empty.
///
/// # Errors
/// Stops on the first error returned by the step function.
pub fn try_run<T, R, E>(
    root: T,
    mut step: impl FnMut(T, &mut Vec<T>, &mut Vec<R>) -> Result<(), E>,
) -> Result<Vec<R>, E> {
    let mut tasks = vec![root];
    let mut results = Vec::new();
    while let Some(task) = tasks.pop() {
        step(task, &mut tasks, &mut results)?;
    }
    Ok(results)
}

/// Run a traversal without a failure path.
pub fn run<T, R>(root: T, mut step: impl FnMut(T, &mut Vec<T>, &mut Vec<R>)) -> Vec<R> {
    let Ok(results) = try_run(root, |task, tasks, results| {
        step(task, tasks, results);
        Ok::<_, Infallible>(())
    });
    results
}

/// Visit nodes without retaining intermediate results.
pub fn visit<T>(root: T, mut step: impl FnMut(T, &mut Vec<T>)) {
    run(root, |task, tasks, _: &mut Vec<()>| step(task, tasks));
}

/// Collect child results sequentially, preserving short-circuiting and scope.
///
/// # Errors
/// Returns the first failed child without visiting later siblings.
pub async fn try_map<I: IntoIterator, R, E>(
    inputs: I,
    mut step: impl AsyncFnMut(I::Item) -> Result<R, E>,
) -> Result<Vec<R>, E> {
    let inputs = inputs.into_iter();
    let mut results = Vec::with_capacity(inputs.size_hint().0);
    for input in inputs {
        results.push(step(input).await?);
    }
    Ok(results)
}

/// Rebuild siblings in order, sharing the parent's mutable state.
pub async fn map<I: IntoIterator, R>(inputs: I, mut step: impl AsyncFnMut(I::Item) -> R) -> Vec<R> {
    let inputs = inputs.into_iter();
    let mut results = Vec::with_capacity(inputs.size_hint().0);
    for input in inputs {
        results.push(step(input).await);
    }
    results
}

/// Stop at the first sibling for which a transformation declines.
pub async fn collect_some<I: IntoIterator, R>(
    inputs: I,
    mut step: impl AsyncFnMut(I::Item) -> Option<R>,
) -> Option<Vec<R>> {
    let inputs = inputs.into_iter();
    let mut results = Vec::with_capacity(inputs.size_hint().0);
    for input in inputs {
        results.push(step(input).await?);
    }
    Some(results)
}
