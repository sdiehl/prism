//! Resource limits shared by the front end, runtime and persistence codecs.
//! Wire bounds are part of the decoder contract. Optimization budgets only
//! decide when to fall back to the original program.

/// The structural nesting a compilation unit may reach before the parse refuses it.
///
/// Brackets, layout blocks, and string interpolations each open one level.
/// Deliberately the stdlib parser's `depth_budget`, so both parsers refuse the
/// same hostile shapes with the same code (`E7102`).
pub const MAX_NESTING: usize = 2048;

/// Cap on recursive instance resolution: a cyclic or diverging instance set
/// reports an error instead of overflowing the stack.
pub const MAX_INSTANCE_DEPTH: usize = 32;

/// Maximum number of arms after expanding one pattern with alternatives.
pub const MAX_OR_EXPANSION: usize = 256;

/// Bound on distinct field shapes visited when deriving Plate for a recursive type.
pub const PLATE_MAX_SHAPES: usize = 512;

/// How deep a decoded term may nest before the decoder refuses the frame.
///
/// This policy bound is independent of the total expansion budget.
pub const MAX_DECODE_DEPTH: usize = 2048;

/// Nested runtime values in a suspended continuation. Frame counts are independent.
pub const MAX_SUSPEND_DEPTH: usize = 256;

/// Default evaluation fuel for configuration materialization.
pub const DEFAULT_STEPS: usize = 1_000_000;

/// Default interpreter fuel for one test.
pub const DEFAULT_TEST_STEPS: usize = 10_000_000;

/// Default interpreter stack depth for one test, in continuation frames.
pub const DEFAULT_TEST_FRAMES: usize = 500_000;

/// Default wall-clock deadline for one test, in seconds.
pub const DEFAULT_TEST_DEADLINE_SECS: u64 = 60;

/// A runaway guard: a correct fixed point converges far below this, so exceeding
/// it means a rewrite is fighting itself.
pub const MAX_TICKS: u64 = 5_000_000;

/// Symbolic reductions per stream fusion candidate.
pub const UNFOLD_BUDGET: u32 = 4000;

/// Largest driven tree accepted by stream fusion.
pub const SIZE_BUDGET: usize = 20_000;

pub const WIRE_LEN_MAX: u64 = 1 << 20;

/// Maximum node table length for either graph codec.
pub const MAX_NODES: u64 = 1 << 20;
/// Maximum number of nodes reconstructed from a shared graph.
pub const MAX_EXPANSION: usize = 1 << 22;
