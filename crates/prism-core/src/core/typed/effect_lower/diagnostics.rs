use std::cell::RefCell;
use std::collections::BTreeSet;

/// Per-lowering reporter for a typed fast-path matcher whose accepted input
/// violates its own post-condition.
#[derive(Debug)]
pub struct DriftLog {
    quiet: bool,
    warned: RefCell<BTreeSet<&'static str>>,
}

impl DriftLog {
    #[must_use]
    pub const fn new(quiet: bool) -> Self {
        Self {
            quiet,
            warned: RefCell::new(BTreeSet::new()),
        }
    }

    pub fn shape_drift(&self, matcher: &'static str) {
        if !self.should_report(matcher) {
            return;
        }
        eprintln!(
            "warning: effect-lowering matcher drift in `{matcher}`: an elaborated clause shape \
             changed, so a fusion fast path was skipped (output is correct but un-fused). This is \
             a compiler-internal signal; please report it."
        );
    }

    // Test the once/quiet policy without capturing stderr. The guard is scoped
    // to one lowering so a long-lived host does not silence later compilations.
    fn should_report(&self, matcher: &'static str) -> bool {
        !self.quiet && self.warned.borrow_mut().insert(matcher)
    }
}

#[cfg(test)]
mod tests {
    use super::DriftLog;

    #[test]
    fn drift_report_is_once_per_matcher_per_lowering() {
        let log = DriftLog::new(false);
        assert!(log.should_report("state_clause"), "first drift warns");
        assert!(!log.should_report("state_clause"), "same matcher deduped");
        assert!(log.should_report("strip_resume"), "distinct matcher warns");

        let quiet = DriftLog::new(true);
        assert!(!quiet.should_report("state_clause"), "quiet is silent");

        let next = DriftLog::new(false);
        assert!(
            next.should_report("state_clause"),
            "a fresh lowering is not silenced by a prior one"
        );
    }
}
