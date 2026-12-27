//! Keep one approved witness and axiom table while extending the proof steps.
//! See PanZk.ZkHol.Incremental.{assemble,append_exact,delta_sound}.
use super::*;
use std::ops::Range;

pub(super) fn check_steps(d: &Dag, range: Range<usize>) -> Result<(), String> {
    for i in range {
        let k = u32::try_from(i).map_err(|_| "HOL step index overflow")?;
        let s = &d.steps[i];
        if !d.step_ok(k, s) {
            return Err(format!("step {k} ({s:?}) does not check"));
        }
    }
    Ok(())
}

/// Verified relative to the supplied axioms. The owned witness and all old
/// steps are immutable through this API. Recovering the underlying DAG by
/// value consumes the evidence that its prefix has been checked.
pub struct CheckedDag(Dag);

impl CheckedDag {
    pub fn new(w: Witness, axs: Vec<(u32, u32)>) -> Result<Self, String> {
        w.base_ok()?;
        Ok(Self(Dag {
            w,
            axs,
            steps: vec![],
        }))
    }

    pub fn dag(&self) -> &Dag {
        &self.0
    }
    pub fn into_dag(self) -> Dag {
        self.0
    }

    /// Atomic extension. The complete suffix is visible during validation,
    /// but each enabled premise lookup must point strictly backwards.
    pub fn append(&mut self, more: &[Step]) -> Result<(), String> {
        self.extend_checked(more, check_steps)
    }

    /// Check the two halves against the same immutable rows, including
    /// cross-half references. Uses the calling thread and one worker.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn append_pair(&mut self, more: &[Step]) -> Result<(), String> {
        self.extend_checked(more, |d, range| {
            let mid = range.start + range.len() / 2;
            std::thread::scope(|scope| {
                let left = std::thread::Builder::new()
                    .spawn_scoped(scope, || check_steps(d, range.start..mid))
                    .map_err(|e| e.to_string())?;
                let right = check_steps(d, mid..range.end);
                left.join().map_err(|_| "HOL worker panicked")??;
                right
            })
        })
    }

    fn extend_checked(
        &mut self,
        more: &[Step],
        check: impl FnOnce(&Dag, Range<usize>) -> Result<(), String>,
    ) -> Result<(), String> {
        let start = self.0.steps.len();
        self.0.steps.extend_from_slice(more);
        let result = check(&self.0, start..self.0.steps.len());
        if result.is_err() {
            self.0.steps.truncate(start);
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_split_agrees_with_full_check() {
        let (d, _) = sample_dag();
        for i in 0..=d.steps.len() {
            let mut checked = CheckedDag::new(d.w.clone(), d.axs.clone()).unwrap();
            checked.append(&d.steps[..i]).unwrap();
            checked.append(&d.steps[i..]).unwrap();
            assert_eq!(checked.into_dag(), d);
        }
    }

    #[test]
    #[cfg(not(target_arch = "wasm32"))]
    fn parallel_rejection_preserves_prefix() {
        let (d, _) = sample_dag();
        let mut checked = CheckedDag::new(d.w.clone(), d.axs.clone()).unwrap();
        checked.append(&d.steps[..2]).unwrap();
        for index in [2, d.steps.len() - 1] {
            let mut bad = d.steps.clone();
            bad[index].rule = u8::MAX;
            assert!(checked.append_pair(&bad[2..]).is_err());
            assert_eq!(checked.dag().steps, &d.steps[..2]);
        }
        let mut forward = d.steps[2];
        forward.p0 = 3;
        assert!(checked.append_pair(&[forward, d.steps[3]]).is_err());
        assert_eq!(checked.dag().steps, &d.steps[..2]);
        checked.append_pair(&d.steps[2..]).unwrap();
        assert_eq!(checked.into_dag(), d);
    }
}
