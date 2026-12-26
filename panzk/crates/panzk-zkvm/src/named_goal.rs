// SPDX-License-Identifier: AGPL-3.0-or-later
//! Goals that name whoever is paid for them.
//!
//! A certificate is of one goal, and a goal says nothing of who proved it. The receiver of an offer asks for `P ∧ f = f` in place of `P`, where `f` are the 256 bits of the finder's address. That is true
//! exactly when `P` is (Lean `PanZk.ZkLean.NamedGoal.named_iff`), and it is another goal for another finder (`named_names_one`). So a certificate that is taken for one finder is refused for every other,
//! and whoever wants one that names themselves needs a proof of `P`, which a hiding certificate does not show.
//!
//! The statement needs nothing that an interface does not have already: `And`, `Eq` and the constructors of `Bits`.

use crate::floor_checker::CodeTerm;
use crate::vk_refine::zlnames;
use crate::zolean_export::LeanExportFile;

const BITS: &str = "PanZk.ZkLean.VaultFloor.Bits";

/// The ids of the constants that such a goal is made of.
#[derive(Clone, Copy, Debug)]
pub struct GoalNames {
    and: u64,
    eq: u64,
    bits: u64,
    nil: u64,
    digits: [u64; 2],
}

fn bits(finder: &[u8; 32]) -> impl DoubleEndedIterator<Item = usize> + '_ {
    finder.iter().flat_map(|b| (0..8).map(move |i| usize::from(b >> i & 1)))
}

fn app(f: CodeTerm, a: CodeTerm) -> CodeTerm {
    CodeTerm::App(Box::new(f), Box::new(a))
}

impl GoalNames {
    /// From the `ZLNAMES` text of an interface.
    pub fn parse(names: &str) -> Result<Self, String> {
        let ids = zlnames(names).map_err(|e| e.to_string())?;
        let id = |n: String| ids.get(n.as_str()).copied().ok_or(format!("the interface has no {n}"));
        Ok(GoalNames { and: id("And".into())?, eq: id("Eq".into())?, bits: id(BITS.into())?, nil: id(format!("{BITS}.nil"))?, digits: [id(format!("{BITS}.b0"))?, id(format!("{BITS}.b1"))?] })
    }

    /// `goal ∧ f = f`.
    pub fn named(&self, goal: CodeTerm, finder: &[u8; 32]) -> CodeTerm {
        let k = |c| CodeTerm::Const(c, vec![]);
        let f = bits(finder).rev().fold(k(self.nil), |t, b| app(k(self.digits[b]), t));
        app(app(k(self.and), goal), app(app(app(CodeTerm::Const(self.eq, vec![1]), k(self.bits)), f.clone()), f))
    }
}

/// Add to `file` the theorem `thm ∧ f = f`, and give its name.
pub fn name_theorem(file: &mut LeanExportFile, thm: &str, finder: &[u8; 32]) -> Result<String, String> {
    let why = |e| format!("{e:?}");
    let goal = file.theorem_type(thm).map_err(why)?;
    let mut f = file.constant(&format!("{BITS}.nil"), &[]).map_err(why)?;
    let digits = [file.constant(&format!("{BITS}.b0"), &[]).map_err(why)?, file.constant(&format!("{BITS}.b1"), &[]).map_err(why)?];
    for b in bits(finder).rev() {
        f = file.apply(digits[b], &[f]);
    }
    let [and, intro, eq, refl, of, proof] = [("And", 0), ("And.intro", 0), ("Eq", 1), ("Eq.refl", 1), (BITS, 0), (thm, 0)].map(|(n, u)| file.constant(n, &vec![1; u]));
    let (eq, refl, of) = (eq.map_err(why)?, refl.map_err(why)?, of.map_err(why)?);
    let same = file.apply(eq, &[of, f, f]);
    let ty = file.apply(and.map_err(why)?, &[goal, same]);
    let itself = file.apply(refl, &[of, f]);
    let val = file.apply(intro.map_err(why)?, &[goal, same, proof.map_err(why)?, itself]);
    let name = format!("{thm}.named");
    file.add_theorem(&name, ty, val).map_err(why)?;
    Ok(name)
}
