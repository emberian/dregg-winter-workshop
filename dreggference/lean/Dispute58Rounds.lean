-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ColDisputeRounds

/-!
The Dispute58 integration test compares every active interval with the Rust account at each
transition. For each legal step, try an honest opening there and a single changed residue
there. The false trace uses the first-disagreement challenger at each depth.
-/

open Dreggference.ColDispute Dreggference.ColDispute.Wire58

private def dot (i : Nat) : F :=
  ⟨(Q_STREAM - (i+1)) % Q_STREAM, Nat.mod_lt _ q58Pos⟩

private def render (snap : Snapshot) : String :=
  let w := snap.window
  let lvl := if snap.scale = .superChunk then 1 else 0
  s!"{snap.status.byte}/{lvl}/{count snap.scale w}/{w.lo}/{w.hi}/{w.start.val}/{w.target.val}"

def main : IO Unit := do
  for n in [31, 32, 33, 2048, 2049, 2081] do
    let h : Fin n → F := fun i => dot i.val
    -- Tabulate the actual prefix function once and share it across all picks.
    let sums := (Array.range (n+1)).map (running h (zZero _ q58Pos))
    let p := fun i => sums[i]?.getD (zZero _ q58Pos)
    -- The six timeout or endpoint-fault paths, using the Rust FaultKind numbers.
    for mode in [2, 3, 4, 5, 10, 11] do
      let who : Worker := fun s w =>
        if (mode = 2 ∧ s = .chunk) ∨ (mode = 3 ∧ s = .step) then none
        else some fun i =>
          let x := p (cut s w i)
          if i = count s w ∧ ((mode = 4 ∧ s = .chunk) ∨ (mode = 5 ∧ s = .step))
            then zAdd _ q58Pos x ⟨1, by decide⟩ else x
      let chooser : Challenger := fun s w _ =>
        if (mode = 10 ∧ s = .chunk) ∨ (mode = 11 ∧ s = .step) then [] else [count s w - 1]
      let t := run h (p n) who chooser
      let some verdict := t.verdict | throw (IO.userError s!"unexpected refusal at {n}/{mode}")
      let code : Status := if verdict = .slashWorker then .slash else .exonerate
      IO.println s!"{n} fault {mode} {String.intercalate " " (t.events.map render)} {code.byte}"
    for j in [:n] do
      for fraud in [false, true] do
        let worker := fun i =>
          if fraud && j < i then zAdd _ q58Pos (p i) ⟨1, by decide⟩ else p i
        let chooser : Challenger := fun s w v =>
          count s w :: (if fraud then challenge p s w v else [(j - w.lo) / s.stride])
        let t := run h (worker n) (truthful worker) chooser
        let some verdict := t.verdict | throw (IO.userError s!"unexpected refusal at {n}/{j}")
        let code : Status := if verdict = .slashWorker then .slash else .exonerate
        IO.println s!"{n} {j} {fraud} {String.intercalate " " (t.events.map render)} {code.byte}"
