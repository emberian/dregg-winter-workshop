-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningScheduleBudget

/-!
# The bound verifier's transcript as a permutation strategy

Issue the blocks to the same oracle used by the prover. Collect replies
at marked calls, squeeze as many additional blocks as the indices need,
then hand the verifier's actual coins to the Merkle continuation.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.BinPcsVerify
open Dsig.Spine.FiatShamir.Lazy (S Log padEmpty stream)
open Dsig.Spine.OpeningIop
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Next := List S → Strategy Output
abbrev Merkle := Output → Coins → Strategy Output

def walk : Tape → S → Next → Strategy Output
  | [], _, k => k []
  | (mark,b)::bs, s, k =>
    .fwd (argument s b) fun y => walk bs y (fun ys => k (if mark then y::ys else ys))

def edges (p : S → S) : Tape → S → Log
  | [], _ => []
  | (_,b)::bs, s =>
    let x := argument s b
    (x,p x) :: edges p bs (p x)

theorem edges_length (p : S → S) (bs : Tape) (s : S) :
    (edges p bs s).length = bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons a bs ih => obtain ⟨_,_⟩ := a; simp [edges, ih]

theorem walk_run (p pinv : S → S) (bs : Tape) (s : S) (k : Next) :
    let rest := (k ((starts p bs s).map p)).run p pinv
    (walk bs s k).run p pinv = (rest.1, edges p bs s ++ rest.2) := by
  induction bs generalizing s k with
  | nil => rfl
  | cons a bs ih =>
    obtain ⟨mark,b⟩ := a
    cases mark <;> simp only [walk, Strategy.run, edges, starts, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, ih, List.cons_append]

theorem walk_within (bs : Tape) (s : S) (k : Next) (v q : Nat)
    (hk : ∀ ys, (k ys).Within v) (bound : bs.length + v ≤ q) :
    (walk bs s k).Within q := by
  induction bs generalizing s k q v with
  | nil =>
    suffices mono : ∀ (a : Strategy Output) (n : Nat), a.Within n → n ≤ q → a.Within q from
      mono _ v (hk []) (by simpa using bound)
    intro a
    clear bound
    induction a generalizing q with
    | done => intro n _ _; cases q <;> trivial
    | fwd x k ih | inv x k ih =>
      rintro (_ | n) h hq
      · exact False.elim h
      cases q with
      | zero => omega
      | succ q => exact fun y => ih y q n (h y) (by omega)
  | cons a bs ih =>
    obtain ⟨mark,b⟩ := a
    rw [List.length_cons] at bound
    cases q with
    | zero => omega
    | succ q =>
      rw [walk, Strategy.Within]
      intro y
      exact ih y _ v q (fun ys => hk _) (by omega)

/-- The remaining blocks contain only continuation words. There is no
additional selection on a refill. -/
def refills (r : Row) : Tape := List.replicate (r.queries / 17) (true, [])

theorem refill_read (p : S → S) (n : Nat) (s : S) :
    (starts p (List.replicate n (true,[])) s).map p = stream padEmpty p n (padEmpty s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, starts]
    simp only [↓reduceIte, List.map_cons, ih]
    rfl

def unpack (r : Row) : List Bool → List S → List S → List OpCoin
  | _, [], _ => []
  | [], y::_, zs => [coin r (y::zs)]
  | two::ks, y::ys, zs =>
    .pair (fieldAt y 0, if two then fieldAt y 5 else Dsig.Piop.CommRingOps.zero) :: unpack r ks ys zs

theorem unpack_eq (r : Row) (p : S → S) (ks : List Bool) (xs : List S) :
    let ys := xs.map p
    let last := ys.getD ks.length {}
    unpack r ks ys ((starts p (refills r) last).map p) = readCoins r p ks xs := by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      dsimp only [refills]
      rw [refill_read]
      rfl
  | cons two ks ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.map_cons, List.length_cons, List.getD_cons_succ, unpack, readCoins]
      exact congrArg (_ :: ·) (ih xs)

def assemble (r : Row) (cs : List OpCoin) :=
  coinsOf r (cs.map fun c => (noOpMsg,c))

theorem assemble_eq (r : Row) (c : Coins) (h : c.rs.length = wordVars r) :
    assemble r (((c.eta,c.alpha)::c.rs).map OpCoin.pair ++ [.query c.powWord c.qIdx]) = c := by
  have htx : (((c.eta,c.alpha)::c.rs).map OpCoin.pair ++ [OpCoin.query c.powWord c.qIdx]).map
      (fun z => (noOpMsg,z)) = fsTxOf emptyProof noOpMsg.2 c := by
    simp [fsTxOf, noOpMsg, List.map_map, Function.comp_def]
  rw [assemble, htx]
  exact coinsOf_fsTxOf r _ _ _ h

def actual (r : Row) (o : Output) (p : S → S) :=
  coinsBoundP p (.turboShake r.target.digestBytes) r o.pf (@stmtTranscript (Permutation.of p) r o)

def resume (r : Row) (o : Output) (m : Merkle) (ys : List S) : Strategy Output :=
  let ks := kinds (commands r o)
  walk (refills r) (ys.getD ks.length {}) fun zs => m o (assemble r (unpack r ks ys zs))

def continuation (r : Row) (m : Merkle) (o : Output) :=
  walk (tape r o) {} (resume r o m)

def calls (r : Row) (o : Output) (p : S → S) : Log :=
  let ks := kinds (commands r o)
  let ys := (starts p (tape r o) {}).map p
  edges p (tape r o) {} ++ edges p (refills r) (ys.getD ks.length {})

/-- All continuation calls precede the Merkle check. Its challenges
are the very `coinsBoundP` of the strategy's output. -/
theorem continuation_run (r : Row) (hr : r.shapeOk = true) (m : Merkle) (o : Output) (p pinv : S → S) :
    let check := (m o (actual r o p)).run p pinv
    (continuation r m o).run p pinv = (check.1, calls r o p ++ check.2) := by
  letI := Permutation.of p
  have h := tape_coins r o (commands_ready r o)
  have len : (actual r o p).rs.length = wordVars r :=
    (length_coinsBound_rs (.turboShake r.target.digestBytes) r o.pf (stmtTranscript r o)).trans
      (shape_facts r hr).1
  let ks := kinds (commands r o)
  let ys := (starts p (tape r o) {}).map p
  have eq : assemble r (unpack r ks ys ((starts p (refills r) (ys.getD ks.length {})).map p)) =
      actual r o p := by
    rw [show unpack r ks ys _ = readCoins r p ks (starts p (tape r o) {}) from
      unpack_eq r p ks (starts p (tape r o) {})]
    unfold ks
    change readCoins r p (kinds (commands r o)) (starts p (tape r o) {}) = _ at h
    rw [h]
    exact assemble_eq r _ len
  simp only [continuation, walk_run, resume, calls, List.append_assoc]
  unfold ys ks at eq
  rw [eq]

def eligible (r : Row) (pre : Nat) (o : Output) : Prop :=
  r.shapeOk = true ∧ WellFormed r o ∧ claimsBad r o.claims = false ∧
    shapeBad r o.claims o.pf = false ∧ prefixBlocks o.pre ≤ pre

open Classical in
noncomputable def complete (r : Row) (pre : Nat) (m : Merkle) : Continuation :=
  fun o => if eligible r pre o then continuation r m o else .done o

theorem complete_within (r : Row) (pre : Nat) (m : Merkle)
    (hm : ∀ o, eligible r pre o → ∀ c, (m o c).Within (8645 * r.queries)) (o : Output) :
    (complete r pre m o).Within (verifierCalls r + pre) := by
  unfold complete
  split
  · rename_i he
    have ht := tape_cost r o he.1 he.2.1 he.2.2.1 he.2.2.2.1
    have hp := he.2.2.2.2
    unfold continuation
    apply walk_within _ _ _ (r.queries / 17 + 8645 * r.queries)
    · intro ys
      unfold resume
      exact walk_within _ _ _ _ _ (fun zs => hm _ he _) (by simp [refills])
    · unfold verifierCalls
      omega
  · cases verifierCalls r + pre <;> trivial

theorem eligible_of_accepts (r : Row) (hr : r.shapeOk = true) (o : Output)
    (p : S → S) (ha : Accepts p r o) (hw : WellFormed r o) (pre : Nat) (hp : prefixBlocks o.pre ≤ pre) :
    eligible r pre o := by
  letI := Permutation.of p
  have h := (verifyBound_ok_iff (.turboShake r.target.digestBytes) r o.root o.claims o.pf
    (stmtTranscript r o)).mp ha
  exact ⟨hr, hw, h.1, h.2.1, hp⟩

#assert_std_axioms walk_run walk_within refill_read unpack_eq continuation_run complete_within eligible_of_accepts
end Dsig.Spine.OpeningFs.Query.Schedule
