import Dsig.Verifier.WordRowsCSound
import Dsig.Spine.IntMulSound
import Dsig.Piop.TwistNodes

/-! # The compiled word-row receiver at the model: its rounds

`Dsig.Verifier.WordRowsC.receive` is the flat word coprocessor's whole verifier after its
header, which `dsig-slab` runs compiled (`word_rows_lean.rs`, `WordAndCo::verify_in`). Here its
operations act on a field `F` itself and on a state `St` (`model`), as
`Dsig.Verifier.ClaimBatchCDyn`'s do: the field operations, a zero test that answers true only for
zero (`Env.isZ`), the point (the challenges in the order drawn, `Env.ch`) and `eq` on it as
`WordRowsCSound.instModel` reads them, `strideSum` the compiled `WiringC.strideSum` at that
point, the scratch list, `recv` appending the prover's message for the challenges drawn so far
(`Env.P`, a prover strategy), `draw` appending the next challenge, `assertZero` conjoining
`h = 0` to the state's verdict, `node` the environment's nodes (`Env.nd`) and `inv` the field's
inverse. That the Rust operations compute these is the contract of `dsig-slab/src/word_rows_lean.rs`
and `dsig-slab/src/intmul_lean.rs`, outside the proof.

* `drawN_model`: drawing `k` challenges pushes them and keeps the verdict.
* `roundNext_eval`, `quadRounds_model`: in characteristic two the inner rounds end at
  `Dsig.Spine.IntMulSound.scRunC` of the messages along the challenges.
* `cubicNext_eq`: in characteristic two, with `a ∉ {0, 1}`, the receiver's degree-three round is
  `Dsig.Piop.Twist.nodeNext` at the nodes `0, 1, a, a + 1` (`wNode a`), the Lagrange interpolant
  of the decoded values (`poly::interpolate_at` at `domain_node(0 .. 3)`, `domain_node(3) =
  domain_node(2) + 1` in `GF(2^64)`).
* `cubicRounds_model`: the outer rounds push five entries each, draw one challenge each, keep
  the verdict, and end at the fold of `nodeNext` along the challenges, which is
  `Dsig.Piop.Twist.scRunNodes` for messages of three values (`sumcheck_sound_terms_nodes`
  bounds it for every prover strategy).
-/

namespace Dsig.Verifier.WordRowsCDyn

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit top roundNext
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (roundCoeffs scRunC)
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

/-! ## The model -/

/-- The environment of an evaluation: the statement's words, the zero test, the nodes, the
prover's strategy (the message of tag `k` after the challenges drawn so far) and the challenges
in the order drawn. -/
structure Env (F : Type) [LawfulField F] where
  w : UInt64 → UInt64
  isZ : F → Bool
  isZ_ok : ∀ v, isZ v = true → v = CommRingOps.zero
  nd : UInt64 → F
  P : List F → Nat → List F
  ch : List F

/-- The state of an evaluation: the scratch list, the number of challenges drawn, and whether
every `assertZero` so far held. -/
structure St (F : Type) where
  s : List F
  d : Nat
  ok : Bool

section base

variable {F : Type} [LawfulField F]

/-- Field elements of the model. -/
abbrev Model (_ : Env F) : Type := F

/-- `h = 0` as a Boolean (the model's check). -/
noncomputable def isZeroB (h : F) : Bool := @decide (h = zero) (Classical.propDecidable _)

theorem isZeroB_iff (h : F) : isZeroB h = true ↔ h = zero := by
  unfold isZeroB; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The evaluator's environment (`WordRowsCSound`'s) at the point of the challenges. -/
def Env.wenv (env : Env F) : WiringCSound.Env F := ⟨env.ch, env.w, env.isZ, env.isZ_ok⟩

noncomputable instance model (env : Env F) : RecvOps (Model env) (St F) where
  mul a b := (mul (a : F) (b : F) : F)
  add a b := (add (a : F) (b : F) : F)
  zero := (zero : F)
  one := (one : F)
  coord i := env.ch.getD i.toNat (zero : F)
  eq b n i := (eqVec (WiringCSound.vec env.ch b n) i.toNat : F)
  word := env.w
  push t h := { t with s := t.s ++ [(h : F)] }
  get t i := t.s.getD i.toNat zero
  len t := UInt64.ofNat t.s.length
  isZero v := env.isZ v
  addEqMul a h b n i := (add (a : F) (mul (h : F) (eqVec (WiringCSound.vec env.ch b n) i.toNat)) : F)
  strideSum t zb K wb n base stride count :=
    { t with s := WiringC.strideSum (H := WiringCSound.Model env.wenv) t.s zb K wb n base stride count }
  recv t tag k :=
    { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero }
  draw t := { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 }
  assertZero t h := { t with ok := t.ok && isZeroB (h : F) }
  node i := env.nd i
  inv h := LawfulField.inv (h : F)

section model

variable {env : Env F}

@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = (mul (a : F) (b : F) : F) := rfl
@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = (add (a : F) (b : F) : F) := rfl
@[simp] theorem zero_def : (WordRowsC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (WordRowsC.one : Model env) = (one : F) := rfl
@[simp] theorem word_def (i : UInt64) : Ops.word (Model env) i = env.w i := rfl
@[simp] theorem push_def (t : St F) (h : Model env) :
    Ops.push (H := Model env) t h = { t with s := t.s ++ [(h : F)] } := rfl
@[simp] theorem get_def (t : St F) (i : UInt64) : (Ops.get t i : Model env) = t.s.getD i.toNat zero := rfl
@[simp] theorem len_def (t : St F) : Ops.len (H := Model env) t = UInt64.ofNat t.s.length := rfl
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.ch.getD i.toNat zero := rfl
@[simp] theorem recv_def (t : St F) (tag k : UInt64) :
    RecvOps.recv (H := Model env) t tag k
      = { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero } := rfl
@[simp] theorem draw_def (t : St F) :
    RecvOps.draw (H := Model env) t = { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 } := rfl
@[simp] theorem assertZero_def (t : St F) (h : Model env) :
    RecvOps.assertZero t h = { t with ok := t.ok && isZeroB (h : F) } := rfl
@[simp] theorem node_def (i : UInt64) : (RecvOps.node (T := St F) i : Model env) = env.nd i := rfl
@[simp] theorem inv_def (h : Model env) : (RecvOps.inv (T := St F) h : Model env) = LawfulField.inv (h : F) := rfl

end model

/-! ## Drawing -/

section loops

variable {env : Env F}

/-- The last entry of a list, zero for an empty one. -/
def last (s : List F) : F := s.getD (s.length - 1) zero

theorem last_snoc (s : List F) (x : F) : last (s ++ [x]) = x := by
  simp [last]

theorem top_model (t : St F) (h : t.s.length < 2 ^ 64) : (WordRowsC.top (H := Model env) t : F) = last t.s := by
  show t.s.getD (UInt64.ofNat t.s.length - 1).toNat zero = _
  unfold last
  by_cases h0 : t.s.length = 0
  · simp [h0]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [UInt64.toNat_ofNat_of_lt' h]; simp; omega)), UInt64.toNat_ofNat_of_lt' h]
    simp

/-- **Drawing `k` challenges** pushes the next `k` the environment draws and keeps the verdict. -/
theorem drawN_model : ∀ (m : Nat) (k : UInt64) (t : St F), k.toNat = m →
    drawN (H := Model env) k t
      = { s := t.s ++ (List.range m).map (fun j => env.ch.getD (t.d + j) zero), d := t.d + m, ok := t.ok }
  | 0, k, t, hk => by
    have h : ¬ 0 < k := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega
    rw [drawN, dite_eq_right_of_eq_false (eq_false h)]
    simp
  | m + 1, k, t, hk => by
    have h : 0 < k := UInt64.lt_iff_toNat_lt.2 (by simp; omega)
    have hk' : (k - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hk]; simp
    rw [drawN, dite_eq_left_of_eq_true (eq_true h), draw_def, drawN_model m (k - 1) _ hk']
    simp only [List.append_assoc, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
      List.singleton_append]
    congr 1
    · congr 2
      apply List.map_congr_left
      intro j _
      simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]
    · omega

end loops

end base

/-! ## The inner rounds -/

section rounds

variable {F : Type} [LawfulField F] {env : Env F}

/-- **In characteristic two the receiver's degree-two round is the decompressed one**:
`roundNext` at the message's first two entries is `roundCoeffs 2` of the message, evaluated at
the challenge. -/
theorem roundNext_eval (h2 : Char2 F) (c r : F) (m : List F) :
    (WordRowsC.roundNext (H := Model env) c (m.getD 0 zero) (m.getD 1 zero) r : F)
      = UniPoly.eval ⟨roundCoeffs 2 c m⟩ r := by
  have hc : roundCoeffs 2 c m = [m.getD 0 zero, sub (sub (sub c (m.getD 0 zero)) (m.getD 0 zero)) (m.getD 1 zero),
      m.getD 1 zero] := rfl
  show add (m.getD 0 zero) (mul r (add (add c (m.getD 1 zero)) (mul r (m.getD 1 zero))))
    = UniPoly.evalCoeffs (roundCoeffs 2 c m) r
  rw [hc]
  show _ = add (m.getD 0 zero) (mul r (add (sub (sub (sub c (m.getD 0 zero)) (m.getD 0 zero)) (m.getD 1 zero))
    (mul r (add (m.getD 1 zero) (mul r zero)))))
  have hcc : add (add c (m.getD 0 zero)) (m.getD 0 zero) = c := by rw [add_assoc, add_self_char2 h2, add_zero]
  rw [LawfulCommRing.mul_zero, add_zero, sub_char2 h2, sub_char2 h2, sub_char2 h2, hcc]

/-- **The inner rounds.** From a state whose last entry is the claim `c`, `quadRounds` over the
challenges `rs` (the next `|rs|` the environment draws) pushes four entries per round, draws
`|rs|` challenges, keeps the verdict, and ends at `scRunC Q 2 pref c rs`, the compressed rounds
of the messages `Q` (`hP`: the message of tag `2` after `j` more challenges is
`Q (pref ++ rs.take j)`). -/
theorem quadRounds_model (h2 : Char2 F) (Q : List F → List F) :
    ∀ (rs pref : List F) (t : St F) (k : UInt64), k.toNat = rs.length →
      t.s.length + 4 * rs.length < 2 ^ 64 →
      (∀ j, j < rs.length → env.ch.getD (t.d + j) zero = rs.getD j zero) →
      (∀ j, j < rs.length → env.P (env.ch.take (t.d + j)) 2 = Q (pref ++ rs.take j)) →
      (quadRounds (H := Model env) k t).d = t.d + rs.length ∧ (quadRounds (H := Model env) k t).ok = t.ok ∧
        (quadRounds (H := Model env) k t).s.length = t.s.length + 4 * rs.length ∧
        (∃ mid, (quadRounds (H := Model env) k t).s = t.s ++ mid) ∧
        last (quadRounds (H := Model env) k t).s = scRunC Q 2 pref (last t.s) rs
  | [], pref, t, k, hk, _, _, _ => by
    have h : ¬ 0 < k := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at hk this; omega
    rw [quadRounds, dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨rfl, rfl, by simp, ⟨[], by simp⟩, rfl⟩
  | r :: rs, pref, t, k, hk, hlen, hch, hP => by
    have h : 0 < k := UInt64.lt_iff_toNat_lt.2 (by simp at hk ⊢; omega)
    have hk' : (k - 1).toNat = rs.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp at hk ⊢; omega)), hk]; simp
    have hr : env.ch.getD t.d zero = r := by simpa using hch 0 (by simp)
    have hm : env.P (env.ch.take t.d) 2 = Q pref := by simpa using hP 0 (by simp)
    simp only [List.length_cons] at hlen
    have h2' : (2 : UInt64).toNat = 2 := rfl
    have hsz : UInt64.size = 2 ^ 64 := rfl
    have g3 : (UInt64.ofNat (t.s.length + 3) - 3).toNat = t.s.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp)), UInt64.toNat_ofNat_of_lt' (by omega)]; simp
    have g2 : (UInt64.ofNat (t.s.length + 3) - 2).toNat = t.s.length + 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp)), UInt64.toNat_ofNat_of_lt' (by omega)]; simp
    have g1 : (UInt64.ofNat (t.s.length + 3) - 1).toNat = t.s.length + 2 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp)), UInt64.toNat_ofNat_of_lt' (by omega)]; simp
    have e2 : List.map (fun i => (Q pref).getD i zero) (List.range 2)
        = [(Q pref).getD 0 zero, (Q pref).getD 1 zero] := rfl
    have hs3 : t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero] ++ [r]
        = t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r] := by simp
    have q0 : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).getD t.s.length zero = (Q pref).getD 0 zero := by
      simp [List.getD_eq_getElem?_getD]
    have q1 : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).getD (t.s.length + 1) zero
        = (Q pref).getD 1 zero := by
      simp [List.getD_eq_getElem?_getD]
    have q2 : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).getD (t.s.length + 2) zero = r := by
      simp [List.getD_eq_getElem?_getD]
    have hstep : quadRounds (H := Model env) k t = quadRounds (H := Model env) (k - 1)
        { s := t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r, UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r],
          d := t.d + 1, ok := t.ok } := by
      rw [quadRounds, dite_eq_left_of_eq_true (eq_true h)]
      simp only [recv_def, draw_def, len_def, get_def, push_def, h2', hm, hr, e2, hs3]
      have hlen : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).length = t.s.length + 3 := by simp
      rw [hlen, g3, g2, g1, q0, q1, q2, top_model t (by omega), roundNext_eval (env := env) h2]
      simp
    have ih := quadRounds_model h2 Q rs (pref ++ [r])
      { s := t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r, UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r],
        d := t.d + 1, ok := t.ok } (k - 1) hk' (by simp; omega)
      (fun j hj => by
        have := hch (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hP (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j, List.take_succ_cons] using this)
    rw [hstep]
    obtain ⟨hd, hok, hl, ⟨mid, hmid⟩, hlast⟩ := ih
    refine ⟨by rw [hd]; simp; omega, hok, by rw [hl]; simp; omega, ⟨[(Q pref).getD 0 zero, (Q pref).getD 1 zero, r,
      UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r] ++ mid, by rw [hmid]; simp⟩, ?_⟩
    rw [hlast]
    have hl4 : last (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r,
        UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r]) = UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r := by
      simp [last]
    rw [hl4]
    rfl

end rounds

/-! ## The outer rounds -/

section cubic

variable {F : Type} [LawfulField F] {env : Env F}

/-- The nodes the outer rounds are sent at: `0, 1, a, a + 1`, which are `domain_node(0 .. 3)` of
`GF(2^64)` for `a = domain_node(2)` (the bit patterns `0, 1, 2, 3`). -/
def wNode (a : F) (i : Nat) : F := if i = 0 then zero else if i = 1 then one else if i = 2 then a else add a one

/-- `c (y0 p0 + y1 p1 + y2 p2 + y3 p3)` as `interpAt`'s sum orders it. -/
theorem scale_sum4 (c y0 y1 y2 y3 p0 p1 p2 p3 : F) :
    mul c (add (add (add (mul y0 p0) (mul y1 p1)) (mul y2 p2)) (mul y3 p3))
      = add (add (add (add zero (mul y0 (mul p0 c))) (mul y1 (mul p1 c))) (mul y2 (mul p2 c))) (mul y3 (mul p3 c)) := by
  have h : ∀ y p : F, mul c (mul y p) = mul y (mul p c) := fun y p => by rw [mul_comm c, mul_assoc]
  rw [zero_add, left_distrib, left_distrib, left_distrib, h, h, h, h]

/-- **In characteristic two the receiver's degree-three round is `reduce_round`**: `cubicNext`
with `c = (a² + a)⁻¹` is `nodeNext` at the nodes `0, 1, a, a + 1` of the message `[m0, m1, m2]`
against the claim, the Lagrange interpolant of `m0, claim - m0, m1, m2` at the challenge
(`Dsig.Piop.Twist.interpAt`). Every Lagrange denominator over these nodes is `a (a + 1)`. -/
theorem cubicNext_eq (h2 : Char2 F) (a claim m0 m1 m2 r : F) :
    (WordRowsC.cubicNext (H := Model env) (LawfulField.inv (add (mul a a) a)) a claim m0 m1 m2 r : F)
      = nodeNext (wNode a) claim [m0, m1, m2] r := by
  have e1 : add one (add a one) = a := by rw [add_comm, add_assoc, add_self_char2 h2, add_zero]
  have e2 : add a (add a one) = one := by rw [← add_assoc, add_self_char2 h2, zero_add]
  have e3 : add (add a one) one = a := by rw [add_assoc, add_self_char2 h2, add_zero]
  have e4 : add (add a one) a = one := by rw [add_comm, e2]
  have hD0 : prodSkip (fun j => sub (wNode a 0) (wNode a j)) 0 4 = mul a (add a one) := by
    simp [prodSkip, wNode, sub_char2 h2, zero_add, one_mul]
  have hD1 : prodSkip (fun j => sub (wNode a 1) (wNode a j)) 1 4 = mul a (add a one) := by
    simp only [prodSkip, wNode, sub_char2 h2]
    simp [add_zero, one_mul, mul_one, e1, add_comm one a, mul_comm (add a one) a]
  have hD2 : prodSkip (fun j => sub (wNode a 2) (wNode a j)) 2 4 = mul a (add a one) := by
    simp [prodSkip, wNode, sub_char2 h2, add_zero, one_mul, mul_one, e2]
  have hD3 : prodSkip (fun j => sub (wNode a 3) (wNode a j)) 3 4 = mul a (add a one) := by
    simp only [prodSkip, wNode, sub_char2 h2]
    simp [add_zero, one_mul, mul_one, e3, e4, mul_comm (add a one) a]
  have hc : add (mul a a) a = mul a (add a one) := by rw [left_distrib, mul_one]
  show _ = interpAt (wNode a) (decodeRound claim [m0, m1, m2]) 4 r
  unfold interpAt
  simp only [sumTo]
  rw [hD0, hD1, hD2, hD3]
  have n0 : prodSkip (fun j => sub r (wNode a j)) 0 4 = mul (add r one) (mul (add r a) (add (add r a) one)) := by
    simp [prodSkip, wNode, sub_char2 h2, one_mul, mul_assoc, add_assoc]
  have n1 : prodSkip (fun j => sub r (wNode a j)) 1 4 = mul r (mul (add r a) (add (add r a) one)) := by
    simp [prodSkip, wNode, sub_char2 h2, one_mul, mul_one, add_zero, mul_assoc, add_assoc]
  have n2 : prodSkip (fun j => sub r (wNode a j)) 2 4 = mul r (mul (add r one) (add (add r a) one)) := by
    simp [prodSkip, wNode, sub_char2 h2, one_mul, mul_one, add_zero, mul_assoc, add_assoc]
  have n3 : prodSkip (fun j => sub r (wNode a j)) 3 4 = mul r (mul (add r one) (add r a)) := by
    simp [prodSkip, wNode, sub_char2 h2, one_mul, mul_one, add_zero, mul_assoc]
  rw [n0, n1, n2, n3]
  simp only [decodeRound, List.getD_cons_zero, List.getD_cons_succ, sub_char2 h2]
  rw [← hc, ← scale_sum4]
  rfl

/-- The outer rounds' claims: from the claim `c`, each round's next claim is `nodeNext` at the
nodes `wNode a` of the message `Q` sends after the challenges so far. -/
def nodeRun (a : F) (Q : List F → List F) : List F → F → List F → F
  | _, c, [] => c
  | pref, c, r :: rs => nodeRun a Q (pref ++ [r]) (nodeNext (wNode a) c (Q pref) r) rs

/-- For a strategy that sends three values a round, `nodeRun` is the node-value sum-check
verifier `Dsig.Piop.Twist.scRunNodes` of degree three, which `sumcheck_sound_terms_nodes`
bounds. -/
theorem scRunNodes_eq_nodeRun [DecidableEq F] (a : F) (Q : List F → List F) (hQ : ∀ p, (Q p).length = 3) :
    ∀ (rs pref : List F) (c : F), scRunNodes (wNode a) Q (fun _ => 3) pref c rs = some (nodeRun a Q pref c rs)
  | [], _, _ => rfl
  | r :: rs, pref, c => by
    rw [scRunNodes, ite_eq_left_iff.mpr (fun hn => absurd ⟨hQ pref, by rw [hQ pref]; decide⟩ hn), scRunNodes_eq_nodeRun a Q hQ rs]
    rfl

/-- **The outer rounds.** From a state whose last entry is the claim `c`, `cubicRounds` with
`c' = (a² + a)⁻¹` over the challenges `rs` (the next `|rs|` the environment draws) pushes five
entries per round, draws `|rs|` challenges, keeps the verdict, and ends at `nodeRun a Q pref c rs`
(`hP`: the three values of the message of tag `0` after `j` more challenges are
`Q (pref ++ rs.take j)`). -/
theorem cubicRounds_model (h2 : Char2 F) (a : F) (Q : List F → List F) :
    ∀ (rs pref : List F) (t : St F) (k : UInt64), k.toNat = rs.length →
      t.s.length + 5 * rs.length < 2 ^ 64 →
      (∀ j, j < rs.length → env.ch.getD (t.d + j) zero = rs.getD j zero) →
      (∀ j, j < rs.length → (List.range 3).map (fun i => (env.P (env.ch.take (t.d + j)) 0).getD i zero)
        = Q (pref ++ rs.take j)) →
      (cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a k t).d = t.d + rs.length ∧
        (cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a k t).ok = t.ok ∧
        (cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a k t).s.length = t.s.length + 5 * rs.length ∧
        (∃ mid, (cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a k t).s = t.s ++ mid) ∧
        last (cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a k t).s = nodeRun a Q pref (last t.s) rs
  | [], pref, t, k, hk, _, _, _ => by
    have h : ¬ 0 < k := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at hk this; omega
    rw [cubicRounds, dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨rfl, rfl, by simp, ⟨[], by simp⟩, rfl⟩
  | r :: rs, pref, t, k, hk, hlen, hch, hP => by
    have h : 0 < k := UInt64.lt_iff_toNat_lt.2 (by simp at hk ⊢; omega)
    have hk' : (k - 1).toNat = rs.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp at hk ⊢; omega)), hk]; simp
    have hr : env.ch.getD t.d zero = r := by simpa using hch 0 (by simp)
    have hm : (List.range 3).map (fun i => (env.P (env.ch.take t.d) 0).getD i zero) = Q pref := by
      simpa using hP 0 (by simp)
    simp only [List.length_cons] at hlen
    have h3' : (3 : UInt64).toNat = 3 := rfl
    have h0' : (0 : UInt64).toNat = 0 := rfl
    have hsz : UInt64.size = 2 ^ 64 := rfl
    have g : ∀ q : Nat, 1 ≤ q → q ≤ 4 →
        (UInt64.ofNat (t.s.length + 4) - UInt64.ofNat q).toNat = t.s.length + 4 - q := by
      intro q hq1 hq4
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]; omega)),
        UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]
    have e3 : List.map (fun i => (env.P (env.ch.take t.d) 0).getD i zero) (List.range 3) = [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero)] := rfl
    have hQ : Q pref = [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero)] := by rw [← hm, e3]
    have hs4 : t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero)] ++ [r] = t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r] := by simp
    have hstep : cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a k t
        = cubicRounds (H := Model env) (LawfulField.inv (add (mul a a) a)) a (k - 1)
          { s := t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r, nodeNext (wNode a) (last t.s) (Q pref) r], d := t.d + 1, ok := t.ok } := by
      rw [cubicRounds, dite_eq_left_of_eq_true (eq_true h)]
      simp only [recv_def, draw_def, len_def, get_def, push_def, h3', h0', e3, hr, hs4]
      have hlen4 : (t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r]).length = t.s.length + 4 := by simp
      rw [hlen4, show (4 : UInt64) = UInt64.ofNat 4 from rfl, show (3 : UInt64) = UInt64.ofNat 3 from rfl,
        show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (1 : UInt64) = UInt64.ofNat 1 from rfl,
        g 4 (by omega) (by omega), g 3 (by omega) (by omega), g 2 (by omega) (by omega), g 1 (by omega) (by omega)]
      have v0 : (t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r]).getD (t.s.length + 4 - 4) zero = ((env.P (env.ch.take t.d) 0).getD 0 zero) := by simp [List.getD_eq_getElem?_getD]
      have v1 : (t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r]).getD (t.s.length + 4 - 3) zero = ((env.P (env.ch.take t.d) 0).getD 1 zero) := by
        rw [show t.s.length + 4 - 3 = t.s.length + 1 by omega]; simp [List.getD_eq_getElem?_getD]
      have v2 : (t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r]).getD (t.s.length + 4 - 2) zero = ((env.P (env.ch.take t.d) 0).getD 2 zero) := by
        rw [show t.s.length + 4 - 2 = t.s.length + 2 by omega]; simp [List.getD_eq_getElem?_getD]
      have v3 : (t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r]).getD (t.s.length + 4 - 1) zero = r := by
        rw [show t.s.length + 4 - 1 = t.s.length + 3 by omega]; simp [List.getD_eq_getElem?_getD]
      rw [v0, v1, v2, v3, top_model t (by omega), cubicNext_eq (env := env) h2, hQ]
      simp
    have ih := cubicRounds_model h2 a Q rs (pref ++ [r])
      { s := t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r, nodeNext (wNode a) (last t.s) (Q pref) r], d := t.d + 1, ok := t.ok } (k - 1) hk'
      (by simp; omega)
      (fun j hj => by
        have := hch (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hP (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j, List.take_succ_cons] using this)
    rw [hstep]
    obtain ⟨hd, hok, hl, ⟨mid, hmid⟩, hlast⟩ := ih
    refine ⟨by rw [hd]; simp; omega, hok, by rw [hl]; simp; omega,
      ⟨[((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r, nodeNext (wNode a) (last t.s) (Q pref) r] ++ mid, by rw [hmid]; simp⟩, ?_⟩
    rw [hlast]
    have hl5 : last (t.s ++ [((env.P (env.ch.take t.d) 0).getD 0 zero), ((env.P (env.ch.take t.d) 0).getD 1 zero), ((env.P (env.ch.take t.d) 0).getD 2 zero), r, nodeNext (wNode a) (last t.s) (Q pref) r])
        = nodeNext (wNode a) (last t.s) (Q pref) r := by
      simp [last]
    rw [hl5]
    rfl

end cubic

#assert_std_axioms drawN_model roundNext_eval quadRounds_model cubicNext_eq scRunNodes_eq_nodeRun cubicRounds_model

end Dsig.Verifier.WordRowsCDyn
