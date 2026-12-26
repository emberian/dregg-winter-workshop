import Dsig.Verifier.ClaimBatchCRecv
import Dsig.Verifier.ClaimBatchCRun
import Dsig.Piop.TwistEndToEndChar2
import Dsig.BinField.ChallengeField
import Dsig.Tooth

/-! # The compiled claim-batch receiver over a challenge field, with the trust in Rust named

`ClaimBatchC.receiveC` (`cb_receive`) is `ClaimBatchC.receive` at `instRecv cx`, whose operations
are the bodiless externs `cb_*` that `dsig-slab/src/claim_batch_lean.rs` supplies. This module
states, in one place, what those externs must do for the soundness count of
`ClaimBatchCRun.receive_sound` to describe the run, and ends the count at a challenge field (`Dsig.BinField.ChallengeField`: `GF(2^320)` or `GF(2^192)`).

## Why the trust is stated per call

A map of instances from `instRecv cx` to the model (`ClaimBatchCRecv.RHom`, every operation for
every argument) cannot exist: a token is only the scratch list's length, so two pushes of
different values onto the same token return the same token and the map cannot tell the lists
apart (`no_universal_hom`). The same holds of handles in general: 2^64 handles closed under the
field operations cannot carry the subfield a challenge generates. So what Rust must satisfy is
stated at the calls the receiver makes:

* `Arena`: what the Rust arena holds at the end of an evaluation: the value of each handle
  (`val`, `Arena::public` in the transparent mode), its scratch list of handles (`scr`), and
  whether the evaluation did not fail (`ok`).
* `Call.<member>`: for each extern of `ClaimBatchC`'s classes, by its member's name, what one
  call must return, in terms of `Arena` and the model's environment: the point (`coord`, `eq`),
  the prover's messages (`recv`, `Env.P`) and the challenges (`draw`, `Env.ch`) are tied to
  what the arena holds here.
* `pair cx env A`: `receive` run once over both: each operation is the extern's call on the Rust
  handles and tokens and the model's operation on the model's values, and records whether the
  call met its `Call` clause; the branches follow the model (`env.isZ`, the scratch length,
  `env.w`), so the model's run is exactly its second component (`run_model`).
* `OpsSound cx env A t0 vs K defer`: the trust, one named hypothesis: Rust's words are `env.w`,
  its zero test is `env.isZ` of the value, and, if the evaluation did not fail, every call of the
  paired run met its clause and the scratch list ends at the run's last token. Each operand
  reached at a zero test must have a valid derivation and a public handle, including tests
  that skip a summand, and `len` of a token is the token. `batchWeight_fst` transfers the weight
  across all those branches.
* `audit Rs env A`, `calls_made`: the externs' own run (Rust's zero test, `len` and words for
  every branch) with the clause of each call it makes. Under `OpsSound` it is the paired run's
  Rust side, so its clauses hold: the trust is about the calls `cb_receive` makes
  (`receiveC_calls`, at the export).

The hiding mode's arena holds carried values: `Dsig.Verifier.HidEnd` reads `OpsSound` of them
under a mask bank.

## The results

* `accepts`: under `OpsSound`, if Rust's evaluation did not fail then the model's run accepts,
  and Rust's scratch list reads, entry by entry, as the model's.
* `receive_sound_ops`, `receive_sound_field`: `ClaimBatchCRun.receive_sound` with acceptance
  "Rust's evaluation did not fail" and the reduced claim's value read from Rust's scratch list,
  for every family of runs, one per challenge pair, each satisfying `OpsSound`. The receiver's own
  first check (`wordsOk`, `countOk`) is discharged; `Char2` is discharged at a challenge field (`Dsig.BinField.ChallengeField`: `GF(2^320)` or `GF(2^192)`). -/

namespace Dsig.Verifier.ClaimBatchCEnd

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit top
open Dsig.Verifier.ClaimBatchCDyn
open Dsig.Verifier.ClaimBatchCRecv (RHom receive_hom)
open Dsig.Verifier.ClaimBatchCSound (decode)
open Dsig.Verifier.ClaimBatchCRun (envAt eOf claimsOf)
open Dsig.Piop Dsig.Piop.Twist Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

/-! ## The universal map is impossible -/

/-- **No map of instances relates `cb_*` to the model for every argument.** A token of the
compiled instance is the scratch list's length, so `cb_push t 0` and `cb_push t 1` have the same
length, hence (`len`) are the same token, while the model's lists differ. So the trust cannot be
stated as `RHom φ ψ` from `instRecv cx` to `model env`: that hypothesis is never satisfied. -/
theorem no_universal_hom {F : Type} [LawfulIntegralDomain F] (cx : UInt64) (env : Env F)
    (φ : Hd cx → F) (ψ : Tk cx → St F)
    (h : RHom (H₁ := Hd cx) (T₁ := Tk cx) (H₂ := Model env) (T₂ := St F) φ ψ) : False := by
  have hk : ∀ x : Hd cx, (ψ (Ops.push (H := Hd cx) (T := Tk cx) (0 : UInt64) x)).s = (ψ (0 : UInt64)).s ++ [φ x] :=
    fun x => congrArg St.s (h.push (0 : UInt64) x)
  have hl : ∀ x : Hd cx, Ops.push (H := Hd cx) (T := Tk cx) (0 : UInt64) x
      = UInt64.ofNat ((ψ (0 : UInt64)).s.length + 1) := by
    intro x
    have e : Ops.len (H := Model env) (ψ (Ops.push (H := Hd cx) (T := Tk cx) (0 : UInt64) x))
        = Ops.push (H := Hd cx) (T := Tk cx) (0 : UInt64) x := h.len _
    rw [len_def, hk x, List.length_append, List.length_singleton] at e
    exact e.symm
  have e := congrArg (fun t => (ψ t).s)
    ((hl (Ops.zero (H := Hd cx))).trans (hl (Ops.one (H := Hd cx))).symm)
  simp only [hk] at e
  have e' := List.append_cancel_left e
  simp only [List.cons.injEq, and_true] at e'
  have hz : φ (Ops.zero (H := Hd cx)) = (zero : F) := h.zero
  have ho : φ (Ops.one (H := Hd cx)) = (one : F) := h.one
  rw [hz, ho] at e'
  exact LawfulIntegralDomain.zero_ne_one e'

/-! ## What the arena holds, and what each call must return -/

/-- What the Rust arena holds at the end of an evaluation: the value of each handle (in the
transparent mode `Arena::public`; a handle that names no value fails the evaluation), the scratch
list of handles, whether the evaluation did not fail (`!Arena::failed`), and which handles name
public values (every one in the transparent mode; a carried value of the hiding mode is never
tested as zero). -/
structure Arena (F : Type) where
  val : UInt64 → F
  scr : List UInt64
  ok : Bool
  pub : UInt64 → Prop

/-- The value Rust hands on as the reduced claim's: its scratch list's last entry. -/
def Arena.last {F : Type} (A : Arena F) : F := A.val (A.scr.getD (A.scr.length - 1) 0)

namespace Call

variable {F : Type} [LawfulCommRing F] (Rs : RecvOps UInt64 UInt64) (env : Env F) (A : Arena F)

/-- `cb_mul a b`: a handle of the product of the operands' values. -/
def mul (a b : UInt64) : Prop := A.val (Rs.mul a b) = CommRingOps.mul (A.val a) (A.val b)
/-- `cb_add a b`: a handle of the sum. -/
def add (a b : UInt64) : Prop := A.val (Rs.add a b) = CommRingOps.add (A.val a) (A.val b)
/-- `cb_zero`: a handle of `0`. -/
def zero : Prop := A.val (Rs.zero) = CommRingOps.zero
/-- `cb_one`: a handle of `1`. -/
def one : Prop := A.val (Rs.one) = CommRingOps.one
/-- `cb_coord i`: a handle of coordinate `i` of the model's point `env.x` (the claims' points,
then the challenges), zero past it. -/
def coord (i : UInt64) : Prop := A.val (Rs.coord i) = env.x.getD i.toNat CommRingOps.zero
/-- `cb_eq b n i`: a handle of `eq` of the point's coordinates `b .. b + n` at the low `n` bits
of `i`. -/
def eq (b n i : UInt64) : Prop := A.val (Rs.eq b n i) = eqVec (WiringCSound.vec env.x b n) i.toNat
/-- `cb_push t h`: `h` becomes entry `t` of the scratch list, and the new length is returned. -/
def push (t h : UInt64) : Prop := (Rs.push t h).toNat = t.toNat + 1 ∧ A.scr.getD t.toNat 0 = h
/-- `cb_get t i`: entry `i < t` of the scratch list. -/
def get (t i : UInt64) : Prop := i.toNat < t.toNat ∧ Rs.get t i = A.scr.getD i.toNat 0
/-- `cb_recv t tag k`, with `d` challenges drawn so far: the `k` values pushed are the first `k`
of the prover's message `tag` after those challenges (`env.P`). -/
def recv (t tag k : UInt64) (d : Nat) : Prop :=
  (Rs.recv t tag k).toNat = t.toNat + k.toNat ∧
    ∀ j, j < k.toNat → A.val (A.scr.getD (t.toNat + j) 0) = (env.P (env.ch.take d) tag.toNat).getD j CommRingOps.zero
/-- `cb_draw t`, with `d` challenges drawn so far: the value pushed is the model's next
challenge `env.ch[d]`. That the challenges are the transcript's is what this clause asks. -/
def draw (t : UInt64) (d : Nat) : Prop :=
  (Rs.draw t).toNat = t.toNat + 1 ∧ A.val (A.scr.getD t.toNat 0) = env.ch.getD d CommRingOps.zero
/-- `cb_assert_zero t h`: the token unchanged; an evaluation that did not fail had `h` zero. -/
def assertZero (t h : UInt64) : Prop := Rs.assertZero t h = t ∧ A.val h = CommRingOps.zero
/-- `cb_absorb t tag h`: the token unchanged. -/
def absorb (t tag h : UInt64) : Prop := Rs.absorb t tag h = t
/-- `cb_absorb_word t tag w`: the token unchanged. -/
def absorbWord (t tag w : UInt64) : Prop := Rs.absorbWord t tag w = t

end Call

/-! ## The paired run -/

section pair

variable {F : Type} [LawfulCommRing F]

/-- The scratch list of Rust reads as the model's state `σ` at the token `t`: `t` is its length,
every entry's value is the model's, and every check so far held. -/
def Inv (A : Arena F) (t : UInt64) (σ : St F) : Prop :=
  t.toNat = σ.s.length ∧ σ.ok = true ∧ ∀ j, j < σ.s.length → A.val (A.scr.getD j 0) = σ.s.getD j zero

/-- A handle of the paired run: Rust's handle, the model's value, and whether every call that
made it met its clause (then the two agree). -/
structure PH {F : Type} (A : Arena F) where
  a : UInt64
  v : F
  g : Prop
  agree : g → A.val a = v

/-- A token of the paired run: Rust's token, the model's state, and whether every call that made
it met its clause (then Rust's scratch list reads as the model's, `Inv`). -/
structure PT {F : Type} [LawfulCommRing F] (A : Arena F) where
  t : UInt64
  σ : St F
  g : Prop
  inv : g → Inv A t σ

/-- The handles of the paired run of the operations `Rs` against the model `env`. -/
abbrev Pair (_Rs : RecvOps UInt64 UInt64) (_env : Env F) (A : Arena F) : Type := PH A

/-- Its tokens. -/
abbrev PairT (_Rs : RecvOps UInt64 UInt64) (_env : Env F) (A : Arena F) : Type := PT A

theorem getD_snoc_left (s : List F) (x : F) (j : Nat) (h : j < s.length) : (s ++ [x]).getD j zero = s.getD j zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (s r : List F) (j : Nat) :
    (s ++ r).getD (s.length + j) zero = r.getD j zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

variable (Rs : RecvOps UInt64 UInt64) (env : Env F) (A : Arena F)

/-- `push` in the paired run. -/
def pPush (tk : PT A) (h : PH A) : PT A where
  t := Rs.push tk.t h.a
  σ := { tk.σ with s := tk.σ.s ++ [h.v] }
  g := tk.g ∧ h.g ∧ Call.push Rs A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1, i1]; simp, i2, fun j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j tk.σ.s.length with hj' | hj'
    · rw [getD_snoc_left _ _ _ hj']; exact i3 j hj'
    · have e : j = tk.σ.s.length := by omega
      subst e
      have := getD_append_right' tk.σ.s [h.v] 0
      simp only [Nat.add_zero] at this
      rw [this, ← i1, hc.2, h.agree gh]; rfl

/-- `get` in the paired run. -/
def pGet (tk : PT A) (i : UInt64) : PH A where
  a := Rs.get tk.t i
  v := tk.σ.s.getD i.toNat zero
  g := tk.g ∧ Call.get Rs A tk.t i
  agree := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, -, i3⟩ := tk.inv gt
    rw [hc.2]; exact i3 _ (i1 ▸ hc.1)

/-- `recv` in the paired run. -/
def pRecv (tk : PT A) (tag k : UInt64) : PT A where
  t := Rs.recv tk.t tag k
  σ := { tk.σ with s := tk.σ.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take tk.σ.d) tag.toNat).getD i zero }
  g := tk.g ∧ Call.recv Rs env A tk.t tag k tk.σ.d
  inv := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1, i1]; simp, i2, fun j hj => ?_⟩
    simp only [List.length_append, List.length_map, List.length_range] at hj
    rcases Nat.lt_or_ge j tk.σ.s.length with hj' | hj'
    · rw [show (tk.σ.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take tk.σ.d) tag.toNat).getD i zero).getD j zero
          = tk.σ.s.getD j zero by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']]
      exact i3 j hj'
    · obtain ⟨u, rfl⟩ : ∃ u, j = tk.σ.s.length + u := ⟨j - tk.σ.s.length, by omega⟩
      rw [getD_append_right', ← i1, hc.2 u (by omega)]
      simp [List.getD_eq_getElem?_getD, show u < k.toNat by omega]

/-- `draw` in the paired run. -/
def pDraw (tk : PT A) : PT A where
  t := Rs.draw tk.t
  σ := { tk.σ with s := tk.σ.s ++ [env.ch.getD tk.σ.d zero], d := tk.σ.d + 1 }
  g := tk.g ∧ Call.draw Rs env A tk.t tk.σ.d
  inv := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1, i1]; simp, i2, fun j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j tk.σ.s.length with hj' | hj'
    · rw [getD_snoc_left _ _ _ hj']; exact i3 j hj'
    · have e : j = tk.σ.s.length := by omega
      subst e
      have := getD_append_right' tk.σ.s [env.ch.getD tk.σ.d zero] 0
      simp only [Nat.add_zero] at this
      rw [this, ← i1, hc.2]; rfl

/-- `assertZero` in the paired run. -/
noncomputable def pAssertZero (tk : PT A) (h : PH A) : PT A where
  t := Rs.assertZero tk.t h.a
  σ := { tk.σ with ok := tk.σ.ok && isZeroB h.v }
  g := tk.g ∧ h.g ∧ Call.assertZero Rs A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1]; exact i1, ?_, i3⟩
    show (tk.σ.ok && isZeroB h.v) = true
    rw [i2, Bool.true_and, isZeroB_iff, ← h.agree gh, hc.2]

/-- `absorb` in the paired run. -/
def pAbsorb (tk : PT A) (tag : UInt64) (h : PH A) : PT A where
  t := Rs.absorb tk.t tag h.a
  σ := tk.σ
  g := tk.g ∧ h.g ∧ Call.absorb Rs tk.t tag h.a
  inv := fun ⟨gt, _, hc⟩ => by
    show Inv A (Rs.absorb tk.t tag h.a) tk.σ
    rw [show Rs.absorb tk.t tag h.a = tk.t from hc]; exact tk.inv gt

/-- `absorbWord` in the paired run. -/
def pAbsorbWord (tk : PT A) (tag w : UInt64) : PT A where
  t := Rs.absorbWord tk.t tag w
  σ := tk.σ
  g := tk.g ∧ Call.absorbWord Rs tk.t tag w
  inv := fun ⟨gt, hc⟩ => by
    show Inv A (Rs.absorbWord tk.t tag w) tk.σ
    rw [show Rs.absorbWord tk.t tag w = tk.t from hc]; exact tk.inv gt

/-- **The paired run's operations.** Each is the extern's call on Rust's handles and tokens
beside the model's operation (`ClaimBatchCDyn.model`) on its values and state, recording its
`Call` clause; the branches (`isZero`, `len`, `word`) are the model's. -/
noncomputable instance pair : RecvOps (Pair Rs env A) (PairT Rs env A) where
  mul p q := ⟨Rs.mul p.a q.a, mul p.v q.v, p.g ∧ q.g ∧ Call.mul Rs A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  add p q := ⟨Rs.add p.a q.a, add p.v q.v, p.g ∧ q.g ∧ Call.add Rs A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  zero := ⟨Rs.zero, zero, Call.zero Rs A, id⟩
  one := ⟨Rs.one, one, Call.one Rs A, id⟩
  coord i := ⟨Rs.coord i, env.x.getD i.toNat zero, Call.coord Rs env A i, id⟩
  eq b n i := ⟨Rs.eq b n i, eqVec (WiringCSound.vec env.x b n) i.toNat, Call.eq Rs env A b n i, id⟩
  word := env.w
  push := pPush Rs A
  get := pGet Rs A
  len tk := UInt64.ofNat tk.σ.s.length
  isZero p := env.isZ p.v
  recv := pRecv Rs env A
  draw := pDraw Rs env A
  assertZero := pAssertZero Rs A
  absorb := pAbsorb Rs A
  absorbWord := pAbsorbWord Rs A

/-- **The model's run is the paired run's second component**: the model values and states of
`pair` are a map of instances to `ClaimBatchCDyn.model env`. -/
theorem sndHom : RHom (H₁ := Pair Rs env A) (T₁ := PairT Rs env A) (H₂ := Model env) (T₂ := St F)
    (fun p => PH.v p) (fun tk => PT.σ tk) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  absorb _ _ _ := rfl
  absorbWord _ _ _ := rfl

/-- The paired run's first token: Rust's token `t0` over the claims' values `vs` (and, in the
deferred form, their weights), with the clause that Rust's scratch list reads as them. -/
def start (t0 : UInt64) (vs : List F) : PT A := ⟨t0, ⟨vs, 0, true⟩, Inv A t0 ⟨vs, 0, true⟩, id⟩

/-- The paired run of the claim batch's receiver. -/
noncomputable def run (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool) : PT A :=
  receive (H := Pair Rs env A) (T := PairT Rs env A) (start A t0 vs) K defer

/-- **The paired run's model component is `receive` at the model** (`receive_hom`). -/
theorem run_model (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool) :
    (run Rs env A t0 vs K defer).σ = receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K defer :=
  receive_hom (sndHom Rs env A) (start A t0 vs) K defer

/-! ## The actual zero-test sites

The weight has three sites: the running product in `eqGo`, the block factor in `axesGo`
and the segment selector in `segsGo`. Follow each short circuit. In particular a selector
that skips a whole segment still has to meet its clause, although its handle does not reach
the returned value. The projection proof below relates this traversal to `batchWeight`. -/

namespace Tests

section checks
variable {H T : Type} [Ops H T] (P : H → Prop)

local infixl:65 " ⊞ " => Ops.add
local infixl:70 " ⊠ " => Ops.mul

def eqLoop (b n k j : UInt64) (acc : H) : Prop :=
  if _h : j < n then
    P acc ∧ (Ops.isZero acc ≠ true →
      eqLoop b n k (j + 1) (acc ⊠ ClaimBatchC.eqBit (Ops.coord (b + j)) (ClaimBatchC.bit k j)))
  else True
termination_by (n - j).toNat
decreasing_by exact sub_succ_lt _h

def selector (b n k : UInt64) : Prop :=
  (k >>> n != 0) ≠ true → eqLoop P b n k 0 ClaimBatchC.one

def axes (zb nc sel kEnd k zpos rpos : UInt64) (acc : H) : Prop :=
  if _h : k < kEnd then
    let o := oA H + 4 * k
    let v := rd H o
    let x := rd H (o + 2)
    if rd H (o + 1) == 0 then
      let acc' := pairProd (zb + zpos) rpos x 0 (acc ⊠ eqAtC (zb + zpos + x) (v - x) (rd H (o + 3)))
      selector P (zb + zpos + x) (v - x) (rd H (o + 3)) ∧ P acc' ∧
        (Ops.isZero acc' ≠ true → axes zb nc sel kEnd (k + 1) (zpos + v) (rpos + x) acc')
    else axes zb nc sel kEnd (k + 1) (zpos + v) rpos
      (acc ⊠ (ClaimBatchC.one ⊞ prefixAt (zb + zpos) v x))
  else True
termination_by (kEnd - k).toNat
decreasing_by all_goals exact sub_succ_lt _h

def piece (zb rb nc q : UInt64) : Prop :=
  let o := oP H + 3 * q
  axes P zb (rb + nc) (rd H o) (rd H (o + 1) + rd H (o + 2)) (rd H (o + 1)) 6 (rb + 6) ClaimBatchC.one

def pieces (zb rb nc qEnd q : UInt64) : Prop :=
  if h : q < qEnd then piece P zb rb nc q ∧ pieces zb rb nc qEnd (q + 1) else True
termination_by (qEnd - q).toNat
decreasing_by exact sub_succ_lt h

def segments (zb rb n nc nS s : UInt64) : Prop :=
  if h : s < nS then
    let o := 6 + 4 * s
    let v := rd H (o + 1)
    let f : H := eqAtC (zb + v) (n - v) (rd H o >>> v)
    selector P (zb + v) (n - v) (rd H o >>> v) ∧ P f ∧
      (Ops.isZero f ≠ true → pieces P zb rb nc (rd H (o + 2) + rd H (o + 3)) (rd H (o + 2))) ∧
      segments zb rb n nc nS (s + 1)
  else True
termination_by (nS - s).toNat
decreasing_by exact sub_succ_lt h

def claim (zb rb : UInt64) : Prop :=
  isTiled H = true → segments P zb rb (nVars H) (ncVars H) (nSegs H) 0

def loop (zb rb n K i : UInt64) : Prop :=
  if h : i < K then claim P (zb + i * n) rb ∧ loop zb rb n K (i + 1) else True
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt h

def batch (K : UInt64) : Prop := loop P 0 (K * nVars H + 1) (nVars H) K 0

/-- The bad shape and deferred branches never compute a tiling weight. -/
def receiver (K : UInt64) (defer : Bool) : Prop :=
  (wordsOk H && countOk K) = true → defer = false → batch P K

end checks

/-- A projection of weight operations. Only the handles at which the branch condition
`P` is established have to commute with `isZero`. -/
structure Projection {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂]
    (P : H₁ → Prop) (φ : H₁ → H₂) : Prop where
  mul : ∀ a b, φ (Ops.mul a b) = Ops.mul (φ a) (φ b)
  add : ∀ a b, φ (Ops.add a b) = Ops.add (φ a) (φ b)
  zero : φ (Ops.zero (H := H₁)) = Ops.zero
  one : φ (Ops.one (H := H₁)) = Ops.one
  coord : ∀ i, φ (Ops.coord i) = Ops.coord i
  eq : ∀ b n i, φ (Ops.eq b n i) = Ops.eq b n i
  word : ∀ i, Ops.word H₁ i = Ops.word H₂ i
  isZero : ∀ x, P x → Ops.isZero x = Ops.isZero (φ x)

section projection

variable {H₁ T₁ H₂ T₂ : Type} [Ops H₁ T₁] [Ops H₂ T₂]
  {P : H₁ → Prop} {φ : H₁ → H₂} (hφ : Projection P φ)
include hφ

theorem rd_hom (i : UInt64) : rd H₁ i = rd H₂ i := hφ.word i
theorem oA_hom : oA H₁ = oA H₂ := by simp only [oA, oP, nSegs, nPieces, rd_hom hφ]
theorem oP_hom : oP H₁ = oP H₂ := by simp only [oP, nSegs, rd_hom hφ]

theorem axesVarsFrom_hom (kEnd k acc : UInt64) : axesVarsFrom H₁ kEnd k acc = axesVarsFrom H₂ kEnd k acc := by
  conv => lhs; rw [axesVarsFrom]
  conv => rhs; rw [axesVarsFrom]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_hom hφ, oA_hom hφ, axesVarsFrom_hom kEnd (k + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt h

theorem axesFreeFrom_hom (kEnd k acc : UInt64) : axesFreeFrom H₁ kEnd k acc = axesFreeFrom H₂ kEnd k acc := by
  conv => lhs; rw [axesFreeFrom]
  conv => rhs; rw [axesFreeFrom]
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, rd_hom hφ, oA_hom hφ, axesFreeFrom_hom kEnd (k + 1)]
  · simp only [h, ↓reduceDIte]
termination_by (kEnd - k).toNat
decreasing_by exact sub_succ_lt h

/-- The receiver's first check reads words only, so it is the same at both instances. -/
theorem wordsOk_hom : wordsOk H₁ = wordsOk H₂ := by
  have ha : axisOk H₁ = axisOk H₂ := funext fun a => by simp only [axisOk, rd_hom hφ, oA_hom hφ]
  have hp : ∀ v, pieceOk H₁ v = pieceOk H₂ v := fun v => funext fun q => by
    simp only [pieceOk, rd_hom hφ, oP_hom hφ, nAxes, ncVars, axesVarsFrom_hom hφ, axesFreeFrom_hom hφ]; rfl
  have hs : segOk H₁ = segOk H₂ := funext fun s => by simp only [segOk, rd_hom hφ, nVars, nPieces, hp]; rfl
  simp only [wordsOk, nVars, ncVars, isTiled, nSegs, nPieces, nAxes, rd_hom hφ, ha, hs]; rfl

theorem zero_hom : φ (ClaimBatchC.zero (H := H₁)) = ClaimBatchC.zero := hφ.zero
theorem one_hom : φ (ClaimBatchC.one (H := H₁)) = ClaimBatchC.one := hφ.one

theorem eqBit_hom (x : H₁) (b : Bool) : φ (ClaimBatchC.eqBit x b) = ClaimBatchC.eqBit (φ x) b := by
  unfold ClaimBatchC.eqBit; cases b <;> simp [hφ.add, one_hom hφ]

theorem pairProd_hom (a b k j : UInt64) (acc : H₁) :
    φ (pairProd a b k j acc) = pairProd a b k j (φ acc) := by
  conv => lhs; rw [pairProd]
  conv => rhs; rw [pairProd]
  by_cases h : j < k
  · simp only [h, ↓reduceDIte, pairProd_hom a b k (j + 1), hφ.mul, hφ.add, hφ.coord, one_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (k - j).toNat
decreasing_by exact sub_succ_lt h

theorem eqGo_hom (b n k j : UInt64) (acc : H₁) (hc : eqLoop P b n k j acc) :
    φ (eqGo b n k j acc) = eqGo b n k j (φ acc) := by
  conv => lhs; rw [eqGo]
  conv => rhs; rw [eqGo]
  rw [eqLoop] at hc
  by_cases h : j < n
  · simp only [h, ↓reduceDIte] at hc ⊢
    rw [← hφ.isZero acc hc.1]
    by_cases hz : Ops.isZero acc = true
    · simp only [hz, ↓reduceIte]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rw [eqGo_hom b n k (j + 1) _ (hc.2 hz), hφ.mul, eqBit_hom hφ, hφ.coord]
  · simp only [h, ↓reduceDIte]
termination_by (n - j).toNat
decreasing_by exact sub_succ_lt h

theorem eqAtC_hom (b n k : UInt64) (hc : selector P b n k) :
    φ (eqAtC (H := H₁) b n k) = eqAtC (H := H₂) b n k := by
  unfold eqAtC
  split
  · exact zero_hom hφ
  · rename_i h
    rw [eqGo_hom hφ _ _ _ _ _ (hc h), one_hom hφ]

theorem prefixGo_hom (zb live j : UInt64) (p e : H₁) :
    φ (prefixGo zb live j p e) = prefixGo zb live j (φ p) (φ e) := by
  conv => lhs; rw [prefixGo]
  conv => rhs; rw [prefixGo]
  by_cases h : 0 < j
  · simp only [h, ↓reduceDIte]
    split
    · rw [prefixGo_hom zb live (j - 1)]; simp only [hφ.add, hφ.mul, hφ.coord, one_hom hφ]
    · rw [prefixGo_hom zb live (j - 1)]; simp only [hφ.add, hφ.mul, hφ.coord, one_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by j.toNat
decreasing_by all_goals exact pred_lt h

theorem prefixAt_hom (zb v live : UInt64) : φ (prefixAt (H := H₁) zb v live) = prefixAt (H := H₂) zb v live := by
  unfold prefixAt; simp only [apply_ite φ, prefixGo_hom hφ, zero_hom hφ, one_hom hφ]

theorem axesGo_hom (zb nc sel kEnd k zpos rpos : UInt64) (acc : H₁)
    (hc : axes P zb nc sel kEnd k zpos rpos acc) :
    φ (axesGo zb nc sel kEnd k zpos rpos acc) = axesGo zb nc sel kEnd k zpos rpos (φ acc) := by
  conv => lhs; rw [axesGo]
  conv => rhs; rw [axesGo]
  rw [axes] at hc
  by_cases h : k < kEnd
  · simp only [h, ↓reduceDIte, ← rd_hom hφ, ← oA_hom hφ] at hc ⊢
    split at hc <;> rename_i ht
    · rw [ite_eq_left ht, ite_eq_left ht]
      have he := eqAtC_hom hφ _ _ _ hc.1
      rw [← he, ← hφ.mul, ← pairProd_hom hφ, ← hφ.isZero _ hc.2.1]
      split
      · exact zero_hom hφ
      · rename_i hz
        exact axesGo_hom zb nc sel kEnd (k + 1) _ _ _ (hc.2.2 hz)
    · rw [ite_eq_right ht, ite_eq_right ht, axesGo_hom zb nc sel kEnd (k + 1) _ _ _ hc, hφ.mul, hφ.add, one_hom hφ, prefixAt_hom hφ]
  · simp only [h, ↓reduceDIte, hφ.mul, hφ.eq]
termination_by (kEnd - k).toNat
decreasing_by all_goals exact sub_succ_lt h

theorem pieceTerm_hom (zb rb nc q : UInt64) (hc : piece P zb rb nc q) :
    φ (pieceTerm (H := H₁) zb rb nc q) = pieceTerm (H := H₂) zb rb nc q := by
  unfold pieceTerm
  simp only [← rd_hom hφ, ← oP_hom hφ, ← one_hom hφ]
  exact axesGo_hom hφ _ _ _ _ _ _ _ _ hc

theorem piecesGo_hom (zb rb nc qEnd q : UInt64) (acc : H₁) (hc : pieces P zb rb nc qEnd q) :
    φ (piecesGo zb rb nc qEnd q acc) = piecesGo zb rb nc qEnd q (φ acc) := by
  conv => lhs; rw [piecesGo]
  conv => rhs; rw [piecesGo]
  rw [pieces] at hc
  by_cases h : q < qEnd
  · simp only [h, ↓reduceDIte] at hc ⊢
    rw [piecesGo_hom zb rb nc qEnd (q + 1) _ hc.2, hφ.add, pieceTerm_hom hφ _ _ _ _ hc.1]
  · simp only [h, ↓reduceDIte]
termination_by (qEnd - q).toNat
decreasing_by exact sub_succ_lt h

theorem segsGo_hom (zb rb n nc nS s : UInt64) (acc : H₁) (hc : segments P zb rb n nc nS s) :
    φ (segsGo zb rb n nc nS s acc) = segsGo zb rb n nc nS s (φ acc) := by
  conv => lhs; rw [segsGo]
  conv => rhs; rw [segsGo]
  rw [segments] at hc
  by_cases h : s < nS
  · simp only [h, ↓reduceDIte, ← rd_hom hφ] at hc ⊢
    have he := eqAtC_hom hφ _ _ _ hc.1
    rw [← he, ← hφ.isZero _ hc.2.1]
    split
    · exact segsGo_hom zb rb n nc nS (s + 1) _ hc.2.2.2
    · rename_i hz
      rw [segsGo_hom zb rb n nc nS (s + 1) _ hc.2.2.2, hφ.add, hφ.mul,
        piecesGo_hom hφ _ _ _ _ _ _ (hc.2.2.1 hz), zero_hom hφ]
  · simp only [h, ↓reduceDIte]
termination_by (nS - s).toNat
decreasing_by all_goals exact sub_succ_lt h

theorem claimWeight_hom (zb rb : UInt64) (hc : claim P zb rb) :
    φ (claimWeight (H := H₁) zb rb) = claimWeight (H := H₂) zb rb := by
  have ht : isTiled H₂ = isTiled H₁ := by unfold isTiled; rw [rd_hom hφ]
  unfold claimWeight
  rw [ht]
  split
  · rename_i h
    rw [hφ.mul, pairProd_hom hφ, one_hom hφ, segsGo_hom hφ _ _ _ _ _ _ _ (hc h), zero_hom hφ]
    simp only [nVars, ncVars, nSegs, rd_hom hφ]
  · rw [pairProd_hom hφ, one_hom hφ]
    simp only [nVars, rd_hom hφ]

theorem batchGo_hom (zb rb n K : UInt64) (γ : H₁) (i : UInt64) (pw acc : H₁) (hc : loop P zb rb n K i) :
    φ (batchGo zb rb n K γ i pw acc) = batchGo zb rb n K (φ γ) i (φ pw) (φ acc) := by
  conv => lhs; rw [batchGo]
  conv => rhs; rw [batchGo]
  rw [loop] at hc
  by_cases h : i < K
  · simp only [h, ↓reduceDIte] at hc ⊢
    rw [batchGo_hom zb rb n K γ (i + 1) _ _ hc.2, hφ.mul, hφ.add, hφ.mul, claimWeight_hom hφ _ _ hc.1]
  · simp only [h, ↓reduceDIte]
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt h

/-- Branch agreement only on the tested handles suffices to transport the actual tiling
weight, including all short circuits. -/
theorem batchWeight_hom (K : UInt64) (hc : batch P K) :
    φ (ClaimBatchC.batchWeight (H := H₁) K) = ClaimBatchC.batchWeight (H := H₂) K := by
  unfold ClaimBatchC.batchWeight
  rw [batchGo_hom hφ _ _ _ _ _ _ _ _ hc, hφ.coord, one_hom hφ, zero_hom hφ]
  simp only [nVars, rd_hom hφ]

end projection

/-! ### The receiver around the weight

Outside the weight the receiver branches on words alone, and reads the scratch list at places
it computes from `len`. A projection of the receiver's operations has to commute with `len`
only on the tokens `G` holds of, and `G` of a token gives `G` of the token it was made from:
then `G` of the last token carries the whole run across (`receive_proj`). -/

/-- A projection of the receiver's operations: `Projection` on the handles, every token
operation carried by `ψ`, `len` on the tokens `G` holds of. -/
structure RProjection {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂]
    (P : H₁ → Prop) (G : T₁ → Prop) (φ : H₁ → H₂) (ψ : T₁ → T₂) : Prop extends Projection P φ where
  push : ∀ t h, ψ (Ops.push t h) = Ops.push (ψ t) (φ h)
  get : ∀ t i, φ (Ops.get t i) = Ops.get (ψ t) i
  len : ∀ t, G t → Ops.len (H := H₁) t = Ops.len (H := H₂) (ψ t)
  recv : ∀ t tag k, ψ (RecvOps.recv (H := H₁) t tag k) = RecvOps.recv (H := H₂) (ψ t) tag k
  draw : ∀ t, ψ (RecvOps.draw (H := H₁) t) = RecvOps.draw (H := H₂) (ψ t)
  assertZero : ∀ t h, ψ (RecvOps.assertZero t h) = RecvOps.assertZero (ψ t) (φ h)
  absorb : ∀ t tag h, ψ (RecvOps.absorb t tag h) = RecvOps.absorb (ψ t) tag (φ h)
  absorbWord : ∀ t tag w, ψ (RecvOps.absorbWord (H := H₁) t tag w) = RecvOps.absorbWord (H := H₂) (ψ t) tag w
  push_g : ∀ t (h : H₁), G (Ops.push t h) → G t
  recv_g : ∀ t tag k, G (RecvOps.recv (H := H₁) t tag k) → G t
  draw_g : ∀ t, G (RecvOps.draw (H := H₁) t) → G t
  assertZero_g : ∀ t (h : H₁), G (RecvOps.assertZero t h) → G t
  absorb_g : ∀ t tag (h : H₁), G (RecvOps.absorb t tag h) → G t
  absorbWord_g : ∀ t tag w, G (RecvOps.absorbWord (H := H₁) t tag w) → G t

section receiver

variable {H₁ T₁ H₂ T₂ : Type} [RecvOps H₁ T₁] [RecvOps H₂ T₂]
  {P : H₁ → Prop} {G : T₁ → Prop} {φ : H₁ → H₂} {ψ : T₁ → T₂} (hφ : RProjection P G φ ψ)
include hφ

theorem top_proj (t : T₁) (hg : G t) :
    φ (ClaimBatchC.top (H := H₁) t) = ClaimBatchC.top (H := H₂) (ψ t) := by
  unfold ClaimBatchC.top; rw [hφ.get, hφ.len t hg]

theorem absorbFrom_proj (tag e i : UInt64) (t : T₁) :
    ψ (absorbFrom (H := H₁) tag e i t) = absorbFrom (H := H₂) tag e i (ψ t) := by
  conv => lhs; rw [absorbFrom]
  conv => rhs; rw [absorbFrom]
  by_cases h : i < e
  · simp only [h, ↓reduceDIte]
    rw [absorbFrom_proj tag e (i + 1), hφ.absorb, hφ.get]
  · simp only [h, ↓reduceDIte]
termination_by (e - i).toNat
decreasing_by exact sub_succ_lt h

theorem absorbFrom_g (tag e i : UInt64) (t : T₁) (hg : G (absorbFrom (H := H₁) tag e i t)) : G t := by
  rw [absorbFrom] at hg
  by_cases h : i < e
  · simp only [h, ↓reduceDIte] at hg
    exact hφ.absorb_g _ _ _ (absorbFrom_g tag e (i + 1) _ hg)
  · simp only [h, ↓reduceDIte] at hg
    exact hg
termination_by (e - i).toNat
decreasing_by exact sub_succ_lt h

theorem rlcGo_proj (t : T₁) (b K : UInt64) (γ : H₁) (i : UInt64) (pw acc : H₁) :
    φ (rlcGo t b K γ i pw acc) = rlcGo (ψ t) b K (φ γ) i (φ pw) (φ acc) := by
  conv => lhs; rw [rlcGo]
  conv => rhs; rw [rlcGo]
  by_cases h : i < K
  · simp only [h, ↓reduceDIte]
    rw [rlcGo_proj t b K γ (i + 1), hφ.mul, hφ.add, hφ.mul, hφ.get]
  · simp only [h, ↓reduceDIte]
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt h

theorem roundNext_proj (claim c0 c2 r : H₁) :
    φ (roundNext claim c0 c2 r) = roundNext (φ claim) (φ c0) (φ c2) (φ r) := by
  unfold roundNext; simp only [hφ.add, hφ.mul]

theorem rounds_g (k : UInt64) (t : T₁) (hg : G (rounds (H := H₁) k t)) : G t := by
  rw [rounds] at hg
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte] at hg
    exact hφ.recv_g _ _ _ (hφ.draw_g _ (hφ.push_g _ _ (rounds_g (k - 1) _ hg)))
  · simp only [h, ↓reduceDIte] at hg
    exact hg
termination_by k.toNat
decreasing_by exact pred_lt h

theorem rounds_proj (k : UInt64) (t : T₁) (hg : G (rounds (H := H₁) k t)) :
    ψ (rounds (H := H₁) k t) = rounds (H := H₂) k (ψ t) := by
  rw [rounds] at hg
  conv => lhs; rw [rounds]
  conv => rhs; rw [rounds]
  by_cases h : 0 < k
  · simp only [h, ↓reduceDIte] at hg ⊢
    have g3 := hφ.push_g _ _ (rounds_g hφ (k - 1) _ hg)
    have g0 := hφ.recv_g _ _ _ (hφ.draw_g _ g3)
    rw [rounds_proj (k - 1) _ hg]
    simp only [hφ.push, roundNext_proj hφ, hφ.get, top_proj hφ t g0, hφ.len _ g3, hφ.draw, hφ.recv]
  · simp only [h, ↓reduceDIte]
termination_by k.toNat
decreasing_by exact pred_lt h

/-- **The receiver's run is carried by a projection**, from `G` of its last token and the
tests of the weight it computes. -/
theorem receive_proj (t : T₁) (K : UInt64) (defer : Bool)
    (hg : G (receive (H := H₁) t K defer)) (hc : receiver P K defer) :
    ψ (receive (H := H₁) t K defer) = receive (H := H₂) (ψ t) K defer := by
  have hwd : wordsOk H₁ = wordsOk H₂ := wordsOk_hom hφ.toProjection
  by_cases hb : (wordsOk H₁ && countOk K) = true
  · have hb' : (wordsOk H₂ && countOk K) = true := by rw [← hwd]; exact hb
    have hg0 := hg
    simp only [receive, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg0
    have g6 := hφ.push_g _ _ (hφ.push_g _ _ hg0)
    have g5 := hφ.assertZero_g _ _ g6
    have g4 := hφ.recv_g _ _ _ g5
    have g3 := rounds_g hφ _ _ g4
    have g2 := hφ.push_g _ _ g3
    have g1 := hφ.draw_g _ g2
    have n1 : ¬ (!(wordsOk H₁ && countOk K)) = true := by rw [hb]; decide
    have n2 : ¬ (!(wordsOk H₂ && countOk K)) = true := by rw [hb']; decide
    unfold receive
    rw [if_neg n1, if_neg n2]
    extract_lets t1 gB t2 γ t3 t4 eB t5 e w t6 t1' gB' t2' γ' t3' t4' eB' t5' e' w' t6'
    have h1 : ψ t1 = t1' := by simp only [t1, t1', absorbFrom_proj hφ, hφ.absorbWord]
    have hgB : gB = gB' := by
      show Ops.len (H := H₁) t1 = Ops.len (H := H₂) t1'
      rw [← h1]; exact hφ.len t1 g1
    have h2 : ψ t2 = t2' := by simp only [t2, t2', hφ.draw, h1]
    have hγ : φ γ = γ' := by simp only [γ, γ', hφ.get, h2, hgB]
    have h3 : ψ t3 = t3' := by
      simp only [t3, t3', hφ.push, rlcGo_proj hφ, h2, hγ, one_hom hφ.toProjection, zero_hom hφ.toProjection]
    have h4 : ψ t4 = t4' := by
      show ψ (rounds (H := H₁) (ncVars H₁) t3) = rounds (H := H₂) (ncVars H₂) t3'
      rw [rounds_proj hφ _ t3 g4, h3, show ncVars H₁ = ncVars H₂ from rd_hom hφ.toProjection 2]
    have heB : eB = eB' := by
      show Ops.len (H := H₁) t4 = Ops.len (H := H₂) t4'
      rw [← h4]; exact hφ.len t4 g4
    have h5 : ψ t5 = t5' := by simp only [t5, t5', hφ.recv, h4]
    have he : φ e = e' := by simp only [e, e', hφ.get, h5, heB]
    have hw : φ w = w' := by
      by_cases hd : defer = true
      · simp only [w, w']
        rw [if_pos hd, if_pos hd, rlcGo_proj hφ, h5, hγ, one_hom hφ.toProjection, zero_hom hφ.toProjection]
      · simp only [w, w']
        rw [if_neg hd, if_neg hd]
        exact batchWeight_hom hφ.toProjection K (hc hb (by simpa using hd))
    have h6 : ψ t6 = t6' := by simp only [t6, t6', hφ.assertZero, h5, hφ.add, hφ.mul, hφ.get, heB, he, hw]
    rw [hφ.push, hφ.push, h6, hw, he]
  · have p1 : (!(wordsOk H₁ && countOk K)) = true := by
      cases hx : (wordsOk H₁ && countOk K)
      · rfl
      · exact absurd hx hb
    have p2 : (!(wordsOk H₂ && countOk K)) = true := by rw [← hwd]; exact p1
    unfold receive
    rw [if_pos p1, if_pos p2, hφ.assertZero, one_hom hφ.toProjection]

end receiver

end Tests

/-- A tested operand must have a valid derivation and a public Rust handle.
In particular this applies to the result of a multiplication or addition. -/
def Testable (p : Pair Rs env A) : Prop := p.g ∧ A.pub p.a

/-- **The trust in Rust's operations, for one evaluation of `cb_receive`.** `Rs` are the
operations (for the Rust evaluation `cx`, `ClaimBatchC.instRecv cx`), `env` the model's environment (the statement's words, a zero test true only of zero,
the claims' points, the prover's messages, the challenges), `A` what the arena holds at its end,
`t0` the token `cb_receive` is given over the claims' values `vs`.

* `word`: `cb_word` reads the words `env.w`.
* `len`: a token is the scratch list's length, as the receiver reads it (`instRecv`'s `len` is
  the identity).
* `isZero`: `cb_is_zero` of a public handle is `env.isZ` of its value. The theorems hold for every test
  `env.isZ` true only of zero; the transparent arena's test is exact, which is such a test.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause,
  and Rust's scratch list began as `vs` (`start`).
* `tests`: each actual zero-test operand passed its clauses and is public.
* `done`: if the evaluation did not fail, the scratch list ends at the run's last token (the
  driver's check `t == arena.scratch().len()`).

Who discharges it: the Rust arena (`claim_batch_lean.rs` over `intmul_lean::Arena`, transparent
mode) and its driver. Lean does not see Rust; this is the one place the dependence is stated. -/
structure OpsSound (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool) : Prop where
  word : ∀ i, Rs.word i = env.w i
  len : ∀ t, Rs.len t = t
  isZero : ∀ h, A.pub h → Rs.isZero h = env.isZ (A.val h)
  calls : A.ok = true → (run Rs env A t0 vs K defer).g
  done : A.ok = true → A.scr.length = (run Rs env A t0 vs K defer).t.toNat
  tests : A.ok = true → Tests.receiver (Testable Rs env A) K defer

/-- A concrete skip decision always agrees, even when its tested handle will not
contribute to the weight. -/
theorem pair_isZero {t0 : UInt64} {vs : List F} {K : UInt64} {defer : Bool}
    (hs : OpsSound Rs env A t0 vs K defer) (p : Pair Rs env A) (hp : Testable Rs env A p) :
    Ops.isZero p = Rs.isZero p.a := by
  show env.isZ p.v = _
  rw [hs.isZero _ hp.2, p.agree hp.1]

/-- In a successful call on a valid shape that computes the weight, its paired handle
is exactly the handle the externs compute. The receiver's other branch uses deferred weights. -/
theorem batchWeight_fst {t0 : UInt64} {vs : List F} {K : UInt64}
    (hs : OpsSound Rs env A t0 vs K false) (hok : A.ok = true)
    (hw : (wordsOk (Pair Rs env A) && countOk K) = true) :
    (ClaimBatchC.batchWeight (H := Pair Rs env A) K).a = @ClaimBatchC.batchWeight UInt64 UInt64 Rs.toOps K := by
  letI : Ops UInt64 UInt64 := Rs.toOps
  have hφ : Tests.Projection (Testable Rs env A) (fun p => p.a) := {
    mul _ _ := rfl
    add _ _ := rfl
    zero := rfl
    one := rfl
    coord _ := rfl
    eq _ _ _ := rfl
    word i := (hs.word i).symm
    isZero p hp := pair_isZero Rs env A hs p hp }
  exact Tests.batchWeight_hom hφ K (hs.tests hok hw rfl)

/-- The two final pushes place the first handle in the penultimate slot. -/
theorem penultimate (t : PairT Rs env A) (w e : Pair Rs env A)
    (hg : (pPush Rs A (pPush Rs A t w) e).g)
    (hd : A.scr.length = (pPush Rs A (pPush Rs A t w) e).t.toNat) :
    2 ≤ A.scr.length ∧ A.scr.getD (A.scr.length - 2) 0 = w.a ∧ A.val w.a = w.v := by
  have he : (pPush Rs A (pPush Rs A t w) e).t.toNat = (pPush Rs A t w).t.toNat + 1 := hg.2.2.1
  have hw : (pPush Rs A t w).t.toNat = t.t.toNat + 1 := hg.1.2.2.1
  rw [he, hw] at hd
  refine ⟨by omega, ?_, w.agree hg.1.2.1⟩
  rw [show A.scr.length - 2 = t.t.toNat by omega]
  exact hg.1.2.2.2

/-- The weight stored in the accepted scratch list is the handle computed by the actual
operations, and its value is the model weight at the same point. -/
theorem weight_at_end {t0 : UInt64} {vs : List F} {K : UInt64}
    (hs : OpsSound Rs env A t0 vs K false) (hok : A.ok = true)
    (hw : (wordsOk (Pair Rs env A) && countOk K) = true) :
    2 ≤ A.scr.length ∧
    A.scr.getD (A.scr.length - 2) 0 = @ClaimBatchC.batchWeight UInt64 UInt64 Rs.toOps K ∧
    A.val (A.scr.getD (A.scr.length - 2) 0) = ClaimBatchC.batchWeight (H := Model env) K := by
  have hg := hs.calls hok
  have hd := hs.done hok
  simp only [run, receive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg hd
  obtain ⟨hl, hslot, hval⟩ := penultimate Rs env A _ (ClaimBatchC.batchWeight (H := Pair Rs env A) K) _ hg hd
  refine ⟨hl, hslot.trans (batchWeight_fst Rs env A hs hok hw), ?_⟩
  rw [hslot, hval]
  exact ClaimBatchCRecord.batchWeight_hom (sndHom Rs env A).toHom K

/-! ## The calls `cb_receive` makes

The paired run branches as the model does. `audit` is the externs' own run and nothing beside
it: the handles and tokens `Rs` returns, its own zero test, `len` and words for the control
flow, and with each handle and token the clauses of the calls that made it. The one thing it
keeps that Rust does not return is the number of challenges drawn, which the clauses of `recv`
and `draw` name the prover's message and the challenge by. -/

/-- A handle the externs returned, with the clauses of the calls that made it. -/
structure AH where
  a : UInt64
  g : Prop

/-- A token the externs returned, the challenges drawn before it, and the clauses of the calls
that made it. -/
structure AT where
  t : UInt64
  d : Nat
  g : Prop

/-- The handles of the externs' run. -/
abbrev Audit (_Rs : RecvOps UInt64 UInt64) (_env : Env F) (_A : Arena F) : Type := AH

/-- Its tokens. -/
abbrev AuditT (_Rs : RecvOps UInt64 UInt64) (_env : Env F) (_A : Arena F) : Type := AT

/-- **The externs' run, with the clause of every call.** Every branch is Rust's: `isZero`, `len`
and `word` are `Rs`'s on the handles and tokens `Rs` returned. -/
instance audit : RecvOps (Audit Rs env A) (AuditT Rs env A) where
  mul p q := ⟨Rs.mul p.a q.a, p.g ∧ q.g ∧ Call.mul Rs A p.a q.a⟩
  add p q := ⟨Rs.add p.a q.a, p.g ∧ q.g ∧ Call.add Rs A p.a q.a⟩
  zero := ⟨Rs.zero, Call.zero Rs A⟩
  one := ⟨Rs.one, Call.one Rs A⟩
  coord i := ⟨Rs.coord i, Call.coord Rs env A i⟩
  eq b n i := ⟨Rs.eq b n i, Call.eq Rs env A b n i⟩
  word := Rs.word
  push tk h := ⟨Rs.push tk.t h.a, tk.d, tk.g ∧ h.g ∧ Call.push Rs A tk.t h.a⟩
  get tk i := ⟨Rs.get tk.t i, tk.g ∧ Call.get Rs A tk.t i⟩
  len tk := Rs.len tk.t
  isZero p := Rs.isZero p.a
  recv tk tag k := ⟨Rs.recv tk.t tag k, tk.d, tk.g ∧ Call.recv Rs env A tk.t tag k tk.d⟩
  draw tk := ⟨Rs.draw tk.t, tk.d + 1, tk.g ∧ Call.draw Rs env A tk.t tk.d⟩
  assertZero tk h := ⟨Rs.assertZero tk.t h.a, tk.d, tk.g ∧ h.g ∧ Call.assertZero Rs A tk.t h.a⟩
  absorb tk tag h := ⟨Rs.absorb tk.t tag h.a, tk.d, tk.g ∧ h.g ∧ Call.absorb Rs tk.t tag h.a⟩
  absorbWord tk tag w := ⟨Rs.absorbWord tk.t tag w, tk.d, tk.g ∧ Call.absorbWord Rs tk.t tag w⟩

/-- The first token of the externs' run. Its clause is the paired run's: Rust's scratch list
reads as the claims' values `vs`, which the driver pushed. -/
def auditStart (t0 : UInt64) (vs : List F) : AT := ⟨t0, 0, Inv A t0 ⟨vs, 0, true⟩⟩

/-- The externs' run of the receiver, with the clauses of the calls it makes. -/
def audited (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool) : AT :=
  receive (H := Audit Rs env A) (T := AuditT Rs env A) (auditStart A t0 vs) K defer

/-- **The audited run is `cb_receive`'s**: its token is the one `receive` returns at the
externs, for every statement and with no hypothesis. -/
theorem audited_fst (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool) :
    (audited Rs env A t0 vs K defer).t = @receive UInt64 UInt64 Rs t0 K defer := by
  letI : RecvOps UInt64 UInt64 := Rs
  have h : RHom (H₁ := Audit Rs env A) (T₁ := AuditT Rs env A) (H₂ := UInt64) (T₂ := UInt64)
      (fun p => AH.a p) (fun tk => AT.t tk) := {
    mul _ _ := rfl
    add _ _ := rfl
    zero := rfl
    one := rfl
    coord _ := rfl
    eq _ _ _ := rfl
    word _ := rfl
    push _ _ := rfl
    get _ _ := rfl
    len _ := rfl
    isZero _ := rfl
    recv _ _ _ := rfl
    draw _ := rfl
    assertZero _ _ := rfl
    absorb _ _ _ := rfl
    absorbWord _ _ _ := rfl }
  exact receive_hom h (auditStart A t0 vs) K defer

/-- **The paired run is the externs' run.** Under `OpsSound`, when the evaluation did not fail,
the paired run's Rust token, its count of challenges and its clauses are those of the audited
run: every branch on a zero test, on `len` and on a word fell the same way. -/
theorem run_audited {t0 : UInt64} {vs : List F} {K : UInt64} {defer : Bool}
    (hs : OpsSound Rs env A t0 vs K defer) (hok : A.ok = true) :
    (⟨(run Rs env A t0 vs K defer).t, (run Rs env A t0 vs K defer).σ.d,
      (run Rs env A t0 vs K defer).g⟩ : AT) = audited Rs env A t0 vs K defer := by
  have hφ : Tests.RProjection (H₁ := Pair Rs env A) (T₁ := PairT Rs env A)
      (H₂ := Audit Rs env A) (T₂ := AuditT Rs env A) (Testable Rs env A) (fun tk => PT.g tk)
      (fun p => ⟨p.a, p.g⟩) (fun tk => ⟨tk.t, tk.σ.d, tk.g⟩) := {
    mul _ _ := rfl
    add _ _ := rfl
    zero := rfl
    one := rfl
    coord _ := rfl
    eq _ _ _ := rfl
    word i := (hs.word i).symm
    isZero p hp := pair_isZero Rs env A hs p hp
    push _ _ := rfl
    get _ _ := rfl
    len tk hg := by
      show UInt64.ofNat tk.σ.s.length = Rs.len tk.t
      rw [hs.len, ← (tk.inv hg).1, UInt64.ofNat_toNat]
    recv _ _ _ := rfl
    draw _ := rfl
    assertZero _ _ := rfl
    absorb _ _ _ := rfl
    absorbWord _ _ _ := rfl
    push_g _ _ h := h.1
    recv_g _ _ _ h := h.1
    draw_g _ h := h.1
    assertZero_g _ _ h := h.1
    absorb_g _ _ _ h := h.1
    absorbWord_g _ _ _ h := h.1 }
  exact Tests.receive_proj hφ (start A t0 vs) K defer (hs.calls hok) (hs.tests hok)

/-- **Every call `cb_receive` makes met its clause.** Under `OpsSound`, when the evaluation did
not fail: the clauses gathered along the externs' own run hold, and the token the paired run
ends at is the one `cb_receive` returns. -/
theorem calls_made {t0 : UInt64} {vs : List F} {K : UInt64} {defer : Bool}
    (hs : OpsSound Rs env A t0 vs K defer) (hok : A.ok = true) :
    (audited Rs env A t0 vs K defer).g ∧
      (run Rs env A t0 vs K defer).t = @receive UInt64 UInt64 Rs t0 K defer := by
  have e := run_audited Rs env A hs hok
  exact ⟨(congrArg AT.g e).mp (hs.calls hok),
    (congrArg AT.t e).trans (audited_fst Rs env A t0 vs K defer)⟩

/-- At the compiled instance a token is the scratch list's length, so `OpsSound.len` asks
nothing of Rust there. -/
theorem instRecv_len (cx t : UInt64) : (instRecv cx).len t = t := rfl

/-- **`cb_receive` returns the paired run's token, and every call it made met its clause**:
`calls_made` at the compiled instance, whose run is the export `ClaimBatchC.receiveC`. -/
theorem receiveC_calls {cx t0 : UInt64} {vs : List F} {K defer : UInt64}
    (hs : OpsSound (instRecv cx) env A t0 vs K (defer != 0)) (hok : A.ok = true) :
    (audited (instRecv cx) env A t0 vs K (defer != 0)).g ∧
      receiveC cx t0 K defer = (run (instRecv cx) env A t0 vs K (defer != 0)).t :=
  ⟨(calls_made (instRecv cx) env A hs hok).1, (calls_made (instRecv cx) env A hs hok).2.symm⟩

theorem not_max_lt (x : UInt64) : ¬ ((0 : UInt64) - 1).toNat < x.toNat := by
  have hx := x.toNat_lt
  have hm : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := by decide
  omega

/-- A `len` that answers `0` is refused on every statement the receiver takes. The receiver
reads the claim before the last value at `len t - 1`, which would lie past every scratch list:
the clause of that `get` fails in the externs' run, whatever the paired run's clauses say. -/
#tooth zero_len_refused : ∀ (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool),
    (∀ t, Rs.len t = 0) → (wordsOk (Audit Rs env A) && countOk K) = true →
    ¬ (audited Rs env A t0 vs K defer).g := by
  intro t0 vs K defer hlen hb hg
  simp only [audited, receive, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
  obtain ⟨⟨⟨-, ⟨⟨-, ⟨h, -⟩⟩, -, -⟩, -⟩, -, -⟩, -, -⟩ := hg
  change (Rs.len _ - 1).toNat < _ at h
  simp only [hlen] at h
  exact not_max_lt _ h

/-- Publicity cannot be erased at the first running-product test, even when all
computed values and handles are unchanged. -/
#tooth private_accumulator_refused :
    ∀ (p : Pair Rs env A), ¬ A.pub p.a → ∀ b n k j, j < n →
      ¬ Tests.eqLoop (Testable Rs env A) b n k j p := by
  intro p hn b n k j h bad
  rw [Tests.eqLoop, dite_eq_left h] at bad
  exact hn bad.1.2

/-- The paired run reads the words `cb_word` reads. -/
theorem pair_word {t0 : UInt64} {vs : List F} {K : UInt64} {defer : Bool}
    (hs : OpsSound Rs env A t0 vs K defer) (i : UInt64) : Ops.word (Pair Rs env A) i = Rs.word i :=
  (hs.word i).symm

/-- **If Rust's evaluation did not fail, the model's run accepts**, and Rust's scratch list is
exactly as long as the model's and reads as it entry by entry. -/
theorem accepts {t0 : UInt64} {vs : List F} {K : UInt64} {defer : Bool}
    (hs : OpsSound Rs env A t0 vs K defer) (hok : A.ok = true) :
    (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K defer).ok = true ∧
      A.scr.length = (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K defer).s.length ∧
      ∀ j, j < (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K defer).s.length →
        A.val (A.scr.getD j 0) = (receive (H := Model env) (T := St F) ⟨vs, 0, true⟩ K defer).s.getD j zero := by
  obtain ⟨i1, i2, i3⟩ := (run Rs env A t0 vs K defer).inv (hs.calls hok)
  rw [run_model] at i1 i2 i3
  exact ⟨i2, (hs.done hok).trans i1, i3⟩

end pair

/-! ## The count, at the field the verifier runs over -/

theorem length_filter_mono {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · have hq := h x (by simp) hp
      simp [hp, hq, ih']
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq, ih']

section count

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

omit [DecidableEq F] in
theorem last_eq (s mid : List F) (w e : F) : (s ++ mid ++ [w, e]).getD ((s ++ mid ++ [w, e]).length - 1) zero = e := by
  simp [List.getD_eq_getElem?_getD]

/-- **Soundness of `cb_receive`, with Rust's operations trusted in the named sense `OpsSound`.**
On the words `env.w`, for `K` claims at the points `env.pts` with the values `vs`, one of them
false of the logical table `(decode env.w).logical W`: for every family of evaluations, one per
challenge pair `p = (γ, ρ ∈ S^nc)`, each satisfying `OpsSound` against the model with the
challenges `γ :: ρ`, the pairs on which the evaluation did not fail and the value Rust hands on
(`Arena.last`) is `W~(ρ)` are at most `((K - 1) |S| + |S| · 2 nc) · |S|^nc / |S|`.

Hypotheses and who discharges them: `h2` (the field; `receive_sound_field`); `hvs`, `hpts`
(the driver `claim_batch_lean::receive` lays out one value and `n` coordinates per claim); `hS`
(the challenge set); `hfalse` (the false statement); `hrun` (`OpsSound`, the Rust arena). The
receiver's own check of the words and of `K` is not assumed: a statement it refuses fails every
evaluation that satisfies `OpsSound`. -/
theorem receive_sound_ops (h2 : Char2 F) (env : Env F) (K : UInt64) (vs : List F) (hvs : vs.length = K.toNat)
    (hpts : env.pts.length = K.toNat * (env.w 1).toNat) (S : List F) (hS : S.Nodup) (W : List Bool → F)
    (hfalse : ∃ c ∈ claimsOf env K vs, ¬ c.Holds ((decode env.w).logical W))
    (Rs : F × List F → RecvOps UInt64 UInt64) (A : F × List F → Arena F) (t0 : UInt64)
    (hrun : ∀ p, OpsSound (Rs p) (envAt env p.1 p.2) (A p) t0 vs K false) :
    ((coinPairs S (tuples S (env.w 2).toNat)).filter (fun p =>
        (A p).ok && decide (mle p.2 W = (A p).last))).length * S.length
      ≤ ((K.toNat - 1) * S.length + S.length * ((env.w 2).toNat * 2)) * S.length ^ (env.w 2).toNat := by
  by_cases hc : wordsOk (Model env) = true ∧ countOk K = true
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_))
      (ClaimBatchCRun.receive_sound h2 env hc.1 K hc.2 vs hvs hpts S hS W hfalse)
    intro p hp hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨hok, hv⟩ := hr
    have hρ := mem_tuples_length S _ p.2 (ClaimBatchCRun.mem_coinPairs_snd _ _ p hp)
    have hok' : wordsOk (Model (envAt env p.1 p.2)) = true := by
      rw [ClaimBatchCRun.wordsOk_w (env₁ := envAt env p.1 p.2) (env₂ := env) rfl]; exact hc.1
    obtain ⟨-, mid, hs⟩ := ClaimBatchCRun.receive_model h2 (envAt env p.1 p.2) hok' K hc.2 vs hvs p.1 p.2 hρ rfl hpts
    obtain ⟨hacc, hlen, hent⟩ := accepts (Rs p) (envAt env p.1 p.2) (A p) (hrun p) hok
    refine ⟨hacc, ?_⟩
    rw [hv]
    unfold Arena.last
    rw [hlen, hent _ (by rw [hs]; simp), hs, last_eq]
    rfl
  · have hnil : ∀ p, (A p).ok = false := by
      intro p
      cases hA : (A p).ok
      · rfl
      · exfalso
        have hm := (accepts (Rs p) (envAt env p.1 p.2) (A p) (hrun p) hA).1
        have hw : wordsOk (Model (envAt env p.1 p.2)) = wordsOk (Model env) :=
          ClaimBatchCRun.wordsOk_w (env₁ := envAt env p.1 p.2) (env₂ := env) rfl
        have hb : (!(wordsOk (Model (envAt env p.1 p.2)) && countOk K)) = true := by
          rw [hw]
          cases h1 : wordsOk (Model env) <;> cases h3 : countOk K <;> simp_all
        unfold ClaimBatchC.receive at hm
        simp only [hb, ↓reduceIte] at hm
        simp only [assertZero_def, one_def, Bool.true_and] at hm
        exact LawfulIntegralDomain.zero_ne_one ((isZeroB_iff _).1 hm).symm
    rw [List.filter_eq_nil_iff.2 (fun p _ => by simp [hnil p])]
    simp

end count

open Dsig.BinField (ChallengeField) in
/-- **`receive_sound_ops` over a challenge field** (`bin320`: `GF(2^320)`; `bin192`:
`GF(2^192)`): the field's characteristic discharged (`ChallengeField.char2`). What remains: the
input layout (`hvs`, `hpts`), the challenge set (`hS`), the false statement (`hfalse`), and
`OpsSound` of each evaluation (`hrun`). -/
theorem receive_sound_field (F : ChallengeField) (env : Env F.E) (K : UInt64) (vs : List F.E) (hvs : vs.length = K.toNat)
    (hpts : env.pts.length = K.toNat * (env.w 1).toNat) (S : List F.E) (hS : S.Nodup)
    (W : List Bool → F.E) (hfalse : ∃ c ∈ claimsOf env K vs, ¬ c.Holds ((decode env.w).logical W))
    (Rs : F.E × List F.E → RecvOps UInt64 UInt64) (A : F.E × List F.E → Arena F.E) (t0 : UInt64)
    (hrun : ∀ p, OpsSound (Rs p) (envAt env p.1 p.2) (A p) t0 vs K false) :
    ((coinPairs S (tuples S (env.w 2).toNat)).filter (fun p =>
        (A p).ok && decide (mle p.2 W = (A p).last))).length * S.length
      ≤ ((K.toNat - 1) * S.length + S.length * ((env.w 2).toNat * 2)) * S.length ^ (env.w 2).toNat :=
  receive_sound_ops F.char2 env K vs hvs hpts S hS W hfalse Rs A t0 hrun

#assert_std_axioms no_universal_hom sndHom run_model accepts pair_isZero pair_word receive_sound_ops
  receive_sound_field Tests.batchWeight_hom batchWeight_fst penultimate weight_at_end private_accumulator_refused
  Tests.wordsOk_hom Tests.receive_proj audited_fst run_audited calls_made zero_len_refused
  instRecv_len receiveC_calls

end Dsig.Verifier.ClaimBatchCEnd
