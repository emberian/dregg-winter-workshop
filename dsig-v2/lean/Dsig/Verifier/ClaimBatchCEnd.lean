import Dsig.Verifier.ClaimBatchCRecv
import Dsig.Verifier.ClaimBatchCRun
import Dsig.Piop.TwistEndToEndChar2
import Dsig.BinField.ChallengeField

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
  paired run met its clause and the scratch list ends at the run's last token. With the first
  two, the paired run branches as `cb_receive` does wherever its handles agree
  (`pair_isZero`, `pair_word`), so its calls are the ones `cb_receive` makes.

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

/-- **The trust in Rust's operations, for one evaluation of `cb_receive`.** `Rs` are the
operations (for the Rust evaluation `cx`, `ClaimBatchC.instRecv cx`), `env` the model's environment (the statement's words, a zero test true only of zero,
the claims' points, the prover's messages, the challenges), `A` what the arena holds at its end,
`t0` the token `cb_receive` is given over the claims' values `vs`.

* `word`: `cb_word` reads the words `env.w`.
* `isZero`: `cb_is_zero` of a public handle is `env.isZ` of its value. The theorems hold for every test
  `env.isZ` true only of zero; the transparent arena's test is exact, which is such a test.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause,
  and Rust's scratch list began as `vs` (`start`).
* `done`: if the evaluation did not fail, the scratch list ends at the run's last token (the
  driver's check `t == arena.scratch().len()`).

Who discharges it: the Rust arena (`claim_batch_lean.rs` over `intmul_lean::Arena`, transparent
mode) and its driver. Lean does not see Rust; this is the one place the dependence is stated. -/
structure OpsSound (t0 : UInt64) (vs : List F) (K : UInt64) (defer : Bool) : Prop where
  word : ∀ i, Rs.word i = env.w i
  isZero : ∀ h, A.pub h → Rs.isZero h = env.isZ (A.val h)
  calls : A.ok = true → (run Rs env A t0 vs K defer).g
  done : A.ok = true → A.scr.length = (run Rs env A t0 vs K defer).t.toNat

/-- Where its handles agree, the paired run branches on the zero test as `cb_receive` does. -/
theorem pair_isZero {t0 : UInt64} {vs : List F} {K : UInt64} {defer : Bool}
    (hs : OpsSound Rs env A t0 vs K defer) (p : Pair Rs env A) (hp : p.g) (hpub : A.pub p.a) :
    Ops.isZero p = Rs.isZero p.a := by
  show env.isZ p.v = _
  rw [hs.isZero _ hpub, p.agree hp]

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
  receive_sound_field

end Dsig.Verifier.ClaimBatchCEnd
