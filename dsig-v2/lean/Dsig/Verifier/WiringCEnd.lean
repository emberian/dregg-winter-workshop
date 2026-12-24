import Dsig.Verifier.WiringCRecv
import Dsig.Verifier.WiringCRunSound
import Dsig.Piop.TwistEndToEndChar2
import Dsig.BinField.ChallengeField

/-! # The compiled wiring receiver over a challenge field, with the trust in Rust named

`WiringC.wiringReceiveC` (`sw_wiring_receive`) is `WiringC.receive` at `instRecv cx`, whose
operations are the bodiless externs `sw_*` that `dsig-slab/src/wiring_lean.rs` supplies. As
`Dsig.Verifier.ClaimBatchCEnd` does for the claim batch (its module documentation gives the
reasons for the form), this module states what those externs must do, per call, in one named
hypothesis `OpsSound`, and ends `WiringCRunSound.receive_sound` at a challenge field (`Dsig.BinField.ChallengeField`: `GF(2^320)` or `GF(2^192)`).

* `no_universal_hom`: the trust cannot be a map of instances for every argument.
* `Arena`, `Call.<member>` (one per extern, by its member's name), `pair`, `run_model`,
  `OpsSound`, `pair_isZero`, `pair_word`, `accepts`: as in `ClaimBatchCEnd`, with the wiring's
  `addEqMul` and without `absorb`.
* `receive_sound_ops`, `receive_sound_field`: `WiringCRunSound.receive_sound` with acceptance
  "Rust's evaluation did not fail" and each block's value read from Rust's scratch list, for every
  family of evaluations, one per challenge tuple, each satisfying `OpsSound`. The receiver's own
  first check (`recvOk`) is discharged; `Char2` is discharged by the challenge field; Rust's checks of the
  statement (`WordsOk`, `(decode w).ok`) and the layout's facts stay, named.

The hiding mode's arena holds carried values: `Dsig.Verifier.HidEnd` reads `OpsSound` of them
under a mask bank. -/

namespace Dsig.Verifier.WiringCEnd

open Dsig.Verifier.WiringC hiding zero one bit eqBit top
open Dsig.Verifier.WiringCDyn
open Dsig.Verifier.WiringCRecv (RHom receive_hom)
open Dsig.Verifier.WiringCRun (vB dB valB fullB isZeroB_one)
open Dsig.Verifier.WiringCRunSound (withCh vMax recvOk_ch)
open Dsig.Verifier.WiringCWords (WordsOk decode)
open Dsig.Verifier.WiringCover (Layout)
open Dsig.Verifier.WiringC (blkOff)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

/-! ## The universal map is impossible -/

/-- **No map of instances relates `sw_*` to the model for every argument.** A token of the
compiled instance is the scratch list's length, so `sw_push t 0` and `sw_push t 1` have the same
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

/-- The value Rust hands on as block `j`'s, of `nB`: entry `j` of the last `nB` of its scratch
list (`wiring_lean::receive`). -/
def Arena.value {F : Type} (A : Arena F) (nB j : Nat) : F := A.val (A.scr.getD (A.scr.length - nB + j) 0)

namespace Call

variable {F : Type} [LawfulCommRing F] (Rs : RecvOps UInt64 UInt64) (env : Env F) (A : Arena F)

/-- `sw_mul a b`: a handle of the product of the operands' values. -/
def mul (a b : UInt64) : Prop := A.val (Rs.mul a b) = CommRingOps.mul (A.val a) (A.val b)
/-- `sw_add a b`: a handle of the sum. -/
def add (a b : UInt64) : Prop := A.val (Rs.add a b) = CommRingOps.add (A.val a) (A.val b)
/-- `sw_zero`: a handle of `0`. -/
def zero : Prop := A.val (Rs.zero) = CommRingOps.zero
/-- `sw_one`: a handle of `1`. -/
def one : Prop := A.val (Rs.one) = CommRingOps.one
/-- `sw_coord i`: a handle of coordinate `i` of the model's point, the challenges `env.ch` in the
order drawn, zero past them. -/
def coord (i : UInt64) : Prop := A.val (Rs.coord i) = env.ch.getD i.toNat CommRingOps.zero
/-- `sw_eq b n i`: a handle of `eq` of the point's coordinates `b .. b + n` at the low `n` bits
of `i`. -/
def eq (b n i : UInt64) : Prop := A.val (Rs.eq b n i) = eqVec (WiringCSound.vec env.ch b n) i.toNat
/-- `sw_add_eq_mul a h b n i`: a handle of `a + h · eq(b, n, i)`. -/
def addEqMul (a h b n i : UInt64) : Prop :=
  A.val (Rs.addEqMul a h b n i)
    = CommRingOps.add (A.val a) (CommRingOps.mul (A.val h) (eqVec (WiringCSound.vec env.ch b n) i.toNat))
/-- `sw_push t h`: `h` becomes entry `t` of the scratch list, and the new length is returned. -/
def push (t h : UInt64) : Prop := (Rs.push t h).toNat = t.toNat + 1 ∧ A.scr.getD t.toNat 0 = h
/-- `sw_get t i`: entry `i < t` of the scratch list. -/
def get (t i : UInt64) : Prop := i.toNat < t.toNat ∧ Rs.get t i = A.scr.getD i.toNat 0
/-- `sw_recv t tag k`, with `d` challenges drawn so far: the `k` values pushed are the first `k`
of the prover's message `tag` after those challenges (`env.P`). -/
def recv (t tag k : UInt64) (d : Nat) : Prop :=
  (Rs.recv t tag k).toNat = t.toNat + k.toNat ∧
    ∀ j, j < k.toNat → A.val (A.scr.getD (t.toNat + j) 0) = (env.P (env.ch.take d) tag.toNat).getD j CommRingOps.zero
/-- `sw_draw t`, with `d` challenges drawn so far: the value pushed is the model's next
challenge `env.ch[d]`. That the challenges are the transcript's is what this clause asks. -/
def draw (t : UInt64) (d : Nat) : Prop :=
  (Rs.draw t).toNat = t.toNat + 1 ∧ A.val (A.scr.getD t.toNat 0) = env.ch.getD d CommRingOps.zero
/-- `sw_assert_zero t h`: the token unchanged; an evaluation that did not fail had `h` zero. -/
def assertZero (t h : UInt64) : Prop := Rs.assertZero t h = t ∧ A.val h = CommRingOps.zero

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

/-- **The paired run's operations.** Each is the extern's call on Rust's handles and tokens
beside the model's operation (`WiringCDyn.model`) on its values and state, recording its
`Call` clause; the branches (`isZero`, `len`, `word`) are the model's. -/
noncomputable instance pair : RecvOps (Pair Rs env A) (PairT Rs env A) where
  mul p q := ⟨Rs.mul p.a q.a, mul p.v q.v, p.g ∧ q.g ∧ Call.mul Rs A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  add p q := ⟨Rs.add p.a q.a, add p.v q.v, p.g ∧ q.g ∧ Call.add Rs A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  zero := ⟨Rs.zero, zero, Call.zero Rs A, id⟩
  one := ⟨Rs.one, one, Call.one Rs A, id⟩
  coord i := ⟨Rs.coord i, env.ch.getD i.toNat zero, Call.coord Rs env A i, id⟩
  eq b n i := ⟨Rs.eq b n i, eqVec (WiringCSound.vec env.ch b n) i.toNat, Call.eq Rs env A b n i, id⟩
  addEqMul p q b n i := ⟨Rs.addEqMul p.a q.a b n i, add p.v (mul q.v (eqVec (WiringCSound.vec env.ch b n) i.toNat)),
    p.g ∧ q.g ∧ Call.addEqMul Rs env A p.a q.a b n i, fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  word := env.w
  push := pPush Rs A
  get := pGet Rs A
  len tk := UInt64.ofNat tk.σ.s.length
  isZero p := env.isZ p.v
  recv := pRecv Rs env A
  draw := pDraw Rs env A
  assertZero := pAssertZero Rs A

/-- **The model's run is the paired run's second component**: the model values and states of
`pair` are a map of instances to `WiringCDyn.model env`. -/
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
  addEqMul _ _ _ _ _ := rfl

/-- The paired run's first token: the empty scratch list at Rust's token `0`
(`wiring_lean::receive` calls `sw_wiring_receive` from `0`). -/
def start : PT A := ⟨0, ⟨[], 0, true⟩, True, fun _ => ⟨rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- The paired run of the wiring's receiver. -/
noncomputable def run (bw nB : UInt64) : PT A :=
  receive (H := Pair Rs env A) (T := PairT Rs env A) (start A) bw nB

/-- **The paired run's model component is `receive` at the model** (`WiringCRecv.receive_hom`). -/
theorem run_model (bw nB : UInt64) :
    (run Rs env A bw nB).σ = receive (H := Model env) (T := St F) ⟨[], 0, true⟩ bw nB :=
  receive_hom (sndHom Rs env A) (start A) bw nB

/-- **The trust in Rust's operations, for one evaluation of `sw_wiring_receive`.** `Rs` are the
operations (for the Rust evaluation `cx`, `WiringC.instRecv cx`), `env` the model's environment (the statement's words, a zero test true only of zero,
the prover's messages, the challenges), `A` what the arena holds at its end, `bw`, `nB` the
blocks' words and count.

* `word`: `sw_word` reads the words `env.w`.
* `isZero`: `sw_is_zero` of a public handle is `env.isZ` of its value. The theorems hold for every test
  `env.isZ` true only of zero; the transparent arena's test is exact, which is such a test.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause.
* `done`: if the evaluation did not fail, the scratch list ends at the run's last token (the
  driver's check `t == arena.scratch().len()`).

Who discharges it: the Rust arena (`wiring_lean.rs` over `intmul_lean::Arena`, transparent mode)
and its driver `wiring_lean::receive`. -/
structure OpsSound (bw nB : UInt64) : Prop where
  word : ∀ i, Rs.word i = env.w i
  isZero : ∀ h, A.pub h → Rs.isZero h = env.isZ (A.val h)
  calls : A.ok = true → (run Rs env A bw nB).g
  done : A.ok = true → A.scr.length = (run Rs env A bw nB).t.toNat

/-- Where its handles agree, the paired run branches on the zero test as `sw_wiring_receive` does. -/
theorem pair_isZero {bw nB : UInt64} (hs : OpsSound Rs env A bw nB) (p : Pair Rs env A) (hp : p.g)
    (hpub : A.pub p.a) :
    Ops.isZero p = Rs.isZero p.a := by
  show env.isZ p.v = _
  rw [hs.isZero _ hpub, p.agree hp]

/-- The paired run reads the words `sw_word` reads. -/
theorem pair_word {bw nB : UInt64} (hs : OpsSound Rs env A bw nB) (i : UInt64) :
    Ops.word (Pair Rs env A) i = Rs.word i :=
  (hs.word i).symm

/-- **If Rust's evaluation did not fail, the model's run accepts**, and Rust's scratch list is
exactly as long as the model's and reads as it entry by entry. -/
theorem accepts {bw nB : UInt64} (hs : OpsSound Rs env A bw nB) (hok : A.ok = true) :
    (receive (H := Model env) (T := St F) ⟨[], 0, true⟩ bw nB).ok = true ∧
      A.scr.length = (receive (H := Model env) (T := St F) ⟨[], 0, true⟩ bw nB).s.length ∧
      ∀ j, j < (receive (H := Model env) (T := St F) ⟨[], 0, true⟩ bw nB).s.length →
        A.val (A.scr.getD j 0) = (receive (H := Model env) (T := St F) ⟨[], 0, true⟩ bw nB).s.getD j zero := by
  obtain ⟨i1, i2, i3⟩ := (run Rs env A bw nB).inv (hs.calls hok)
  rw [run_model] at i1 i2 i3
  exact ⟨i2, (hs.done hok).trans i1, i3⟩

end pair

/-! ## The count, at the field the verifier runs over -/

section count

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

omit [DecidableEq F] in
theorem tail_getD (mid : List F) (f : Nat → F) (nB j : Nat) (hj : j < nB) :
    (mid ++ (List.range nB).map f).getD ((mid ++ (List.range nB).map f).length - nB + j) zero = f j := by
  simp only [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [hj]

/-- **Soundness of `sw_wiring_receive`, with Rust's operations trusted in the named sense
`OpsSound`.** `WiringCRunSound.receive_sound`'s statement, with acceptance "Rust's evaluation did
not fail" and each block's value the one Rust hands on (`Arena.value`): for every family of
evaluations, one per challenge tuple `ch ∈ S^(μ + Σ v_B)`, each satisfying `OpsSound` against
the model with the challenges `ch`, the tuples on which the evaluation did not fail and every
block's claim `(ρ_B ‖ bits(sel_B), value_B)` is true of `m` are at most
`(μ + 2 v_max) |S|^(μ + Σ v_B) / |S|`, when the wiring fails on `m`.

Hypotheses and who discharges them: `h2` (the field; `receive_sound_field`); `hw`, `hok` (Rust's
`Wiring::check_evaluable` and `Wiring::validate_bounds`, before the compiled receiver); `hL`,
`hbits`, `hnB`, `hblk` (the layout and the blocks `Wiring::verify_bound` builds with
`touched_blocks(cover)`); `hS` (the challenge set); `hfail` (the false statement); `hrun`
(`OpsSound`, the Rust arena). The receiver's own first check `recvOk` is not assumed: a statement
it refuses fails every evaluation that satisfies `OpsSound`. -/
theorem receive_sound_ops (h2 : Char2 F) (env : Env F) (hw : WordsOk env.w)
    (hok : (decode env.w).ok) (bw nB : UInt64)
    (L : Layout) (hL : L.ok) (hbits : L.bitVars = (decode env.w).bitVars)
    (hnB : nB.toNat = ((decode env.w).blocks L).length)
    (hblk : ∀ j, j < nB.toNat →
      (blkOff (H := Model env) bw (UInt64.ofNat j)).toNat = (((decode env.w).blocks L).getD j (0, 0)).1 ∧
      vB env bw j = (((decode env.w).blocks L).getD j (0, 0)).2)
    (S : List F) (hS : S.Nodup) (m : Nat → Bool) (hfail : ¬ (decode env.w).Holds m)
    (Rs : List F → RecvOps UInt64 UInt64) (A : List F → Arena F)
    (hrun : ∀ ch, OpsSound (Rs ch) (withCh env ch) (A ch) bw nB) :
    ((tuples S (dB env bw (decode env.w).mu nB.toNat)).filter (fun ch =>
        (A ch).ok
          && decide (∀ j, j < nB.toNat → (A ch).value nB.toNat j
              = mle (fun x => bitVal (m x))
                  (fullB (withCh env ch) bw (decode env.w).bitVars (decode env.w).mu j)))).length * S.length
      ≤ ((decode env.w).mu + 2 * vMax (vB env bw) nB.toNat) * S.length ^ (dB env bw (decode env.w).mu nB.toNat) := by
  by_cases hrecv : recvOk (H := Model env) bw nB = true
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (WiringCRunSound.filter_len_mono _ _ _ ?_))
      (WiringCRunSound.receive_sound h2 env hw hok bw nB hrecv L hL hbits hnB hblk S hS m hfail)
    intro ch hmem hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨hA, hv⟩ := hr
    have hrecv' : recvOk (H := Model (withCh env ch)) bw nB = true := by rw [recvOk_ch env hw hok]; exact hrecv
    obtain ⟨hacc, hlen, hent⟩ := accepts (Rs ch) (withCh env ch) (A ch) (hrun ch) hA
    have hch : dB (withCh env ch) bw (decode (withCh env ch).w).mu nB.toNat ≤ (withCh env ch).ch.length := by
      have := tuples_length S _ ch hmem
      unfold dB at this ⊢
      rw [WiringCRunSound.vB_ch]
      exact Nat.le_of_eq this.symm
    obtain ⟨mid, hs⟩ := (WiringCRun.receive_model h2 (withCh env ch) hw hok bw nB hrecv' hch).1
    refine ⟨hacc, fun j hj => ?_⟩
    rw [← hv j hj]
    unfold Arena.value
    have hlt : (A ch).scr.length - nB.toNat + j < (receive (H := Model (withCh env ch)) (T := St F) ⟨[], 0, true⟩ bw nB).s.length := by
      rw [hlen, hs]; simp; omega
    rw [hent _ hlt, hlen, hs, tail_getD mid _ _ _ hj]
    rfl
  · have hnil : ∀ ch, (A ch).ok = false := by
      intro ch
      cases hA : (A ch).ok
      · rfl
      · exfalso
        have hm := (accepts (Rs ch) (withCh env ch) (A ch) (hrun ch) hA).1
        have hb : (!recvOk (H := Model (withCh env ch)) bw nB) = true := by
          rw [recvOk_ch env hw hok]; simpa using hrecv
        unfold WiringC.receive at hm
        simp only [hb, ↓reduceIte, assertZero_def, one_def, Bool.true_and] at hm
        rw [isZeroB_one] at hm
        exact Bool.false_ne_true hm
    rw [List.filter_eq_nil_iff.2 (fun ch _ => by simp [hnil ch])]
    simp

end count

open Dsig.BinField (ChallengeField) in
/-- **`receive_sound_ops` over a challenge field** (`bin320`: `GF(2^320)`; `bin192`:
`GF(2^192)`): the field's characteristic discharged (`ChallengeField.char2`). What remains: Rust's
checks of the statement (`hw`, `hok`), the layout's facts (`hL`, `hbits`, `hnB`, `hblk`), the
challenge set (`hS`), the false statement (`hfail`), and `OpsSound` of each evaluation (`hrun`). -/
theorem receive_sound_field (F : ChallengeField) (env : Env F.E) (hw : WordsOk env.w)
    (hok : (decode env.w).ok) (bw nB : UInt64)
    (L : Layout) (hL : L.ok) (hbits : L.bitVars = (decode env.w).bitVars)
    (hnB : nB.toNat = ((decode env.w).blocks L).length)
    (hblk : ∀ j, j < nB.toNat →
      (blkOff (H := Model env) bw (UInt64.ofNat j)).toNat = (((decode env.w).blocks L).getD j (0, 0)).1 ∧
      vB env bw j = (((decode env.w).blocks L).getD j (0, 0)).2)
    (S : List F.E) (hS : S.Nodup) (m : Nat → Bool) (hfail : ¬ (decode env.w).Holds m)
    (Rs : List F.E → RecvOps UInt64 UInt64) (A : List F.E → Arena F.E)
    (hrun : ∀ ch, OpsSound (Rs ch) (withCh env ch) (A ch) bw nB) :
    ((tuples S (dB env bw (decode env.w).mu nB.toNat)).filter (fun ch =>
        (A ch).ok
          && decide (∀ j, j < nB.toNat → (A ch).value nB.toNat j
              = mle (fun x => bitVal (m x))
                  (fullB (withCh env ch) bw (decode env.w).bitVars (decode env.w).mu j)))).length * S.length
      ≤ ((decode env.w).mu + 2 * vMax (vB env bw) nB.toNat) * S.length ^ (dB env bw (decode env.w).mu nB.toNat) :=
  receive_sound_ops F.char2 env hw hok bw nB L hL hbits hnB hblk S hS m hfail Rs A hrun

#assert_std_axioms no_universal_hom sndHom run_model accepts pair_isZero pair_word receive_sound_ops
  receive_sound_field

end Dsig.Verifier.WiringCEnd
