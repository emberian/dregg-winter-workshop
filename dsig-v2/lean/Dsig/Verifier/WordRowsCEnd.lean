import Dsig.Verifier.WordRowsCRecv
import Dsig.Verifier.WordRowsCRunSound
import Dsig.Verifier.WiringCEnd
import Dsig.BinField.ChallengeField

/-! # The compiled word-row receiver over a challenge field, with the trust in Rust named

`WordRowsC.receiveC` (`wr_receive`) is `WordRowsC.receive` at `instRecv cx`, whose operations
are the bodiless externs `wr_*` that `dsig-slab/src/word_rows_lean.rs` supplies. As
`Dsig.Verifier.ClaimBatchCEnd` does for the claim batch (its module documentation gives the
reasons for the form), this module states what those externs must do, per call, in one named
hypothesis `OpsSound`, and ends `WordRowsCRunSound.receive_sound_lanes` at a challenge field (`Dsig.BinField.ChallengeField`: `GF(2^320)` or `GF(2^192)`).

* `Call.<member>`, one per extern by its member's name, over the arena of `WiringCEnd.Arena`.
  `Call.node` ties the model's nodes `Env.nd` to Rust's. `Call.strideSum` is stated through
  the wiring: `wr_stride_sum` runs the compiled `WiringC.strideSum` over `sw_*` operations on the
  same arena, and the clause is that this run meets the wiring's clauses (`WiringCEnd`'s paired
  run); `pStrideSum`'s proof carries that run's reading to the word rows' model through
  `WiringCEnd.sndHom` and `WiringCDyn.hom`.
* `pair`, `run_model` (by `WordRowsCRecv.receive_hom`), `OpsSound`, `pair_isZero`, `pair_word`,
  `accepts`, as in `ClaimBatchCEnd`.
* `receive_sound_ops`, `receive_sound_field`: `receive_sound_lanes` with acceptance "Rust's
  evaluation did not fail", for every family of evaluations, one per challenge tuple, each
  satisfying `OpsSound`. The receiver's own first check (`recvOk`) is discharged; `Char2` by
  the challenge field. The returned claim's value is stated as the model reads it (`val`, the prover's
  last message), as `receive_sound_lanes` has it.

The hiding mode's arena holds carried values: `Dsig.Verifier.HidEnd` reads `OpsSound` of them
under a mask bank. -/

namespace Dsig.Verifier.WordRowsCEnd

open Dsig.Verifier.WordRowsC hiding zero one bit eqBit top
open Dsig.Verifier.WordRowsCDyn
open Dsig.Verifier.WordRowsCRecv (RHom receive_hom)
open Dsig.Verifier.WordRowsCRun (lanes nAll nIn nOut val)
open Dsig.Verifier.WordRowsCRunSound (withCh gateAt)
open Dsig.Verifier.WordRowsCWords (decode)
open Dsig.Verifier.WiringCEnd (Arena)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

/-! ## The universal map is impossible -/

/-- **No map of instances relates `wr_*` to the model for every argument.** A token of the
compiled instance is the scratch list's length, so `wr_push t 0` and `wr_push t 1` have the same
length, hence (`len`) are the same token, while the model's lists differ. So the trust cannot be
stated as `RHom φ ψ` from `instRecv cx` to `model env`: that hypothesis is never satisfied. -/
theorem no_universal_hom {F : Type} [LawfulField F] (cx : UInt64) (env : Env F)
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

/-- The wiring's environment of the same statement, prover and challenges. -/
def wiringEnv {F : Type} [LawfulField F] (env : Env F) : WiringCDyn.Env F := ⟨env.w, env.isZ, env.isZ_ok, env.P, env.ch⟩

/-- The wiring's paired run starts from Rust's token `t` over the scratch list `s`. -/
def wstart {F : Type} [LawfulField F] (A : Arena F) (t : UInt64) (s : List F) : WiringCEnd.PT A :=
  ⟨t, ⟨s, 0, true⟩, WiringCEnd.Inv A t ⟨s, 0, true⟩, id⟩

namespace Call

variable {F : Type} [LawfulField F] (Rs : RecvOps UInt64 UInt64) (env : Env F) (A : Arena F)

/-- `wr_mul a b`: a handle of the product of the operands' values. -/
def mul (a b : UInt64) : Prop := A.val (Rs.mul a b) = CommRingOps.mul (A.val a) (A.val b)
/-- `wr_add a b`: a handle of the sum. -/
def add (a b : UInt64) : Prop := A.val (Rs.add a b) = CommRingOps.add (A.val a) (A.val b)
/-- `wr_zero`: a handle of `0`. -/
def zero : Prop := A.val (Rs.zero) = CommRingOps.zero
/-- `wr_one`: a handle of `1`. -/
def one : Prop := A.val (Rs.one) = CommRingOps.one
/-- `wr_coord i`: a handle of coordinate `i` of the model's point, the challenges `env.ch` in the
order drawn, zero past them. -/
def coord (i : UInt64) : Prop := A.val (Rs.coord i) = env.ch.getD i.toNat CommRingOps.zero
/-- `wr_eq b n i`: a handle of `eq` of the point's coordinates `b .. b + n` at the low `n` bits
of `i`. -/
def eq (b n i : UInt64) : Prop := A.val (Rs.eq b n i) = eqVec (WiringCSound.vec env.ch b n) i.toNat
/-- `wr_add_eq_mul a h b n i`: a handle of `a + h · eq(b, n, i)`. -/
def addEqMul (a h b n i : UInt64) : Prop :=
  A.val (Rs.addEqMul a h b n i)
    = CommRingOps.add (A.val a) (CommRingOps.mul (A.val h) (eqVec (WiringCSound.vec env.ch b n) i.toNat))
/-- `wr_node i`: a handle of the domain's node `i`, `env.nd i` (`Field::domain_node`). -/
def node (i : UInt64) : Prop := A.val (Rs.node i) = env.nd i
/-- `wr_inv h`: a handle of the inverse of `h`'s value. -/
def inv (h : UInt64) : Prop := A.val (Rs.inv h) = LawfulField.inv (A.val h)
/-- `wr_stride_sum t …` over the scratch list `s`: Rust runs the compiled `WiringC.strideSum`
over operations `Rs'` of the wiring's (its `sw_*` ones) on the same arena (`wiring_lean::stride_sum`),
and returns that run's token; every call of that run meets its clause in the wiring's sense
(`WiringCEnd`'s paired run, from Rust's token `t` over `s`, against the same statement words,
zero test, prover and challenges). -/
def strideSum (t : UInt64) (s : List F) (zb K wb n base stride count : UInt64) : Prop :=
  ∃ Rs' : WiringC.RecvOps UInt64 UInt64,
    Rs.strideSum t zb K wb n base stride count
        = (WiringC.strideSum (H := WiringCEnd.Pair Rs' (wiringEnv env) A) (T := WiringCEnd.PairT Rs' (wiringEnv env) A)
            (wstart A t s) zb K wb n base stride count).t ∧
      (WiringC.strideSum (H := WiringCEnd.Pair Rs' (wiringEnv env) A) (T := WiringCEnd.PairT Rs' (wiringEnv env) A)
            (wstart A t s) zb K wb n base stride count).g
/-- `wr_push t h`: `h` becomes entry `t` of the scratch list, and the new length is returned. -/
def push (t h : UInt64) : Prop := (Rs.push t h).toNat = t.toNat + 1 ∧ A.scr.getD t.toNat 0 = h
/-- `wr_get t i`: entry `i < t` of the scratch list. -/
def get (t i : UInt64) : Prop := i.toNat < t.toNat ∧ Rs.get t i = A.scr.getD i.toNat 0
/-- `wr_recv t tag k`, with `d` challenges drawn so far: the `k` values pushed are the first `k`
of the prover's message `tag` after those challenges (`env.P`). -/
def recv (t tag k : UInt64) (d : Nat) : Prop :=
  (Rs.recv t tag k).toNat = t.toNat + k.toNat ∧
    ∀ j, j < k.toNat → A.val (A.scr.getD (t.toNat + j) 0) = (env.P (env.ch.take d) tag.toNat).getD j CommRingOps.zero
/-- `wr_draw t`, with `d` challenges drawn so far: the value pushed is the model's next
challenge `env.ch[d]`. That the challenges are the transcript's is what this clause asks. -/
def draw (t : UInt64) (d : Nat) : Prop :=
  (Rs.draw t).toNat = t.toNat + 1 ∧ A.val (A.scr.getD t.toNat 0) = env.ch.getD d CommRingOps.zero
/-- `wr_assert_zero t h`: the token unchanged; an evaluation that did not fail had `h` zero. -/
def assertZero (t h : UInt64) : Prop := Rs.assertZero t h = t ∧ A.val h = CommRingOps.zero

end Call

/-! ## The paired run -/

section pair

variable {F : Type} [LawfulField F]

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
structure PT {F : Type} [LawfulField F] (A : Arena F) where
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

/-- `strideSum` in the paired run: the model's is `WiringC.strideSum` at `WiringCSound`'s model of
the point. -/
noncomputable def pStrideSum (tk : PT A) (zb K wb n base stride count : UInt64) : PT A where
  t := Rs.strideSum tk.t zb K wb n base stride count
  σ := { tk.σ with s := WiringC.strideSum (H := WiringCSound.Model env.wenv) tk.σ.s zb K wb n base stride count }
  g := tk.g ∧ Call.strideSum Rs env A tk.t tk.σ.s zb K wb n base stride count
  inv := fun ⟨gt, Rs', ht, hg⟩ => by
    obtain ⟨-, i2, -⟩ := tk.inv gt
    have hw := (WiringC.strideSum (H := WiringCEnd.Pair Rs' (wiringEnv env) A) (T := WiringCEnd.PairT Rs' (wiringEnv env) A)
      (wstart A tk.t tk.σ.s) zb K wb n base stride count).inv hg
    rw [WiringCRecord.strideSum_hom (WiringCEnd.sndHom Rs' (wiringEnv env) A).toHom] at hw
    have hs := WiringCRecord.strideSum_hom (WiringCDyn.hom (wiringEnv env)) (⟨tk.σ.s, 0, true⟩ : WiringCDyn.St F)
      zb K wb n base stride count
    obtain ⟨w1, -, w3⟩ := hw
    have hσ : (wstart A tk.t tk.σ.s).σ = (⟨tk.σ.s, 0, true⟩ : WiringCDyn.St F) := rfl
    rw [hσ, hs] at w1 w3
    exact ⟨by rw [ht]; exact w1, i2, w3⟩

/-- **The paired run's operations.** Each is the extern's call on Rust's handles and tokens
beside the model's operation (`WordRowsCDyn.model`) on its values and state, recording its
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
  strideSum := pStrideSum Rs env A
  node i := ⟨Rs.node i, env.nd i, Call.node Rs env A i, id⟩
  inv p := ⟨Rs.inv p.a, LawfulField.inv p.v, p.g ∧ Call.inv Rs A p.a, fun ⟨gp, hc⟩ => by rw [hc, p.agree gp]⟩
  word := env.w
  push := pPush Rs A
  get := pGet Rs A
  len tk := UInt64.ofNat tk.σ.s.length
  isZero p := env.isZ p.v
  recv := pRecv Rs env A
  draw := pDraw Rs env A
  assertZero := pAssertZero Rs A

/-- **The model's run is the paired run's second component**: the model values and states of
`pair` are a map of instances to `WordRowsCDyn.model env`. -/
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
  strideSum _ _ _ _ _ _ _ _ := rfl
  node _ := rfl
  inv := rfl

/-- The paired run's first token: the empty scratch list at Rust's token `0`
(`word_rows_lean::receive` calls `wr_wiring_receive` from `0`). -/
def start : PT A := ⟨0, ⟨[], 0, true⟩, True, fun _ => ⟨rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- The paired run of the word-row receiver. -/
noncomputable def run : PT A :=
  receive (H := Pair Rs env A) (T := PairT Rs env A) (start A)

/-- **The paired run's model component is `receive` at the model** (`WordRowsCRecv.receive_hom`). -/
theorem run_model :
    (run Rs env A).σ = receive (H := Model env) (T := St F) ⟨[], 0, true⟩ :=
  receive_hom (sndHom Rs env A) (WordRowsCRun.recvOk_words (fun _ => rfl)) (start A)

/-- **The trust in Rust's operations, for one evaluation of `wr_wiring_receive`.** `Rs` are the
operations (for the Rust evaluation `cx`, `WordRowsC.instRecv cx`), `env` the model's environment (the statement's words, a zero test true only of zero,
the domain's nodes, the prover's messages, the challenges), `A` what the arena holds at its end.

* `word`: `wr_word` reads the words `env.w`.
* `isZero`: `wr_is_zero` of a public handle is `env.isZ` of its value. The theorems hold for every test
  `env.isZ` true only of zero; the transparent arena's test is exact, which is such a test.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause.
* `done`: if the evaluation did not fail, the scratch list ends at the run's last token (the
  driver's check `t == arena.scratch().len()`).

Who discharges it: the Rust arena (`word_rows_lean.rs` over `intmul_lean::Arena`, transparent mode)
and its driver `word_rows_lean::receive`. -/
structure OpsSound : Prop where
  word : ∀ i, Rs.word i = env.w i
  isZero : ∀ h, A.pub h → Rs.isZero h = env.isZ (A.val h)
  calls : A.ok = true → (run Rs env A).g
  done : A.ok = true → A.scr.length = (run Rs env A).t.toNat

/-- Where its handles agree, the paired run branches on the zero test as `wr_wiring_receive` does. -/
theorem pair_isZero (hs : OpsSound Rs env A) (p : Pair Rs env A) (hp : p.g) (hpub : A.pub p.a) :
    Ops.isZero p = Rs.isZero p.a := by
  show env.isZ p.v = _
  rw [hs.isZero _ hpub, p.agree hp]

/-- The paired run reads the words `wr_word` reads. -/
theorem pair_word (hs : OpsSound Rs env A) (i : UInt64) :
    Ops.word (Pair Rs env A) i = Rs.word i :=
  (hs.word i).symm

/-- **If Rust's evaluation did not fail, the model's run accepts**, and Rust's scratch list is
exactly as long as the model's and reads as it entry by entry. -/
theorem accepts (hs : OpsSound Rs env A) (hok : A.ok = true) :
    (receive (H := Model env) (T := St F) ⟨[], 0, true⟩).ok = true ∧
      A.scr.length = (receive (H := Model env) (T := St F) ⟨[], 0, true⟩).s.length ∧
      ∀ j, j < (receive (H := Model env) (T := St F) ⟨[], 0, true⟩).s.length →
        A.val (A.scr.getD j 0) = (receive (H := Model env) (T := St F) ⟨[], 0, true⟩).s.getD j zero := by
  obtain ⟨i1, i2, i3⟩ := (run Rs env A).inv (hs.calls hok)
  rw [run_model] at i1 i2 i3
  exact ⟨i2, (hs.done hok).trans i1, i3⟩

end pair

/-! ## The count, at the field the verifier runs over -/

section count

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- **Soundness of `wr_receive`, with Rust's operations trusted in the named sense `OpsSound`.**
`WordRowsCRunSound.receive_sound_lanes`' statement with acceptance "Rust's evaluation did not
fail": for every family of evaluations, one per challenge tuple `ch ∈ S^(2N + nLin + 1 + 6 + wv)`,
each satisfying `OpsSound` against the model with the challenges `ch`, the tuples on which the
evaluation did not fail and the returned claim `v = m~(ρ ‖ r_l)` is true are at most
`(N + 3N + lv + nLin + 5 + 2(6 + wv)) |S|^(2N + nLin + 1 + 6 + wv) / |S|`, when a lane of `m` has a
false active product row or a linear row with a nonzero side.

Hypotheses and who discharges them: `h2` (the field; `receive_sound_field`); `hnd` (the node
Rust serves for `2` is neither `0` nor `1`; `Call.node` ties `env.nd` to it); `hS` (the challenge
set); `hfalse` (the false statement); `hrun` (`OpsSound`, the Rust arena). The receiver's own
first check `recvOk` is not assumed. -/
theorem receive_sound_ops (h2 : Char2 F) (env : Env F)
    (hnd : env.nd 2 ≠ zero ∧ env.nd 2 ≠ one) (S : List F) (hS : S.Nodup) (m : Nat → F)
    (hfalse : (∃ l, l < 2 ^ lanes env ∧ ∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧
        gateAt (decode env.w) (WordRowsCRunSound.lane m (nIn env) l) (64 * p + b) ≠ zero) ∨
      (∃ l, l < 2 ^ lanes env ∧ ∃ y, y < 2 ^ WordRowsCRun.nLin env ∧ ∃ s, s < 3 ∧
        WordRowsCRunSound.sideVal (WordRowsCRunSound.linSys env) (WordRowsCRunSound.lane m (nIn env) l) s y ≠ zero))
    (Rs : List F → RecvOps UInt64 UInt64) (A : List F → Arena F) (hrun : ∀ ch, OpsSound (Rs ch) (withCh env ch) (A ch)) :
    ((tuples S (2 * nAll env + WordRowsCRun.nLin env + 1 + nIn env)).filter fun ch =>
        (A ch).ok &&
        decide (val (withCh env ch) =
          mle m (WordRowsCRun.seg ch (2 * nAll env + WordRowsCRun.nLin env + 1) (nIn env) ++
            WordRowsCRun.seg ch (nAll env + nOut env) (lanes env)))).length
      * S.length
    ≤ (nAll env + 3 * nAll env + lanes env + WordRowsCRun.nLin env + 5 + 2 * nIn env) *
        S.length ^ (2 * nAll env + WordRowsCRun.nLin env + 1 + nIn env) := by
  by_cases hrecv : recvOk (Model env) = true
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (WiringCRunSound.filter_len_mono _ _ _ ?_))
      (WordRowsCRunSound.receive_sound_lanes h2 env hrecv hnd S hS m hfalse)
    intro ch _ hr
    simp only [WordRowsCRunSound.accTrue, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    exact ⟨(accepts (Rs ch) (withCh env ch) (A ch) (hrun ch) hr.1).1, hr.2⟩
  · have hnil : ∀ ch, (A ch).ok = false := by
      intro ch
      cases hA : (A ch).ok
      · rfl
      · exfalso
        have hm := (accepts (Rs ch) (withCh env ch) (A ch) (hrun ch) hA).1
        have hb : (!recvOk (Model (withCh env ch))) = true := by
          have e : recvOk (Model (withCh env ch)) = recvOk (Model env) := WordRowsCRun.recvOk_words (fun _ => rfl)
          rw [e]; simpa using hrecv
        unfold WordRowsC.receive at hm
        simp only [hb, ↓reduceIte, assertZero_def, one_def, Bool.true_and] at hm
        exact LawfulIntegralDomain.zero_ne_one ((isZeroB_iff _).1 hm).symm
    rw [List.filter_eq_nil_iff.2 (fun ch _ => by simp [hnil ch])]
    simp

end count

open Dsig.BinField (ChallengeField) in
/-- **`receive_sound_ops` over a challenge field** (`bin320`: `GF(2^320)`; `bin192`:
`GF(2^192)`): the field's characteristic discharged (`ChallengeField.char2`). What remains: the
node (`hnd`), the challenge set (`hS`), the false statement (`hfalse`), and `OpsSound` of each
evaluation (`hrun`). -/
theorem receive_sound_field (F : ChallengeField) (env : Env F.E)
    (hnd : env.nd 2 ≠ zero ∧ env.nd 2 ≠ one) (S : List F.E) (hS : S.Nodup) (m : Nat → F.E)
    (hfalse : (∃ l, l < 2 ^ lanes env ∧ ∃ p ∈ (decode env.w).rows, ∃ b, b < 64 ∧
        gateAt (decode env.w) (WordRowsCRunSound.lane m (nIn env) l) (64 * p + b) ≠ zero) ∨
      (∃ l, l < 2 ^ lanes env ∧ ∃ y, y < 2 ^ WordRowsCRun.nLin env ∧ ∃ s, s < 3 ∧
        WordRowsCRunSound.sideVal (WordRowsCRunSound.linSys env) (WordRowsCRunSound.lane m (nIn env) l) s y ≠ zero))
    (Rs : List F.E → RecvOps UInt64 UInt64) (A : List F.E → Arena F.E)
    (hrun : ∀ ch, OpsSound (Rs ch) (withCh env ch) (A ch)) :
    ((tuples S (2 * nAll env + WordRowsCRun.nLin env + 1 + nIn env)).filter fun ch =>
        (A ch).ok &&
        decide (val (withCh env ch) =
          mle m (WordRowsCRun.seg ch (2 * nAll env + WordRowsCRun.nLin env + 1) (nIn env) ++
            WordRowsCRun.seg ch (nAll env + nOut env) (lanes env)))).length
      * S.length
    ≤ (nAll env + 3 * nAll env + lanes env + WordRowsCRun.nLin env + 5 + 2 * nIn env) *
        S.length ^ (2 * nAll env + WordRowsCRun.nLin env + 1 + nIn env) :=
  receive_sound_ops F.char2 env hnd S hS m hfalse Rs A hrun

#assert_std_axioms no_universal_hom sndHom run_model accepts pair_isZero pair_word receive_sound_ops
  receive_sound_field

end Dsig.Verifier.WordRowsCEnd
