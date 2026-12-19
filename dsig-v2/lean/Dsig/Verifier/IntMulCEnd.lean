import Dsig.Verifier.IntMulCRecord
import Dsig.Verifier.WiringCEnd

/-! # The compiled multiplier receiver, with the trust in Rust named

`IntMulC.receiveC` (`im_receive`) is `IntMulC.receive` at `instHd cx`, whose operations are the
bodiless externs `im_*` that `dsig-slab/src/intmul_lean.rs` supplies over its arena
(`intmul_lean::Arena`, at the challenge field the statement's word `3` names). As
`Dsig.Verifier.WiringCEnd` does for the wiring (its module documentation gives the reasons for the
form: `no_universal_hom`) and `Dsig.Verifier.ArxCEnd` for the hash receiver, this module states
what those externs must do, per call, in one named hypothesis `OpsSound`, and concludes that when
Rust's evaluation did not fail the model's run (`IntMulCSound.model`) accepts and Rust's scratch
list reads as the model's.

* `Call.<member>`: one clause per extern, by its member's name, over `WiringCEnd.Arena`. The
  field's kernels are tied to the model's environment here: `frob h j` is `j` squarings
  (`sqIter`), `gpow o` the generator `env.g` to the weight at the words `o .. o + 4`, `basis t j`
  the `j`-th Frobenius conjugate of basis element `t`; `eqIdx` names the model's state `σ` the
  call reads, which the paired run's invariant (`Inv`) ties to Rust's scratch list.
* `pair`: the paired run's operations (Rust's call beside the model's operation, recording the
  call's clause); `sndHom`: its second component is a map of instances (`IntMulCRecord.Hom`) to
  the model; `run_model`: the paired run's model component is `IntMulC.receive` at the model
  (`IntMulCRecord.receive_hom`).
* `OpsSound`, `accepts`: if Rust's evaluation did not fail, the model's run accepts and Rust's
  scratch list is the model's, value by value. `IntMulCReceiveSound`'s count is about that model
  run; `Dsig.Verifier.FlatCEnd.run_of_intMul` takes `accepts`' conclusion for a multiplier run of
  the flat sequence.

`isZero` has no clause: the receiver's run does not depend on its answer
(`IntMulCRecord.receive_hom` holds of instances that disagree on it). `OpsSound` describes the
transparent arena: in the hiding mode a handle holds a carried value, not a field element, and
nothing here describes that mode. -/

namespace Dsig.Verifier.IntMulCEnd

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.BinField (npow sqIter)
open Dsig.Verifier.IntMulCSound
open Dsig.Verifier.WiringCEnd (Arena PH getD_append_right')

set_option autoImplicit false

/-! ## What each call must return -/

namespace Call

variable {F : Type} [LawfulCommRing F] (cx : UInt64) (env : Env F) (A : Arena F)

/-- `im_mul`: the product of the handles' values. -/
def mul (a b : UInt64) : Prop := A.val (IntMulC.cMul cx a b) = CommRingOps.mul (A.val a) (A.val b)
/-- `im_add`: the sum. -/
def add (a b : UInt64) : Prop := A.val (IntMulC.cAdd cx a b) = CommRingOps.add (A.val a) (A.val b)
/-- `im_sub`: the difference. -/
def sub (a b : UInt64) : Prop := A.val (IntMulC.cSub cx a b) = CommRingOps.sub (A.val a) (A.val b)
/-- `im_zero`: zero. -/
def zero : Prop := A.val (IntMulC.cZero cx) = CommRingOps.zero
/-- `im_one`: one. -/
def one : Prop := A.val (IntMulC.cOne cx) = CommRingOps.one
/-- `im_frob`: `j` squarings of the handle's value. -/
def frob (h j : UInt64) : Prop := A.val (IntMulC.cFrob cx h j) = sqIter (A.val h) j.toNat
/-- `im_gpow`: the generator to the weight whose limbs are the words `o .. o + 4`. -/
def gpow (o : UInt64) : Prop := A.val (IntMulC.cGpow cx o) = npow env.g (weight env o)
/-- `im_basis`: basis element `t` after `j` squarings. -/
def basis (t j : UInt64) : Prop := A.val (IntMulC.cBasis cx t j) = sqIter (env.basis t.toNat) j.toNat
/-- `im_eq_idx` at the token `t` of the state `σ`: `eq` of the `n` entries from `b` at `i`. -/
def eqIdx (t b n i : UInt64) (σ : St F) : Prop :=
  A.val (IntMulC.cEqIdx cx t b n i) = eqTab (vec σ.s b.toNat n.toNat) i.toNat
/-- `im_push`: the next token, and the handle at the old one. -/
def push (t h : UInt64) : Prop := (IntMulC.cPush cx t h).toNat = t.toNat + 1 ∧ A.scr.getD t.toNat 0 = h
/-- `im_get`: an entry below the token. -/
def get (t i : UInt64) : Prop := i.toNat < t.toNat ∧ IntMulC.cGet cx t i = A.scr.getD i.toNat 0
/-- `im_recv`: `k` entries, the prover's message `tag` after the `d` challenges drawn. -/
def recv (t tag k : UInt64) (d : Nat) : Prop :=
  (IntMulC.cRecv cx t tag k).toNat = t.toNat + k.toNat ∧
    ∀ u, u < k.toNat →
      A.val (A.scr.getD (t.toNat + u) 0) = (env.P (env.ch.take d) tag.toNat).getD u CommRingOps.zero
/-- `im_draw`: one entry, the challenge after the `d` drawn. -/
def draw (t : UInt64) (d : Nat) : Prop :=
  (IntMulC.cDraw cx t).toNat = t.toNat + 1 ∧ A.val (A.scr.getD t.toNat 0) = env.ch.getD d CommRingOps.zero
/-- `im_assert_zero`: the token unchanged, the handle's value zero. -/
def assertZero (t h : UInt64) : Prop := IntMulC.cAssertZero cx t h = t ∧ A.val h = CommRingOps.zero

end Call

/-! ## The paired run -/

section pair

variable {F : Type} [LawfulCommRing F]

/-- Rust's scratch list reads as the model's state `σ` at the token `t`: `t` is its length,
every entry's value is the model's, and every check so far held. -/
def Inv (A : Arena F) (t : UInt64) (σ : St F) : Prop :=
  t.toNat = σ.s.length ∧ σ.ok = true ∧ ∀ j, j < σ.s.length → A.val (A.scr.getD j 0) = σ.s.getD j zero

/-- A token of the paired run: Rust's token, the model's state, and whether every call that made
it met its clause (then Rust's scratch list reads as the model's, `Inv`). -/
structure PT (A : Arena F) where
  t : UInt64
  σ : St F
  g : Prop
  inv : g → Inv A t σ

/-- The handles of the paired run of the evaluation `cx` against the model `env`. -/
abbrev Pair (_cx : UInt64) (_env : Env F) (A : Arena F) : Type := PH A

/-- Its tokens. -/
abbrev PairT (_cx : UInt64) (_env : Env F) (A : Arena F) : Type := PT A

/-- A run of entries appended to `s`, read by Rust from the token `s.length`. -/
theorem inv_append (A : Arena F) (σ : St F) (t t' : UInt64) (r : List F) (ok : Bool)
    (hi : Inv A t σ) (hok : ok = true) (ht : t'.toNat = t.toNat + r.length)
    (hr : ∀ u, u < r.length → A.val (A.scr.getD (t.toNat + u) 0) = r.getD u zero) :
    t'.toNat = (σ.s ++ r).length ∧ ok = true ∧
      ∀ j, j < (σ.s ++ r).length → A.val (A.scr.getD j 0) = (σ.s ++ r).getD j zero := by
  obtain ⟨i1, -, i3⟩ := hi
  refine ⟨by rw [ht, i1, List.length_append], hok, fun j hj => ?_⟩
  rw [List.length_append] at hj
  rcases Nat.lt_or_ge j σ.s.length with hj' | hj'
  · rw [show (σ.s ++ r).getD j zero = σ.s.getD j zero by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']]
    exact i3 j hj'
  · obtain ⟨u, rfl⟩ : ∃ u, j = σ.s.length + u := ⟨j - σ.s.length, by omega⟩
    rw [getD_append_right', ← i1]
    exact hr u (by omega)

variable (cx : UInt64) (env : Env F) (A : Arena F)

/-- `push` in the paired run. -/
def pPush (tk : PT A) (h : PH A) : PT A where
  t := IntMulC.cPush cx tk.t h.a
  σ := { tk.σ with s := tk.σ.s ++ [h.v] }
  g := tk.g ∧ h.g ∧ Call.push cx A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => inv_append A tk.σ tk.t _ [h.v] tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; rfl) fun u hu => by
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0; rw [Nat.add_zero, hc.2, h.agree gh]; rfl

/-- `get` in the paired run. -/
def pGet (tk : PT A) (i : UInt64) : PH A where
  a := IntMulC.cGet cx tk.t i
  v := tk.σ.s.getD i.toNat zero
  g := tk.g ∧ Call.get cx A tk.t i
  agree := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, -, i3⟩ := tk.inv gt
    rw [hc.2]; exact i3 _ (i1 ▸ hc.1)

/-- `recv` in the paired run. -/
def pRecv (tk : PT A) (tag k : UInt64) : PT A where
  t := IntMulC.cRecv cx tk.t tag k
  σ := { tk.σ with s := tk.σ.s ++ (List.range k.toNat).map fun i =>
    (env.P (env.ch.take tk.σ.d) tag.toNat).getD i zero }
  g := tk.g ∧ Call.recv cx env A tk.t tag k tk.σ.d
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ _ tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; simp) fun u hu => by
      simp only [List.length_map, List.length_range] at hu
      rw [hc.2 u hu]; simp [List.getD_eq_getElem?_getD, hu]

/-- `draw` in the paired run. -/
def pDraw (tk : PT A) : PT A where
  t := IntMulC.cDraw cx tk.t
  σ := { tk.σ with s := tk.σ.s ++ [env.ch.getD tk.σ.d zero], d := tk.σ.d + 1 }
  g := tk.g ∧ Call.draw cx env A tk.t tk.σ.d
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ [env.ch.getD tk.σ.d zero] tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; rfl) fun u hu => by
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0; rw [Nat.add_zero, hc.2]; rfl

/-- `assertZero` in the paired run. -/
noncomputable def pAssertZero (tk : PT A) (h : PH A) : PT A where
  t := IntMulC.cAssertZero cx tk.t h.a
  σ := { tk.σ with ok := tk.σ.ok && @decide (h.v = zero) (Classical.propDecidable _) }
  g := tk.g ∧ h.g ∧ Call.assertZero cx A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1]; exact i1, ?_, i3⟩
    show (tk.σ.ok && @decide (h.v = zero) (Classical.propDecidable _)) = true
    rw [i2, Bool.true_and]
    exact @decide_eq_true (h.v = zero) (Classical.propDecidable _) (by rw [← h.agree gh, hc.2])

/-- **The paired run's operations.** Each is the extern's call on Rust's handles and tokens
beside the model's operation (`IntMulCSound.model`) on its values and state, recording its `Call`
clause; `len`, `word` and `isZero` are the model's. -/
noncomputable instance pair : IntMulC.Ops (Pair cx env A) (PairT cx env A) where
  mul p q := ⟨IntMulC.cMul cx p.a q.a, mul p.v q.v, p.g ∧ q.g ∧ Call.mul cx A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  add p q := ⟨IntMulC.cAdd cx p.a q.a, add p.v q.v, p.g ∧ q.g ∧ Call.add cx A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  sub p q := ⟨IntMulC.cSub cx p.a q.a, sub p.v q.v, p.g ∧ q.g ∧ Call.sub cx A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  zero := ⟨IntMulC.cZero cx, zero, Call.zero cx A, id⟩
  one := ⟨IntMulC.cOne cx, one, Call.one cx A, id⟩
  isZero p := @decide (p.v = zero) (Classical.propDecidable _)
  frob p j := ⟨IntMulC.cFrob cx p.a j, sqIter p.v j.toNat, p.g ∧ Call.frob cx A p.a j,
    fun ⟨gp, hc⟩ => by rw [hc, p.agree gp]⟩
  gpow o := ⟨IntMulC.cGpow cx o, npow env.g (weight env o), Call.gpow cx env A o, id⟩
  basis t j := ⟨IntMulC.cBasis cx t j, sqIter (env.basis t.toNat) j.toNat, Call.basis cx env A t j, id⟩
  eqIdx tk b n i := ⟨IntMulC.cEqIdx cx tk.t b n i, eqTab (vec tk.σ.s b.toNat n.toNat) i.toNat,
    tk.g ∧ Call.eqIdx cx A tk.t b n i tk.σ, fun ⟨_, hc⟩ => hc⟩
  word := env.w
  push := pPush cx A
  get := pGet cx A
  len tk := UInt64.ofNat tk.σ.s.length
  recv := pRecv cx env A
  draw := pDraw cx env A
  assertZero := pAssertZero cx A

/-- **The model's run is the paired run's second component**: the model values and states of
`pair` are a map of instances (`IntMulCRecord.Hom`) to `IntMulCSound.model env`. -/
theorem sndHom : IntMulCRecord.Hom (H₁ := Pair cx env A) (T₁ := PairT cx env A) (H₂ := Model env) (T₂ := Tok env)
    (fun p => PH.v p) (fun tk => PT.σ tk) where
  mul _ _ := rfl
  add _ _ := rfl
  sub _ _ := rfl
  zero := rfl
  one := rfl
  frob _ _ := rfl
  gpow _ := rfl
  basis _ _ := rfl
  eqIdx _ _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl

/-- The paired run's first token: the empty scratch list at Rust's token `0`
(`intmul_lean::receive` calls `im_receive` from `0`). -/
def start : PT A := ⟨0, ⟨[], 0, true⟩, True, fun _ => ⟨rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- The paired run of the multiplier's receiver. -/
noncomputable def run : PT A := IntMulC.receive (H := Pair cx env A) (T := PairT cx env A) (start A)

/-- **The paired run's model component is `receive` at the model** (`IntMulCRecord.receive_hom`). -/
theorem run_model : (run cx env A).σ = IntMulC.receive (H := Model env) (T := Tok env) ⟨[], 0, true⟩ :=
  IntMulCRecord.receive_hom (sndHom cx env A) (start A)

/-- **The trust in Rust's operations, for one evaluation of `im_receive`.** `cx` is the
evaluation, `env` the model's environment (the field's generator and basis, the statement's
words, the prover's messages, the challenges), `A` what the arena holds at its end.

* `word`: `im_word` reads the words `env.w`.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause.
* `done`: if the evaluation did not fail, the scratch list ends at the run's last token (the
  driver's check that the token is the scratch list's length).

Who discharges it: the Rust arena (`intmul_lean::Arena` in the transparent mode, at the field the
statement names) and its driver `intmul_lean::receive`. -/
structure OpsSound : Prop where
  word : ∀ i, IntMulC.cWord cx i = env.w i
  calls : A.ok = true → (run cx env A).g
  done : A.ok = true → A.scr.length = (run cx env A).t.toNat

/-- The paired run reads the words `im_word` reads. -/
theorem pair_word (hs : OpsSound cx env A) (i : UInt64) :
    IntMulC.Ops.word (Pair cx env A) i = IntMulC.cWord cx i := (hs.word i).symm

/-- **If Rust's evaluation did not fail, the model's run accepts**, and Rust's scratch list is the
model's, value by value. -/
theorem accepts (hs : OpsSound cx env A) (hok : A.ok = true) :
    (IntMulC.receive (H := Model env) (T := Tok env) ⟨[], 0, true⟩).ok = true ∧
      A.scr.map A.val = (IntMulC.receive (H := Model env) (T := Tok env) ⟨[], 0, true⟩).s := by
  obtain ⟨i1, i2, i3⟩ := (run cx env A).inv (hs.calls hok)
  rw [run_model] at i1 i2 i3
  refine ⟨i2, List.ext_getElem (by rw [List.length_map, hs.done hok, i1]) fun j h1 h2 => ?_⟩
  have := i3 j h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
  rw [List.getElem_map, this]

end pair

#assert_std_axioms inv_append sndHom run_model pair_word accepts

end Dsig.Verifier.IntMulCEnd
