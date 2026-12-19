import Dsig.Verifier.ArxCSlotRel
import Dsig.Verifier.ArxCRecord
import Dsig.Verifier.WiringCEnd

/-! # The compiled hash receiver, with the trust in Rust named

`ArxC.receiveC` (`ax_receive`) is `ArxC.receive` at `instHd cx`, whose operations are the
bodiless externs `ax_*` that `dsig-slab/src/arx/lean.rs` supplies over the multiplier's arena
(`intmul_lean::Arena`). As `Dsig.Verifier.WiringCEnd` does for the wiring (its module
documentation gives the reasons for the form: `no_universal_hom`), this module states what those
externs must do, per call, in one named hypothesis `OpsSound`, and ends
`ArxCSlotRel.receive_sound_slots_tab` with acceptance "Rust's evaluation did not fail" and the
claims read from Rust's scratch list.

* `Call.<member>`: one clause per extern, by its member's name, over `WiringCEnd.Arena`; the
  clauses of the table and vector kernels (`eqIdx`, `eqPush`, `dot`, `vadd`, `msum`) name the
  model's state `σ` the call reads, which the paired run's invariant (`Inv`) ties to Rust's
  scratch list.
* `pair`: the paired run's operations (Rust's call beside the model's operation, recording the
  call's clause); `sndHom`: its second component is a map of instances (`ArxCRecord.Hom`) to the
  model; `run_model`: the paired run's model component is `ArxC.receive` at the model
  (`ArxCRecord.receive_hom`).
* `OpsSound`, `accepts`: if Rust's evaluation did not fail, the model's run accepts and Rust's
  scratch list reads as the model's.
* `receive_sound_ops`: `receive_sound_slots_tab`'s count over `GF(2^320)` with that acceptance.

`OpsSound` describes the transparent arena: in the hiding mode a handle holds a carried value,
not a field element, and nothing here describes that mode. -/

namespace Dsig.Verifier.ArxCEnd

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound
open Dsig.Verifier.WiringCEnd (Arena PH getD_snoc_left getD_append_right')

set_option autoImplicit false

/-! ## What each call must return -/

namespace Call

variable {F : Type} [LawfulField F] (cx : UInt64) (env : Env F) (A : Arena F)

/-- `ax_mul`: the product of the handles' values. -/
def mul (a b : UInt64) : Prop := A.val (ArxC.cMul cx a b) = CommRingOps.mul (A.val a) (A.val b)
/-- `ax_add`: the sum. -/
def add (a b : UInt64) : Prop := A.val (ArxC.cAdd cx a b) = CommRingOps.add (A.val a) (A.val b)
/-- `ax_sub`: the difference. -/
def sub (a b : UInt64) : Prop := A.val (ArxC.cSub cx a b) = CommRingOps.sub (A.val a) (A.val b)
/-- `ax_zero`: zero. -/
def zero : Prop := A.val (ArxC.cZero cx) = CommRingOps.zero
/-- `ax_one`: one. -/
def one : Prop := A.val (ArxC.cOne cx) = CommRingOps.one
/-- `ax_inv`: the inverse (`BinExt::inverse`). -/
def inv (a : UInt64) : Prop := A.val (ArxC.cInv cx a) = LawfulField.inv (A.val a)
/-- `ax_node`: the interpolation node `i`. -/
def node (i : UInt64) : Prop := A.val (ArxC.cNode cx i) = env.node i.toNat
/-- `ax_skip_pt`: the skip domain's point `j`. -/
def skipPt (j : UInt64) : Prop := A.val (ArxC.cSkipPt cx j) = env.skipPt j.toNat
/-- `ax_pin_pt`: the pinned coordinate `i`. -/
def pinPt (i : UInt64) : Prop := A.val (ArxC.cPinPt cx i) = env.pinPt i.toNat
/-- `ax_eq_idx` at the token `t` of the state `σ`: `eq` of the `n` entries from `b` at `i`. -/
def eqIdx (t b n i : UInt64) (σ : St F) : Prop :=
  A.val (ArxC.cEqIdx cx t b n i) = eqTab (vec σ.s b.toNat n.toNat) i.toNat
/-- `ax_push`: the next token, and the handle at the old one. -/
def push (t h : UInt64) : Prop := (ArxC.cPush cx t h).toNat = t.toNat + 1 ∧ A.scr.getD t.toNat 0 = h
/-- `ax_get`: an entry below the token. -/
def get (t i : UInt64) : Prop := i.toNat < t.toNat ∧ ArxC.cGet cx t i = A.scr.getD i.toNat 0
/-- `ax_recv`: `k` entries, the prover's `n`-th message after the `d` challenges drawn. -/
def recv (t tag k : UInt64) (d n : Nat) : Prop :=
  (ArxC.cRecv cx t tag k).toNat = t.toNat + k.toNat ∧
    ∀ u, u < k.toNat → A.val (A.scr.getD (t.toNat + u) 0) = (env.P (env.ch.take d) n).getD u CommRingOps.zero
/-- `ax_draw`: one entry, the challenge after the `d` drawn. -/
def draw (t : UInt64) (d : Nat) : Prop :=
  (ArxC.cDraw cx t).toNat = t.toNat + 1 ∧ A.val (A.scr.getD t.toNat 0) = env.ch.getD d CommRingOps.zero
/-- `ax_assert_zero`: the token unchanged, the handle's value zero. -/
def assertZero (t h : UInt64) : Prop := ArxC.cAssertZero cx t h = t ∧ A.val h = CommRingOps.zero
/-- `ax_eq_push` at the state `σ`: the table of `eq` of the `n` entries from `b`. -/
def eqPush (t b n : UInt64) (σ : St F) : Prop :=
  (ArxC.cEqPush cx t b n).toNat = t.toNat + 2 ^ n.toNat ∧
    ∀ u, u < 2 ^ n.toNat → A.val (A.scr.getD (t.toNat + u) 0) = eqTab (vec σ.s b.toNat n.toNat) u
/-- `ax_dot` at the state `σ`: the inner product of two runs of `n` entries. -/
def dot (t x y n : UInt64) (σ : St F) : Prop :=
  A.val (ArxC.cDot cx t x y n) =
    sumTo (fun i => CommRingOps.mul (σ.s.getD (x.toNat + i) CommRingOps.zero) (σ.s.getD (y.toNat + i) CommRingOps.zero))
      n.toNat
/-- `ax_vadd` at the state `σ`: `n` entries, the sums of three runs. -/
def vadd (t x y z n : UInt64) (σ : St F) : Prop :=
  (ArxC.cVadd cx t x y z n).toNat = t.toNat + n.toNat ∧
    ∀ u, u < n.toNat → A.val (A.scr.getD (t.toNat + u) 0) =
      CommRingOps.add (CommRingOps.add (σ.s.getD (x.toNat + u) CommRingOps.zero) (σ.s.getD (y.toNat + u) CommRingOps.zero))
        (σ.s.getD (z.toNat + u) CommRingOps.zero)
/-- `ax_msum` at the state `σ`: the sum of the run's entries at the set bits of `m`. -/
def msum (t x m n : UInt64) (σ : St F) : Prop :=
  A.val (ArxC.cMsum cx t x m n) =
    sumTo (fun b => if m.toNat.testBit b then σ.s.getD (x.toNat + b) CommRingOps.zero else CommRingOps.zero) n.toNat

end Call

/-! ## The paired run -/

section pair

variable {F : Type} [LawfulField F]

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

/-- A run of `n` entries appended to `s`, read by Rust from the token `s.length`. -/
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
  t := ArxC.cPush cx tk.t h.a
  σ := { tk.σ with s := tk.σ.s ++ [h.v] }
  g := tk.g ∧ h.g ∧ Call.push cx A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => inv_append A tk.σ tk.t _ [h.v] tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; rfl) fun u hu => by
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0; rw [Nat.add_zero, hc.2, h.agree gh]; rfl

/-- `get` in the paired run. -/
def pGet (tk : PT A) (i : UInt64) : PH A where
  a := ArxC.cGet cx tk.t i
  v := tk.σ.s.getD i.toNat zero
  g := tk.g ∧ Call.get cx A tk.t i
  agree := fun ⟨gt, hc⟩ => by
    obtain ⟨i1, -, i3⟩ := tk.inv gt
    rw [hc.2]; exact i3 _ (i1 ▸ hc.1)

/-- `recv` in the paired run. -/
def pRecv (tk : PT A) (tag k : UInt64) : PT A where
  t := ArxC.cRecv cx tk.t tag k
  σ := ⟨tk.σ.s ++ (List.range k.toNat).map (fun i => (env.P (env.ch.take tk.σ.d) tk.σ.n).getD i zero),
    tk.σ.d, tk.σ.n + 1, tk.σ.ok⟩
  g := tk.g ∧ Call.recv cx env A tk.t tag k tk.σ.d tk.σ.n
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ _ tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; simp) fun u hu => by
      simp only [List.length_map, List.length_range] at hu
      rw [hc.2 u hu]; simp [List.getD_eq_getElem?_getD, hu]

/-- `draw` in the paired run. -/
def pDraw (tk : PT A) : PT A where
  t := ArxC.cDraw cx tk.t
  σ := { tk.σ with s := tk.σ.s ++ [env.ch.getD tk.σ.d zero], d := tk.σ.d + 1 }
  g := tk.g ∧ Call.draw cx env A tk.t tk.σ.d
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ [env.ch.getD tk.σ.d zero] tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; rfl) fun u hu => by
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0; rw [Nat.add_zero, hc.2]; rfl

/-- `assertZero` in the paired run. -/
noncomputable def pAssertZero (tk : PT A) (h : PH A) : PT A where
  t := ArxC.cAssertZero cx tk.t h.a
  σ := { tk.σ with ok := tk.σ.ok && @decide (h.v = zero) (Classical.propDecidable _) }
  g := tk.g ∧ h.g ∧ Call.assertZero cx A tk.t h.a
  inv := fun ⟨gt, gh, hc⟩ => by
    obtain ⟨i1, i2, i3⟩ := tk.inv gt
    refine ⟨by rw [hc.1]; exact i1, ?_, i3⟩
    show (tk.σ.ok && @decide (h.v = zero) (Classical.propDecidable _)) = true
    rw [i2, Bool.true_and]
    exact @decide_eq_true (h.v = zero) (Classical.propDecidable _) (by rw [← h.agree gh, hc.2])

/-- `eqPush` in the paired run. -/
def pEqPush (tk : PT A) (b n : UInt64) : PT A where
  t := ArxC.cEqPush cx tk.t b n
  σ := { tk.σ with s := tk.σ.s ++ (List.range (2 ^ n.toNat)).map (eqTab (vec tk.σ.s b.toNat n.toNat)) }
  g := tk.g ∧ Call.eqPush cx A tk.t b n tk.σ
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ _ tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; simp) fun u hu => by
      simp only [List.length_map, List.length_range] at hu
      rw [hc.2 u hu]; simp [List.getD_eq_getElem?_getD, hu]

/-- `vadd` in the paired run. -/
def pVadd (tk : PT A) (x y z n : UInt64) : PT A where
  t := ArxC.cVadd cx tk.t x y z n
  σ := { tk.σ with s := tk.σ.s ++ (List.range n.toNat).map (fun i =>
    add (add (tk.σ.s.getD (x.toNat + i) zero) (tk.σ.s.getD (y.toNat + i) zero)) (tk.σ.s.getD (z.toNat + i) zero)) }
  g := tk.g ∧ Call.vadd cx A tk.t x y z n tk.σ
  inv := fun ⟨gt, hc⟩ => inv_append A tk.σ tk.t _ _ tk.σ.ok (tk.inv gt) (tk.inv gt).2.1
    (by rw [hc.1]; simp) fun u hu => by
      simp only [List.length_map, List.length_range] at hu
      rw [hc.2 u hu]; simp [List.getD_eq_getElem?_getD, hu]

/-- **The paired run's operations.** Each is the extern's call on Rust's handles and tokens
beside the model's operation (`ArxCSound.model`) on its values and state, recording its `Call`
clause; `len` and `word` (the control flow) are the model's. -/
noncomputable instance pair : ArxC.Ops (Pair cx env A) (PairT cx env A) where
  mul p q := ⟨ArxC.cMul cx p.a q.a, mul p.v q.v, p.g ∧ q.g ∧ Call.mul cx A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  add p q := ⟨ArxC.cAdd cx p.a q.a, add p.v q.v, p.g ∧ q.g ∧ Call.add cx A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  sub p q := ⟨ArxC.cSub cx p.a q.a, sub p.v q.v, p.g ∧ q.g ∧ Call.sub cx A p.a q.a,
    fun ⟨gp, gq, hc⟩ => by rw [hc, p.agree gp, q.agree gq]⟩
  zero := ⟨ArxC.cZero cx, zero, Call.zero cx A, id⟩
  one := ⟨ArxC.cOne cx, one, Call.one cx A, id⟩
  inv p := ⟨ArxC.cInv cx p.a, LawfulField.inv p.v, p.g ∧ Call.inv cx A p.a,
    fun ⟨gp, hc⟩ => by rw [hc, p.agree gp]⟩
  node i := ⟨ArxC.cNode cx i, env.node i.toNat, Call.node cx env A i, id⟩
  skipPt j := ⟨ArxC.cSkipPt cx j, env.skipPt j.toNat, Call.skipPt cx env A j, id⟩
  pinPt i := ⟨ArxC.cPinPt cx i, env.pinPt i.toNat, Call.pinPt cx env A i, id⟩
  eqIdx tk b n i := ⟨ArxC.cEqIdx cx tk.t b n i, eqTab (vec tk.σ.s b.toNat n.toNat) i.toNat,
    tk.g ∧ Call.eqIdx cx A tk.t b n i tk.σ, fun ⟨_, hc⟩ => hc⟩
  word := env.w
  push := pPush cx A
  get := pGet cx A
  len tk := UInt64.ofNat tk.σ.s.length
  recv := pRecv cx env A
  draw := pDraw cx env A
  assertZero := pAssertZero cx A
  eqPush := pEqPush cx A
  dot tk x y n := ⟨ArxC.cDot cx tk.t x y n,
    sumTo (fun i => mul (tk.σ.s.getD (x.toNat + i) zero) (tk.σ.s.getD (y.toNat + i) zero)) n.toNat,
    tk.g ∧ Call.dot cx A tk.t x y n tk.σ, fun ⟨_, hc⟩ => hc⟩
  vadd := pVadd cx A
  msum tk x m n := ⟨ArxC.cMsum cx tk.t x m n,
    sumTo (fun b => if m.toNat.testBit b then tk.σ.s.getD (x.toNat + b) zero else zero) n.toNat,
    tk.g ∧ Call.msum cx A tk.t x m n tk.σ, fun ⟨_, hc⟩ => hc⟩

/-- **The model's run is the paired run's second component**: the model values and states of
`pair` are a map of instances (`ArxCRecord.Hom`) to `ArxCSound.model env`. -/
theorem sndHom : ArxCRecord.Hom (H₁ := Pair cx env A) (T₁ := PairT cx env A) (H₂ := Model env) (T₂ := Tok env)
    (fun p => PH.v p) (fun tk => PT.σ tk) where
  mul _ _ := rfl
  add _ _ := rfl
  sub _ _ := rfl
  zero := rfl
  one := rfl
  inv _ := rfl
  node _ := rfl
  skipPt _ := rfl
  pinPt _ := rfl
  eqIdx _ _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  eqPush _ _ _ := rfl
  dot _ _ _ _ := rfl
  vadd _ _ _ _ _ := rfl
  msum _ _ _ _ := rfl

/-- The paired run's first token: the empty scratch list at Rust's token `0`
(`arx::lean` calls `ax_receive` from `0`). -/
def start : PT A := ⟨0, ⟨[], 0, 0, true⟩, True, fun _ => ⟨rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- The paired run of the hash receiver. -/
noncomputable def run : PT A := ArxC.receive (H := Pair cx env A) (T := PairT cx env A) (start A)

/-- **The paired run's model component is `receive` at the model** (`ArxCRecord.receive_hom`). -/
theorem run_model : (run cx env A).σ = ArxC.receive (H := Model env) (T := Tok env) ⟨[], 0, 0, true⟩ :=
  ArxCRecord.receive_hom (sndHom cx env A) (start A)

/-- **The trust in Rust's operations, for one evaluation of `ax_receive`.** `cx` is the
evaluation, `env` the model's environment (the nodes, skip points and pinned coordinates, the
statement's words, the prover's messages, the challenges), `A` what the arena holds at its end.

* `word`: `ax_word` reads the words `env.w`.
* `calls`: if the evaluation did not fail, every call of the paired run met its `Call` clause.
* `done`: if the evaluation did not fail, the scratch list ends at the run's last token (the
  driver's check `tk == arena.scratch().len()`).

Who discharges it: the Rust arena (`arx/lean.rs` over `intmul_lean::Arena`, transparent mode)
and its driver `ArxLean::verify`. -/
structure OpsSound : Prop where
  word : ∀ i, ArxC.cWord cx i = env.w i
  calls : A.ok = true → (run cx env A).g
  done : A.ok = true → A.scr.length = (run cx env A).t.toNat

/-- The paired run reads the words `ax_word` reads. -/
theorem pair_word (hs : OpsSound cx env A) (i : UInt64) : ArxC.Ops.word (Pair cx env A) i = ArxC.cWord cx i :=
  (hs.word i).symm

/-- **If Rust's evaluation did not fail, the model's run accepts**, and Rust's scratch list is the
model's, value by value. -/
theorem accepts (hs : OpsSound cx env A) (hok : A.ok = true) :
    (ArxC.receive (H := Model env) (T := Tok env) ⟨[], 0, 0, true⟩).ok = true ∧
      A.scr.map A.val = (ArxC.receive (H := Model env) (T := Tok env) ⟨[], 0, 0, true⟩).s := by
  obtain ⟨i1, i2, i3⟩ := (run cx env A).inv (hs.calls hok)
  rw [run_model] at i1 i2 i3
  refine ⟨i2, List.ext_getElem (by rw [List.length_map, hs.done hok, i1]) fun j h1 h2 => ?_⟩
  have := i3 j h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
  rw [List.getElem_map, this]

end pair

/-! ## The count over `GF(2^320)` -/

open Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun
  Dsig.Verifier.ArxCPosModel Dsig.Verifier.ArxCSlotRel
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}
open Dsig.Compiler.ArxSkipSound (skipPt)
open Dsig.Compiler

theorem filter_len_mono {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    have ih := filter_len_mono p q l fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · simp [hp, h x List.mem_cons_self hp, ih]
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [List.length_cons]; omega
      · exact ih

open Dsig.BinField (ChallengeField) in
open Dsig.Compiler.ArxPinned (Pinned) in
/-- **Soundness of `ax_receive` over a challenge field, with Rust's operations trusted in the named
sense `OpsSound`.** `ArxCSlotRel.receive_sound_slots_tab`'s count, with acceptance "Rust's
evaluation did not fail and the claims Rust hands on (its scratch list's values) are true": for
every family of evaluations, one per challenge tuple, each satisfying `OpsSound` against the model
over `E = CF.E` at the receiver's constant tables (the nodes `nodeTab CF`, the skip points
`skipPt CF`, the field's pinned coordinates `pinTab pins`) with those challenges, the tuples on
which the evaluation did not fail and `retOk` holds of Rust's list are at most the bound, when a
committed slot breaks the program's relation. The theorem is about `ArxC.receive`, the definition
the native receiver runs, through `OpsSound`.

Hypotheses and who discharges them: `hc` (the field's pinned count is the `8` the compiled
receiver pins, `ArxC.outer`'s `d = min V 8`: `rfl` at `GF(2^320)`, `pinned320`; no record at
`GF(2^192)` satisfies it, since seven coordinates are all `GF(2^192)` holds independent); `hok`
(the compiled `wordsOk` the Rust caller runs); `hmul` (`IntMulC.receive`'s claim, for every
instance); `hS` (the challenge set); `hbad` (the false statement); `hrun` (`OpsSound`, the Rust
arena). -/
theorem receive_sound_field (CF : ChallengeField) (pins : Pinned CF) (hc : pins.count = 8)
    (w : UInt64 → UInt64) (P : List E → Nat → List E) (R : List E)
    (A B : Nat → Nat → Bool) (hok : ArxC.wordsOk (Wd w) = true)
    (hmul : ∀ m, m < nM w → ∀ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat →
      MulAdviceOk (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).1
        (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.1)
    (S : List E) (hS : S.Nodup)
    (hbad : ∃ m, m < nM w ∧ ∃ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat ∧
      ¬ Arx.Rel (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).1
          (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.1
          (slotWords w (ArxCPos.slotOf (cfgOf pins w A B) (A m) (B m) i)).2.2)
    (cx : List E → UInt64) (Ar : List E → Arena E)
    (hrun : ∀ rs, OpsSound (cx rs) (⟨nodeTab CF, skipPt CF, pinTab pins, w, P, rs ++ R⟩ : Env E) (Ar rs)) :
    ((tuples S (nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)))).filter (fun rs =>
        (Ar rs).ok && retOk pins w A B ((Ar rs).scr.map (Ar rs).val))).length * S.length
      ≤ (((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) +
          ((3 * nM w - 1) + 2 * ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv)))
        * S.length ^ (nOuter w + (1 + ((cfgOf pins w A B).sa + (cfgOf pins w A B).hv))) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (filter_len_mono _ _ _ fun rs _ hr => ?_))
    (receive_sound_slots_tab w P R A B hc hok hmul S hS hbad)
  simp only [Bool.and_eq_true] at hr ⊢
  obtain ⟨hA, hv⟩ := hr
  obtain ⟨hacc, hs⟩ := accepts (cx rs) _ (Ar rs) (hrun rs) hA
  exact ⟨hacc, hs ▸ hv⟩

open Dsig.BinField (bin320) in
open Dsig.Compiler.ArxPinned (pinned320) in
/-- **`receive_sound_field` at `GF(2^320)`**: the field `bin320` (`E = BinExt320`), its pinned
coordinates `pinned320` (`ArxSkip.pinPoint`; `skipPt bin320` is `ArxSkip.skipPoint`,
`ArxSkipSound.skipPt_bin320`), `hc` by `rfl`. Hypotheses as `receive_sound_field`'s. -/
theorem receive_sound_ops (w : UInt64 → UInt64) (P : List Dsig.BinField.BinExt320 → Nat → List Dsig.BinField.BinExt320)
    (R : List Dsig.BinField.BinExt320)
    (A B : Nat → Nat → Bool) (hok : ArxC.wordsOk (Wd w) = true)
    (hmul : ∀ m, m < nM w → ∀ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat →
      MulAdviceOk (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pinned320 w A B) (A m) (B m) i)).1
        (slotWords w (ArxCPos.slotOf (cfgOf pinned320 w A B) (A m) (B m) i)).2.1)
    (S : List Dsig.BinField.BinExt320) (hS : S.Nodup)
    (hbad : ∃ m, m < nM w ∧ ∃ i, i < 2 ^ (ArxC.lpOf (Wd w) (UInt64.ofNat m)).toNat ∧
      ¬ Arx.Rel (decode w) (slotWords w (ArxCPos.slotOf (cfgOf pinned320 w A B) (A m) (B m) i)).1
          (slotWords w (ArxCPos.slotOf (cfgOf pinned320 w A B) (A m) (B m) i)).2.1
          (slotWords w (ArxCPos.slotOf (cfgOf pinned320 w A B) (A m) (B m) i)).2.2)
    (cx : List Dsig.BinField.BinExt320 → UInt64) (Ar : List Dsig.BinField.BinExt320 → Arena Dsig.BinField.BinExt320)
    (hrun : ∀ rs, OpsSound (cx rs) (⟨nodeTab bin320, skipPt bin320, pinTab pinned320, w, P, rs ++ R⟩ : Env Dsig.BinField.BinExt320) (Ar rs)) :
    ((tuples S (nOuter w + (1 + ((cfgOf pinned320 w A B).sa + (cfgOf pinned320 w A B).hv)))).filter (fun rs =>
        (Ar rs).ok && retOk pinned320 w A B ((Ar rs).scr.map (Ar rs).val))).length * S.length
      ≤ (((nV w - min 8 (nV w)) + (nM w - 1) + 255 + 3 * nV w) +
          ((3 * nM w - 1) + 2 * ((cfgOf pinned320 w A B).sa + (cfgOf pinned320 w A B).hv)))
        * S.length ^ (nOuter w + (1 + ((cfgOf pinned320 w A B).sa + (cfgOf pinned320 w A B).hv))) :=
  receive_sound_field bin320 pinned320 rfl w P R A B hok hmul S hS hbad cx Ar hrun

#assert_std_axioms inv_append sndHom run_model pair_word accepts filter_len_mono receive_sound_field receive_sound_ops

end Dsig.Verifier.ArxCEnd
