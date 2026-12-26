-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.FieldSpec
import SolanaLift.LastProof.Verifier

/-!
# Elements at addresses, and calls of the field's functions on them

The program keeps elements of `E` at fixed places and calls `fMul`, `fMulAdd`, `fAdd`, `fSub` with three of them in `r1`,
`r2`, `r3`. Read through `eltAt`, such a call is an update of one element (`call_op`). A list of calls whose addresses come
from `r6` to `r10` with offsets (`call3`, as `roundF` and `shiftF` make them) is a fold of those updates over a map from
addresses to elements (`calls_fold`), wherever the addresses are pairwise the same or apart (`Sep`) and the elements are
canonical. `roundF_spec`: the round of a sum-check takes the claim to the value at the challenge of the polynomial whose
coefficient of `X` makes its sum over `0` and `1` the claim.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false

/-! ## Apart -/

/-- The 24 bytes at `x` and at `y` do not meet, and neither passes the end of the addresses. -/
def Sep (x y : UInt64) : Prop :=
  (x.toNat + 24 ≤ y.toNat ∨ y.toNat + 24 ≤ x.toNat) ∧ x.toNat + 24 ≤ 18446744073709551616 ∧ y.toNat + 24 ≤ 18446744073709551616

theorem Sep.symm {x y : UInt64} (h : Sep x y) : Sep y x := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem sub_toNat (z x : UInt64) : (z - x).toNat = if x.toNat ≤ z.toNat then z.toNat - x.toNat else 18446744073709551616 + z.toNat - x.toNat := by
  rw [UInt64.toNat_sub]
  have := z.toNat_lt; have := x.toNat_lt
  split <;> omega

theorem Sep.apart {x y : UInt64} (h : Sep x y) : ∀ z, z - x < 24 → ¬ (z - y < 24) := by
  intro z h1 h2
  rw [UInt64.lt_iff_toNat_lt, sub_toNat] at h1 h2
  simp only [UInt64.reduceToNat] at h1 h2
  have := z.toNat_lt
  obtain ⟨h3, h4, h5⟩ := h
  split at h1 <;> split at h2 <;> omega

/-- A byte of word `i` of the element at `A`. -/
theorem word_byte (A : UInt64) (hA : A.toNat + 24 ≤ 18446744073709551616) (i : Nat) (hi : i < 6) (j : UInt64) (hj : j < 4) :
    (A + cOf i + j).toNat = A.toNat + 4 * i + j.toNat := by
  have hj' := UInt64.lt_iff_toNat_lt.mp hj
  simp only [UInt64.reduceToNat] at hj'
  have hc : (cOf i).toNat = 4 * i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, hc]
  omega

/-- The element at `A` is read from its 24 bytes alone. -/
theorem eltAt_congr {b b' : UInt64 → UInt8} {A : UInt64} (h : ∀ i, i < 6 → ∀ j, j < 4 → b (A + cOf i + j) = b' (A + cOf i + j)) :
    eltAt b A = eltAt b' A := by
  unfold eltAt
  congr 1
  funext i
  unfold wd
  by_cases hi : i < 6
  · rw [get32_congr (h i hi)]
  · have : cOf i = 20 := by unfold cOf; split <;> first | rfl | omega
    rw [this]
    exact congrArg UInt64.toNat (get32_congr (fun j hj => h 5 (by decide) j hj))

theorem canon_congr {b b' : UInt64 → UInt8} {A : UInt64} (h : ∀ i, i < 6 → ∀ j, j < 4 → b (A + cOf i + j) = b' (A + cOf i + j))
    (c : Canon b A) : Canon b' A := fun i hi => by
  unfold wd; rw [← get32_congr (h i hi)]; exact c i hi

/-- Bytes outside the 24 at `d` are kept, so the element at an `A` apart from `d` is too. -/
theorem kept_apart {b b' : UInt64 → UInt8} {A d : UInt64} (hk : ∀ z, ¬ (z - d < 24) → b' z = b z) (hs : Sep A d) :
    ∀ i, i < 6 → ∀ j, j < 4 → b (A + cOf i + j) = b' (A + cOf i + j) := by
  intro i hi j hj
  refine (hk _ ?_).symm
  have e := word_byte A hs.2.1 i hi j hj
  intro h
  rw [UInt64.lt_iff_toNat_lt, sub_toNat, e] at h
  simp only [UInt64.reduceToNat] at h
  have := UInt64.lt_iff_toNat_lt.mp hj
  simp only [UInt64.reduceToNat] at this
  obtain ⟨h1, h2, h3⟩ := hs
  split at h <;> omega

/-! ## One call -/

/-- What the call leaves, from what is at its result `d` and its operands `a`, `b`. -/
def FOp.val : FOp → Ext → Ext → Ext → Ext
  | .mul, _, a, b => CommRingOps.mul a b
  | .mulAdd, d, a, b => CommRingOps.add d (CommRingOps.mul a b)
  | .add, _, a, b => CommRingOps.add a b
  | .sub, _, a, b => CommRingOps.sub a b

/-- The program has the field's functions where `verifier` puts them. -/
structure HasField (fs : List Code) : Prop where
  mul : fs[fMul]? = some (productF false)
  mulAdd : fs[fMulAdd]? = some (productF true)
  add : fs[fAdd]? = some addF
  sub : fs[fSub]? = some subF

theorem exec_call {fs : List Code} {D f n : Nat} {s u : St} (h : Exec fs D (.call f) s n u) :
    ∃ d b m o, D = d + 1 ∧ fs[f]? = some b ∧ Runs fs d b s.enter m o ∧ n = m + 2 ∧ u = s.leave o.st := by
  cases h with
  | call hf hb => exact ⟨_, _, _, _, rfl, hf, hb, rfl, rfl⟩

theorem exec_seq {fs : List Code} {D n : Nat} {a b : Code} {s u : St} (h : Exec fs D (.seq a b) s n u) :
    ∃ t n1 n2, Exec fs D a s n1 t ∧ Exec fs D b t n2 u ∧ n = n1 + n2 := by
  cases h with
  | seq ha hb => exact ⟨_, _, _, ha, hb, rfl⟩

/-- **A call of one of the field's functions** with its result's address in `r1` and its operands' in `r2` and `r3`: the
element at `r1` becomes `op.val` of the three, canonical, and nothing outside its 24 bytes changes. A product's result is
apart from its second operand; a sum's or difference's is the same as each operand or apart. -/
theorem call_op {fs : List Code} (F : HasField fs) (op : FOp) {D n : Nat} {u v : St} (h : Exec fs D (.call op.fn) u n v)
    (ha : Canon u.mem.byte (u.reg 2)) (hb : Canon u.mem.byte (u.reg 3)) (hd : op = .mulAdd → Canon u.mem.byte (u.reg 1))
    (h2 : u.reg 2 = u.reg 1 ∨ Sep (u.reg 2) (u.reg 1)) (h3 : (op = .add ∨ op = .sub) ∧ u.reg 3 = u.reg 1 ∨ Sep (u.reg 3) (u.reg 1)) :
    Canon v.mem.byte (u.reg 1) ∧
    eltAt v.mem.byte (u.reg 1) = op.val (eltAt u.mem.byte (u.reg 1)) (eltAt u.mem.byte (u.reg 2)) (eltAt u.mem.byte (u.reg 3)) ∧
    (∀ z, ¬ (z - u.reg 1 < 24) → v.mem.byte z = u.mem.byte z) ∧ v.mem.rd = u.mem.rd ∧ v.mem.wr = u.mem.wr ∧
    (∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → v.reg q = u.reg q) := by
  obtain ⟨d, b, m, o, -, hf, hb', -, rfl⟩ := exec_call h
  have e1 : u.enter.reg 1 = u.reg 1 := enter_reg u 1 (by decide)
  have e2 : u.enter.reg 2 = u.reg 2 := enter_reg u 2 (by decide)
  have e3 : u.enter.reg 3 = u.reg 3 := enter_reg u 3 (by decide)
  have em : u.enter.mem = u.mem := enter_mem u
  have hi : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → (u.leave o.st).reg q = u.reg q := fun q hq => leave_hi u o.st q hq
  have beside (x : UInt64) (hx : x = u.reg 1 ∨ Sep x (u.reg 1)) : Beside x (u.reg 1) := by
    rcases hx with rfl | hs
    · exact .inl rfl
    · exact .inr hs.apart
  rw [leave_mem]
  cases op with
  | mul | mulAdd =>
    have hs : Sep (u.reg 3) (u.reg 1) := by
      rcases h3 with ⟨hop, -⟩ | e
      · rcases hop with hop | hop <;> cases hop
      · exact e
    first
    | (rw [show FOp.fn .mul = fMul from rfl, F.mul] at hf; cases hf
       obtain ⟨t, rfl⟩ := hb'.straight rfl
       have hx : Exec fs d _ u.enter m t := hb'
       simp only [Out.st]
       have := productF_spec (plus := false) hx (by rw [e1, e3]; exact hs.apart) (by rw [e2, em]; exact ha)
         (by rw [e3, em]; exact hb) (fun h => by cases h)
       rw [e1, e2, e3, em] at this
       obtain ⟨-, c, v, k, rd, wr, -⟩ := this
       exact ⟨c, v, k, rd, wr, hi⟩)
    | (rw [show FOp.fn .mulAdd = fMulAdd from rfl, F.mulAdd] at hf; cases hf
       obtain ⟨t, rfl⟩ := hb'.straight rfl
       have hx : Exec fs d _ u.enter m t := hb'
       simp only [Out.st]
       have := productF_spec (plus := true) hx (by rw [e1, e3]; exact hs.apart) (by rw [e2, em]; exact ha)
         (by rw [e3, em]; exact hb) (fun _ => by rw [e1, em]; exact hd rfl)
       rw [e1, e2, e3, em] at this
       obtain ⟨-, c, v, k, rd, wr, -⟩ := this
       exact ⟨c, v, k, rd, wr, hi⟩)
  | add | sub =>
    have b3 : Beside (u.reg 3) (u.reg 1) := by
      rcases h3 with ⟨-, e⟩ | e
      · exact .inl e
      · exact .inr e.apart
    first
    | (rw [show FOp.fn .add = fAdd from rfl, F.add] at hf; cases hf
       obtain ⟨t, rfl⟩ := hb'.straight rfl
       have hx : Exec fs d _ u.enter m t := hb'
       simp only [Out.st]
       have := addSub_spec (minus := false) hx (by rw [e1, e2]; exact beside _ h2) (by rw [e1, e3]; exact b3)
         (by rw [e2, em]; exact ha) (by rw [e3, em]; exact hb)
       rw [e1, e2, e3, em] at this
       obtain ⟨-, c, v, k, rd, wr, -⟩ := this
       exact ⟨c, v, k, rd, wr, hi⟩)
    | (rw [show FOp.fn .sub = fSub from rfl, F.sub] at hf; cases hf
       obtain ⟨t, rfl⟩ := hb'.straight rfl
       have hx : Exec fs d _ u.enter m t := hb'
       simp only [Out.st]
       have := addSub_spec (minus := true) hx (by rw [e1, e2]; exact beside _ h2) (by rw [e1, e3]; exact b3)
         (by rw [e2, em]; exact ha) (by rw [e3, em]; exact hb)
       rw [e1, e2, e3, em] at this
       obtain ⟨-, c, v, k, rd, wr, -⟩ := this
       exact ⟨c, v, k, rd, wr, hi⟩)

/-! ## Calls whose addresses are registers with offsets -/

/-- A call of `call3`'s form: the result and the operands are registers of `r6` to `r10` with offsets. -/
structure COp where
  op : FOp
  d : Reg × Int32
  a : Reg × Int32
  b : Reg × Int32

def COp.code (o : COp) : Code := call3 o.op.fn o.d o.a o.b

/-- The address a register and an offset name. -/
def place (R : Reg → UInt64) (x : Reg × Int32) : UInt64 := R x.1 + sext32To64 x.2

/-- The registers are among `r6` to `r10`. -/
def COp.regsOk (o : COp) : Bool :=
  [o.d.1, o.a.1, o.b.1].all fun r => decide (6 ≤ r ∧ r ≤ 10)

/-- What a call does to a map from addresses to elements. -/
def COp.apply (R : Reg → UInt64) (o : COp) (M : UInt64 → Ext) : UInt64 → Ext := fun A =>
  if A = place R o.d then o.op.val (M (place R o.d)) (M (place R o.a)) (M (place R o.b)) else M A

/-- Its addresses. -/
def COp.places (R : Reg → UInt64) (o : COp) : List UInt64 := [place R o.d, place R o.a, place R o.b]

/-- The addresses of the calls are pairwise the same or apart; a product's result is not its second operand. -/
structure Laid (R : Reg → UInt64) (L : List COp) (As Ws : List UInt64) : Prop where
  sub : ∀ o ∈ L, ∀ A ∈ o.places R, A ∈ As
  dst : ∀ o ∈ L, place R o.d ∈ Ws
  sep : ∀ x ∈ As, ∀ y ∈ As, x = y ∨ Sep x y
  regs : ∀ o ∈ L, o.regsOk = true
  prod : ∀ o ∈ L, o.op = .mul ∨ o.op = .mulAdd → place R o.b ≠ place R o.d

theorem call3_regs (fs : List Code) (D : Nat) (o : COp) (hr : o.regsOk = true) {s u : St} {n : Nat}
    (h : Exec fs D (.ops [mov r1 o.d.1, addi r1 o.d.2, mov r2 o.a.1, addi r2 o.a.2, mov r3 o.b.1, addi r3 o.b.2]) s n u) :
    u.mem = s.mem ∧ u.reg 1 = place s.reg o.d ∧ u.reg 2 = place s.reg o.a ∧ u.reg 3 = place s.reg o.b ∧
    ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → u.reg q = s.reg q := by
  obtain ⟨-, rfl⟩ := exec_ops h (fun k e => by cases e)
  simp only [COp.regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨d6, d10⟩, ⟨a6, a10⟩, ⟨b6, b10⟩⟩ := hr
  have n1 : o.d.1 ≠ 1 := fun e => by rw [e] at d6; exact absurd d6 (by decide)
  have n2a : o.a.1 ≠ 1 := fun e => by rw [e] at a6; exact absurd a6 (by decide)
  have n2b : o.a.1 ≠ 2 := fun e => by rw [e] at a6; exact absurd a6 (by decide)
  have n3a : o.b.1 ≠ 1 := fun e => by rw [e] at b6; exact absurd b6 (by decide)
  have n3b : o.b.1 ≠ 2 := fun e => by rw [e] at b6; exact absurd b6 (by decide)
  have n3c : o.b.1 ≠ 3 := fun e => by rw [e] at b6; exact absurd b6 (by decide)
  refine ⟨by asm [], ?_, ?_, ?_, fun q hq => ?_⟩
  · asm [place, n1]
  · asm [place, n2a]
  · asm [place, n3a, n3b]
  · have q1 : q ≠ 1 := fun e => by rw [e] at hq; exact absurd hq.1 (by decide)
    have q2 : q ≠ 2 := fun e => by rw [e] at hq; exact absurd hq.1 (by decide)
    have q3 : q ≠ 3 := fun e => by rw [e] at hq; exact absurd hq.1 (by decide)
    asm [q1, q2, q3]

/-- The state, a map of elements and what holds of them between the calls: at every address that is known (`Kn`), the
element there is canonical and is the map's. -/
structure CInv (R : Reg → UInt64) (As Ws : List UInt64) (s : St) (Kn : UInt64 → Prop) (M : UInt64 → Ext) (t : St) : Prop where
  regs : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → t.reg q = R q
  elts : ∀ A ∈ As, Kn A → Canon t.mem.byte A ∧ eltAt t.mem.byte A = M A
  rd : t.mem.rd = s.mem.rd
  wr : t.mem.wr = s.mem.wr
  out : ∀ z, (∀ A ∈ Ws, ¬ (z - A < 24)) → t.mem.byte z = s.mem.byte z

/-- Every call reads only known elements, and what it writes is known after it. -/
def KnownOk (R : Reg → UInt64) : List COp → (UInt64 → Prop) → Prop
  | [], _ => True
  | o :: L, Kn => (Kn (place R o.a) ∧ Kn (place R o.b) ∧ (o.op = .mulAdd → Kn (place R o.d))) ∧
      KnownOk R L (fun A => Kn A ∨ A = place R o.d)

/-- Where every call reads only elements of `K`, and `K` is known, the calls read known elements. -/
theorem knownOk_of (R : Reg → UInt64) (K : UInt64 → Prop) :
    ∀ (L : List COp) (Kn : UInt64 → Prop), (∀ A, K A → Kn A) →
      (∀ o ∈ L, K (place R o.a) ∧ K (place R o.b) ∧ (o.op = .mulAdd → K (place R o.d))) → KnownOk R L Kn
  | [], _, _, _ => trivial
  | o :: L, Kn, hK, h => by
    obtain ⟨ha, hb, hd⟩ := h o List.mem_cons_self
    exact ⟨⟨hK _ ha, hK _ hb, fun e => hK _ (hd e)⟩,
      knownOk_of R K L _ (fun A hA => .inl (hK A hA)) (fun o' ho => h o' (List.mem_cons_of_mem _ ho))⟩

/-- `R` agrees with the registers `r6` to `r10` of `t` wherever a place reads one. -/
theorem place_regs {R R' : Reg → UInt64} (h : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → R' q = R q) (x : Reg × Int32)
    (hx : 6 ≤ x.1 ∧ x.1 ≤ 10) : place R' x = place R x := by
  unfold place; rw [h _ hx]

theorem one_call {fs : List Code} (F : HasField fs) {D n : Nat} (R : Reg → UInt64) (As Ws : List UInt64) (s : St) (o : COp)
    (lay : Laid R [o] As Ws) (Kn : UInt64 → Prop) (hk : Kn (place R o.a) ∧ Kn (place R o.b) ∧ (o.op = .mulAdd → Kn (place R o.d)))
    (M : UInt64 → Ext) {t u : St} (I : CInv R As Ws s Kn M t) (h : Exec fs D o.code t n u) :
    CInv R As Ws s (fun A => Kn A ∨ A = place R o.d) (o.apply R M) u := by
  have hr := lay.regs o (List.mem_singleton_self o)
  have hr' := hr
  simp only [COp.regsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hr'
  obtain ⟨hd, ha, hb⟩ := hr'
  obtain ⟨w, n1, n2, hw, hc, -⟩ := exec_seq h
  obtain ⟨wm, w1, w2, w3, wr⟩ := call3_regs fs D o hr hw
  have pd : place t.reg o.d = place R o.d := place_regs I.regs _ hd
  have pa : place t.reg o.a = place R o.a := place_regs I.regs _ ha
  have pb : place t.reg o.b = place R o.b := place_regs I.regs _ hb
  rw [pd] at w1; rw [pa] at w2; rw [pb] at w3
  have mem (A : UInt64) (h : A ∈ o.places R) : A ∈ As := lay.sub o (List.mem_singleton_self o) A h
  have md := mem (place R o.d) (by simp [COp.places])
  have ma := mem (place R o.a) (by simp [COp.places])
  have mb := mem (place R o.b) (by simp [COp.places])
  have ea := I.elts _ ma hk.1
  have eb := I.elts _ mb hk.2.1
  have ha2 : w.reg 2 = w.reg 1 ∨ Sep (w.reg 2) (w.reg 1) := by
    rw [w1, w2]; exact lay.sep _ ma _ md
  have hb3 : (o.op = .add ∨ o.op = .sub) ∧ w.reg 3 = w.reg 1 ∨ Sep (w.reg 3) (w.reg 1) := by
    rw [w1, w3]
    rcases lay.sep _ mb _ md with e | e
    · refine .inl ⟨?_, e⟩
      cases hop : o.op with
      | mul => exact absurd e (lay.prod o (List.mem_singleton_self o) (.inl hop))
      | mulAdd => exact absurd e (lay.prod o (List.mem_singleton_self o) (.inr hop))
      | add => exact .inl rfl
      | sub => exact .inr rfl
    · exact .inr e
  obtain ⟨c, v, k, rd, wr', regs⟩ := call_op F o.op hc (by rw [w2, wm]; exact ea.1) (by rw [w3, wm]; exact eb.1)
    (fun e => by rw [w1, wm]; exact (I.elts _ md (hk.2.2 e)).1) ha2 hb3
  rw [w1] at c; rw [w1, w2, w3, wm] at v; rw [w1, wm] at k; rw [wm] at rd wr'
  refine ⟨fun q hq => (regs q hq).trans ((wr q hq).trans (I.regs q hq)), fun A hA hkA => ?_, rd.trans I.rd,
    wr'.trans I.wr, fun z hz => ?_⟩
  · unfold COp.apply
    by_cases e : A = place R o.d
    · subst e
      simp only [↓reduceIte]
      refine ⟨c, ?_⟩
      rw [v, ea.2, eb.2]
      cases hop : o.op with
      | mulAdd => rw [(I.elts _ md (hk.2.2 hop)).2]
      | _ => rfl
    · simp only [e, ↓reduceIte]
      have hs : Sep A (place R o.d) := (lay.sep _ hA _ md).resolve_left e
      have kA : Kn A := hkA.resolve_right e
      exact ⟨canon_congr (kept_apart k hs) (I.elts A hA kA).1, by rw [← eltAt_congr (kept_apart k hs), (I.elts A hA kA).2]⟩
  · rw [k z (hz _ (lay.dst o (List.mem_singleton_self o)))]
    exact I.out z hz

theorem Laid.tail {R : Reg → UInt64} {o : COp} {L : List COp} {As Ws : List UInt64} (h : Laid R (o :: L) As Ws) :
    Laid R L As Ws :=
  ⟨fun o' ho => h.sub o' (List.mem_cons_of_mem _ ho), fun o' ho => h.dst o' (List.mem_cons_of_mem _ ho), h.sep, fun o' ho => h.regs o' (List.mem_cons_of_mem _ ho),
    fun o' ho => h.prod o' (List.mem_cons_of_mem _ ho)⟩

theorem Laid.head {R : Reg → UInt64} {o : COp} {L : List COp} {As Ws : List UInt64} (h : Laid R (o :: L) As Ws) :
    Laid R [o] As Ws :=
  ⟨fun o' ho => h.sub o' (by rw [List.mem_singleton.mp ho]; exact List.mem_cons_self),
    fun o' ho => h.dst o' (by rw [List.mem_singleton.mp ho]; exact List.mem_cons_self), h.sep,
    fun o' ho => h.regs o' (by rw [List.mem_singleton.mp ho]; exact List.mem_cons_self),
    fun o' ho => h.prod o' (by rw [List.mem_singleton.mp ho]; exact List.mem_cons_self)⟩

/-- The folded map describes every initially known address and every destination,
including fresh destinations overwritten by a later call. -/
theorem calls_fold {fs : List Code} (F : HasField fs) {D : Nat} (R : Reg → UInt64) (As Ws : List UInt64) (s : St) :
    ∀ (L : List COp) (Kn : UInt64 → Prop) (M : UInt64 → Ext) {t u : St} {n : Nat}, Laid R L As Ws → KnownOk R L Kn →
      CInv R As Ws s Kn M t → Exec fs D (.all (L.map COp.code)) t n u →
      ∃ Kn', (∀ A, Kn A → Kn' A) ∧ (∀ o ∈ L, Kn' (place R o.d)) ∧
        CInv R As Ws s Kn' (L.foldl (fun M o => o.apply R M) M) u
  | [], Kn, M, t, u, n, _, _, I, h => by
    obtain ⟨-, rfl⟩ := exec_ops h (fun k e => by cases e)
    exact ⟨Kn, fun _ h => h, (fun _ ho => by cases ho), I⟩
  | [o], Kn, M, t, u, n, lay, kn, I, h => by
    refine ⟨fun A => Kn A ∨ A = place R o.d, fun _ h => .inl h, ?_, one_call F R As Ws s o lay Kn kn.1 M I h⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact .inr rfl
  | o :: o' :: L, Kn, M, t, u, n, lay, kn, I, h => by
    obtain ⟨w, n1, n2, hw, hrest, -⟩ := exec_seq h
    have I' := one_call F R As Ws s o lay.head Kn kn.1 M I hw
    obtain ⟨Kn', hK, hD, I''⟩ := calls_fold F R As Ws s (o' :: L) _ (o.apply R M) lay.tail kn.2 I' hrest
    refine ⟨Kn', fun A hA => hK A (.inl hA), ?_, I''⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hK _ (.inr rfl)
    · exact hD _ ha

/-- The last value at a destination is readable even if no element was
known there on entry. -/
theorem calls_destination {fs : List Code} (F : HasField fs) {D n : Nat} {R : Reg → UInt64}
    {As Ws : List UInt64} {s t u : St} {L : List COp} {Kn : UInt64 → Prop} {M : UInt64 → Ext}
    (lay : Laid R L As Ws) (kn : KnownOk R L Kn) (I : CInv R As Ws s Kn M t)
    (h : Exec fs D (.all (L.map COp.code)) t n u) (o : COp) (ho : o ∈ L) :
    Canon u.mem.byte (place R o.d) ∧
      eltAt u.mem.byte (place R o.d) = (L.foldl (fun m a => a.apply R m) M) (place R o.d) := by
  obtain ⟨_, -, dest, result⟩ := calls_fold F R As Ws s L Kn M lay kn I h
  exact result.elts _ (lay.sub o ho _ List.mem_cons_self) (dest o ho)

end SolanaLift.LastProof

#assert_std_axioms SolanaLift.LastProof.call_op SolanaLift.LastProof.calls_fold SolanaLift.LastProof.calls_destination
