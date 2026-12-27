import Dsig.Compiler.Arx
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.ArxEncode` — the `ARXP` bytes of a program that fits determine it

`Arx.encode` writes registers and counts as `u32`s, so a register `i` and `i + 2 ^ 32` have the same bytes.
`Prog.Fits` is what the format holds: a well-formed program whose registers, outputs and `lin` terms are
counted by a `u32`. On those programs `encode` is injective (`encode_inj`); without the bound it is not
(`encode_not_injective`).
-/

namespace Dsig.Compiler.Arx

set_option autoImplicit false

variable {w : Nat}

/-- The number of terms of a `lin` is a `u32`. -/
def Op.Short : Op w → Prop
  | .lin _ ts => ts.length < 2 ^ 32
  | _ => True

instance (op : Op w) : Decidable op.Short := by cases op <;> simp only [Op.Short] <;> infer_instance

/-- A program the `ARXP` format holds. -/
def Prog.Fits (p : Prog w) : Prop :=
  p.WF ∧ p.inputs + p.ops.length < 2 ^ 32 ∧ p.outputs.length < 2 ^ 32 ∧ ∀ op ∈ p.ops, op.Short

instance (p : Prog w) : Decidable p.Fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- `Prog.Fits` as one pass over the ops. -/
def Prog.fits (p : Prog w) : Bool :=
  (p.ops.zipIdx p.inputs).all (fun x => decide (x.1.WF x.2) && decide x.1.Short) &&
    p.outputs.all (fun o => decide (o < p.inputs + p.ops.length)) &&
    decide (p.inputs + p.ops.length < 2 ^ 32) && decide (p.outputs.length < 2 ^ 32)

theorem Prog.fits_iff (p : Prog w) : p.fits = true ↔ p.Fits := by
  have ops : ∀ (l : List (Op w)) (n : Nat), (l.zipIdx n).all (fun x => decide (x.1.WF x.2) && decide x.1.Short) = true ↔
      OpsWF n l ∧ ∀ op ∈ l, op.Short := by
    intro l
    induction l with
    | nil => intro n; simp [OpsWF]
    | cons op l ih =>
      intro n
      simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, ih, OpsWF, List.forall_mem_cons]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  simp only [Prog.fits, Prog.Fits, Prog.WF, Bool.and_eq_true, ops, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨⟨a, c⟩, d, e, b⟩, fun ⟨⟨a, c⟩, d, e, b⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩

/-- The per-operation bound from the program scan, also for an op selected after the scan. -/
theorem Prog.short_of_fits {p : Prog w} (h : p.fits = true) {op : Op w} (ho : op ∈ p.ops) :
    op.Short :=
  ((Prog.fits_iff p).mp h).2.2.2 op ho

private theorem byte_inj {a b : Nat} (h : UInt8.ofNat (a % 256) = UInt8.ofNat (b % 256)) : a % 256 = b % 256 := by
  have := congrArg UInt8.toNat h
  simpa using this

private theorem u32_app {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) {x y : List UInt8}
    (h : u32le n ++ x = u32le m ++ y) : n = m ∧ x = y := by
  obtain ⟨h, rest⟩ := List.append_inj h rfl
  refine ⟨?_, rest⟩
  simp only [u32le, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0 := byte_inj h0; have h1 := byte_inj h1; have h2 := byte_inj h2; have h3 := byte_inj h3
  omega

private theorem u64_app (hw : w ≤ 64) {c d : BitVec w} {x y : List UInt8}
    (h : u64le c.toNat ++ x = u64le d.toNat ++ y) : c = d ∧ x = y := by
  obtain ⟨h, rest⟩ := List.append_inj h rfl
  refine ⟨BitVec.eq_of_toNat_eq ?_, rest⟩
  have hc : c.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) hw)
  have hd : d.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le d.isLt (Nat.pow_le_pow_right (by decide) hw)
  simp only [u64le, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h0 := byte_inj h0; have h1 := byte_inj h1; have h2 := byte_inj h2; have h3 := byte_inj h3
  have h4 := byte_inj h4; have h5 := byte_inj h5; have h6 := byte_inj h6; have h7 := byte_inj h7
  omega

private theorem code_inj (hw : w ≤ 64) {s t : Sh} (hs : s.below w = true) (ht : t.below w = true) (h0 : s.code.1 = t.code.1)
    (h1 : UInt8.ofNat s.code.2 = UInt8.ofNat t.code.2) : s = t := by
  have e := congrArg UInt8.toNat h1
  cases s <;> cases t <;> first
    | rfl
    | (simp [Sh.code] at h0; done)
    | (simp only [Sh.below, decide_eq_true_eq, Sh.code, UInt8.toNat_ofNat'] at hs ht e
       congr 1; omega)

private theorem terms_app (hw : w ≤ 64) {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) :
    ∀ {ts us : List (Nat × Sh)}, ts.length = us.length → (∀ t ∈ ts, t.1 < n ∧ t.2.below w = true) → (∀ t ∈ us, t.1 < m ∧ t.2.below w = true) →
      ∀ {x y : List UInt8}, (ts.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ x =
        (us.flatMap fun t => u32le t.1 ++ [t.2.code.1, UInt8.ofNat t.2.code.2]) ++ y → ts = us ∧ x = y
  | [], [], _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, l, _, _, _, _, _ => nomatch l
  | _ :: _, [], l, _, _, _, _, _ => nomatch l
  | t :: ts, u :: us, l, ht, hu, x, y, h => by
    obtain ⟨t1, t2⟩ := ht t List.mem_cons_self
    obtain ⟨u1, u2⟩ := hu u List.mem_cons_self
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e1, h⟩ := u32_app (by omega) (by omega) h
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨c1, c2, h⟩ := h
    obtain ⟨e, r⟩ := terms_app hw hn hm (Nat.succ.inj l) (fun a ha => ht a (List.mem_cons_of_mem _ ha))
      (fun a ha => hu a (List.mem_cons_of_mem _ ha)) h
    exact ⟨by rw [e, Prod.ext e1 (code_inj hw t2 u2 c1 c2)], r⟩

private theorem op_app (hw : w ≤ 64) {n : Nat} (hn : n < 2 ^ 32) {a b : Op w} (ha : a.WF n) (hb : b.WF n)
    (sa : a.Short) (sb : b.Short) {x y : List UInt8} (h : encodeOp a ++ x = encodeOp b ++ y) : a = b ∧ x = y := by
  cases a <;> cases b <;>
    simp only [encodeOp, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at h
  all_goals first
    | exact absurd h.1 (by decide)
    | skip
  all_goals
    simp only [Op.WF, Op.Short] at ha hb sa sb
    replace h := h.2
  case lin.lin c ts d us =>
    replace h := u64_app hw h
    obtain ⟨e, h⟩ := h
    subst e
    replace h := u32_app sa sb h
    obtain ⟨l, h⟩ := h
    replace h := terms_app hw hn hn l ha hb h
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨rfl, h⟩
  case addc.addc | andc.andc =>
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    replace h := u64_app hw h
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨rfl, h⟩
  case andx.andx =>
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨rfl, h⟩
  case copy.copy =>
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨rfl, h⟩
  all_goals
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨rfl, h⟩

private theorem ops_app (hw : w ≤ 64) : ∀ {as bs : List (Op w)} {n : Nat}, as.length = bs.length → n + as.length < 2 ^ 32 →
    OpsWF n as → OpsWF n bs → (∀ a ∈ as, a.Short) → (∀ b ∈ bs, b.Short) →
      ∀ {x y : List UInt8}, as.flatMap encodeOp ++ x = bs.flatMap encodeOp ++ y → as = bs ∧ x = y
  | [], [], _, _, _, _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, l, _, _, _, _, _, _, _, _ => nomatch l
  | _ :: _, [], _, l, _, _, _, _, _, _, _, _ => nomatch l
  | a :: as, b :: bs, n, l, hn, wa, wb, sa, sb, x, y, h => by
    simp only [List.length_cons] at l hn
    simp only [List.flatMap_cons, List.append_assoc] at h
    replace h := op_app hw (by omega) wa.1 wb.1 (sa a List.mem_cons_self) (sb b List.mem_cons_self) h
    obtain ⟨e, h⟩ := h
    subst e
    replace h := ops_app hw (Nat.succ.inj l) (by omega) wa.2 wb.2 (fun c hc => sa c (List.mem_cons_of_mem _ hc))
      (fun c hc => sb c (List.mem_cons_of_mem _ hc)) h
    obtain ⟨e, h⟩ := h
    subst e
    exact ⟨rfl, h⟩

private theorem outs_inj {n : Nat} (hn : n < 2 ^ 32) : ∀ {as bs : List Nat}, as.length = bs.length → (∀ a ∈ as, a < n) →
    (∀ b ∈ bs, b < n) → as.flatMap u32le = bs.flatMap u32le → as = bs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, l, _, _, _ => nomatch l
  | _ :: _, [], l, _, _, _ => nomatch l
  | a :: as, b :: bs, l, ha, hb, h => by
    simp only [List.flatMap_cons] at h
    have h1 := ha a List.mem_cons_self
    have h2 := hb b List.mem_cons_self
    replace h := u32_app (by omega) (by omega) h
    obtain ⟨e, h⟩ := h
    subst e
    rw [outs_inj hn (Nat.succ.inj l) (fun c hc => ha c (List.mem_cons_of_mem _ hc))
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) h]

/-- **The bytes determine the program**, among programs that fit the format. -/
theorem encode_inj (hw : w ≤ 64) {p q : Prog w} (hp : p.Fits) (hq : q.Fits)
    (h : (encode p).data.toList = (encode q).data.toList) : p = q := by
  obtain ⟨⟨wp, op⟩, np, lp, sp⟩ := hp
  obtain ⟨⟨wq, oq⟩, nq, lq, sq⟩ := hq
  obtain ⟨ip, opsp, outp⟩ := p
  obtain ⟨iq, opsq, outq⟩ := q
  simp only at *
  simp only [encode, List.append_assoc] at h
  replace h := (List.append_inj h rfl).2
  replace h := (List.append_inj h rfl).2
  replace h := (List.append_inj h rfl).2
  replace h := u32_app (by omega) (by omega) h
  obtain ⟨e, h⟩ := h
  subst e
  replace h := u32_app (by omega) (by omega) h
  obtain ⟨l, h⟩ := h
  replace h := u32_app lp lq h
  obtain ⟨l', h⟩ := h
  replace h := ops_app hw l np wp wq sp sq h
  obtain ⟨e, h⟩ := h
  subst e
  rw [outs_inj np l' op oq h]

/-- Two programs with the same bytes and different values on the same input: the second reads a register
`2 ^ 32` past the first's. -/
theorem encode_not_injective : ∃ p q : Prog 64, (encode p).data.toList = (encode q).data.toList ∧
    p.eval [1] ≠ q.eval [1] := by
  refine ⟨⟨1, [], [0]⟩, ⟨1, [], [2 ^ 32]⟩, by decide +kernel, ?_⟩
  simp [Prog.eval, evalOps]

#assert_std_axioms Prog.fits_iff encode_inj encode_not_injective

end Dsig.Compiler.Arx
