import RvLift.Arx.Ops
import Dsig.Tactics.StdAxioms

/-!
# A lifted region runs as its program says

`lift_sound`: for every configuration, region and entry state, if `lift` produces a program and
the entry state holds the region's code and read-only bytes and the known register values, gives
the program its inputs (the words `Cfg.srcs` names, then the port reads), every condition register
of the program's run is `1`, and the region's port accesses run against the port memory at entry,
then running the machine for the region's length leaves it running at the region's exit pc with
every register, the memory (the region's stores over the entry memory, or after the stores went
into the port over the port's cells) and the output (the bytes its `write` calls appended) as the
lifter's final state says, read off the program's registers. `lift_out` restates it for the words
an `ArxCo` instance commits. One instruction is one proof for every instruction (`liftCore_ok`):
`Term.sym_ok` by induction on the meaning's terms from the operators' laws (`Op1.sym_res`,
`Op2.sym_res`), the memory's (`bytesAt_ok`, `mergeBytes_ok`) and the port's (`portLoad_ok`);
`effects_ok`, `storeAct_ok` (a record for the log, or a port store, `portStore_ok`) and `commit_ok`
for the write and the store, and `liftSem_ok` for the continuation; the machine's step is the
meaning's run by definition (`RvLift.Isa.exec`). `write` calls append bytes (`outByte_ok`,
`writeOut_ok`).

The memory port (`RvLift.Arx.PortRun`): the lifter state's memory is its log over the entry memory
before the first flush and over the port's cells after it (`Agrees.mem`, `baseMem`). A flush
(`flush_ok`) writes the carried stores and the log into the port: the same machine values, the
memory now the port's cells. A port read writes back the word it read (`portMem_reads`), a store
merged into its cell is the store (`write64_merge`), and a byte no store reaches is in no cell an
access writes (`portMem_ro`), which keeps read-only forwarding and the fetched code sound after a
flush (`base_ro`, `liftOne_ok`).

Sums the lifter keeps lazily (`Sym.off`) are written into registers where an operation reads them
(`force_ok`: the machine values do not change); a branch on a lazy sum being nonzero is a pending
condition (`lazy_ok`, `PendHolds`), and `finish_ok` shows that the condition registers the
region's end adds (`B.chk`, one per run of excluded values) imply every pending condition.
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx

/-! ## The operators' laws -/

theorem lo32_sub (a b : Word) : lo32 (a - b) = lo32 a - lo32 b := by
  simp only [lo32]; bv_omega

theorem lo32_sext (i : BitVec 12) : lo32 (i.signExtend 64) = i.signExtend 32 := by
  ext k hk
  simp [lo32, BitVec.getElem_signExtend, show k < 64 by omega]

theorem addw_eq (a b : Word) : sext32 (lo32 a + lo32 b) = ((a + b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← BitVec.setWidth_add _ _ (by decide), ← sext_lo]

theorem subw_eq (a b : Word) : sext32 (lo32 a - lo32 b) = ((a - b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← lo32_sub, ← sext_lo]

/-! ## The multiplier's laws -/

theorem mulHigh_eq (x y : Word) : mulHigh x y = MOp.eval .mulhu x y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  have hxy : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  have h1 : x.toNat < 2 ^ 128 := Nat.lt_trans hx (by decide)
  have h2 : y.toNat < 2 ^ 128 := Nat.lt_trans hy (by decide)
  simp only [mulHigh, MOp.eval, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_mul,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hxy,
    Nat.shiftRight_eq_div_pow]

section mul
variable {s0 : State} {inp : List Word} {b : B} (hl : inp.length = b.nin)
include hl

theorem whole_res {i : Nat} (hi : i < (b.vals inp).length) :
    b.Ext (b.whole i).1 ∧ (b.whole i).2 < ((b.whole i).1.vals inp).length ∧
      ((b.whole i).1.vals inp).getD (b.whole i).2 0 = (b.vals inp).getD i 0 := by
  have hcopy := share_res hl (.copy i)
  unfold B.whole
  split
  · exact ⟨B.Ext.refl _, hi, rfl⟩
  · split <;> first | exact ⟨B.Ext.refl _, hi, rfl⟩ | exact hcopy

omit hl in
theorem mulHigh_comm (x y : Word) : mulHigh x y = mulHigh y x := by simp only [mulHigh, Nat.mul_comm]

/-- The pair `B.prodPair` names, an existing one or a new one, holds the low and the high word of
the product of registers `i` and `j`. -/
theorem prodPair_res {i j : Nat} (hi : i < (b.vals inp).length) (hj : j < (b.vals inp).length) :
    b.Ext (b.prodPair i j).1 ∧ (b.prodPair i j).2 + 1 < ((b.prodPair i j).1.vals inp).length ∧
      ((b.prodPair i j).1.vals inp).getD (b.prodPair i j).2 0 =
        (b.vals inp).getD i 0 * (b.vals inp).getD j 0 ∧
      ((b.prodPair i j).1.vals inp).getD ((b.prodPair i j).2 + 1) 0 =
        mulHigh ((b.vals inp).getD i 0) ((b.vals inp).getD j 0) := by
  unfold B.prodPair
  split
  · rename_i l hf
    obtain ⟨hf, hh⟩ := Option.filter_eq_some_iff.1 hf
    obtain ⟨-, v1⟩ := B.holds_get hl (B.find_holds hf)
    obtain ⟨l2, v2⟩ := B.holds_get hl hh
    exact ⟨B.Ext.refl _, l2, v1, v2⟩
  · have hl1 : inp.length = (b.push (.mul i j)).1.nin := hl
    have hidx : (b.push (.mul i j)).2 + 1 = ((b.push (.mul i j)).1.push (.mulhi i j)).2 := by
      rw [B.push_idx hl1, B.push_idx hl, push_len]
    refine ⟨((B.push_ext _ _).trans (B.push_ext _ _)).trans (B.note_ext _ _), ?_, ?_, ?_⟩
    · rw [B.note_vals, push_len, push_len, B.push_idx hl]; omega
    · rw [B.note_vals, push_get_lt _ (by rw [push_len, B.push_idx hl]; omega), push_get hl]; rfl
    · rw [B.note_vals, hidx, push_get hl1]
      simp only [evalOp]
      rw [push_get_lt _ hi, push_get_lt _ hj]

theorem asShared_res {x : Sym} {b' : B} {i : Nat} (h : b.asShared x = some (b', i)) (hx : x.Ok (b.vals inp)) :
    b.Ext b' ∧ i < (b'.vals inp).length ∧ (b'.vals inp).getD i 0 = x.val s0 (b.vals inp) := by
  cases x with
  | const c =>
    simp only [B.asShared, Option.some.injEq] at h
    have := share_res hl (.lin c [])
    rw [h] at this; exact this
  | reg r nz =>
    simp only [B.asShared, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨B.Ext.refl _, hx.1, rfl⟩
  | _ => simp [B.asShared] at h

/-- The multiplier pair holds the low and the high word of the product of the operands' values. -/
theorem mulPair_res {x y : Sym} {b' : B} {lo hi : Nat} (h : b.mulPair x y = some (b', lo, hi))
    (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    b.Ext b' ∧ lo < (b'.vals inp).length ∧ hi < (b'.vals inp).length ∧
      (b'.vals inp).getD lo 0 = x.val s0 (b.vals inp) * y.val s0 (b.vals inp) ∧
      (b'.vals inp).getD hi 0 = mulHigh (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp)) := by
  unfold B.mulPair at h
  obtain ⟨⟨b1, i⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b2, j⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨e1, li, vi⟩ := asShared_res (s0 := s0) hl h1 hx
  have hl1 : inp.length = b1.nin := by rw [e1.1]; exact hl
  have hy1 := Sym.ok_ext (s0 := s0) e1 hy
  obtain ⟨e2, lj, vj⟩ := asShared_res (s0 := s0) hl1 h2 hy1.1
  have hl2 : inp.length = b2.nin := by rw [e2.1]; exact hl1
  obtain ⟨t2, ht2⟩ := e2.vals (inp := inp)
  have li2 : i < (b2.vals inp).length := by rw [ht2, List.length_append]; omega
  obtain ⟨u1, u2, u3⟩ := whole_res hl2 li2
  have hlu : inp.length = (b2.whole i).1.nin := by rw [u1.1]; exact hl2
  obtain ⟨tu, htu⟩ := u1.vals (inp := inp)
  have lj2 : j < ((b2.whole i).1.vals inp).length := by rw [htu, List.length_append]; omega
  obtain ⟨v1, v2, v3⟩ := whole_res hlu lj2
  have hlv : inp.length = ((b2.whole i).1.whole j).1.nin := by rw [v1.1]; exact hlu
  obtain ⟨tv, htv⟩ := v1.vals (inp := inp)
  -- the operands' values in the state before the products
  have xi : (((b2.whole i).1.whole j).1.vals inp).getD (b2.whole i).2 0 = x.val s0 (b.vals inp) := by
    rw [htv, getD_append_lt u2, u3, ht2, getD_append_lt li, vi]
  have yj : (((b2.whole i).1.whole j).1.vals inp).getD ((b2.whole i).1.whole j).2 0 =
      y.val s0 (b.vals inp) := by
    rw [v3, htu, getD_append_lt lj, vj, hy1.2]
  have lu : (b2.whole i).2 < (((b2.whole i).1.whole j).1.vals inp).length := by
    rw [htv, List.length_append]; omega
  have e3 : b.Ext ((b2.whole i).1.whole j).1 := e1.trans (e2.trans (u1.trans v1))
  split
  · obtain ⟨e, l, w1, w2⟩ := prodPair_res hlv lu v2
    rw [xi, yj] at w1 w2
    exact ⟨e3.trans e, by omega, l, w1, w2⟩
  · obtain ⟨e, l, w1, w2⟩ := prodPair_res hlv v2 lu
    rw [xi, yj] at w1 w2
    exact ⟨e3.trans e, by omega, l, by rw [w1, BitVec.mul_comm], by rw [w2, mulHigh_comm]⟩

theorem mul_res {x y : Sym} {p : B × Sym} (h : b.mul x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) * y.val s0 (b.vals inp)) := by
  have gen : ∀ q, b.mulPair x y = some q → (q.1, Sym.reg q.2.1 ones) = p →
      Res (s0 := s0) inp b p (x.val s0 (b.vals inp) * y.val s0 (b.vals inp)) := by
    rintro ⟨b', lo, hi⟩ hq rfl
    obtain ⟨e, l1, -, v1, -⟩ := mulPair_res (s0 := s0) hl hq hx hy
    exact ⟨e, ⟨l1, mask_ones _⟩, by simp only [Sym.val]; exact v1⟩
  cases x <;> cases y <;> simp only [B.mul, Option.some.injEq] at h <;>
    first
    | (subst h; exact Res.self trivial rfl)
    | (obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h; exact gen q hq he)

theorem mulhu_res {x y : Sym} {p : B × Sym} (h : b.mulhu x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (MOp.eval .mulhu (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
  have gen : ∀ q, b.mulPair x y = some q → (q.1, Sym.reg q.2.2 ones) = p →
      Res (s0 := s0) inp b p (MOp.eval .mulhu (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
    rintro ⟨b', lo, hi⟩ hq rfl
    obtain ⟨e, -, l2, -, v2⟩ := mulPair_res (s0 := s0) hl hq hx hy
    exact ⟨e, ⟨l2, mask_ones _⟩, by simp only [Sym.val]; exact v2.trans (mulHigh_eq _ _)⟩
  cases x <;> cases y <;> simp only [B.mulhu, Option.some.injEq] at h <;>
    first
    | (subst h; exact Res.self trivial rfl)
    | (obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h; exact gen q hq he)

end mul

theorem lo32_mul (a b : Word) : lo32 (a * b) = lo32 a * lo32 b := BitVec.setWidth_mul _ _ (by decide)

theorem mulw_eq (a b : Word) : sext32 (lo32 a * lo32 b) = ((a * b) <<< (32 + 0)).sshiftRight (32 + 0) := by
  rw [← lo32_mul, ← sext_lo]

/-! ## Shifts by a register, signed high words and division -/

/-- The symbol `y` names a register of `b`'s program (or is a constant) and stands for `v`. -/
def Is (s0 : State) (inp : List Word) (b : B) (y : Sym) (v : Word) : Prop :=
  y.Ok (b.vals inp) ∧ y.val s0 (b.vals inp) = v

section arith
variable {s0 : State} {inp : List Word} {b : B}

theorem Res.is {p : B × Sym} {v : Word} (h : Res (s0 := s0) inp b p v) : Is s0 inp p.1 p.2 v := h.2

theorem Is.mono {b' : B} {y : Sym} {v : Word} (h : Is s0 inp b y v) (e : b.Ext b') : Is s0 inp b' y v :=
  ⟨(Sym.ok_ext (s0 := s0) e h.1).1, (Sym.ok_ext (s0 := s0) e h.1).2.trans h.2⟩

theorem Is.konst (c : Word) : Is s0 inp b (.const c) c := ⟨trivial, rfl⟩

theorem Is.reg {i : Nat} (h : i < (b.vals inp).length) : Is s0 inp b (.reg i ones) ((b.vals inp).getD i 0) :=
  ⟨⟨h, mask_ones _⟩, rfl⟩

theorem ext_nin {b' : B} (e : b.Ext b') (hl : inp.length = b.nin) : inp.length = b'.nin := by rw [e.1]; exact hl

variable {x y : Sym} {u w : Word} {p : B × Sym} (hl : inp.length = b.nin)
include hl

theorem xor_is (h : b.xor x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (u ^^^ w) := hx.2 ▸ hy.2 ▸ xor_res hl h hx.1 hy.1
theorem and_is (h : b.and x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (u &&& w) := hx.2 ▸ hy.2 ▸ and_res hl h hx.1 hy.1
theorem or_is (h : b.or x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (u ||| w) := hx.2 ▸ hy.2 ▸ or_res hl h hx.1 hy.1
theorem sub_is (h : b.sub x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (u - w) := hx.2 ▸ hy.2 ▸ sub_res hl h hx.1 hy.1
theorem ltu_is (h : b.ltu x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (bit (u.ult w)) := hx.2 ▸ hy.2 ▸ ltu_res hl h hx.1 hy.1
theorem not1_is (h : b.not1 x = some p) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (u ^^^ 1) := hx.2 ▸ not1_res hl h hx.1
theorem shl_is {k : Nat} (h : b.shl k x = some p) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (u <<< k) := hx.2 ▸ shl_res hl h hx.1
theorem shr_is {k : Nat} (h : b.shr k x = some p) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (u >>> k) := hx.2 ▸ shr_res hl h hx.1
theorem sar_is {k : Nat} (h : b.sar k x = some p) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (u.sshiftRight k) := hx.2 ▸ sar_res hl h hx.1
theorem mulhu_is (h : b.mulhu x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (mulHigh u w) := by
  rw [mulHigh_eq]; exact hx.2 ▸ hy.2 ▸ mulhu_res hl h hx.1 hy.1
/-- The low 32 bits sign-extended. -/
theorem sextw_is (h : b.shlSar 0 0 x = some p) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (sext32 (lo32 u)) := by
  have := shlSar_res (s0 := s0) hl h hx.1
  rw [hx.2, Nat.add_zero, ← sext_lo] at this; exact this

/-! ### Shifts -/

theorem shC_is {op : SOp} {k : Nat} (h : b.shC op k x = some p) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (shV op u k) := by
  cases op
  · exact shl_is hl h hx
  · exact shr_is hl h hx
  · exact sar_is hl h hx

/-- `B.splat`: a bit of a register in every bit of one. -/
theorem splat_is {j k : Nat} (hk : k < 64) :
    b.Ext (b.splat j k).1 ∧ Is s0 inp (b.splat j k).1 (.reg (b.splat j k).2 ones)
      (if ((b.vals inp).getD j 0).getLsbD k then BitVec.allOnes 64 else 0) := by
  have hl1 : inp.length = (b.push (.lin 0 [(j, .shl (63 - k))])).1.nin := hl
  refine ⟨(B.push_ext _ _).trans (B.push_ext _ _), ⟨?_, mask_ones _⟩, ?_⟩
  · show (B.push _ _).2 < _
    rw [B.push_idx hl1]; unfold B.splat; rw [push_len (b := (b.push _).1)]; omega
  · show ((B.push _ _).1.vals inp).getD (B.push _ _).2 0 = _
    rw [push_get hl1]; simp only [evalOp]; rw [push_get hl]
    simp only [evalOp, linVal, List.foldl, Sh.eval, zxor]
    show signV _ = _
    rw [signV_eq, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp [show 63 - (63 - k) = k by omega]

/-- `B.sel`: `y` where the register is all ones, `x` where it is zero. -/
theorem sel_is {s : Nat} {c : Bool} (h : b.sel s y x = some p) (hs : Is s0 inp b (.reg s ones) (if c then BitVec.allOnes 64 else 0))
    (hy : Is s0 inp b y w) (hx : Is s0 inp b x u) : Res (s0 := s0) inp b p (if c then w else u) := by
  obtain ⟨d, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, h2, h3⟩ := Option.bind_eq_some_iff.1 h
  have r1 := xor_is hl h1 hx hy
  have hl1 := r1.nin hl
  have r2 := and_is hl1 h2 r1.is (hs.mono r1.1)
  have r3 := xor_is (r2.nin hl1) h3 (hx.mono (r1.1.trans r2.1)) r2.is
  have := Res.seq r1 (Res.seq r2 r3)
  cases c
  · simpa using this
  · simp only [↓reduceIte, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at this ⊢
    exact this

omit hl in
/-- `B.barrel`: the shifts by `2^k` for the set bits of the amount. -/
theorem barrel_is {op : SOp} {j : Nat} {m : Word} : ∀ (ks : List Nat) {b : B} {x : Sym} {u : Word} {p : B × Sym},
    inp.length = b.nin → (∀ k ∈ ks, k < 64) → b.barrel op j m ks x = some p → (Sym.reg j m).Ok (b.vals inp) →
    Is s0 inp b x u → Res (s0 := s0) inp b p (barrelV op ((b.vals inp).getD j 0) ks u)
  | [], b, x, u, p, _, _, h, _, hx => by
    simp only [B.barrel, Option.some.injEq] at h; subst h; exact ⟨B.Ext.refl _, hx⟩
  | k :: ks, b, x, u, p, hl, hk, h, hj, hx => by
    simp only [B.barrel] at h
    split at h
    · obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨z, h2, h3⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨e0, s0'⟩ := splat_is (s0 := s0) (j := j) hl (hk k (List.mem_cons_self ..))
      have hl0 := ext_nin e0 hl
      have r1 := shC_is hl0 h1 (hx.mono e0)
      have hl1 := r1.nin hl0
      have r2 := sel_is hl1 h2 (s0'.mono r1.1) r1.is (hx.mono (e0.trans r1.1))
      have e := e0.trans (r1.1.trans r2.1)
      have kj := Sym.ok_ext (s0 := s0) e hj
      have r3 := barrel_is ks (r2.nin hl1) (fun k' h' => hk k' (List.mem_cons_of_mem _ h')) h3 kj.1 r2.is
      have hv := kj.2; simp only [Sym.val] at hv; rw [hv] at r3
      exact Res.trans e r3
    · rename_i hm
      have hb : ((b.vals inp).getD j 0).getLsbD k = false := by
        cases hc : ((b.vals inp).getD j 0).getLsbD k
        · rfl
        · exact absurd ((mask_iff _ _).1 hj.2 k hc) hm
      have := barrel_is ks hl (fun k' h' => hk k' (List.mem_cons_of_mem _ h')) h hj hx
      simp only [barrelV, hb, Bool.false_eq_true, ↓reduceIte]; exact this

theorem shR_is {op : SOp} {ks : List Nat} (hk : ∀ k ∈ ks, k < 64) (h : b.shR op ks x y = some p) (hx : Is s0 inp b x u)
    (hy : Is s0 inp b y w) : Res (s0 := s0) inp b p (shV op u (amtOf w ks)) := by
  obtain ⟨oy, rfl⟩ := hy
  cases y with
  | const c => exact shC_is hl h hx
  | reg j m => rw [← barrelV_eq]; exact barrel_is ks hl hk h oy hx
  | _ => simp [B.shR] at h

theorem shRW_is {op : SOp} (h : b.shRW op x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (op.evalW u (w.extractLsb' 0 5)) := by
  have hk : (w.extractLsb' 0 5).toNat < 32 := (w.extractLsb' 0 5).isLt
  have h5 : ∀ k ∈ [0, 1, 2, 3, 4], k < 64 := by decide
  cases op with
  | slli =>
    obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := shR_is hl h5 h1 hx hy
    have r2 := sextw_is (r1.nin hl) h2 r1.is
    rw [amtOf5] at r2
    have e : sext32 (lo32 (u <<< (w.extractLsb' 0 5).toNat)) = SOp.evalW .slli u (w.extractLsb' 0 5) := by
      show _ = sext32 (lo32 u <<< (w.extractLsb' 0 5).toNat)
      rw [sext_lo, slliw_eq _ _ hk, ← BitVec.shiftLeft_add, Nat.add_comm]
    exact Res.seq r1 (e ▸ r2)
  | srli =>
    obtain ⟨t, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r0 := shl_is hl h0 hx
    have r1 := shR_is (r0.nin hl) h5 h1 r0.is (hy.mono r0.1)
    have r2 := sar_is (r1.nin (r0.nin hl)) h2 r1.is
    rw [amtOf5] at r2
    have e : ((u <<< 32) >>> (w.extractLsb' 0 5).toNat).sshiftRight 32 = SOp.evalW .srli u (w.extractLsb' 0 5) :=
      (srlw_sar u _ hk).symm
    exact Res.seq r0 (Res.seq r1 (e ▸ r2))
  | srai =>
    obtain ⟨t, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r0 := shl_is hl h0 hx
    have r1 := shR_is (r0.nin hl) h5 h1 r0.is (hy.mono r0.1)
    have r2 := sar_is (r1.nin (r0.nin hl)) h2 r1.is
    rw [amtOf5] at r2
    have e : ((u <<< 32).sshiftRight (w.extractLsb' 0 5).toNat).sshiftRight 32 = SOp.evalW .srai u (w.extractLsb' 0 5) := by
      show _ = sext32 ((lo32 u).sshiftRight (w.extractLsb' 0 5).toNat)
      rw [sraiw_eq _ _ hk, ← BitVec.sshiftRight_add, Nat.add_comm]
    exact Res.seq r0 (Res.seq r1 (e ▸ r2))

/-! ### Signed high words -/

theorem subNeg_is {t : Sym} {v : Word} (h : b.subNeg t x y = some p) (ht : Is s0 inp b t v) (hx : Is s0 inp b x u)
    (hy : Is s0 inp b y w) : Res (s0 := s0) inp b p (v - (signV u &&& w)) := by
  obtain ⟨s, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, h2, h3⟩ := Option.bind_eq_some_iff.1 h
  have r1 := sar_is hl h1 hx
  have r2 := and_is (r1.nin hl) h2 r1.is (hy.mono r1.1)
  have r3 := sub_is (r2.nin (r1.nin hl)) h3 (ht.mono (r1.1.trans r2.1)) r2.is
  exact Res.seq r1 (Res.seq r2 r3)

theorem mulhs_is {both : Bool} (h : b.mulhs both x y = some p) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    Res (s0 := s0) inp b p (if both then MOp.eval .mulh u w else MOp.eval .mulhsu u w) := by
  obtain ⟨t, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, h2, h3⟩ := Option.bind_eq_some_iff.1 h
  have r1 := mulhu_is hl h1 hx hy
  have hl1 := r1.nin hl
  have r2 := subNeg_is hl1 h2 r1.is (hx.mono r1.1) (hy.mono r1.1)
  cases both
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h3 ⊢
    subst h3; rw [mulhsu_eq]; exact Res.seq r1 r2
  · simp only [↓reduceIte] at h3 ⊢
    have e := r1.1.trans r2.1
    have r3 := subNeg_is (r2.nin hl1) h3 r2.is (hy.mono e) (hx.mono e)
    rw [mulh_eq]; exact Res.seq r1 (Res.seq r2 r3)

/-! ### Division -/

theorem mulPair_is {b' : B} {lo hi : Nat} (h : b.mulPair x y = some (b', lo, hi)) (hx : Is s0 inp b x u)
    (hy : Is s0 inp b y w) : b.Ext b' ∧ Is s0 inp b' (.reg lo ones) (u * w) ∧ Is s0 inp b' (.reg hi ones) (mulHigh u w) := by
  obtain ⟨e, l1, l2, v1, v2⟩ := mulPair_res (s0 := s0) hl h hx.1 hy.1
  rw [hx.2, hy.2] at v1 v2
  exact ⟨e, ⟨⟨l1, mask_ones _⟩, v1⟩, ⟨⟨l2, mask_ones _⟩, v2⟩⟩

omit hl in
theorem divCond {c d z : Bool} (h : ((bit d ^^^ bit z) ^^^ (bit c <<< 1)) ^^^ 1 = 1) : c = false ∧ d = z := by
  revert h; cases c <;> cases d <;> cases z <;> decide

omit hl in
theorem xor_one {v : Word} (h : v ^^^ 1 = 1) : v = 0 := by
  have := congrArg (· ^^^ (1 : Word)) h
  simpa [BitVec.xor_assoc] using this

/-- **The division core**: whatever the quotient's register holds, the remainder is `a - q * y`, and
when the two conditions are `1` they are the quotient (up to a zero divisor, `zeroV`) and the remainder. -/
theorem divCore_is {q : Nat} {b' : B} {r z g t : Sym} {Q : Word} (h : b.divCore q x y = some (b', r, z, g, t))
    (hq : Is s0 inp b (.reg q ones) Q) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    b.Ext b' ∧ Is s0 inp b' r (u - Q * w) ∧ Is s0 inp b' z (bit ((0 : Word).ult w)) ∧ g.Ok (b'.vals inp) ∧ t.Ok (b'.vals inp) ∧
      (g.val s0 (b'.vals inp) = 1 → t.val s0 (b'.vals inp) = 1 → Q ||| zeroV w = divU u w ∧ u - Q * w = remU u w) := by
  unfold B.divCore at h
  obtain ⟨⟨b1, lo, hi⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r2, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨z', h5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c2, h6, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, h7, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f, h8, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨g', h9, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t', h10, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  dsimp only at h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨e1, vlo, vhi⟩ := mulPair_is hl h1 hq hy
  have l1 := ext_nin e1 hl
  have s2 := sub_is l1 h2 (hx.mono e1) vlo
  have l2 := s2.nin l1
  have s3 := ltu_is l2 h3 (hx.mono (e1.trans s2.1)) (vlo.mono s2.1)
  have l3 := s3.nin l2
  have e3 := e1.trans (s2.1.trans s3.1)
  have s4 := ltu_is l3 h4 (s2.is.mono s3.1) (hy.mono e3)
  have l4 := s4.nin l3
  have e4 := e3.trans s4.1
  have s5 := ltu_is l4 h5 (Is.konst 0) (hy.mono e4)
  have l5 := s5.nin l4
  have s6 := shl_is l5 h6 (s3.is.mono (s4.1.trans s5.1))
  have l6 := s6.nin l5
  have s7 := xor_is l6 h7 (s4.is.mono (s5.1.trans s6.1)) (s5.is.mono s6.1)
  have l7 := s7.nin l6
  have s8 := xor_is l7 h8 s7.is (s6.is.mono s7.1)
  have l8 := s8.nin l7
  have s9 := not1_is l8 h9 s8.is
  have l9 := s9.nin l8
  have e29 := s2.1.trans (s3.1.trans (s4.1.trans (s5.1.trans (s6.1.trans (s7.1.trans (s8.1.trans s9.1))))))
  have s10 := not1_is l9 h10 (vhi.mono e29)
  refine ⟨e1.trans (e29.trans s10.1), s2.is.mono ((s3.1.trans (s4.1.trans (s5.1.trans (s6.1.trans (s7.1.trans (s8.1.trans s9.1)))))).trans s10.1),
    s5.is.mono ((s6.1.trans (s7.1.trans (s8.1.trans s9.1))).trans s10.1), (s9.is.mono s10.1).1, s10.is.1, fun hg ht => ?_⟩
  rw [(s9.is.mono s10.1).2] at hg
  rw [s10.is.2] at ht
  obtain ⟨hc, hd⟩ := divCond hg
  exact udiv_unique (xor_one ht) hc hd

theorem negIf_is {s : Sym} {v : Word} (h : b.negIf s x = some p) (hs : Is s0 inp b s v) (hx : Is s0 inp b x u) :
    Res (s0 := s0) inp b p (negIf v u) := by
  obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have r1 := xor_is hl h1 hx hs
  exact Res.seq r1 (sub_is (r1.nin hl) h2 r1.is (hs.mono r1.1))

theorem orZero_is {z : Sym} (h : b.orZero x z = some p) (hx : Is s0 inp b x u) (hz : Is s0 inp b z (bit ((0 : Word).ult w))) :
    Res (s0 := s0) inp b p (u ||| zeroV w) := by
  obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, h3, h4⟩ := Option.bind_eq_some_iff.1 h
  have r1 := not1_is hl h1 hz
  have l1 := r1.nin hl
  have r2 := shl_is l1 h2 r1.is
  have l2 := r2.nin l1
  have r3 := sar_is l2 h3 r2.is
  have r4 := or_is (r3.nin l2) h4 (hx.mono (r1.1.trans (r2.1.trans r3.1))) r3.is
  have hm : ((bit ((0 : Word).ult w) ^^^ 1) <<< 63).sshiftRight 63 = zeroV w := by
    rw [zero_ult]; unfold zeroV
    by_cases hw : w = 0
    · subst hw; decide
    · rw [show (w != 0) = true by simpa using hw]; simp only [hw, ↓reduceIte]; decide
  rw [hm] at r4
  exact Res.seq r1 (Res.seq r2 (Res.seq r3 r4))

/-- An operand of a division at 64 bits. -/
def DivOp.arg (d : DivOp) (u : Word) : Word :=
  if d.w then if d.sgn then sext32 (lo32 u) else (lo32 u).setWidth 64 else u

omit hl in
theorem and_lo (u : Word) : u &&& 0xffffffff = (lo32 u).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffff : Word).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, lo32_toNat]
  omega

theorem divArg_is {d : DivOp} (h : b.divArg d x = some p) (hx : Is s0 inp b x u) : Res (s0 := s0) inp b p (d.arg u) := by
  unfold B.divArg at h; unfold DivOp.arg
  split at h <;> rename_i hw <;> simp only [hw, ↓reduceIte, Bool.false_eq_true]
  · split at h <;> rename_i hs <;> simp only [hs, ↓reduceIte, Bool.false_eq_true]
    · exact sextw_is hl h hx
    · rw [← and_lo]; exact and_is hl h hx (Is.konst _)
  · simp only [Option.some.injEq] at h; subst h; exact ⟨B.Ext.refl _, hx⟩

theorem signAbs_is {sgn : Bool} {b' : B} {s a : Sym} (h : b.signAbs sgn x = some (b', s, a)) (hx : Is s0 inp b x u) :
    b.Ext b' ∧ Is s0 inp b' s (if sgn then signV u else 0) ∧ Is s0 inp b' a (if sgn then absV u else u) := by
  unfold B.signAbs at h
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨B.Ext.refl _, Is.konst 0, hx⟩
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨m, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, h2, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have r1 := sar_is hl h1 hx
    have r2 := negIf_is (r1.nin hl) h2 r1.is (hx.mono r1.1)
    exact ⟨r1.1.trans r2.1, r1.is.mono r2.1, r2.is⟩

/-- The value of a division. -/
def DivOp.val (d : DivOp) (a c : Word) : Word :=
  let v := if d.rem then if d.sgn then remS (d.arg a) (d.arg c) else remU (d.arg a) (d.arg c)
    else if d.sgn then divS (d.arg a) (d.arg c) else divU (d.arg a) (d.arg c)
  if d.w then sext32 (lo32 v) else v

omit hl in
/-- **A division operator is its `DivOp`.** -/
theorem divOp_eval {f : Op2} {d : DivOp} (h : f.divOp = some d) (a c : Word) : d.val a c = f.eval a c := by
  cases f with
  | m op => cases op <;> simp only [Op2.divOp, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  | mw op =>
    cases op <;> simp only [Op2.divOp, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      simp only [DivOp.val, DivOp.arg, ↓reduceIte, Bool.false_eq_true, Op2.eval, MWOp.eval, divw_eq, divuw_eq, remw_eq, remuw_eq]
  | _ => simp [Op2.divOp] at h

/-- **A division's law**: when the two conditions `B.divide` names are `1`, the result is the
operator's value, whatever the free input word `q` holds. -/
theorem divide_is {q : Nat} {d : DivOp} {b' : B} {v g t : Sym} (h : b.divide q d x y = some (b', v, g, t))
    (hq : q < (b.vals inp).length) (hx : Is s0 inp b x u) (hy : Is s0 inp b y w) :
    b.Ext b' ∧ v.Ok (b'.vals inp) ∧ g.Ok (b'.vals inp) ∧ t.Ok (b'.vals inp) ∧
      (g.val s0 (b'.vals inp) = 1 → t.val s0 (b'.vals inp) = 1 → v.val s0 (b'.vals inp) = d.val u w) := by
  unfold B.divide at h
  obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b3, sa, a⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b4, sc, c⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨b5, r, z, g', t'⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, h6, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f, h7, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  dsimp only at h3 h4 h5 h6 h7
  have r1 := divArg_is hl h1 hx
  have l1 := r1.nin hl
  have r2 := divArg_is l1 h2 (hy.mono r1.1)
  have l2 := r2.nin l1
  obtain ⟨e3, vsa, va⟩ := signAbs_is l2 h3 (r1.is.mono r2.1)
  have l3 := ext_nin e3 l2
  obtain ⟨e4, vsc, vc⟩ := signAbs_is l3 h4 (r2.is.mono e3)
  have l4 := ext_nin e4 l3
  have e04 := r1.1.trans (r2.1.trans (e3.trans e4))
  have vq : Is s0 inp b4 (.reg q ones) ((b.vals inp).getD q 0) := (Is.reg hq).mono e04
  generalize (b.vals inp).getD q 0 = Q at vq
  -- recording the quotient changes no register
  have hquo : ∀ u : Quo, ∀ y v, Is s0 inp b4 y v → Is s0 inp (b4.addQuo u) y v := fun _ _ _ h => h
  obtain ⟨e5, vr, vz, og, ot, hdiv⟩ := divCore_is (s0 := s0) (b := b4.addQuo ⟨q, b4.ops.size, a, c⟩) l4 h5
    (hquo _ _ _ vq) (hquo _ _ _ (va.mono e4)) (hquo _ _ _ vc)
  replace e5 : b4.Ext b5 := e5
  have l5 := ext_nin e5 l4
  -- the result at 64 bits, given the core's
  have r6 : ∃ V, Res (s0 := s0) inp b5 o V ∧ (Q ||| zeroV (if d.sgn then absV (d.arg w) else d.arg w) =
        divU (if d.sgn then absV (d.arg u) else d.arg u) (if d.sgn then absV (d.arg w) else d.arg w) ∧
      (if d.sgn then absV (d.arg u) else d.arg u) - Q * (if d.sgn then absV (d.arg w) else d.arg w) =
        remU (if d.sgn then absV (d.arg u) else d.arg u) (if d.sgn then absV (d.arg w) else d.arg w) →
      V = if d.rem then if d.sgn then remS (d.arg u) (d.arg w) else remU (d.arg u) (d.arg w)
        else if d.sgn then divS (d.arg u) (d.arg w) else divU (d.arg u) (d.arg w)) := by
    obtain ⟨rem, sgn, wd⟩ := d
    cases rem <;> cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at h6 vr vz vsa vsc ⊢
    · -- divu
      obtain ⟨o1, h61, h62⟩ := Option.bind_eq_some_iff.1 h6
      simp only [Option.some.injEq] at h61; subst h61
      exact ⟨_, orZero_is l5 h62 (vq.mono e5) vz, fun hv => hv.1⟩
    · -- div
      obtain ⟨o1, h61, h62⟩ := Option.bind_eq_some_iff.1 h6
      obtain ⟨o0, h60, h61⟩ := Option.bind_eq_some_iff.1 h61
      have k0 := xor_is l5 h60 (vsa.mono (e4.trans e5)) (vsc.mono e5)
      have k1 := negIf_is (k0.nin l5) h61 k0.is (vq.mono (e5.trans k0.1))
      have k2 := orZero_is (k1.nin (k0.nin l5)) h62 k1.is (vz.mono (k0.1.trans k1.1))
      refine ⟨_, Res.seq k0 (Res.seq k1 k2), fun hv => ?_⟩
      rw [divS_eq, ← hv.1]
      unfold zeroV; simp only [absV_zero]
      split
      · rw [orOnes, orOnes]
      · simp only [or0]
    · simp only [Option.some.injEq] at h6; subst h6
      exact ⟨_, ⟨B.Ext.refl _, vr⟩, fun hv => hv.2⟩
    · have k1 := negIf_is l5 h6 (vsa.mono (e4.trans e5)) vr
      exact ⟨_, k1, fun hv => by rw [remS_eq, ← hv.2]⟩
  obtain ⟨V, k6, hV⟩ := r6
  have k7 : Res (s0 := s0) inp o.1 f (if d.w then sext32 (lo32 V) else V) := by
    cases hw : d.w <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at h7 ⊢
    · simp only [Option.some.injEq] at h7; subst h7; exact ⟨B.Ext.refl _, k6.is⟩
    · exact sextw_is (k6.nin l5) h7 k6.is
  have e57 := k6.1.trans k7.1
  have kg := Sym.ok_ext (s0 := s0) e57 og
  have kt := Sym.ok_ext (s0 := s0) e57 ot
  refine ⟨e04.trans (e5.trans e57), k7.is.1, kg.1, kt.1, fun hg ht => ?_⟩
  rw [kg.2] at hg; rw [kt.2] at ht
  rw [k7.is.2, hV (hdiv hg ht)]; rfl

end arith

section laws
variable {s0 : State} {inp : List Word} {b : B}

/-- **A one-operand operator's law**: the lifter's value of `f` on `x` is `f.eval` of `x`'s. -/
theorem Op1.sym_res {f : Op1} {x : Sym} {p : B × Sym} (hl : inp.length = b.nin) (h : f.sym b x = some p)
    (hx : x.Ok (b.vals inp)) : Res (s0 := s0) inp b p (f.eval (x.val s0 (b.vals inp))) := by
  cases f with
  | i op imm =>
    cases op <;> simp only [Op1.sym] at h
    · exact add_res hl h hx trivial
    · have r := slt_res (s0 := s0) hl h hx trivial; simp only [Sym.val] at r; exact r
    · exact ltu_res hl h hx trivial
    · exact xor_res hl h hx trivial
    · exact or_res hl h hx trivial
    · exact and_res hl h hx trivial
  | s op sh =>
    cases op <;> simp only [Op1.sym] at h
    · exact shl_res hl h hx
    · exact shr_res hl h hx
    · exact sar_res hl h hx
  | sw op sh =>
    have hk : sh.toNat < 32 := sh.isLt
    cases op <;> simp only [Op1.sym] at h
    · have := shlSar_res (s0 := s0) hl h hx
      rw [Nat.add_zero, ← slliw_eq _ _ hk] at this; exact this
    · split at h
      · rename_i h0
        have := shlSar_res (s0 := s0) hl h hx
        rw [Nat.add_zero, ← sext_lo] at this
        simp only [Op1.eval, SOp.evalW, BitVec.ushiftRight_eq', h0, BitVec.ushiftRight_zero]; exact this
      · rename_i h0
        have := shlShr_res (s0 := s0) hl h hx
        rw [← srliw_eq _ _ (by omega) hk] at this; exact this
    · have := shlSar_res (s0 := s0) hl h hx
      rw [Nat.add_zero, ← sraiw_eq _ _ hk] at this; exact this
  | addiw imm =>
    simp only [Op1.sym] at h
    obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := add_res (s0 := s0) hl h1 hx trivial
    have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, Nat.add_zero, ← sext_lo] at r2
    change Res _ _ _ (sext32 (lo32 (x.val s0 (b.vals inp) + imm.signExtend 64))) at r2
    rw [show lo32 (x.val s0 (b.vals inp) + imm.signExtend 64) = lo32 (x.val s0 (b.vals inp)) + imm.signExtend 32 by
      rw [← lo32_sext]; exact BitVec.setWidth_add _ _ (by decide)] at r2
    exact Res.seq r1 r2

/-- **A two-operand operator's law**: the lifter's value of `f` on `x` and `y` is `f.eval` of
theirs. -/
theorem Op2.sym_res {f : Op2} {x y : Sym} {p : B × Sym} (hl : inp.length = b.nin)
    (h : f.sym b x y = some p) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (f.eval (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
  cases f with
  | r op =>
    have h6 : ∀ k ∈ [0, 1, 2, 3, 4, 5], k < 64 := by decide
    cases op <;> simp only [Op2.sym] at h
    · exact add_res hl h hx hy
    · exact sub_res hl h hx hy
    · have := shR_is (s0 := s0) hl h6 h ⟨hx, rfl⟩ ⟨hy, rfl⟩; rw [amtOf6] at this; exact this
    · exact slt_res hl h hx hy
    · exact ltu_res hl h hx hy
    · exact xor_res hl h hx hy
    · have := shR_is (s0 := s0) hl h6 h ⟨hx, rfl⟩ ⟨hy, rfl⟩; rw [amtOf6] at this; exact this
    · have := shR_is (s0 := s0) hl h6 h ⟨hx, rfl⟩ ⟨hy, rfl⟩; rw [amtOf6] at this; exact this
    · exact or_res hl h hx hy
    · exact and_res hl h hx hy
  | rw op =>
    cases op <;> simp only [Op2.sym] at h
    case sllw => exact shRW_is hl h ⟨hx, rfl⟩ ⟨hy, rfl⟩
    case srlw => exact shRW_is hl h ⟨hx, rfl⟩ ⟨hy, rfl⟩
    case sraw => exact shRW_is hl h ⟨hx, rfl⟩ ⟨hy, rfl⟩
    all_goals obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    · have r1 := add_res (s0 := s0) hl h1 hx hy
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
      rw [r1.2.2, ← addw_eq] at r2
      exact Res.seq r1 r2
    · have r1 := sub_res (s0 := s0) hl h1 hx hy
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
      rw [r1.2.2, ← subw_eq] at r2
      exact Res.seq r1 r2
  | m op =>
    cases op <;> simp only [Op2.sym, reduceCtorEq] at h
    · exact mul_res hl h hx hy
    · exact mulhs_is hl h ⟨hx, rfl⟩ ⟨hy, rfl⟩
    · exact mulhs_is hl h ⟨hx, rfl⟩ ⟨hy, rfl⟩
    · exact mulhu_res hl h hx hy
  | mw op =>
    cases op <;> simp only [Op2.sym, reduceCtorEq] at h
    obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := mul_res (s0 := s0) hl h1 hx hy
    have r2 := shlSar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, ← mulw_eq] at r2
    exact Res.seq r1 r2

end laws


/-! ## The port's memory

An address `base + c` is the cell `base + (c &&& ~~~7)` plus the offset `c &&& 7` (`split7`); a
word put together byte by byte (`St.mergeBytes`) has the bytes of its pieces (`byteOf_piece`,
`byteOf_romPiece`). Accesses that write back the word they read leave the memory as it is
(`portMem_reads`); an aligned access whose cell holds no byte `Cfg.ro` leaves those bytes alone
(`portMem_ro`); and writing a cell's word with a store's bytes merged in (`mergeVal`, what
`B.merge` computes) is the store (`write64_merge`). -/

theorem split7 (c : Word) : (c &&& ~~~7) + (c &&& 7) = c := by
  rw [add_of_and_zero (by ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not]; cases c[i] <;> simp)]
  ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]; cases c[i] <;> cases (7 : Word)[i] <;> rfl

theorem and7_lt (c : Word) : (c &&& 7).toNat < 8 := by
  rw [BitVec.toNat_and]
  have := Nat.and_le_right (n := c.toNat) (m := (7 : Word).toNat)
  have h7 : (7 : Word).toNat = 7 := rfl
  omega

theorem aligned_self {k : Word} (h : k &&& 7 = 0) : k &&& ~~~7 = k := by
  ext i hi
  have := congrArg (fun v : Word => v[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at this
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  cases hk : k[i] <;> simp_all

theorem ofNat_toNat64 (x : Word) : BitVec.ofNat 64 x.toNat = x := by simp

theorem add_sub_toNat (k x : Word) : k + BitVec.ofNat 64 (x - k).toNat = x := by
  rw [ofNat_toNat64, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The cell word a store of `w` bytes of `v` at byte `d` leaves when the cell held `rdv`
(`B.merge`). -/
def mergeVal (rdv v : Word) (d : Nat) (w : SWidth) : Word :=
  if w = .sd ∧ d = 0 then v else (rdv &&& ~~~(cellMask d w)) ^^^ ((v <<< (8 * d)) &&& cellMask d w)

theorem byteOf_merge (rdv v : Word) (d : Nat) (w : SWidth) (hd : d + w.bytes ≤ 8) (j : Nat) (hj : j < 8) :
    byteOf (mergeVal rdv v d w) j = if d ≤ j ∧ j < d + w.bytes then byteOf v (j - d) else byteOf rdv j := by
  have hw : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  unfold mergeVal
  split
  · rename_i hsd
    obtain ⟨rfl, rfl⟩ := hsd
    simp only [SWidth.bytes, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, hj, ite_true]
  ext b hb
  simp only [byteOf, BitVec.getElem_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    cellMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  split
  · simp only [BitVec.getElem_extractLsb']
    have e : 8 * j + b - 8 * d = 8 * (j - d) + b := by omega
    simp [e, show 8 * j + b < 64 by omega, show ¬ 8 * j + b < 8 * d by omega,
      show 64 - 8 * w.bytes + (8 * (j - d) + b) < 64 by omega]
  · simp only [BitVec.getElem_extractLsb']
    by_cases hlt : j < d
    · simp [show 8 * j + b < 8 * d by omega, show 8 * j + b < 64 by omega]
    · simp [show ¬ 8 * j + b < 8 * d by omega, show 8 * j + b < 64 by omega,
        show ¬ 64 - 8 * w.bytes + (8 * j + b - 8 * d) < 64 by omega]

/-- **A store merged into its cell**: writing the cell's word with the store's bytes merged in is
the store, at `k + d`. -/
theorem write64_merge (M : Mem) (k v : Word) (d : Nat) (w : SWidth) (hd : d + w.bytes ≤ 8) :
    M.write64 k (mergeVal (M.read64 k) v d w) = w.store M (k + BitVec.ofNat 64 d) v := by
  funext x
  rw [Mem.write64_apply, store_apply]
  have hw : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have hk := k.isLt; have hx := x.isLt
  by_cases h8 : (x - k).toNat < 8
  · rw [if_pos h8]
    have hb := byteOf_merge (M.read64 k) v d w hd _ h8
    simp only [byteOf] at hb; rw [hb]
    have e1 : ((x - (k + BitVec.ofNat 64 d)).toNat < w.bytes) ↔ (d ≤ (x - k).toNat ∧ (x - k).toNat < d + w.bytes) := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h8 ⊢; omega
    by_cases hin : d ≤ (x - k).toNat ∧ (x - k).toNat < d + w.bytes
    · rw [if_pos hin, if_pos (e1.2 hin)]
      congr 2
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h8 hin ⊢; omega
    · rw [if_neg hin, if_neg (fun h => hin (e1.1 h))]
      have := byte_read64 M k _ h8
      simp only [byteOf] at this; rw [this, add_sub_toNat]
  · rw [if_neg h8, if_neg]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h8 ⊢; omega

theorem write64_read64 (m : Mem) (a : Word) : m.write64 a (m.read64 a) = m := by
  funext x
  rw [Mem.write64_apply]
  split
  · rename_i h
    have := byte_read64 m a _ h
    simp only [byteOf] at this; rw [this, add_sub_toNat]
  · rfl

/-- Accesses that each write back the word they read leave the memory as it is. -/
theorem portMem_reads {ok : Word → Bool} : ∀ {M : Mem} {ops : List PW}, PortRun ok M ops →
    (∀ o ∈ ops, o.wr = o.rd) → portMem M ops = M
  | _, [], _, _ => rfl
  | M, o :: t, h, hw => by
    obtain ⟨-, -, h3, h4⟩ := h
    have e : M.write64 o.key o.wr = M := by rw [hw o (List.mem_cons_self ..), h3, write64_read64]
    rw [e] at h4
    show portMem (M.write64 o.key o.wr) t = M
    rw [e]; exact portMem_reads h4 (fun o' ho => hw o' (List.mem_cons_of_mem _ ho))

/-- A byte no store reaches is not in a cell the accesses write. -/
theorem portMem_ro {cfg : Cfg} {x : Word} (hx : cfg.ro x = true) : ∀ {M : Mem} {ops : List PW},
    PortRun (cellFree cfg) M ops → portMem M ops x = M x
  | _, [], _ => rfl
  | M, o :: t, h => by
    obtain ⟨h1, h2, -, h4⟩ := h
    show portMem (M.write64 o.key o.wr) t x = M x
    rw [portMem_ro hx h4, Mem.write64_apply, if_neg]
    intro h8
    simp only [cellFree, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h1
    have := h1 _ h8
    rw [aligned_self h2, add_sub_toNat] at this
    rw [hx] at this; cases this

/-- Byte `d + e` of the cell from its base `a &&& ~~~7`, where `d` is `a`'s offset in the cell. -/
theorem cell_byte (a z : Word) : (a &&& ~~~7) + BitVec.ofNat 64 ((a &&& 7).toNat + (z - a).toNat) = z := by
  rw [BitVec.ofNat_add, ofNat_toNat64, ofNat_toNat64, ← BitVec.add_assoc, split7, BitVec.add_comm,
    BitVec.sub_add_cancel]

theorem getLsbD_255 (n : Nat) : (255 : Word).getLsbD n = decide (n < 8) := by
  rw [show (255 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : n < 8 <;> simp [h] <;> omega

theorem byteOf_xor (x y : Word) (j : Nat) : byteOf (x ^^^ y) j = byteOf x j ^^^ byteOf y j := by
  ext i hi; simp [byteOf]

theorem byteOf_zero (j : Nat) : byteOf 0 j = 0 := by ext i hi; simp [byteOf]

theorem byteOf_piece (v : Word) (k i j : Nat) (hi : i < 8) (hj : j < 8) :
    byteOf (((v >>> (8 * k)) &&& 0xff) <<< (8 * i)) j = if j = i then byteOf v k else 0 := by
  ext b hb
  simp only [byteOf, BitVec.getElem_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, getLsbD_255]
  by_cases hji : j = i
  · subst hji; simp only [ite_true, BitVec.getElem_extractLsb']
    have e : 8 * j + b - 8 * j = b := by omega
    simp [e, hb, show 8 * j + b < 64 by omega, show ¬ 8 * j + b < 8 * j by omega]
  · simp only [hji, ite_false]
    by_cases hlt : j < i
    · simp [show 8 * j + b < 8 * i by omega]
    · simp [show ¬ 8 * j + b - 8 * i < 8 by omega]

theorem byteOf_romPiece (z : BitVec 8) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    byteOf (z.setWidth 64 <<< (8 * i)) j = if j = i then z else 0 := by
  ext b hb
  simp only [byteOf, BitVec.getElem_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hji : j = i
  · subst hji; simp only [ite_true]
    have e : 8 * j + b - 8 * j = b := by omega
    simp [e, hb, show 8 * j + b < 64 by omega, show ¬ 8 * j + b < 8 * j by omega]
    omega
  · simp only [hji, ite_false]
    by_cases hlt : j < i
    · simp [show 8 * j + b < 8 * i by omega]
    · simp only [show ¬ 8 * j + b < 8 * i by omega, decide_false, Bool.not_false, Bool.and_true]
      rw [BitVec.getLsbD_of_ge z _ (by omega)]; simp

/-! ## The invariants -/

/-- The lifter's registers read the machine's. -/
def RegsAgree (s0 : State) (inp : List Word) (σ : St) (s : State) : Prop :=
  ∀ r, s.reg r = (σ.rd r).val s0 (σ.b.vals inp)

/-- Every register symbol of the lifter is `Ok`. -/
def RegsOk (inp : List Word) (σ : St) : Prop := ∀ r, (σ.rd r).Ok (σ.b.vals inp)

/-- An input word at entry: a register, or the eight bytes at address `a`. -/
def srcVal (s0 : State) : Src → Word
  | .reg r => s0.reg r
  | .mem a => s0.mem.read64 a

/-- A port access's words at the program registers `vs`: the key, the word read and the word
written (for a read, the word read). -/
def PA.val (vs : List Word) (x : PA) : PW := ⟨vs.getD x.key 0, vs.getD x.rd 0, vs.getD (x.wr.getD x.rd) 0⟩

/-- A port access names registers of the program, and its read is a port-read input. -/
def AccOk (cfg : Cfg) (vs : List Word) (x : PA) : Prop :=
  x.key < vs.length ∧ cfg.srcs.length ≤ x.rd ∧ x.rd < cfg.srcs.length + cfg.nport ∧ x.rd < vs.length ∧
    x.wr.getD x.rd < vs.length

/-- No carried store holds a byte no store reaches. -/
def CarryFree (cfg : Cfg) : Prop := ∀ p ∈ cfg.carry, ∀ x, (x - p.1).toNat < p.2.bytes → cfg.ro x = false

/-- The lifter's own invariant: every symbol names a register of the program so far; every port
access's registers are the program's and its read an input after `Cfg.srcs`; before the first
flush there is no access, and after it no carried store holds a byte no store reaches. -/
structure OkInv (cfg : Cfg) (inp : List Word) (σ : St) : Prop where
  nin : inp.length = σ.b.nin
  regs : RegsOk inp σ
  log : ∀ e ∈ σ.log, e.y.Ok (σ.b.vals inp)
  out : ∀ y ∈ σ.out.toList, y.Ok (σ.b.vals inp)
  conds : ∀ q ∈ σ.conds.toList, q < (σ.b.vals inp).length
  pend : ∀ e ∈ σ.pend, (Sym.reg e.1 e.2.1).Ok (σ.b.vals inp)
  nport : σ.b.nin = cfg.srcs.length + cfg.nport
  acc : ∀ x ∈ σ.acc.toList, AccOk cfg (σ.b.vals inp) x
  unflushed : σ.flushed = false → σ.acc = #[]
  carry : σ.flushed = true → CarryFree cfg

/-- Every store of `l` lies within a store of `l'`, or (when `fl`) went into the port, whose cells
hold no byte `Cfg.ro`. -/
def LogLe {α : Type} (cfg : Cfg) (l l' : List (Rec α)) (fl : Bool) : Prop :=
  ∀ r ∈ l, (∃ r' ∈ l', r.within r' = true) ∨ (fl = true ∧ ∀ x, r.covers x = true → cfg.ro x = false)

theorem LogLe.of_eq {α : Type} {cfg : Cfg} {l l' : List (Rec α)} {fl : Bool} (h : l' = l) : LogLe cfg l l' fl :=
  fun r hr => .inl ⟨r, h ▸ hr, within_refl r⟩

theorem LogLe.trans {α : Type} {cfg : Cfg} {l1 l2 l3 : List (Rec α)} {f2 f3 : Bool} (h1 : LogLe cfg l1 l2 f2)
    (h2 : LogLe cfg l2 l3 f3) (hf : f2 = true → f3 = true) : LogLe cfg l1 l3 f3 := by
  intro r hr
  rcases h1 r hr with ⟨r2, hr2, w1⟩ | ⟨hf2, hfree⟩
  · rcases h2 r2 hr2 with ⟨r3, hr3, w2⟩ | ⟨hf3, hfree2⟩
    · exact .inl ⟨r3, hr3, within_trans w1 w2⟩
    · exact .inr ⟨hf3, fun x hx => hfree2 x (covers_within w1 hx)⟩
  · exact .inr ⟨hf hf2, hfree⟩

/-- `σ'` continues `σ`: its ops, condition registers, pcs, pending conditions, read-only reads and
port accesses extend `σ`'s, each of `σ`'s stores lies within one of `σ'` or went into the port,
and a flush is never undone. -/
def St.Le (cfg : Cfg) (σ σ' : St) : Prop :=
  σ.b.Ext σ'.b ∧ (∃ t, σ'.conds.toList = σ.conds.toList ++ t) ∧ (∃ t, σ'.pcs.toList = σ.pcs.toList ++ t) ∧
    (∃ t, σ'.pend = σ.pend ++ t) ∧ LogLe cfg σ.log σ'.log σ'.flushed ∧
    (∃ t, σ'.roms.toList = σ.roms.toList ++ t) ∧ (∃ t, σ'.acc.toList = σ.acc.toList ++ t) ∧
    (σ.flushed = true → σ'.flushed = true)

theorem St.Le.refl {cfg : Cfg} (σ : St) : St.Le cfg σ σ :=
  ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq rfl, ⟨[], by simp⟩, ⟨[], by simp⟩, id⟩

theorem St.Le.trans {cfg : Cfg} {a b c : St} (h1 : St.Le cfg a b) (h2 : St.Le cfg b c) : St.Le cfg a c := by
  obtain ⟨e1, ⟨t1, c1⟩, ⟨u1, p1⟩, ⟨w1, q1⟩, l1, ⟨y1, r1⟩, ⟨z1, a1⟩, f1⟩ := h1
  obtain ⟨e2, ⟨t2, c2⟩, ⟨u2, p2⟩, ⟨w2, q2⟩, l2, ⟨y2, r2⟩, ⟨z2, a2⟩, f2⟩ := h2
  exact ⟨e1.trans e2, ⟨t1 ++ t2, by rw [c2, c1, List.append_assoc]⟩, ⟨u1 ++ u2, by rw [p2, p1, List.append_assoc]⟩,
    ⟨w1 ++ w2, by rw [q2, q1, List.append_assoc]⟩, l1.trans l2 f2,
    ⟨y1 ++ y2, by rw [r2, r1, List.append_assoc]⟩, ⟨z1 ++ z2, by rw [a2, a1, List.append_assoc]⟩, f2 ∘ f1⟩

/-- The machine state agrees with the lifter's state at the program registers `σ.b.vals inp`;
`P0` is the port's memory at the region's entry. Memory is the log over the entry memory before
the first flush, and over the port's cells after it (`P0` after the accesses' writes). -/
structure Agrees (s0 : State) (P0 : Mem) (inp : List Word) (σ : St) (s : State) : Prop where
  running : s.status = .running
  pc : s.pc = σ.pc
  regs : RegsAgree s0 inp σ s
  mem : s.mem = storeMem (if σ.flushed then portMem P0 (σ.acc.toList.map (PA.val (σ.b.vals inp))) else s0.mem)
    (Sym.val s0 (σ.b.vals inp)) σ.log
  input : s.input = s0.input
  output : s.output = s0.output ++ σ.out.toList.map fun y => (y.val s0 (σ.b.vals inp)).setWidth 8

/-- The memory under the log (`Agrees.mem`). -/
def baseMem (s0 : State) (P0 : Mem) (inp : List Word) (σ : St) : Mem :=
  if σ.flushed then portMem P0 (σ.acc.toList.map (PA.val (σ.b.vals inp))) else s0.mem

/-- The accesses run against the port memory at the region's entry. -/
def PortOk (cfg : Cfg) (P0 : Mem) (inp : List Word) (σ : St) : Prop :=
  PortRun (cellFree cfg) P0 (σ.acc.toList.map (PA.val (σ.b.vals inp)))

/-- What the region's start provides: the input words `Cfg.srcs` names come first, and the port
memory at entry is the entry memory outside the carried stores. -/
structure Entry (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) : Prop where
  inp : ∃ prd, inp = cfg.srcs.map (srcVal s0) ++ prd
  port : ∀ x, (∀ p ∈ cfg.carry, ¬ (x - p.1).toNat < p.2.bytes) → s0.mem x = P0 x

theorem PA.val_append {cfg : Cfg} {vs : List Word} (t : List Word) {x : PA} (h : AccOk cfg vs x) :
    PA.val (vs ++ t) x = PA.val vs x := by
  simp only [PA.val, getD_append_lt h.1, getD_append_lt h.2.2.2.1, getD_append_lt h.2.2.2.2]

theorem accW_append {cfg : Cfg} {vs : List Word} (t : List Word) {l : List PA} (h : ∀ x ∈ l, AccOk cfg vs x) :
    l.map (PA.val (vs ++ t)) = l.map (PA.val vs) :=
  List.map_congr_left fun x hx => PA.val_append t (h x hx)

theorem AccOk.append {cfg : Cfg} {vs : List Word} (t : List Word) {x : PA} (h : AccOk cfg vs x) :
    AccOk cfg (vs ++ t) x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [AccOk, List.length_append]; omega

theorem St.set_rd (σ : St) (rd : Reg) (y : Sym) (r : Reg) :
    (σ.set rd y).rd r = if r = rd ∧ r ≠ 0 then y else σ.rd r := by
  unfold St.set St.rd
  by_cases h0 : rd = 0
  · subst h0; by_cases hr : r = 0 <;> simp [hr]
  · by_cases hr : r = rd
    · subst hr; simp [h0]
    · simp [h0, hr]

theorem Sym.ok_append_ok {vs : List Word} (t : List Word) {y : Sym} (h : y.Ok vs) : y.Ok (vs ++ t) := by
  cases y with
  | reg r nz =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rw [getD_append_lt h1]; exact h2⟩
  | off r nz c w =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rw [getD_append_lt h1]; exact h2⟩
  | _ => trivial

section fields
variable (σ : St) (rd : Reg) (b : B) (y : Sym) (pc' : Word)
@[simp] theorem wrTo_b : (σ.wrTo rd b y pc').b = b := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_log : (σ.wrTo rd b y pc').log = σ.log := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_conds : (σ.wrTo rd b y pc').conds = σ.conds := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pcs : (σ.wrTo rd b y pc').pcs = σ.pcs := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pend : (σ.wrTo rd b y pc').pend = σ.pend := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_roms : (σ.wrTo rd b y pc').roms = σ.roms := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_out : (σ.wrTo rd b y pc').out = σ.out := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_acc : (σ.wrTo rd b y pc').acc = σ.acc := by simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_flushed : (σ.wrTo rd b y pc').flushed = σ.flushed := by
  simp only [St.wrTo, St.set]; split <;> rfl
@[simp] theorem wrTo_pc : (σ.wrTo rd b y pc').pc = pc' := rfl
theorem wrTo_rd (r : Reg) : (σ.wrTo rd b y pc').rd r = if r = rd ∧ r ≠ 0 then y else σ.rd r := by
  have := St.set_rd { σ with b := b } rd y r
  simp only [St.wrTo, St.rd] at this ⊢
  exact this
end fields

section inv
variable {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word}

theorem Agrees.base {σ : St} {s : State} (ha : Agrees s0 P0 inp σ s) :
    s.mem = storeMem (baseMem s0 P0 inp σ) (Sym.val s0 (σ.b.vals inp)) σ.log := ha.mem

/-- A byte of the memory a lifter state describes: the newest store covering it, else the memory
under the log. -/
theorem agrees_byte {σ : St} {s : State} (ha : Agrees s0 P0 inp σ s) (x : Word) :
    s.mem x = match σ.log.reverse.find? (·.covers x) with
      | some r => byteOf (r.y.val s0 (σ.b.vals inp)) (x - r.a).toNat
      | none => baseMem s0 P0 inp σ x := by
  rw [ha.base, storeMem_apply]
  cases σ.log.reverse.find? (·.covers x) <;> rfl

theorem baseMem_congr {σ σ' : St} (h : OkInv cfg inp σ) (he : σ.b.Ext σ'.b) (hf : σ'.flushed = σ.flushed)
    (hacc : σ'.acc = σ.acc) : baseMem s0 P0 inp σ' = baseMem s0 P0 inp σ := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  unfold baseMem
  rw [hf, hacc, ht, accW_append t h.acc]

theorem PortOk.of_le {σ σ' : St} (h : OkInv cfg inp σ) (le : St.Le cfg σ σ') (hp : PortOk cfg P0 inp σ') :
    PortOk cfg P0 inp σ := by
  obtain ⟨e, -, -, -, -, -, ⟨t, ht⟩, -⟩ := le
  obtain ⟨u, hu⟩ := e.vals (inp := inp)
  unfold PortOk at hp ⊢
  rw [ht, List.map_append, hu, accW_append u h.acc] at hp
  exact (PortRun.append.1 hp).1

theorem OkInv.ext {σ : St} {b' : B} (h : OkInv cfg inp σ) (he : σ.b.Ext b') : OkInv cfg inp { σ with b := b' } := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨by rw [he.1]; exact h.nin, fun r => ?_, fun e hm => ?_, fun y hm => ?_, fun q hq => ?_, fun e hm => ?_,
    by rw [he.1]; exact h.nport, fun x hx => ?_, h.unflushed, h.carry⟩
  · have := Sym.ok_append_ok t (h.regs r); rw [← ht] at this; exact this
  · have := Sym.ok_append_ok t (h.log e hm); rw [← ht] at this; exact this
  · have := Sym.ok_append_ok t (h.out y hm); rw [← ht] at this; exact this
  · have := h.conds q hq; show q < (b'.vals inp).length; rw [ht, List.length_append]; omega
  · have := Sym.ok_append_ok t (h.pend e hm); rw [← ht] at this; exact this
  · have := (h.acc x hx).append t; rw [← ht] at this; exact this

theorem PortOk.ext {σ : St} {b' : B} (h : OkInv cfg inp σ) (he : σ.b.Ext b') (hp : PortOk cfg P0 inp σ) :
    PortOk cfg P0 inp { σ with b := b' } := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  unfold PortOk at hp ⊢
  show PortRun _ _ (σ.acc.toList.map (PA.val (b'.vals inp)))
  rw [ht, accW_append t h.acc]; exact hp

/-- Agreement carried to a state with the same pc, registers, stores, output and memory under the
log, and ops appended. -/
theorem Agrees.move {σ σ' : St} {s : State} (ha : Agrees s0 P0 inp σ s) (h : OkInv cfg inp σ)
    (he : σ.b.Ext σ'.b) (hpc : σ'.pc = σ.pc) (hregs : σ'.regs = σ.regs) (hlog : σ'.log = σ.log)
    (hout : σ'.out = σ.out) (hbase : baseMem s0 P0 inp σ' = baseMem s0 P0 inp σ) : Agrees s0 P0 inp σ' s := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨ha.running, by rw [hpc]; exact ha.pc, fun r => ?_, ?_, ha.input, ?_⟩
  · rw [ha.regs r]
    show _ = (σ'.rd r).val s0 (σ'.b.vals inp)
    rw [show σ'.rd r = σ.rd r by simp only [St.rd, hregs], ht, (Sym.ok_append t (h.regs r)).2]
  · show s.mem = storeMem (baseMem s0 P0 inp σ') _ _
    rw [hbase, ha.base, hlog, ht]
    exact storeMem_congr _ _ _ _ (fun e he => (Sym.ok_append t (h.log e he)).2.symm)
  · rw [ha.output, hout, ht]; congr 1; apply List.map_congr_left; intro y hy; rw [(Sym.ok_append t (h.out y hy)).2]

theorem Agrees.ext {σ : St} {s : State} {b' : B} (ha : Agrees s0 P0 inp σ s) (h : OkInv cfg inp σ)
    (he : σ.b.Ext b') : Agrees s0 P0 inp { σ with b := b' } s :=
  ha.move h he rfl rfl rfl rfl (baseMem_congr h he rfl rfl)

theorem wrTo_ok {σ : St} {rd : Reg} {b' : B} {y : Sym} {v pc' : Word} (h : OkInv cfg inp σ)
    (hr : Res (s0 := s0) inp σ.b (b', y) v) : OkInv cfg inp (σ.wrTo rd b' y pc') ∧ St.Le cfg σ (σ.wrTo rd b' y pc') := by
  have h1 := h.ext hr.1
  refine ⟨⟨by rw [wrTo_b]; exact h1.nin, fun r => ?_, by rw [wrTo_log, wrTo_b]; exact h1.log,
    by rw [wrTo_out, wrTo_b]; exact h1.out, by rw [wrTo_conds, wrTo_b]; exact h1.conds,
    by rw [wrTo_pend, wrTo_b]; exact h1.pend, by rw [wrTo_b]; exact h1.nport, by rw [wrTo_acc, wrTo_b]; exact h1.acc,
    by rw [wrTo_acc, wrTo_flushed]; exact h1.unflushed, by rw [wrTo_flushed]; exact h1.carry⟩,
    by rw [St.Le, wrTo_b, wrTo_conds, wrTo_pcs, wrTo_pend, wrTo_log, wrTo_roms, wrTo_acc, wrTo_flushed]
       exact ⟨hr.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩, ⟨[], by simp⟩, id⟩⟩
  · show ((σ.wrTo rd b' y pc').rd r).Ok ((σ.wrTo rd b' y pc').b.vals inp)
    rw [wrTo_rd, wrTo_b]
    split
    · exact hr.2.1
    · exact h1.regs r

theorem wrTo_agrees {σ : St} {s s' : State} {rd : Reg} {b' : B} {y : Sym} {v pc' : Word} (ha : Agrees s0 P0 inp σ s)
    (h : OkInv cfg inp σ) (hr : Res (s0 := s0) inp σ.b (b', y) v) (he : Effect s s' rd v pc') :
    Agrees s0 P0 inp (σ.wrTo rd b' y pc') s' := by
  have a1 := ha.ext h hr.1
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := he
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, ?_, by rw [hin]; exact ha.input, ?_⟩
  · rw [hreg r]
    show _ = ((σ.wrTo rd b' y pc').rd r).val s0 ((σ.wrTo rd b' y pc').b.vals inp)
    rw [wrTo_rd, wrTo_b]
    split
    · exact hr.2.2.symm
    · exact a1.regs r
  · rw [hmem, wrTo_log, wrTo_b, wrTo_acc, wrTo_flushed]; exact a1.mem
  · rw [hout, wrTo_out, wrTo_b]; exact a1.output

theorem if_r0 {α : Type} {r : Reg} {a c : α} : (if r = 0 ∧ r ≠ 0 then a else c) = c := by simp

theorem agrees_move {σ : St} {s s' : State} {b' : B} {pc' : Word} {cs : Array Nat} (ha : Agrees s0 P0 inp σ s)
    (h : OkInv cfg inp σ) (he : σ.b.Ext b') (hef : Effect s s' 0 0 pc') :
    Agrees s0 P0 inp { σ with b := b', pc := pc', conds := cs } s' := by
  have a1 := ha.ext h he
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := hef
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, by rw [hmem]; exact a1.mem,
    by rw [hin]; exact ha.input, by rw [hout]; exact a1.output⟩
  rw [hreg r, if_r0]
  exact a1.regs r

theorem bit_eq_one {c : Bool} (h : bit c = 1) : c = true := by cases c <;> simp_all [bit]

theorem dirCond_res {b : B} {op : BOp} {x y : Sym} {d : Bool} {p : B × Sym} (hl : inp.length = b.nin)
    (h : b.dirCond op x y d = some p) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (bit (if d then op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))
      else !op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp)))) := by
  unfold B.dirCond at h
  obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have r1 := cond_res (s0 := s0) hl h1 hx hy
  cases d
  · have r2 := not1_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2, bit_xor_one] at r2
    exact Res.seq r1 r2
  · simp only [ite_true, Option.some.injEq] at h2 ⊢; subst h2; exact r1

theorem branchTo_ok {σ σ' : St} {p : B × Sym} {pc' : Word} {v : Word} (h : OkInv cfg inp σ)
    (r : Res (s0 := s0) inp σ.b p v) (hb : σ.branchTo p pc' = some σ') :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧ σ' = { σ with b := p.1, pc := pc', conds := σ'.conds } ∧
      ((∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) → v = 1) := by
  have hok := h.ext r.1
  unfold St.branchTo at hb
  split at hb
  · rename_i c hc2
    split at hb
    · rename_i hc1
      simp only [Option.some.injEq] at hb; subst hb
      refine ⟨⟨hok.nin, hok.regs, hok.log, hok.out, hok.conds, hok.pend, hok.nport, hok.acc, hok.unflushed, hok.carry⟩,
        ⟨r.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩, ⟨[], by simp⟩, id⟩,
        rfl, rfl, fun _ => ?_⟩
      rw [← r.2.2, hc2, hc1]; rfl
    · simp at hb
  · rename_i q nz hc2
    simp only [Option.some.injEq] at hb; subst hb
    have hq := r.2.1; rw [hc2] at hq
    refine ⟨⟨hok.nin, hok.regs, hok.log, hok.out, fun x hx => ?_, hok.pend, hok.nport, hok.acc, hok.unflushed, hok.carry⟩,
      ⟨r.1, ⟨[q], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩, ⟨[], by simp⟩, id⟩, rfl, rfl,
      fun hc => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hok.conds x hx
      · exact hq.1
    · rw [← r.2.2, hc2]; exact hc q (by simp)
  · simp at hb

/-! ## Memory reads, stores and output -/

/-- The read-only bytes the lifter read are the entry memory's. -/
def RomOk (cfg : Cfg) (s0 : State) (σ : St) : Prop := ∀ x ∈ σ.roms.toList, s0.mem x = (cfg.rom x).getD 0

theorem ok_roms {σ : St} {R : Array Word} (h : OkInv cfg inp σ) : OkInv cfg inp { σ with roms := R } :=
  ⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend, h.nport, h.acc, h.unflushed, h.carry⟩

theorem input_val (hinp : Entry cfg s0 P0 inp) {b : B} (hl : inp.length = b.nin) {x : Src}
    (hx : x ∈ cfg.srcs) :
    (Sym.reg (cfg.srcs.idxOf x) ones).Ok (b.vals inp) ∧
      (Sym.reg (cfg.srcs.idxOf x) ones).val s0 (b.vals inp) = srcVal s0 x := by
  obtain ⟨prd, hprd⟩ := hinp.inp
  have hidx : cfg.srcs.idxOf x < cfg.srcs.length := List.idxOf_lt_length_of_mem hx
  have hlen : cfg.srcs.length ≤ (b.vals inp).length := by
    rw [B.vals_length hl, ← hl, hprd, List.length_append, List.length_map]; omega
  refine ⟨⟨by omega, mask_ones _⟩, ?_⟩
  simp only [Sym.val]
  obtain ⟨t, ht, _⟩ := evalOps_prefix b.ops.toList inp
  have hi2 : cfg.srcs.idxOf x < inp.length := by rw [hprd, List.length_append, List.length_map]; omega
  rw [B.vals, ht, getD_append_lt hi2, hprd, getD_append_lt (by rw [List.length_map]; exact hidx)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
  simp only [Option.map_some, Option.getD_some, List.getElem_idxOf]

/-- A byte the lifter takes as read-only is the entry memory's under the log: before the first
flush the memory under the log is the entry memory; after it, a byte no store reaches is in no
carried store (`OkInv.carry`) and in no cell an access writes (`portMem_ro`). -/
theorem base_ro (hinp : Entry cfg s0 P0 inp) {σ : St} (h : OkInv cfg inp σ) (hp : PortOk cfg P0 inp σ) {x : Word}
    (hx : σ.flushed = true → cfg.ro x = true) : baseMem s0 P0 inp σ x = s0.mem x := by
  unfold baseMem
  split
  · rename_i hf
    rw [portMem_ro (hx hf) hp]
    refine (hinp.port x fun p hpm hr => ?_).symm
    have := h.carry hf p hpm x hr
    rw [hx hf] at this; cases this
  · rfl

theorem romOk_ro {σ : St} {x : Word} (h : σ.romOk cfg x = true) :
    (cfg.rom x).isSome = true ∧ (σ.flushed = true → cfg.ro x = true) := by
  simp only [St.romOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hf => ?_⟩
  rcases h.2 with h2 | h2
  · rw [hf] at h2; cases h2
  · exact h2

theorem PortOk.congr {σ σ' : St} (h : OkInv cfg inp σ) (he : σ.b.Ext σ'.b) (hacc : σ'.acc = σ.acc)
    (hp : PortOk cfg P0 inp σ) : PortOk cfg P0 inp σ' := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  unfold PortOk at hp ⊢
  rw [hacc, ht, accW_append t h.acc]; exact hp

theorem agrees_roms {σ : St} {s : State} {R : Array Word} (ha : Agrees s0 P0 inp σ s) :
    Agrees s0 P0 inp { σ with roms := R } s := ⟨ha.running, ha.pc, ha.regs, ha.mem, ha.input, ha.output⟩

/-! ## States that only grow -/

/-- `σ'` is `σ` with ops appended, read-only reads added and port reads made, and nothing else
changed. -/
structure St.Grow (σ σ' : St) : Prop where
  pc : σ'.pc = σ.pc
  regs : σ'.regs = σ.regs
  log : σ'.log = σ.log
  conds : σ'.conds = σ.conds
  pend : σ'.pend = σ.pend
  pcs : σ'.pcs = σ.pcs
  out : σ'.out = σ.out
  flushed : σ'.flushed = σ.flushed
  nfl : σ'.nfl = σ.nfl
  nflr : σ'.nflr = σ.nflr
  ext : σ.b.Ext σ'.b
  roms : ∃ tr, σ'.roms.toList = σ.roms.toList ++ tr
  acc : ∃ ta, σ'.acc.toList = σ.acc.toList ++ ta ∧ ∀ x ∈ ta, x.wr = none ∧ σ.flushed = true

theorem St.Grow.eq {σ σ' : St} (g : σ.Grow σ') : σ' = { σ with b := σ'.b, roms := σ'.roms, acc := σ'.acc } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -⟩ := g
  cases σ; cases σ'
  simp_all

theorem St.Grow.refl (σ : St) : σ.Grow σ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp, by simp⟩⟩

theorem St.Grow.trans {a b c : St} (h1 : a.Grow b) (h2 : b.Grow c) : a.Grow c := by
  obtain ⟨t1, e1⟩ := h1.roms
  obtain ⟨t2, e2⟩ := h2.roms
  obtain ⟨u1, f1, g1⟩ := h1.acc
  obtain ⟨u2, f2, g2⟩ := h2.acc
  refine ⟨h2.pc.trans h1.pc, h2.regs.trans h1.regs, h2.log.trans h1.log, h2.conds.trans h1.conds,
    h2.pend.trans h1.pend, h2.pcs.trans h1.pcs, h2.out.trans h1.out, h2.flushed.trans h1.flushed,
    h2.nfl.trans h1.nfl, h2.nflr.trans h1.nflr, h1.ext.trans h2.ext,
    ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩, ⟨u1 ++ u2, by rw [f2, f1, List.append_assoc], fun x hx => ?_⟩⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact g1 x hx
  · exact ⟨(g2 x hx).1, by rw [← h1.flushed]; exact (g2 x hx).2⟩

theorem St.Grow.withB {σ : St} {b' : B} (h : σ.b.Ext b') : σ.Grow { σ with b := b' } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, ⟨[], by simp⟩, ⟨[], by simp, by simp⟩⟩

theorem St.Grow.le {σ σ' : St} (g : σ.Grow σ') : St.Le cfg σ σ' :=
  ⟨g.ext, ⟨[], by rw [g.conds]; simp⟩, ⟨[], by rw [g.pcs]; simp⟩, ⟨[], by rw [g.pend]; simp⟩,
    LogLe.of_eq g.log, g.roms, by obtain ⟨ta, hta, -⟩ := g.acc; exact ⟨ta, hta⟩,
    fun hf => by rw [g.flushed]; exact hf⟩

theorem St.Grow.romOk {σ σ' : St} (g : σ.Grow σ') (hr : RomOk cfg s0 σ') :
    RomOk cfg s0 σ := fun x hx => hr x (by obtain ⟨t, e⟩ := g.roms; rw [e]; exact List.mem_append_left _ hx)

theorem St.Grow.ok {σ σ' : St} (h : OkInv cfg inp σ) (g : σ.Grow σ')
    (hacc : ∀ x ∈ σ'.acc.toList, AccOk cfg (σ'.b.vals inp) x) : OkInv cfg inp σ' := by
  have h1 := h.ext g.ext
  have e := g.eq
  obtain ⟨ta, hta, hx⟩ := g.acc
  rw [e]
  refine ⟨h1.nin, h1.regs, h1.log, h1.out, h1.conds, h1.pend, h1.nport, hacc, fun hf => ?_, h.carry⟩
  have hf' : σ.flushed = false := hf
  rw [h.unflushed hf'] at hta
  cases ta with
  | nil => exact Array.ext' (by simpa using hta)
  | cons x _ => have := (hx x (by simp)).2; rw [hf'] at this; cases this

theorem St.Grow.agrees {σ σ' : St} {s : State} (ha : Agrees s0 P0 inp σ s) (h : OkInv cfg inp σ) (g : σ.Grow σ')
    (hp : PortOk cfg P0 inp σ') : Agrees s0 P0 inp σ' s := by
  refine ha.move h g.ext g.pc g.regs g.log g.out ?_
  obtain ⟨ta, hta, hx⟩ := g.acc
  obtain ⟨u, hu⟩ := g.ext.vals (inp := inp)
  unfold baseMem
  rw [g.flushed]
  split
  · unfold PortOk at hp
    rw [hta, List.map_append, hu, accW_append u h.acc] at hp ⊢
    rw [portMem_append, portMem_reads (PortRun.append.1 hp).2]
    intro o ho
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 ho
    simp [PA.val, (hx x hxm).1]
  · rfl

/-- Growth that makes no port access needs no port facts. -/
theorem St.Grow.agrees0 {σ σ' : St} {s : State} (ha : Agrees s0 P0 inp σ s) (h : OkInv cfg inp σ) (g : σ.Grow σ')
    (hacc : σ'.acc = σ.acc) : Agrees s0 P0 inp σ' s :=
  ha.move h g.ext g.pc g.regs g.log g.out (baseMem_congr h g.ext g.flushed hacc)

/-! ## Bytes from the stores -/

/-- The input word `Cfg.inputAt` names is an input and holds the bytes. -/
theorem inputAt_spec {a m : Word} {n : Nat} (h : cfg.inputAt a n = some m) :
    Src.mem m ∈ cfg.srcs ∧ (a - m).toNat + n ≤ 8 := by
  obtain ⟨x, hx, he⟩ := List.exists_of_findSome?_eq_some h
  cases x with
  | reg _ => cases he
  | mem m' =>
    simp only at he
    split at he
    · simp only [Option.some.injEq] at he; subst he; exact ⟨hx, by assumption⟩
    · cases he

theorem mergeByte_res {b : B} {acc y : Sym} {d i : Nat} {p : B × Sym} (hl : inp.length = b.nin)
    (h : b.mergeByte acc y d i = some p) (ha : acc.Ok (b.vals inp)) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (acc.val s0 (b.vals inp) ^^^ (((y.val s0 (b.vals inp) >>> (8 * d)) &&& 0xff) <<< (8 * i))) := by
  obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p3, h3, h4⟩ := Option.bind_eq_some_iff.1 h
  have r1 := shr_res (s0 := s0) hl h1 hy
  have r2 := and_res (s0 := s0) (r1.nin hl) h2 r1.2.1 trivial
  have r3 := shl_res (s0 := s0) (r2.nin (r1.nin hl)) h3 r2.2.1
  have r123 := Res.seq r1 (Res.seq r2 r3)
  have ea := Sym.ok_ext (s0 := s0) r123.1 ha
  have r4 := xor_res (s0 := s0) (r123.nin hl) h4 ea.1 r123.2.1
  have rr := Res.seq r123 r4
  refine ⟨rr.1, rr.2.1, ?_⟩
  rw [r4.2.2, ea.2, r3.2.2, r2.2.2, r1.2.2]; rfl

/-- One more byte in place: when `u` holds the first `i` bytes from `a` of `m` and byte `d` of `y` is
the next, `u` with that byte added holds `i + 1`. -/
theorem mergeByte_byte {m : Mem} {a u v y : Word} {d i : Nat} (hi : i < 8)
    (hb : ∀ j < 8, byteOf u j = if j < i then m (a + BitVec.ofNat 64 j) else 0)
    (hv : v = u ^^^ (((y >>> (8 * d)) &&& 0xff) <<< (8 * i))) (hd : m (a + BitVec.ofNat 64 i) = byteOf y d) :
    ∀ j < 8, byteOf v j = if j < i + 1 then m (a + BitVec.ofNat 64 j) else 0 := by
  intro j hj
  rw [hv, byteOf_xor, hb j hj, byteOf_piece _ _ _ _ hi hj]
  by_cases hji : j = i
  · subst hji; simp [hd]
  · by_cases hlt : j < i
    · simp [hji, hlt, show j < i + 1 by omega]
    · simp [hji, hlt, show ¬ j < i + 1 by omega]

/-- **Bytes put together one by one** (`St.mergeBytes`): after it, byte `j` of the word for
`j < i + k` is the byte at `a + j` of the memory the lifter state describes, and the rest are zero,
when that held for `j < i` before. Each byte comes from the newest store covering it
(`storeMem_apply`) or is a read-only byte, which is the entry memory's under the log (`base_ro`). -/
theorem mergeBytes_ok (hinp : Entry cfg s0 P0 inp) (a : Word) : ∀ (k i : Nat) {σ σ' : St} {acc y : Sym},
    OkInv cfg inp σ → acc.Ok (σ.b.vals inp) → i + k ≤ 8 → St.mergeBytes cfg a k i σ acc = some (σ', y) →
    OkInv cfg inp σ' ∧ σ.Grow σ' ∧ σ'.acc = σ.acc ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ →
        (∀ j < 8, byteOf (acc.val s0 (σ.b.vals inp)) j = if j < i then s.mem (a + BitVec.ofNat 64 j) else 0) →
        ∀ j < 8, byteOf (y.val s0 (σ'.b.vals inp)) j = if j < i + k then s.mem (a + BitVec.ofNat 64 j) else 0
  | 0, i, σ, σ', acc, y, h, hacc, _, hm => by
    simp only [St.mergeBytes, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨h, St.Grow.refl _, rfl, hacc, fun s _ _ _ hb j hj => by simpa using hb j hj⟩
  | k + 1, i, σ, σ', acc, y, h, hacc, hik, hm => by
    simp only [St.mergeBytes] at hm
    have hi8 : i < 8 := by omega
    split at hm
    · rename_i r hr
      obtain ⟨p, h1, hm⟩ := Option.bind_eq_some_iff.1 hm
      have hrl : r ∈ σ.log := List.mem_reverse.1 (List.mem_of_find?_eq_some hr)
      have rr := mergeByte_res (s0 := s0) h.nin h1 hacc (h.log r hrl)
      have hok := h.ext rr.1
      obtain ⟨m1, m2, m3, m4, m5⟩ := mergeBytes_ok hinp a k (i + 1) hok rr.2.1 (by omega) hm
      refine ⟨m1, (St.Grow.withB rr.1).trans m2, m3, m4, fun s ha hrom hp hb j hj => ?_⟩
      have hb' := mergeByte_byte hi8 hb rr.2.2 (by rw [agrees_byte ha, hr])
      have := m5 s (ha.ext h rr.1) hrom (PortOk.ext (σ := σ) h rr.1 hp) hb' j hj
      rw [this, show i + 1 + k = i + (k + 1) by omega]
    · rename_i hr
      split at hm
      · rename_i hro
        obtain ⟨p, hp1, hm⟩ := Option.bind_eq_some_iff.1 hm
        have r1 := xor_res (s0 := s0) h.nin hp1 hacc trivial
        have hok := ok_roms (R := σ.roms.push (a + BitVec.ofNat 64 i)) (h.ext r1.1)
        obtain ⟨m1, m2, m3, m4, m5⟩ := mergeBytes_ok hinp a k (i + 1) hok r1.2.1 (by omega) hm
        have g : σ.Grow { σ with b := p.1, roms := σ.roms.push (a + BitVec.ofNat 64 i) } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r1.1, ⟨[a + BitVec.ofNat 64 i], by simp⟩,
            ⟨[], by simp, by simp⟩⟩
        refine ⟨m1, g.trans m2, m3, m4, fun s ha hrom hp hb j hj => ?_⟩
        have hx : s0.mem (a + BitVec.ofNat 64 i) = (cfg.rom (a + BitVec.ofNat 64 i)).getD 0 :=
          hrom _ (by obtain ⟨tr, htr⟩ := m2.roms; rw [htr]; simp)
        have hb' : ∀ j < 8, byteOf (p.2.val s0 (p.1.vals inp)) j =
            if j < i + 1 then s.mem (a + BitVec.ofNat 64 j) else 0 := by
          intro j hj
          have hc : Sym.val s0 (σ.b.vals inp) (.const (((cfg.rom (a + BitVec.ofNat 64 i)).getD 0).setWidth 64 <<< (8 * i))) =
            ((cfg.rom (a + BitVec.ofNat 64 i)).getD 0).setWidth 64 <<< (8 * i) := rfl
          rw [r1.2.2, hc, byteOf_xor, hb j hj, byteOf_romPiece _ _ _ hi8 hj]
          by_cases hji : j = i
          · subst hji
            rw [agrees_byte ha, hr]
            simp only [base_ro hinp h hp (romOk_ro hro).2, hx]
            simp
          · by_cases hlt : j < i
            · simp [hji, hlt, show j < i + 1 by omega]
            · simp [hji, hlt, show ¬ j < i + 1 by omega]
        have := m5 s (agrees_roms (ha.ext h r1.1)) hrom (PortOk.ext (σ := σ) h r1.1 hp) hb' j hj
        rw [this, show i + 1 + k = i + (k + 1) by omega]
      · split at hm
        · cases hm
        · rename_i hfl
          obtain ⟨m, hmem, hm⟩ := Option.bind_eq_some_iff.1 hm
          obtain ⟨p, h1, hm⟩ := Option.bind_eq_some_iff.1 hm
          obtain ⟨hsrc, hcov⟩ := inputAt_spec hmem
          obtain ⟨o1, o2⟩ := input_val hinp h.nin hsrc
          have rr := mergeByte_res (s0 := s0) h.nin h1 hacc o1
          have hok := h.ext rr.1
          obtain ⟨m1, m2, m3, m4, m5⟩ := mergeBytes_ok hinp a k (i + 1) hok rr.2.1 (by omega) hm
          refine ⟨m1, (St.Grow.withB rr.1).trans m2, m3, m4, fun s ha hrom hp hb j hj => ?_⟩
          have hb0 : baseMem s0 P0 inp σ = s0.mem := by unfold baseMem; rw [Bool.eq_false_iff.2 hfl]; rfl
          have hb' := mergeByte_byte hi8 hb rr.2.2 (by
            rw [agrees_byte ha, hr, o2, srcVal, byte_read64 _ _ _ (by omega), hb0, add_sub_toNat])
          have := m5 s (ha.ext h rr.1) hrom (PortOk.ext (σ := σ) h rr.1 hp) hb' j hj
          rw [this, show i + 1 + k = i + (k + 1) by omega]

/-- What `St.bytesAt` reads: the `n` bytes at `a` are bytes `d, d+1, …` of `y`'s value. -/
theorem bytesAt_ok (hinp : Entry cfg s0 P0 inp) {σ σ1 : St} {a : Word} {n d : Nat} {y : Sym}
    (h : OkInv cfg inp σ) (hn : n ≤ 8) (hb : σ.bytesAt cfg a n = some (σ1, y, d)) :
    OkInv cfg inp σ1 ∧ σ.Grow σ1 ∧ σ1.acc = σ.acc ∧ y.Ok (σ1.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ1 → PortOk cfg P0 inp σ → ∀ op : LOp, op.width.bytes = n →
        op.load s.mem a = op.ext (y.val s0 (σ1.b.vals inp) >>> (8 * d)) := by
  unfold St.bytesAt at hb
  split at hb
  · rename_i r hf
    split at hb
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      have hr : r ∈ σ.log := List.mem_reverse.1 (List.mem_of_find?_eq_some hf)
      refine ⟨h, St.Grow.refl _, rfl, h.log r hr, fun s ha _ _ op hop => ?_⟩
      subst hop
      rw [ha.mem]
      exact load_storeMem_some op _ _ _ a r hf hc
    · obtain ⟨⟨σm, z⟩, hm, he⟩ := Option.map_eq_some_iff.1 hb
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨m1, m2, m3, m4, m5⟩ := mergeBytes_ok hinp a n 0 (acc := .const 0) h trivial (by omega) hm
      refine ⟨m1, m2, m3, m4, fun s ha hrom hp op hop => ?_⟩
      subst hop
      have hbytes := m5 s ha hrom hp (fun j _ => by simp only [Sym.val, byteOf_zero, Nat.not_lt_zero, ite_false])
      refine load_of_bytes op s.mem a _ 0 fun i hi => ?_
      have hi8 : i < 8 := Nat.lt_of_lt_of_le hi (bytes_le8 _)
      rw [Nat.zero_add, hbytes i hi8, if_pos (by omega)]
  · rename_i hf
    split at hb
    · rename_i hall
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      refine ⟨ok_roms h, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, B.Ext.refl _,
        ⟨(List.range n).map fun i => a + BitVec.ofNat 64 i, by simp⟩, ⟨[], by simp, by simp⟩⟩, rfl, trivial,
        fun s ha hrom hp op hop => ?_⟩
      subst hop
      rw [ha.base, load_storeMem_none op _ _ _ a hf]
      refine load_of_bytes op _ a _ 0 fun i hi => ?_
      have hi8 : i < 8 := Nat.lt_of_lt_of_le hi (bytes_le8 _)
      have hok := List.all_eq_true.1 hall i (List.mem_range.2 hi)
      rw [base_ro hinp h hp (romOk_ro hok).2, Nat.zero_add]
      show s0.mem _ = byteOf (cfg.romWord a) i
      rw [Cfg.romWord, byte_read64 _ _ i hi8]
      exact hrom _ (by simp; exact Or.inr ⟨i, hi, rfl⟩)
    · split at hb
      · cases hb
      · rename_i hfl
        obtain ⟨m, hmem, he⟩ := Option.map_eq_some_iff.1 hb
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨hsrc, hcov⟩ := inputAt_spec hmem
        obtain ⟨o1, o2⟩ := input_val hinp h.nin hsrc
        refine ⟨h, St.Grow.refl _, rfl, o1, fun s ha _ _ op hop => ?_⟩
        subst hop
        have hb0 : baseMem s0 P0 inp σ = s0.mem := by unfold baseMem; rw [Bool.eq_false_iff.2 hfl]; rfl
        rw [ha.base, load_storeMem_none op _ _ _ a hf, o2, hb0]
        refine load_of_bytes op s0.mem a _ _ fun i hi => ?_
        rw [srcVal, byte_read64 _ _ _ (by omega), BitVec.ofNat_add, ← BitVec.add_assoc, add_sub_toNat]

theorem and_ff_setWidth (x : Word) : (x &&& 0xff).setWidth 8 = x.setWidth 8 := by
  rw [show (255 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, ← zext_and x 8]
  ext i hi
  simp [BitVec.getElem_setWidth, show i < 64 by omega]

/-- Appending one output byte. -/
theorem outByte_ok (hinp : Entry cfg s0 P0 inp) {σ σ1 : St} {a : Word} (h : OkInv cfg inp σ)
    (hb : σ.outByte cfg a = some σ1) :
    OkInv cfg inp σ1 ∧ St.Le cfg σ σ1 ∧ σ1.pcs = σ.pcs ∧ σ1.pc = σ.pc ∧ σ1.regs = σ.regs ∧ σ1.log = σ.log ∧
      σ1.conds = σ.conds ∧ σ1.pend = σ.pend ∧ σ1.acc = σ.acc ∧ σ1.flushed = σ.flushed ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ1 → PortOk cfg P0 inp σ →
        Agrees s0 P0 inp σ1 { s with output := s.output ++ [s.mem a] } := by
  unfold St.outByte at hb
  obtain ⟨⟨σa, y, d⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨ok1, g1, acc1, hy, hload⟩ := bytesAt_ok hinp h (by decide) h1
  obtain ⟨p1, hp1, hp2⟩ := Option.bind_eq_some_iff.1 hp
  have r1 := shr_res (s0 := s0) ok1.nin hp1 hy
  have r2 := and_res (s0 := s0) (r1.nin ok1.nin) hp2 r1.2.1 trivial
  rw [r1.2.2] at r2
  rw [show ∀ vs, Sym.val s0 vs (Sym.const 255) = (255 : Word) from fun _ => rfl] at r2
  have r := Res.seq r1 r2
  have hok := ok1.ext r.1
  obtain ⟨t, ht⟩ := r.1.vals (inp := inp)
  refine ⟨⟨hok.nin, hok.regs, hok.log, fun z hz => ?_, hok.conds, hok.pend, hok.nport, hok.acc, hok.unflushed,
      hok.carry⟩,
    g1.le.trans ⟨r.1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩,
      ⟨[], by simp⟩, id⟩,
    g1.pcs, g1.pc, g1.regs, g1.log, g1.conds, g1.pend, acc1, g1.flushed, fun s ha hrom hpo => ?_⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hok.out z hz
    · exact r.2.1
  · have hrom' : RomOk cfg s0 σa := hrom
    have hl := hload s ha hrom' hpo .lbu rfl
    have aa := g1.agrees0 ha h acc1
    have a1 := aa.ext ok1 r.1
    refine ⟨a1.running, a1.pc, a1.regs, a1.mem, a1.input, ?_⟩
    show s.output ++ [s.mem a] = s0.output ++ (σa.out.push p.2).toList.map fun z => (z.val s0 (p.1.vals inp)).setWidth 8
    rw [a1.output, Array.toList_push, List.map_append, ← List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    rw [r.2.2, and_ff_setWidth]
    congr 1
    simp only [LOp.load, LOp.ext, Mem.read8] at hl
    have := congrArg (BitVec.setWidth 8) hl
    simp only [List.cons.injEq, and_true]
    simpa using this

/-- Appending `n` output bytes. -/
theorem writeOut_ok (hinp : Entry cfg s0 P0 inp) :
    ∀ (n : Nat) {σ σ2 : St} {a : Word}, OkInv cfg inp σ → σ.writeOut cfg a n = some σ2 →
      OkInv cfg inp σ2 ∧ St.Le cfg σ σ2 ∧ σ2.pcs = σ.pcs ∧ σ2.pc = σ.pc ∧ σ2.regs = σ.regs ∧ σ2.log = σ.log ∧
      σ2.conds = σ.conds ∧ σ2.pend = σ.pend ∧ σ2.acc = σ.acc ∧ σ2.flushed = σ.flushed ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ2 → PortOk cfg P0 inp σ →
        Agrees s0 P0 inp σ2 { s with output := s.output ++ s.mem.readBytes a n }
  | 0, σ, σ2, a, h, hw => by
    simp only [St.writeOut, Option.some.injEq] at hw; subst hw
    exact ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s ha _ _ => by simpa [Mem.readBytes] using ha⟩
  | n + 1, σ, σ2, a, h, hw => by
    simp only [St.writeOut] at hw
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := outByte_ok hinp h h1
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := writeOut_ok hinp n k1 h2
    refine ⟨m1, k2.trans m2, m3.trans k3, m4.trans k4, m5.trans k5, m6.trans k6, m7.trans k7, m8.trans k8,
      m9.trans k9, m10.trans k10, fun s ha hrom hp => ?_⟩
    obtain ⟨-, -, -, -, -, ⟨tr, htr⟩, -, -⟩ := m2
    have hrom1 : RomOk cfg s0 σ1 := fun x hx => hrom x (by rw [htr]; exact List.mem_append_left _ hx)
    have := m11 _ (k11 s ha hrom1 hp) hrom (hp.congr h k2.1 k9)
    simpa [Mem.readBytes, List.append_assoc] using this

end inv

/-! ## One instruction, from its meaning -/

section sem
variable {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word}

/-- What `Term.sym_ok` says of a term `t`. -/
def SymStmt (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) (t : Term) : Prop :=
  ∀ {σ σ' : St} {y : Sym}, OkInv cfg inp σ → t.sym cfg σ = some (σ', y) →
    OkInv cfg inp σ' ∧ σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → y.val s0 (σ'.b.vals inp) = t.eval s

/-- What `Term.addr_ok` says of an address term `a`: its value is the base's plus the constant. -/
def AddrStmt (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) (a : Term) : Prop :=
  ∀ {σ σ' : St} {y : Sym} {c : Word}, OkInv cfg inp σ → a.addrSym cfg σ = some (σ', y, c) →
    OkInv cfg inp σ' ∧ σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → y.val s0 (σ'.b.vals inp) + c = a.eval s

/-- A load's lifting is its address's (`Term.addrSym`) followed by the read. -/
theorem load_sym (cfg : Cfg) (op : LOp) (a : Term) (σ : St) :
    Term.sym cfg (.load op a) σ = (Term.addrSym cfg a σ).bind fun p =>
      match p.2.1 with
      | .const x =>
        match p.1.bytesAt cfg (x + p.2.2) op.width.bytes with
        | some r => ((r.1.b.shr (8 * r.2.2) r.2.1).bind fun q => q.1.ext op q.2).map fun q => ({ r.1 with b := q.1 }, q.2)
        | none => p.1.portLoad cfg op (.const x) p.2.2
      | y => p.1.portLoad cfg op y p.2.2 := by
  cases a with
  | un f a' => cases f with
    | i op' imm => cases op' <;> simp only [Term.sym, Term.addrSym] <;> rfl
    | _ => simp only [Term.sym, Term.addrSym] <;> rfl
  | _ => simp only [Term.sym, Term.addrSym] <;> rfl

theorem addrSym_cases (cfg : Cfg) (a : Term) (σ : St) :
    (∃ imm a', a = .un (.i .addi imm) a' ∧
      a.addrSym cfg σ = (a'.sym cfg σ).map fun p => (p.1, p.2, imm.signExtend 64)) ∨
    a.addrSym cfg σ = (a.sym cfg σ).map fun p => (p.1, p.2, (0 : Word)) := by
  cases a with
  | un f a' => cases f with
    | i op' imm => cases op' <;> first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr rfl
    | _ => exact .inr rfl
  | _ => exact .inr rfl

theorem addr_of {a : Term} (hs : SymStmt cfg s0 P0 inp a)
    (hsub : ∀ imm a', a = .un (.i .addi imm) a' → SymStmt cfg s0 P0 inp a') : AddrStmt cfg s0 P0 inp a := by
  intro σ σ' y c h ha
  rcases addrSym_cases cfg a σ with ⟨imm, a', rfl, he⟩ | he
  · rw [he] at ha
    obtain ⟨⟨σ1, z⟩, h1, h2⟩ := Option.map_eq_some_iff.1 ha
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨o, g, oz, vz⟩ := hsub imm a' rfl h h1
    exact ⟨o, g, oz, fun s ha hr hp => by rw [vz s ha hr hp]; rfl⟩
  · rw [he] at ha
    obtain ⟨⟨σ1, z⟩, h1, h2⟩ := Option.map_eq_some_iff.1 ha
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨o, g, oz, vz⟩ := hs h h1
    exact ⟨o, g, oz, fun s ha hr hp => by rw [vz s ha hr hp]; exact BitVec.add_zero _⟩

/-- The port's key register holds the address `base + c` (`keyOf` is the identity). -/
theorem portKey_res {b : B} (hl : inp.length = b.nin) {base : Sym} {c : Word} {b' : B} {k : Nat}
    (h : b.portKey base c = some (b', k)) (hb : base.Ok (b.vals inp)) :
    b.Ext b' ∧ k < (b'.vals inp).length ∧ (b'.vals inp).getD k 0 = base.val s0 (b.vals inp) + c := by
  unfold B.portKey at h
  obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 h
  have r := add_res (s0 := s0) hl hp hb trivial
  split at h2
  · rename_i x hx
    obtain ⟨e, lk, vk⟩ := asReg_res (s0 := s0) (r.nin hl) h2 trivial
    refine ⟨r.1.trans e, lk, ?_⟩
    rw [vk]; have := r.2.2; rw [hx] at this; exact this
  · obtain ⟨e, lk, vk⟩ := asReg_res (s0 := s0) (r.nin hl) h2 r.2.1
    exact ⟨r.1.trans e, lk, by rw [vk, r.2.2]; rfl⟩

/-- The merged cell word's register holds `mergeVal` of the cell's word and the stored value. -/
theorem merge_res {b : B} (hl : inp.length = b.nin) {rd : Nat} {v : Sym} {d : Nat} {w : SWidth} {b' : B} {i : Nat}
    (h : b.merge rd v d w = some (b', i)) (hrd : rd < (b.vals inp).length) (hv : v.Ok (b.vals inp)) :
    b.Ext b' ∧ i < (b'.vals inp).length ∧
      (b'.vals inp).getD i 0 = mergeVal ((b.vals inp).getD rd 0) (v.val s0 (b.vals inp)) d w := by
  unfold B.merge at h
  unfold mergeVal
  split at h
  · rename_i hw
    rw [if_pos hw]
    exact asReg_res hl h hv
  · rename_i hw
    rw [if_neg hw]
    dsimp only at h
    obtain ⟨p2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p3, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨p4, h4, h⟩ := Option.bind_eq_some_iff.1 h
    have r1 := andc_res (s0 := s0) hl (~~~(cellMask d w)) (i := rd) (m := ones) ⟨hrd, mask_ones _⟩
    have ov1 := Sym.ok_ext (s0 := s0) r1.1 hv
    have r2 := shl_res (s0 := s0) (r1.nin hl) h2 ov1.1
    have r3 := and_res (s0 := s0) (r2.nin (r1.nin hl)) h3 r2.2.1 trivial
    have o1 := Sym.ok_ext (s0 := s0) (r2.1.trans r3.1) r1.2.1
    have r4 := xor_res (s0 := s0) (r3.nin (r2.nin (r1.nin hl))) h4 o1.1 r3.2.1
    obtain ⟨e, li, vi⟩ := asReg_res (s0 := s0) (r4.nin (r3.nin (r2.nin (r1.nin hl)))) h r4.2.1
    refine ⟨r1.1.trans (r2.1.trans (r3.1.trans (r4.1.trans e))), li, ?_⟩
    rw [vi, r4.2.2, o1.2, r1.2.2, r3.2.2, r2.2.2, ov1.2]; rfl

theorem add_cell (k c : Word) : (k + (c &&& ~~~7)) + BitVec.ofNat 64 (c &&& 7).toNat = k + c := by
  rw [ofNat_toNat64, BitVec.add_assoc, split7]

/-- **A load through the port**: its value is the load from the memory the lifter state describes,
which (log empty, after a flush) is the port's cells, whose word the access reads. -/
theorem portLoad_ok {σ σ' : St} {op : LOp} {base : Sym} {c : Word} {y : Sym} (h : OkInv cfg inp σ)
    (hb : base.Ok (σ.b.vals inp)) (hl : σ.portLoad cfg op base c = some (σ', y)) :
    OkInv cfg inp σ' ∧ σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → PortOk cfg P0 inp σ' →
        y.val s0 (σ'.b.vals inp) = op.load s.mem (base.val s0 (σ.b.vals inp) + c) := by
  unfold St.portLoad at hl
  split at hl
  · rename_i hc
    simp only [St.portReady, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hfl, hlog⟩, hn⟩, hd⟩ := hc
    obtain ⟨⟨b1, k⟩, hk, hl2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨e1, lk, vk⟩ := portKey_res (s0 := s0) h.nin hk hb
    have hl1 : inp.length = b1.nin := by rw [e1.1]; exact h.nin
    have hrdl : cfg.srcs.length + σ.acc.size < (b1.vals inp).length := by
      rw [B.vals_length hl1, e1.1, h.nport]; omega
    obtain ⟨p1, hp1, hl3⟩ := Option.bind_eq_some_iff.1 hl2
    obtain ⟨p2, hp2, he⟩ := Option.map_eq_some_iff.1 hl3
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have r1 := shr_res (s0 := s0) hl1 hp1 (show (Sym.reg (cfg.srcs.length + σ.acc.size) ones).Ok (b1.vals inp) from
      ⟨hrdl, mask_ones _⟩)
    have r2 := ext_res (s0 := s0) (r1.nin hl1) hp2 r1.2.1
    have r := Res.seq r1 r2
    have e := e1.trans r.1
    obtain ⟨u, hu⟩ := e.vals (inp := inp)
    obtain ⟨u1, hu1⟩ := r.1.vals (inp := inp)
    have g : σ.Grow { σ with b := p2.1, acc := σ.acc.push ⟨k, cfg.srcs.length + σ.acc.size, none⟩ } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e, ⟨[], by simp⟩,
        ⟨[⟨k, cfg.srcs.length + σ.acc.size, none⟩], by simp, by simp [hfl]⟩⟩
    have hnew : AccOk cfg (p2.1.vals inp) ⟨k, cfg.srcs.length + σ.acc.size, none⟩ := by
      have : (b1.vals inp).length ≤ (p2.1.vals inp).length := by rw [hu1, List.length_append]; omega
      simp only [AccOk, Option.getD_none]; omega
    refine ⟨g.ok h fun x hx => ?_, g, r.2.1, fun s ha hp => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have := (h.acc x hx).append u; rw [← hu] at this; exact this
      · exact hnew
    · -- the port's memory before the access
      have hmem : s.mem = portMem P0 (σ.acc.toList.map (PA.val (σ.b.vals inp))) := by
        rw [ha.mem, hlog, hfl]; rfl
      have hpre : σ.acc.toList.map (PA.val (p2.1.vals inp)) = σ.acc.toList.map (PA.val (σ.b.vals inp)) := by
        rw [hu, accW_append u h.acc]
      unfold PortOk at hp
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil] at hp
      rw [hpre] at hp
      obtain ⟨-, -, hrd, -⟩ := (PortRun.append.1 hp).2
      simp only [PA.val] at hrd
      have hk2 : (p2.1.vals inp).getD k 0 = base.val s0 (σ.b.vals inp) + (c &&& ~~~7) := by
        rw [hu1, getD_append_lt lk, vk]
      have hr2 : (p2.1.vals inp).getD (cfg.srcs.length + σ.acc.size) 0 =
          (b1.vals inp).getD (cfg.srcs.length + σ.acc.size) 0 := by rw [hu1, getD_append_lt hrdl]
      rw [hk2, hr2] at hrd
      rw [r2.2.2, r1.2.2, ← add_cell (base.val s0 (σ.b.vals inp)) c]
      show op.ext ((b1.vals inp).getD _ 0 >>> _) = _
      rw [hrd, hmem]
      refine (load_of_bytes op _ _ _ _ fun i hi => ?_).symm
      rw [byte_read64 _ _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  · simp at hl

/-- **A store through the port**: the access writes the cell with the store's bytes merged in, so
the port's cells after it are the memory after the store (`write64_merge`). -/
theorem portStore_ok {σ σ1 : St} {base : Sym} {c : Word} {w : SWidth} {v : Sym} (h : OkInv cfg inp σ)
    (hb : base.Ok (σ.b.vals inp)) (hv : v.Ok (σ.b.vals inp)) (hs : σ.portStore cfg base c w v = some σ1) :
    OkInv cfg inp σ1 ∧ St.Le cfg σ σ1 ∧ σ1 = { σ with b := σ1.b, acc := σ1.acc } ∧ σ.b.Ext σ1.b ∧ σ.log = [] ∧
      ∀ s, Agrees s0 P0 inp σ s → PortOk cfg P0 inp σ1 →
        baseMem s0 P0 inp σ1 = w.store s.mem (base.val s0 (σ.b.vals inp) + c) (v.val s0 (σ.b.vals inp)) := by
  unfold St.portStore at hs
  split at hs
  · rename_i hc
    simp only [St.portReady, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hfl, hlog⟩, hn⟩, hd⟩ := hc
    obtain ⟨⟨b1, k⟩, hk, hs2⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨e1, lk, vk⟩ := portKey_res (s0 := s0) h.nin hk hb
    have hl1 : inp.length = b1.nin := by rw [e1.1]; exact h.nin
    have hrdl : cfg.srcs.length + σ.acc.size < (b1.vals inp).length := by
      rw [B.vals_length hl1, e1.1, h.nport]; omega
    obtain ⟨⟨b2, wi⟩, hm, he⟩ := Option.map_eq_some_iff.1 hs2
    subst he
    have ov := Sym.ok_ext (s0 := s0) e1 hv
    obtain ⟨e2, lw, vw⟩ := merge_res (s0 := s0) hl1 hm hrdl ov.1
    have e := e1.trans e2
    obtain ⟨u, hu⟩ := e.vals (inp := inp)
    obtain ⟨u2, hu2⟩ := e2.vals (inp := inp)
    have h' := h.ext e
    have hnew : AccOk cfg (b2.vals inp) ⟨k, cfg.srcs.length + σ.acc.size, some wi⟩ := by
      have : (b1.vals inp).length ≤ (b2.vals inp).length := by rw [hu2, List.length_append]; omega
      simp only [AccOk, Option.getD_some]; omega
    refine ⟨⟨h'.nin, h'.regs, h'.log, h'.out, h'.conds, h'.pend, h'.nport, fun x hx => ?_,
      fun hf => (by rw [hfl] at hf; cases hf), fun _ => h.carry hfl⟩,
      ⟨e, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq rfl, ⟨[], by simp⟩,
        ⟨[⟨k, cfg.srcs.length + σ.acc.size, some wi⟩], by simp⟩, id⟩, rfl, e, hlog, fun s ha hp => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have := (h.acc x hx).append u; rw [← hu] at this; exact this
      · exact hnew
    · have hmem : s.mem = portMem P0 (σ.acc.toList.map (PA.val (σ.b.vals inp))) := by
        rw [ha.mem, hlog, hfl]; rfl
      have hpre : σ.acc.toList.map (PA.val (b2.vals inp)) = σ.acc.toList.map (PA.val (σ.b.vals inp)) := by
        rw [hu, accW_append u h.acc]
      unfold PortOk at hp
      show (if σ.flushed then portMem P0 ((σ.acc.push _).toList.map (PA.val (b2.vals inp))) else s0.mem) = _
      rw [if_pos hfl]
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil] at hp ⊢
      rw [hpre] at hp ⊢
      obtain ⟨-, -, hrd, -⟩ := (PortRun.append.1 hp).2
      simp only [PA.val, Option.getD_some] at hrd ⊢
      have hk2 : (b2.vals inp).getD k 0 = base.val s0 (σ.b.vals inp) + (c &&& ~~~7) := by
        rw [hu2, getD_append_lt lk, vk]
      have hr2 : (b2.vals inp).getD (cfg.srcs.length + σ.acc.size) 0 =
          (b1.vals inp).getD (cfg.srcs.length + σ.acc.size) 0 := by rw [hu2, getD_append_lt hrdl]
      rw [hk2, hr2] at hrd
      rw [portMem_append, hk2, vw, hrd, ← hmem, ov.2]
      show s.mem.write64 _ (mergeVal (s.mem.read64 _) _ _ _) = _
      rw [write64_merge _ _ _ _ _ (by have := and7_lt c; omega), add_cell]
  · simp at hs

/-- A load at an address the lifter reads as a base and a constant: through the stores and the
read-only bytes when the base is a constant and `St.bytesAt` takes it, else through the port. -/
theorem load_ok (hinp : Entry cfg s0 P0 inp) (op : LOp) (a : Term) (hA : AddrStmt cfg s0 P0 inp a) {σ σ' : St}
    {y : Sym} (h : OkInv cfg inp σ) (ht : (Term.load op a).sym cfg σ = some (σ', y)) :
    OkInv cfg inp σ' ∧ σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' →
        y.val s0 (σ'.b.vals inp) = (Term.load op a).eval s := by
  rw [load_sym] at ht
  obtain ⟨⟨σ1, x, c⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨ok1, g1, ox, vx⟩ := hA h h1
  dsimp only at h2
  have hport : ∀ {base : Sym}, base.Ok (σ1.b.vals inp) →
      (∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ1 → PortOk cfg P0 inp σ1 →
        base.val s0 (σ1.b.vals inp) + c = a.eval s) → σ1.portLoad cfg op base c = some (σ', y) →
      OkInv cfg inp σ' ∧ σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
        ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' →
          y.val s0 (σ'.b.vals inp) = (Term.load op a).eval s := by
    intro base hb hv hl
    obtain ⟨o2, g2, oy, vy⟩ := portLoad_ok (s0 := s0) (P0 := P0) ok1 hb hl
    refine ⟨o2, g1.trans g2, oy, fun s ha hrom hp => ?_⟩
    have hp1 := PortOk.of_le ok1 g2.le hp
    rw [vy s (g1.agrees ha h hp1) hp, hv s ha (g2.romOk hrom) hp1]; rfl
  split at h2
  · rename_i xc
    split at h2
    · rename_i r hr
      obtain ⟨σ2, yy, d⟩ := r
      obtain ⟨o2, g2, acc2, oyy, hload⟩ := bytesAt_ok hinp ok1 (bytes_le8 _) hr
      obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h2
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨p1, hp1, hp2⟩ := Option.bind_eq_some_iff.1 hq
      have r1 := shr_res (s0 := s0) o2.nin hp1 oyy
      have r2 := ext_res (s0 := s0) (r1.nin o2.nin) hp2 r1.2.1
      rw [r1.2.2] at r2
      have rr := Res.seq r1 r2
      have g3 : σ2.Grow { σ2 with b := q.1 } := St.Grow.withB rr.1
      refine ⟨o2.ext rr.1, g1.trans (g2.trans g3), rr.2.1, fun s ha hrom hp => ?_⟩
      have hp2' := PortOk.of_le o2 g3.le hp
      have hp1' := PortOk.of_le ok1 g2.le hp2'
      have hrom2 := g3.romOk hrom
      have a1 := g1.agrees ha h hp1'
      have hl := hload s a1 hrom2 hp1' op rfl
      have hvx := vx s ha (g2.romOk hrom2) hp1'
      simp only [Sym.val] at hvx
      show _ = op.load s.mem (a.eval s)
      rw [← hvx, hl]
      exact rr.2.2
    · exact hport (base := .const xc) trivial vx h2
  · exact hport ox vx h2

/-- **A term's value in the lifter is the machine's.** For every term, from a lifter state with
its invariant: if `Term.sym` gives a state and a value, the state only grew (ops, read-only reads,
port reads), the value names a register of the program, and at every machine state the lifter's
state describes, with the read-only bytes the entry memory's and the accesses running against the
port memory, the value is the term's at that state. By induction on the term, from the operators'
laws (`Op1.sym_res`, `Op2.sym_res`), the memory's (`bytesAt_ok`) and the port's (`portLoad_ok`). -/
theorem Term.sym_ok (hinp : Entry cfg s0 P0 inp) : ∀ (t : Term) {σ σ' : St} {y : Sym},
    OkInv cfg inp σ → t.sym cfg σ = some (σ', y) → OkInv cfg inp σ' ∧ σ.Grow σ' ∧ y.Ok (σ'.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → y.val s0 (σ'.b.vals inp) = t.eval s
  | .reg r, σ, σ', y, h, ht => by
    simp only [Term.sym, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨h, St.Grow.refl _, h.regs r, fun s ha _ _ => (ha.regs r).symm⟩
  | .pc, σ, σ', y, h, ht => by
    simp only [Term.sym, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨h, St.Grow.refl _, trivial, fun s ha _ _ => ha.pc.symm⟩
  | .imm c, σ, σ', y, h, ht => by
    simp only [Term.sym, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨h, St.Grow.refl _, trivial, fun _ _ _ _ => rfl⟩
  | .un f a, σ, σ', y, h, ht => by
    simp only [Term.sym] at ht
    obtain ⟨⟨σ1, x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨ok1, g1, ox, vx⟩ := Term.sym_ok hinp a h h1
    dsimp only at h2
    split at h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      refine ⟨ok1, g1, trivial, fun s ha hrom hp => ?_⟩
      have := vx s ha hrom hp
      simp only [Sym.val] at this ⊢
      rw [this]; rfl
    · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h2
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have r := Op1.sym_res (s0 := s0) ok1.nin hq ox
      have g2 : σ1.Grow { σ1 with b := q.1 } := St.Grow.withB r.1
      refine ⟨ok1.ext r.1, g1.trans g2, r.2.1, fun s ha hrom hp => ?_⟩
      rw [r.2.2, vx s ha (g2.romOk hrom) (PortOk.of_le ok1 g2.le hp)]
      rfl
  | .bin f a c, σ, σ', y, h, ht => by
    simp only [Term.sym] at ht
    obtain ⟨⟨σ1, x⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨⟨σ2, z⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨ok1, g1, ox, vx⟩ := Term.sym_ok hinp a h h1
    obtain ⟨ok2, g2, oz, vz⟩ := Term.sym_ok hinp c ok1 h3
    obtain ⟨ox2, ex2⟩ := Sym.ok_ext (s0 := s0) g2.ext ox
    dsimp only at h4
    split at h4
    · simp only [Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine ⟨ok2, g1.trans g2, trivial, fun s ha hrom hp => ?_⟩
      have hp1 := PortOk.of_le ok1 g2.le hp
      have e1 := vx s ha (g2.romOk hrom) hp1
      have e2 := vz s (g1.agrees ha h hp1) hrom hp
      simp only [Sym.val] at e1 e2 ⊢
      rw [e1, e2]; rfl
    · obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h4
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have r := Op2.sym_res (s0 := s0) ok2.nin hq ox2 oz
      have g3 : σ2.Grow { σ2 with b := q.1 } := St.Grow.withB r.1
      refine ⟨ok2.ext r.1, g1.trans (g2.trans g3), r.2.1, fun s ha hrom hp => ?_⟩
      have hrom2 := g3.romOk hrom
      have hp2 := PortOk.of_le ok2 g3.le hp
      have hp1 := PortOk.of_le ok1 g2.le hp2
      rw [r.2.2, ex2, vx s ha (g2.romOk hrom2) hp1, vz s (g1.agrees ha h hp1) hrom2 hp2]
      rfl
  | .load op (.un f a'), σ, σ', y, h, ht =>
    load_ok hinp op _ (addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp (.un f a') h ht) (fun imm a'' he => by
      have e : a'' = a' := (Term.un.inj he).2.symm
      rw [e]; intro σ σ' y h ht; exact Term.sym_ok hinp a' h ht)) h ht
  | .load op (.reg r), σ, σ', y, h, ht =>
    load_ok hinp op _ (addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp (.reg r) h ht) (fun _ _ he => by cases he)) h ht
  | .load op .pc, σ, σ', y, h, ht =>
    load_ok hinp op _ (addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp .pc h ht) (fun _ _ he => by cases he)) h ht
  | .load op (.imm c), σ, σ', y, h, ht =>
    load_ok hinp op _ (addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp (.imm c) h ht) (fun _ _ he => by cases he)) h ht
  | .load op (.bin f a c), σ, σ', y, h, ht =>
    load_ok hinp op _ (addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp (.bin f a c) h ht) (fun _ _ he => by cases he)) h ht
  | .load op (.load op' a), σ, σ', y, h, ht =>
    load_ok hinp op _ (addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp (.load op' a) h ht) (fun _ _ he => by cases he)) h ht

/-- An address term's value is its base's plus its constant (`Term.addrSym`). -/
theorem Term.addr_ok (hinp : Entry cfg s0 P0 inp) (a : Term) : AddrStmt cfg s0 P0 inp a :=
  addr_of (by intro σ σ' y h ht; exact Term.sym_ok hinp a h ht)
    (fun _ a' _ => by intro σ σ' y h ht; exact Term.sym_ok hinp a' h ht)

end sem

section sem
variable {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word}

/-- What a meaning's written value is worth at a machine state: the same register, the term's
value. -/
def WriteOk (s0 : State) (vs : List Word) (s : State) : Option (Reg × Term) → Option (Reg × Sym) → Prop
  | some (rd, t), some (rd', y) => rd' = rd ∧ y.val s0 vs = t.eval s
  | none, none => True
  | _, _ => False

/-- What a meaning's store is worth at a machine state: a record of the store's address, width and
value, or a port store whose base and constant make the address. -/
def StoreOk (s0 : State) (vs : List Word) (s : State) : Option (SWidth × Term × Term) → SEff → Prop
  | some (wd, a, v), .record r => r.a = a.eval s ∧ r.w = wd ∧ r.y.val s0 vs = v.eval s
  | some (wd, a, v), .port base c w y => base.val s0 vs + c = a.eval s ∧ w = wd ∧ y.val s0 vs = v.eval s
  | none, .none => True
  | _, _ => False

/-- The store's symbols name registers of the program. -/
def SEff.Ok (vs : List Word) : SEff → Prop
  | .none => True
  | .record r => r.y.Ok vs
  | .port base _ _ v => base.Ok vs ∧ v.Ok vs

theorem WriteOk.ext {vs vs' : List Word} {s : State} {mw : Option (Reg × Term)} {w : Option (Reg × Sym)}
    (hv : ∀ rd y, w = some (rd, y) → y.val s0 vs' = y.val s0 vs) (h : WriteOk s0 vs s mw w) :
    WriteOk s0 vs' s mw w := by
  rcases mw with _ | ⟨rd, t⟩ <;> rcases w with _ | ⟨rd', y⟩ <;> simp only [WriteOk] at h ⊢
  · exact ⟨h.1, by rw [hv rd' y rfl]; exact h.2⟩

theorem SEff.Ok.ext {b b' : B} (he : b.Ext b') {e : SEff} (h : e.Ok (b.vals inp)) :
    e.Ok (b'.vals inp) ∧ ∀ {s : State} {ms : Option (SWidth × Term × Term)},
      StoreOk s0 (b.vals inp) s ms e → StoreOk s0 (b'.vals inp) s ms e := by
  cases e with
  | none => exact ⟨trivial, fun {s ms} hs => by rcases ms with _ | ⟨wd, a, v'⟩ <;> simp only [StoreOk] at hs ⊢⟩
  | record r =>
    obtain ⟨o, v⟩ := Sym.ok_ext (s0 := s0) he (show r.y.Ok (b.vals inp) from h)
    refine ⟨o, fun {s ms} hs => ?_⟩
    rcases ms with _ | ⟨wd, a, v'⟩ <;> simp only [StoreOk] at hs ⊢
    exact ⟨hs.1, hs.2.1, by rw [v]; exact hs.2.2⟩
  | port base c w v =>
    obtain ⟨ob, vb⟩ := Sym.ok_ext (s0 := s0) he (show base.Ok (b.vals inp) from h.1)
    obtain ⟨ov, vv⟩ := Sym.ok_ext (s0 := s0) he (show v.Ok (b.vals inp) from h.2)
    refine ⟨⟨ob, ov⟩, fun {s ms} hs => ?_⟩
    rcases ms with _ | ⟨wd, a, v'⟩ <;> simp only [StoreOk] at hs ⊢
    exact ⟨by rw [vb]; exact hs.1, hs.2.1, by rw [vv]; exact hs.2.2⟩

/-- **A meaning's written value and store, in the lifter.** -/
theorem effects_ok (hinp : Entry cfg s0 P0 inp) {m : Sem} {σ σ1 : St}
    {w : Option (Reg × Sym)} {e : SEff} (h : OkInv cfg inp σ) (he : σ.effects cfg m = some (σ1, w, e)) :
    OkInv cfg inp σ1 ∧ σ.Grow σ1 ∧ (∀ rd y, w = some (rd, y) → y.Ok (σ1.b.vals inp)) ∧ e.Ok (σ1.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ1 → PortOk cfg P0 inp σ1 →
        WriteOk s0 (σ1.b.vals inp) s m.write w ∧ StoreOk s0 (σ1.b.vals inp) s m.store e := by
  unfold St.effects at he
  obtain ⟨⟨σa, wa⟩, hwa, he2⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨⟨σb, rb⟩, hsb, hp⟩ := Option.map_eq_some_iff.1 he2
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl⟩ := hp
  -- the written value
  have hw : OkInv cfg inp σa ∧ σ.Grow σa ∧ (∀ rd y, wa = some (rd, y) → y.Ok (σa.b.vals inp)) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σa → PortOk cfg P0 inp σa → WriteOk s0 (σa.b.vals inp) s m.write wa := by
    unfold St.writeSym at hwa
    rcases hmw : m.write with _ | ⟨rd, t⟩ <;> simp only [hmw] at hwa
    · simp only [Option.some.injEq, Prod.mk.injEq] at hwa
      obtain ⟨rfl, rfl⟩ := hwa
      exact ⟨h, St.Grow.refl _, fun _ _ h => absurd h (by simp), fun _ _ _ _ => trivial⟩
    · obtain ⟨⟨σt, y⟩, ht, hp⟩ := Option.map_eq_some_iff.1 hwa
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨o, g, oy, vy⟩ := Term.sym_ok hinp t h ht
      refine ⟨o, g, fun rd' y' hy => ?_, fun s ha hrom hp => ⟨rfl, vy s ha hrom hp⟩⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      exact oy
  obtain ⟨oka, ga, oa, va⟩ := hw
  unfold St.storeSym at hsb
  rcases hms : m.store with _ | ⟨wd, a, v⟩ <;> simp only [hms] at hsb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsb
    obtain ⟨rfl, rfl⟩ := hsb
    exact ⟨oka, ga, oa, trivial, fun s ha hrom hp => ⟨va s ha hrom hp, trivial⟩⟩
  · obtain ⟨⟨σc, x, c⟩, hx, he3⟩ := Option.bind_eq_some_iff.1 hsb
    obtain ⟨okc, gc, ox, vx⟩ := Term.addr_ok hinp a oka hx
    dsimp only at he3
    -- the stored value, after the address
    have fin : ∀ {σd : St} {z : Sym} {e : SEff}, v.sym cfg σc = some (σd, z) →
        (∀ vs, x.Ok vs → z.Ok vs → e.Ok vs) →
        (∀ s vs, x.val s0 vs + c = a.eval s → z.val s0 vs = v.eval s → StoreOk s0 vs s (some (wd, a, v)) e) →
        OkInv cfg inp σd ∧ σ.Grow σd ∧ (∀ rd y, wa = some (rd, y) → y.Ok (σd.b.vals inp)) ∧ e.Ok (σd.b.vals inp) ∧
          ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σd → PortOk cfg P0 inp σd →
            WriteOk s0 (σd.b.vals inp) s m.write wa ∧ StoreOk s0 (σd.b.vals inp) s (some (wd, a, v)) e := by
      intro σd z e hz hok hst
      obtain ⟨okd, gd, oz, vz⟩ := Term.sym_ok hinp v okc hz
      have gcd := gc.trans gd
      obtain ⟨ox', ex'⟩ := Sym.ok_ext (s0 := s0) gd.ext ox
      refine ⟨okd, ga.trans gcd, fun rd y hy => (Sym.ok_ext (s0 := s0) gcd.ext (oa rd y hy)).1, hok _ ox' oz,
        fun s ha hrom hp => ?_⟩
      have hpc := PortOk.of_le okc gd.le hp
      have hpa := PortOk.of_le oka gc.le hpc
      have hromc := gd.romOk hrom
      have aa := ga.agrees ha h hpa
      refine ⟨WriteOk.ext (fun rd y hy => (Sym.ok_ext (s0 := s0) gcd.ext (oa rd y hy)).2)
        (va s ha (gc.romOk hromc) hpa), hst s _ ?_ (vz s (gc.agrees aa oka hpc) hrom hp)⟩
      rw [ex']; exact vx s aa hromc hpc
    split at he3
    · obtain ⟨⟨σd, z⟩, hz, hp⟩ := Option.map_eq_some_iff.1 he3
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact fin hz (fun _ _ oz => oz) (fun s vs hx hz => ⟨by simpa [Sym.val] using hx, rfl, hz⟩)
    · obtain ⟨⟨σd, z⟩, hz, hp⟩ := Option.map_eq_some_iff.1 he3
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact fin hz (fun _ ox oz => ⟨ox, oz⟩) (fun s vs hx hz => ⟨hx, rfl, hz⟩)

theorem Sem.apply_pc (m : Sem) (s : State) : (m.apply s).pc = s.pc := by
  unfold Sem.apply
  split <;> split <;> simp only [State.setReg] <;> (try split) <;> rfl

theorem Sem.apply_status (m : Sem) (s : State) : (m.apply s).status = s.status := by
  unfold Sem.apply
  split <;> split <;> simp only [State.setReg] <;> (try split) <;> rfl

/-- The memory after a meaning's store, every term read at the entry state `s`. -/
def _root_.RvLift.Isa.Sem.memAfter (m : Sem) (s : State) : Mem :=
  match m.store with
  | some (w, a, v) => w.store s.mem (a.eval s) (v.eval s)
  | none => s.mem

theorem Sem.apply_mem (m : Sem) (s : State) : (m.apply s).mem = m.memAfter s := by
  unfold Sem.apply Sem.memAfter
  dsimp only
  rcases hs : m.store with _ | ⟨w, a, v⟩ <;> rcases hw : m.write with _ | ⟨rd, t⟩ <;>
    simp only [setReg_mem]

theorem storeMem_snoc {α : Type} (m : Mem) (val : α → Word) (l : List (Rec α)) (r : Rec α) :
    storeMem m val (l.filter (fun r' => !r'.within r) ++ [r]) = r.w.store (storeMem m val l) r.a (val r.y) := by
  rw [storeMem_drop, storeMem_append]
  rfl

/-- Agreement at a state whose memory is replaced by the one the new lifter state describes. -/
theorem Agrees.reMem {σ σ' : St} {s : State} (ha : Agrees s0 P0 inp σ s) (h : OkInv cfg inp σ)
    (he : σ.b.Ext σ'.b) (hpc : σ'.pc = σ.pc) (hregs : σ'.regs = σ.regs) (hout : σ'.out = σ.out) :
    Agrees s0 P0 inp σ' { s with mem := storeMem (baseMem s0 P0 inp σ') (Sym.val s0 (σ'.b.vals inp)) σ'.log } := by
  obtain ⟨t, ht⟩ := he.vals (inp := inp)
  refine ⟨ha.running, by rw [hpc]; exact ha.pc, fun r => ?_, rfl, ha.input, ?_⟩
  · show s.reg r = _
    rw [ha.regs r, show σ'.rd r = σ.rd r by simp only [St.rd, hregs], ht, (Sym.ok_append t (h.regs r)).2]
  · show s.output = _
    rw [ha.output, hout, ht]; congr 1; apply List.map_congr_left; intro y hy; rw [(Sym.ok_append t (h.out y hy)).2]

/-- **Making the store** (`St.storeAct`): a record is kept for the log, a port store is its access
now. Afterwards the lifter state describes the memory after the store once the record is logged. -/
theorem storeAct_ok {σ σ1 : St} {e : SEff} {r : Option (Rec Sym)} (h : OkInv cfg inp σ) (he : e.Ok (σ.b.vals inp))
    (hs : σ.storeAct cfg e = some (σ1, r)) :
    OkInv cfg inp σ1 ∧ St.Le cfg σ σ1 ∧ σ1.pcs = σ.pcs ∧ σ1.pc = σ.pc ∧ σ1.conds = σ.conds ∧ σ1.roms = σ.roms ∧
      σ1.regs = σ.regs ∧ σ1.out = σ.out ∧ σ.b.Ext σ1.b ∧ (∀ r0, r = some r0 → r0.y.Ok (σ1.b.vals inp)) ∧
      ∀ (m : Sem) (s : State), Agrees s0 P0 inp σ s → PortOk cfg P0 inp σ1 → StoreOk s0 (σ.b.vals inp) s m.store e →
        Agrees s0 P0 inp σ1 { s with mem := storeMem (baseMem s0 P0 inp σ1) (Sym.val s0 (σ1.b.vals inp)) σ1.log } ∧
        m.memAfter s = storeMem (baseMem s0 P0 inp σ1) (Sym.val s0 (σ1.b.vals inp)) (σ1.storeRec r).log := by
  cases e with
  | none =>
    simp only [St.storeAct, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, rfl, rfl, B.Ext.refl _, fun _ h => (by cases h),
      fun m s ha _ hst => ⟨ha.reMem h (B.Ext.refl _) rfl rfl rfl, ?_⟩⟩
    rcases hms : m.store with _ | ⟨wd, a, v⟩ <;> rw [hms] at hst <;> simp only [StoreOk] at hst
    simp only [Sem.memAfter, hms, St.storeRec]; exact ha.base
  | record r0 =>
    simp only [St.storeAct, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, rfl, rfl, B.Ext.refl _, fun r' hr => ?_,
      fun m s ha _ hst => ⟨ha.reMem h (B.Ext.refl _) rfl rfl rfl, ?_⟩⟩
    · simp only [Option.some.injEq] at hr; subst hr; exact he
    · rcases hms : m.store with _ | ⟨wd, a, v⟩ <;> rw [hms] at hst <;> simp only [StoreOk] at hst
      obtain ⟨ha1, hw1, hv1⟩ := hst
      simp only [Sem.memAfter, hms, St.storeRec]
      rw [storeMem_snoc, ← ha.base, ha1, hw1, hv1]
  | port base c w v =>
    simp only [St.storeAct] at hs
    obtain ⟨σ2, hps, he2⟩ := Option.map_eq_some_iff.1 hs
    simp only [Prod.mk.injEq] at he2
    obtain ⟨rfl, rfl⟩ := he2
    obtain ⟨p1, p2, p3, p4, hlog, p6⟩ := portStore_ok (s0 := s0) (P0 := P0) h he.1 he.2 hps
    refine ⟨p1, p2, by rw [p3], by rw [p3], by rw [p3], by rw [p3], by rw [p3], by rw [p3], p4, fun _ h => (by cases h),
      fun m s ha hp hst => ⟨ha.reMem h p4 (by rw [p3]) (by rw [p3]) (by rw [p3]), ?_⟩⟩
    rcases hms : m.store with _ | ⟨wd, a, v'⟩ <;> rw [hms] at hst <;> simp only [StoreOk] at hst
    obtain ⟨ha1, hw1, hv1⟩ := hst
    have hl2 : σ2.log = [] := by rw [p3]; exact hlog
    simp only [Sem.memAfter, hms, St.storeRec, hl2]
    rw [show storeMem (baseMem s0 P0 inp σ2) (Sym.val s0 (σ2.b.vals inp)) [] = baseMem s0 P0 inp σ2 from rfl,
      p6 s ha hp, ha1, hw1, hv1]

/-- The written value and the store record name registers of the program. -/
def EffOk (vs : List Word) (w : Option (Reg × Sym)) (r : Option (Rec Sym)) : Prop :=
  (∀ rd y, w = some (rd, y) → y.Ok vs) ∧ ∀ r', r = some r' → r'.y.Ok vs

/-- **Committing a meaning's effects** keeps the invariant, and the committed state describes the
machine state the meaning's store and write give, at the new pc. -/
theorem commit_ok {σ : St} {w : Option (Reg × Sym)} {r : Option (Rec Sym)} {pc' : Word}
    (h : OkInv cfg inp σ) (he : EffOk (σ.b.vals inp) w r) :
    OkInv cfg inp (σ.commit w r pc') ∧ St.Le cfg σ (σ.commit w r pc') ∧ (σ.commit w r pc').pcs = σ.pcs ∧
      (σ.commit w r pc').b = σ.b ∧ (σ.commit w r pc').conds = σ.conds ∧ (σ.commit w r pc').pc = pc' ∧
      (σ.commit w r pc').roms = σ.roms ∧
      ∀ (m : Sem) (s : State) (M : Mem), Agrees s0 P0 inp σ { s with mem := M } →
        WriteOk s0 (σ.b.vals inp) s m.write w →
        m.memAfter s = storeMem (baseMem s0 P0 inp σ) (Sym.val s0 (σ.b.vals inp)) (σ.storeRec r).log →
        Agrees s0 P0 inp (σ.commit w r pc') ((m.apply s).setPc pc') := by
  -- the state after the store
  have hS : (σ.storeRec r).b = σ.b ∧ (σ.storeRec r).regs = σ.regs ∧ (σ.storeRec r).out = σ.out ∧
      (σ.storeRec r).conds = σ.conds ∧ (σ.storeRec r).pend = σ.pend ∧ (σ.storeRec r).pcs = σ.pcs ∧
      (σ.storeRec r).roms = σ.roms ∧ (σ.storeRec r).acc = σ.acc ∧ (σ.storeRec r).flushed = σ.flushed := by
    cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hb1, hregs1, ho1, hc1, hp1, hpcs1, hr1, ha1, hf1⟩ := hS
  have hrd1 : ∀ r', (σ.storeRec r).rd r' = σ.rd r' := fun r' => by simp only [St.rd, hregs1]
  have hlog1 : (∀ e ∈ (σ.storeRec r).log, e.y.Ok (σ.b.vals inp)) ∧ LogLe cfg σ.log (σ.storeRec r).log σ.flushed := by
    cases r with
    | none => exact ⟨h.log, LogLe.of_eq rfl⟩
    | some r0 =>
      refine ⟨fun e he' => ?_, fun r' hr' => .inl ?_⟩
      · rcases List.mem_append.1 he' with he' | he'
        · exact h.log e (List.mem_filter.1 he').1
        · rw [List.mem_singleton.1 he']; exact he.2 r0 rfl
      · by_cases hw : r'.within r0 = true
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
        · exact ⟨r', List.mem_append_left _ (List.mem_filter.2 ⟨hr', by simpa using hw⟩), within_refl r'⟩
  -- the registers after the write
  have hrd : ∀ r', (σ.commit w r pc').rd r' = match w with
      | some (rd, y) => if r' = rd ∧ r' ≠ 0 then y else σ.rd r'
      | none => σ.rd r' := by
    intro r'
    cases w with
    | none => exact hrd1 r'
    | some p =>
      obtain ⟨rd, y⟩ := p
      have := St.set_rd (σ.storeRec r) rd y r'
      simp only [St.commit, St.rd] at this ⊢
      rw [this]
      split
      · rfl
      · exact hrd1 r'
  have hfields : (σ.commit w r pc').b = σ.b ∧ (σ.commit w r pc').log = (σ.storeRec r).log ∧
      (σ.commit w r pc').out = σ.out ∧ (σ.commit w r pc').conds = σ.conds ∧
      (σ.commit w r pc').pend = σ.pend ∧ (σ.commit w r pc').pcs = σ.pcs ∧
      (σ.commit w r pc').roms = σ.roms ∧ (σ.commit w r pc').pc = pc' ∧
      (σ.commit w r pc').acc = σ.acc ∧ (σ.commit w r pc').flushed = σ.flushed := by
    cases w with
    | none => exact ⟨hb1, rfl, ho1, hc1, hp1, hpcs1, hr1, rfl, ha1, hf1⟩
    | some p =>
      obtain ⟨rd, y⟩ := p
      simp only [St.commit, St.set]
      split <;> refine ⟨hb1, rfl, ho1, hc1, hp1, hpcs1, hr1, ?_, ha1, hf1⟩ <;> trivial
  obtain ⟨fb, flog, fout, fconds, fpend, fpcs, froms, fpc, facc, ffl⟩ := hfields
  refine ⟨⟨by rw [fb]; exact h.nin, fun r' => ?_, by rw [flog, fb]; exact hlog1.1, by rw [fout, fb]; exact h.out,
    by rw [fconds, fb]; exact h.conds, by rw [fpend, fb]; exact h.pend, by rw [fb]; exact h.nport,
    by rw [facc, fb]; exact h.acc, by rw [facc, ffl]; exact h.unflushed, by rw [ffl]; exact h.carry⟩,
    ⟨by rw [fb]; exact B.Ext.refl _, ⟨[], by rw [fconds]; simp⟩, ⟨[], by rw [fpcs]; simp⟩,
      ⟨[], by rw [fpend]; simp⟩, by rw [flog, ffl]; exact hlog1.2, ⟨[], by rw [froms]; simp⟩,
      ⟨[], by rw [facc]; simp⟩, fun hf => by rw [ffl]; exact hf⟩,
    fpcs, fb, fconds, fpc, froms, fun m s M ha hw hmem => ?_⟩
  · rw [hrd r', fb]
    cases w with
    | none => exact h.regs r'
    | some p =>
      obtain ⟨rd, y⟩ := p
      dsimp only
      split
      · exact he.1 rd y rfl
      · exact h.regs r'
  · have hst := Sem.apply_status m s
    have hfr := m.apply_frame s
    refine ⟨by simp only [State.setPc]; rw [hst]; exact ha.running, fpc.symm ▸ rfl,
      fun r' => ?_, ?_, ?_, ?_⟩
    · -- registers
      show (m.apply s).reg r' = _
      rw [hrd r', fb]
      unfold Sem.apply
      rcases hmw : m.write with _ | ⟨rd, t⟩ <;> rcases w with _ | ⟨rd', y⟩ <;>
        simp only [WriteOk, hmw] at hw ⊢
      · split <;> exact ha.regs r'
      · obtain ⟨rfl, hv⟩ := hw
        rw [reg_setReg]
        split
        · exact hv.symm
        · split <;> exact ha.regs r'
    · -- memory
      show (m.apply s).mem = _
      rw [flog, fb, facc, ffl, Sem.apply_mem]
      exact hmem
    · show (m.apply s).input = _
      rw [hfr.2.2.1]; exact ha.input
    · show (m.apply s).output = _
      rw [hfr.2.2.2, fout, fb]; exact ha.output

/-- Making the store, then committing: the invariant is kept, and the committed state describes
the meaning's store and write at the new pc. -/
theorem actCommit_ok {σ1 σ2 : St} {m : Sem} {w : Option (Reg × Sym)} {e : SEff} {r : Option (Rec Sym)} {pc' : Word}
    (h : OkInv cfg inp σ1) (hw : ∀ rd y, w = some (rd, y) → y.Ok (σ1.b.vals inp)) (he : e.Ok (σ1.b.vals inp))
    (hs : σ1.storeAct cfg e = some (σ2, r)) :
    OkInv cfg inp σ2 ∧ St.Le cfg σ1 σ2 ∧ σ2.conds = σ1.conds ∧ σ1.b.Ext σ2.b ∧
      OkInv cfg inp (σ2.commit w r pc') ∧ St.Le cfg σ2 (σ2.commit w r pc') ∧ (σ2.commit w r pc').pcs = σ1.pcs ∧
      (σ2.commit w r pc').b = σ2.b ∧ (σ2.commit w r pc').conds = σ2.conds ∧ (σ2.commit w r pc').pc = pc' ∧
      (σ2.commit w r pc').roms = σ1.roms ∧
      ∀ s, Agrees s0 P0 inp σ1 s → PortOk cfg P0 inp σ2 → WriteOk s0 (σ1.b.vals inp) s m.write w →
        StoreOk s0 (σ1.b.vals inp) s m.store e → Agrees s0 P0 inp (σ2.commit w r pc') ((m.apply s).setPc pc') := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := storeAct_ok (s0 := s0) (P0 := P0) h he hs
  have eok : EffOk (σ2.b.vals inp) w r := ⟨fun rd y hy => (Sym.ok_ext (s0 := s0) a9 (hw rd y hy)).1, a10⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := commit_ok (s0 := s0) (P0 := P0) (pc' := pc') a1 eok
  refine ⟨a1, a2, a5, a9, c1, c2, c3.trans a3, c4, c5, c6, c7.trans a6, fun s ha hp hwo hst => ?_⟩
  obtain ⟨b1, b2⟩ := a11 m s ha hp hst
  exact c8 m s _ b1 (WriteOk.ext (fun rd y hy => (Sym.ok_ext (s0 := s0) a9 (hw rd y hy)).2) hwo) b2

/-- The environment call, in the lifter (`St.liftEcall`): a marker or a `write` of constant
arguments. -/
theorem liftEcall_ok (hinp : Entry cfg s0 P0 inp) {len : Word} {σ σ' : St} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : σ.liftEcall cfg dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 P0 inp σ s → FetchedLen s .ecall len → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' →
        Agrees s0 P0 inp σ' (step s) := by
  unfold St.liftEcall at hl
  split at hl
  · rename_i k hk
    have h7 : ∀ s, Agrees s0 P0 inp σ s → s.reg ABI.regA7 = k := fun s ha => by rw [ha.regs, hk]; rfl
    split at hl
    · rename_i hm; subst hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend, h.nport, h.acc, h.unflushed, h.carry⟩,
        ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩,
          ⟨[], by simp⟩, id⟩, rfl, fun s ha hf _ _ => ?_⟩
      have hef := step_marker hf (h7 s ha)
      rw [ha.pc] at hef
      exact agrees_move (cs := σ.conds) ha h (B.Ext.refl _) hef
    · split at hl
      · rename_i hw; subst hw
        split at hl
        · rename_i f a n hf ha1 hn
          split at hl
          · rename_i hfn
            obtain ⟨σ2, hw2, he⟩ := Option.map_eq_some_iff.1 hl
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := writeOut_ok hinp n.toNat h hw2
            obtain ⟨b1, c1, p1, q1, l1, r1, u1, f1⟩ := m2
            refine ⟨⟨m1.nin, m1.regs, m1.log, m1.out, m1.conds, m1.pend, m1.nport, m1.acc, m1.unflushed, m1.carry⟩,
              ⟨b1, by simpa using c1, by simpa using p1, by simpa using q1, by simpa using l1, by simpa using r1,
                by simpa using u1, by simpa using f1⟩,
              m3, fun s ha hfe hrom hp => ?_⟩
            have hs := step_write hfe (h7 s ha) (by rw [ha.regs, hf, hfn.1]; rfl)
            have hp0 : PortOk cfg P0 inp σ := PortOk.of_le h ⟨b1, c1, p1, q1, l1, r1, u1, f1⟩ hp
            have ha' := m11 s ha hrom hp0
            have ea : s.reg ABI.regA1 = a := by rw [ha.regs, ha1]; rfl
            have en : s.reg ABI.regA2 = n := by rw [ha.regs, hn]; rfl
            rw [hs, ea, en]
            exact ⟨ha'.running, by simp [ha.pc], ha'.regs, ha'.mem, ha'.input, ha'.output⟩
          · simp at hl
        · simp at hl
      · simp at hl
  · simp at hl

/-- **A division instruction**: the invariant is kept, and at a machine state the old lifter state
describes, with the new state's condition registers `1`, the new state describes the meaning's run.
The quotient's word is free: nothing is asked of it. -/
theorem divWrite_ok {σ σ' : St} {m : Sem} (h : OkInv cfg inp σ) (hd : σ.divWrite cfg m = some σ') :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 P0 inp σ s → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        Agrees s0 P0 inp σ' (m.run s) := by
  unfold St.divWrite at hd
  split at hd
  · rename_i rd f r1 r2 len
    obtain ⟨d, hop, hd⟩ := Option.bind_eq_some_iff.1 hd
    split at hd
    · cases hd
    rename_i x y _
    split at hd
    · rename_i hn
      obtain ⟨⟨b', v, g, t⟩, hdiv, hd⟩ := Option.bind_eq_some_iff.1 hd
      dsimp only at hd
      cases g with
      | reg c1 n1 =>
        cases t with
        | reg c2 n2 =>
          simp only [Option.some.injEq] at hd; subst hd
          have hq : cfg.srcs.length + (cfg.nport - 1 - σ.b.quos.size) < (σ.b.vals inp).length := by
            rw [B.vals_length h.nin, h.nport]; omega
          obtain ⟨e, ov, og, ot, hv⟩ := divide_is (s0 := s0) h.nin hdiv hq ⟨h.regs r1, rfl⟩ ⟨h.regs r2, rfl⟩
          have rs : Res (s0 := s0) inp σ.b (b', v) (v.val s0 (b'.vals inp)) := ⟨e, ov, rfl⟩
          obtain ⟨w1, w2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + len) h rs
          refine ⟨⟨w1.nin, w1.regs, w1.log, w1.out, fun q hq => ?_, w1.pend, w1.nport, w1.acc, w1.unflushed, w1.carry⟩,
            ?_, by show (σ.wrTo rd b' v (σ.pc + len)).pcs = _; rw [wrTo_pcs], fun s ha hc => ?_⟩
          · show q < ((σ.wrTo rd b' v (σ.pc + len)).b.vals inp).length
            rw [wrTo_b]
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
            rcases hq with (hq | rfl) | rfl
            · have := w1.conds q (by rw [wrTo_conds]; exact hq); rw [wrTo_b] at this; exact this
            · exact og.1
            · exact ot.1
          · obtain ⟨a1, -, a3, a4, a5, a6, a7, a8⟩ := w2
            exact ⟨a1, ⟨[c1, c2], by simp⟩, a3, a4, a5, a6, a7, a8⟩
          · have hb : (σ.wr len rd b' v).b = b' := wrTo_b ..
            have hc' : ∀ q ∈ ((σ.conds.push c1).push c2).toList, (b'.vals inp).getD q 0 = 1 := by
              intro q hq; have := hc q hq; rw [← hb]; exact this
            have hval := hv (hc' c1 (by simp)) (hc' c2 (by simp))
            rw [← ha.regs r1, ← ha.regs r2, divOp_eval hop] at hval
            have he : Effect s (Sem.run ⟨some (rd, .bin f (.reg r1) (.reg r2)), none, .fall, len⟩ s) rd (v.val s0 (b'.vals inp)) (σ.pc + len) := by
              rw [hval, ← ha.pc]; exact effect_setReg_nextPc s rd _ _
            have ag := wrTo_agrees ha h rs he
            exact ⟨ag.running, ag.pc, ag.regs, ag.mem, ag.input, ag.output⟩
        | _ => cases hd
      | _ => cases hd
    · cases hd
  · cases hd

/-- **A meaning that falls through, jumps or branches, in the lifter.** For every meaning whose
continuation is not the environment call, from a state with the invariant: if `St.liftSem` gives
a state, it keeps the invariant and continues the old one, and at every machine state the old
one describes, if the new state's condition registers are `1`, its read-only bytes are the entry
memory's and its accesses run against the port memory, the new state describes the meaning's run
(`Sem.run`). One proof for every instruction: `Term.sym_ok` for each term, `effects_ok`, the store
made once every term is read (`storeAct_ok`), `commit_ok`, and the branch's condition
(`dirCond_res`, `branchTo_ok`). -/
theorem liftSem_ok (hinp : Entry cfg s0 P0 inp) {σ σ' : St} {m : Sem} {dirs dirs' : List Bool}
    (hm : m.next ≠ .ecall) (h : OkInv cfg inp σ) (hl : σ.liftSem cfg m dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 P0 inp σ s → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' (m.run s) := by
  unfold St.liftSem at hl
  unfold Sem.run
  -- the effects' values carried to a later builder
  have carry : ∀ {σ1 σ2 : St} {w : Option (Reg × Sym)} {e : SEff}, σ1.b.Ext σ2.b →
      (∀ rd y, w = some (rd, y) → y.Ok (σ1.b.vals inp)) → e.Ok (σ1.b.vals inp) →
      (∀ rd y, w = some (rd, y) → y.Ok (σ2.b.vals inp)) ∧ e.Ok (σ2.b.vals inp) ∧
      ∀ s, WriteOk s0 (σ1.b.vals inp) s m.write w → StoreOk s0 (σ1.b.vals inp) s m.store e →
        WriteOk s0 (σ2.b.vals inp) s m.write w ∧ StoreOk s0 (σ2.b.vals inp) s m.store e :=
    fun g ow oe => ⟨fun rd y hy => (Sym.ok_ext (s0 := s0) g (ow rd y hy)).1, (SEff.Ok.ext (s0 := s0) g oe).1,
      fun _ hw hs => ⟨WriteOk.ext (fun rd y hy => (Sym.ok_ext (s0 := s0) g (ow rd y hy)).2) hw,
        (SEff.Ok.ext (s0 := s0) g oe).2 hs⟩⟩
  rcases hn : m.next with _ | t | ⟨op, a, b, t⟩ | _ | _ <;> simp only [hn] at hl ⊢
  · -- fall through
    split at hl
    · -- a division
      rename_i σ1 hdw
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨k1, k2, k3, k4⟩ := divWrite_ok h hdw
      refine ⟨k1, k2, k3, fun s ha hc _ _ => ?_⟩
      have := k4 s ha hc
      unfold Sem.run at this; rw [hn] at this; exact this
    obtain ⟨⟨σ1, w, e⟩, he, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨⟨σ2, r⟩, hsa, hp⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨ok1, g1, ow1, oe1, ev⟩ := effects_ok hinp h he
    obtain ⟨a1, a2, -, -, c1, c2, c3, -, -, -, c7, c8⟩ :=
      actCommit_ok (s0 := s0) (P0 := P0) (m := m) (pc' := σ.pc + m.len) ok1 ow1 oe1 hsa
    refine ⟨c1, g1.le.trans (a2.trans c2), c3.trans g1.pcs, fun s ha _ hrom hp => ?_⟩
    have hp2 := PortOk.of_le a1 c2 hp
    have hp1 := PortOk.of_le ok1 a2 hp2
    obtain ⟨hw, hs⟩ := ev s ha (fun x hx => hrom x (by rw [c7]; exact hx)) hp1
    rw [show (m.apply s).nextPc m.len = (m.apply s).setPc (σ.pc + m.len) by
      simp only [State.nextPc, State.setPc, Sem.apply_pc, ha.pc]]
    exact c8 s (g1.agrees ha h hp1) hp2 hw hs
  · -- jump
    obtain ⟨⟨σ1, w, e⟩, he, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨⟨σ2, y⟩, ht, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨ok1, g1, ow1, oe1, ev⟩ := effects_ok hinp h he
    obtain ⟨ok2, g2, -, vy⟩ := Term.sym_ok hinp t ok1 ht
    obtain ⟨ow2, oe2, cw⟩ := carry g2.ext ow1 oe1
    dsimp only at h3
    split at h3
    · rename_i v
      split at h3
      · rename_i hal
        obtain ⟨⟨σ3, r⟩, hsa, h4⟩ := Option.map_eq_some_iff.1 h3
        simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        obtain ⟨a1, a2, -, -, c1, c2, c3, -, -, -, c7, c8⟩ :=
          actCommit_ok (s0 := s0) (P0 := P0) (m := m) (pc' := v) ok2 ow2 oe2 hsa
        refine ⟨c1, g1.le.trans (g2.le.trans (a2.trans c2)), c3.trans (g2.pcs.trans g1.pcs),
          fun s ha _ hrom hp => ?_⟩
        have hp3 := PortOk.of_le a1 c2 hp
        have hp2 := PortOk.of_le ok2 a2 hp3
        have hp1 := PortOk.of_le ok1 g2.le hp2
        have hrom2 : RomOk cfg s0 σ2 := fun x hx => hrom x (by rw [c7]; exact hx)
        obtain ⟨hw, hs⟩ := ev s ha (g2.romOk hrom2) hp1
        obtain ⟨hw2, hs2⟩ := cw s hw hs
        have hv : v = t.eval s := vy s (g1.agrees ha h hp1) hrom2 hp2
        rw [← hv]
        unfold Sem.jumpTo
        simp only [hal, ↓reduceIte]
        exact c8 s ((g1.trans g2).agrees ha h hp2) hp3 hw2 hs2
      · cases h3
    · simp at h3
  · -- branch
    rcases dirs with _ | ⟨d, dirs''⟩
    · simp at hl
    obtain ⟨⟨σ1, w, e⟩, he, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨⟨σa, xa⟩, hxa, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨⟨σb, xb⟩, hxb, h4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨⟨σt, y⟩, ht, h5⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨ok1, g1, ow1, oe1, ev⟩ := effects_ok hinp h he
    obtain ⟨oka, ga, oxa, vxa⟩ := Term.sym_ok hinp a ok1 hxa
    obtain ⟨okb, gb, oxb, vxb⟩ := Term.sym_ok hinp b oka hxb
    obtain ⟨okt, gt, -, vt⟩ := Term.sym_ok hinp t okb ht
    have g1t := ga.trans (gb.trans gt)
    obtain ⟨owt, oet, cw⟩ := carry g1t.ext ow1 oe1
    dsimp only at h5
    split at h5
    · rename_i v
      split at h5
      · cases h5
      · rename_i hal
        obtain ⟨⟨σs, r⟩, hsa, h6⟩ := Option.bind_eq_some_iff.1 h5
        obtain ⟨q, hq, h7⟩ := Option.bind_eq_some_iff.1 h6
        obtain ⟨σ'', hbr, h8⟩ := Option.map_eq_some_iff.1 h7
        simp only [Prod.mk.injEq] at h8
        obtain ⟨rfl, rfl⟩ := h8
        obtain ⟨a1, a2, -, a4, c1, c2, c3, c4, -, -, c7, c8⟩ :=
          actCommit_ok (s0 := s0) (P0 := P0) (m := m) (pc' := σ.pc) okt owt oet hsa
        -- the condition's value
        obtain ⟨oxa', exa⟩ := Sym.ok_ext (s0 := s0) ((gb.trans gt).ext.trans a4) oxa
        obtain ⟨oxb', exb⟩ := Sym.ok_ext (s0 := s0) (gt.ext.trans a4) oxb
        have rq := dirCond_res (s0 := s0) a1.nin hq oxa' oxb'
        rw [← c4] at rq
        obtain ⟨k1, k2, k3, k4, k5⟩ := branchTo_ok c1 rq hbr
        refine ⟨k1, g1.le.trans (g1t.le.trans (a2.trans (c2.trans k2))), by rw [k3, c3, g1t.pcs, g1.pcs],
          fun s ha hc hrom hp => ?_⟩
        have hpc := PortOk.of_le c1 k2 hp
        have hps := PortOk.of_le a1 c2 hpc
        have hpt := PortOk.of_le okt a2 hps
        have hpb := PortOk.of_le okb gt.le hpt
        have hpa := PortOk.of_le oka gb.le hpb
        have hp1 := PortOk.of_le ok1 ga.le hpa
        have hromc : RomOk cfg s0 (σs.commit w r σ.pc) := fun x hx => hrom x (by
          obtain ⟨-, -, -, -, -, ⟨tr, htr⟩, -, -⟩ := k2; rw [htr]; exact List.mem_append_left _ hx)
        have hromt : RomOk cfg s0 σt := fun x hx => hromc x (by rw [c7]; exact hx)
        obtain ⟨hw, hs⟩ := ev s ha (g1t.romOk hromt) hp1
        obtain ⟨hw2, hs2⟩ := cw s hw hs
        have aa := g1.agrees ha h hp1
        have ac := c8 s (g1t.agrees aa ok1 hpt) hps hw2 hs2
        have hb1 := bit_eq_one (k5 hc)
        rw [c4, exa, exb, vxa s aa (gb.romOk (gt.romOk hromt)) hpa,
          vxb s (ga.agrees aa ok1 hpa) (gt.romOk hromt) hpb] at hb1
        have hcd : op.cond (a.eval s) (b.eval s) = d := by
          cases d
          · simpa using hb1
          · simpa using hb1
        have hv : v = t.eval s := vt s ((ga.trans gb).agrees aa ok1 hpb) hromt hpt
        -- the machine's next state, from the state after the effects at the old pc
        have hnext : (if op.cond (a.eval s) (b.eval s) then m.jumpTo s (t.eval s) else (m.apply s).nextPc m.len) =
            ((m.apply s).setPc σ.pc).setPc (if d then v else σ.pc + m.len) := by
          rw [hcd, ← hv]
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte, State.nextPc, State.setPc, Sem.apply_pc, ha.pc]
          · simp only [Bool.true_and, Bool.not_eq_true'] at hal
            simp only [↓reduceIte, Sem.jumpTo, show aligned2 v = true by
              cases hv4 : aligned2 v
              · exact absurd hv4 hal
              · rfl, State.setPc]
        rw [hnext, k4]
        exact agrees_move ac c1 rq.1 ⟨rfl, fun r' => by simp; rfl, rfl, rfl, rfl, rfl⟩
    · simp at h5
  · exact absurd hn hm
  · simp at hl

/-- **One instruction in the lifter** (`liftCore`, its meaning's `St.liftSem`): the invariant is
kept, and at every machine state the old lifter state describes that fetches the instruction,
with the new state's condition registers `1`, its read-only bytes the entry memory's and its
accesses running against the port memory, the new state describes the machine's next step.
`liftSem_ok` for the meaning's run, which is the step (`execLen`), and `liftEcall_ok` for the
environment call. -/
theorem liftCore_ok (hinp : Entry cfg s0 P0 inp) {len : Word} {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftCore cfg σ len i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 P0 inp σ s → FetchedLen s i len → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' (step s) := by
  unfold liftCore at hl
  by_cases hi : i = .ecall
  · subst hi
    obtain ⟨k1, k2, k3, k4⟩ := liftEcall_ok hinp h hl
    exact ⟨k1, k2, k3, fun s ha hf _ hr hp => k4 s ha hf hr hp⟩
  · have hm : (semAt len i).next ≠ .ecall := by
      cases i with
      | utype op => cases op <;> simp [semAt]
      | _ => simp_all [semAt]
    obtain ⟨k1, k2, k3, k4⟩ := liftSem_ok hinp hm h hl
    refine ⟨k1, k2, k3, fun s ha hf hc hr hp => ?_⟩
    rw [step_of_fetchedLen hf, execLen]
    exact k4 s ha hc hr hp

#assert_std_axioms Op1.sym_res Op2.sym_res Term.sym_ok Term.addr_ok load_ok portLoad_ok portStore_ok storeAct_ok
  effects_ok commit_ok actCommit_ok liftEcall_ok liftSem_ok liftCore_ok
#assert_std_axioms Term.eval_congr Sem.run_frame

end sem

section inv
variable {cfg : Cfg} {s0 : State} {P0 : Mem} {inp : List Word}

/-! ## Sums written lazily, branches on them pending -/

/-- A pending condition holds on the program registers `vs`. -/
def PendHolds (vs : List Word) (e : Nat × Word × Word × Bool) : Prop :=
  offVal (vs.getD e.1 0) e.2.2.1 e.2.2.2 ≠ 0

/-- `σ'` is `σ` with symbols written into registers: the same machine values, more ops. -/
structure Forced (cfg : Cfg) (s0 : State) (P0 : Mem) (inp : List Word) (σ σ' : St) : Prop where
  ok : OkInv cfg inp σ'
  le : St.Le cfg σ σ'
  pcs : σ'.pcs = σ.pcs
  pc : σ'.pc = σ.pc
  conds : σ'.conds = σ.conds
  pend : σ'.pend = σ.pend
  roms : σ'.roms = σ.roms
  acc : σ'.acc = σ.acc
  flushed : σ'.flushed = σ.flushed
  agrees : ∀ s, Agrees s0 P0 inp σ s → Agrees s0 P0 inp σ' s

theorem Forced.refl {σ : St} (h : OkInv cfg inp σ) : Forced cfg s0 P0 inp σ σ :=
  ⟨h, St.Le.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ha => ha⟩

theorem Forced.trans {a b c : St} (h1 : Forced cfg s0 P0 inp a b) (h2 : Forced cfg s0 P0 inp b c) :
    Forced cfg s0 P0 inp a c :=
  ⟨h2.ok, h1.le.trans h2.le, h2.pcs.trans h1.pcs, h2.pc.trans h1.pc, h2.conds.trans h1.conds,
    h2.pend.trans h1.pend, h2.roms.trans h1.roms, h2.acc.trans h1.acc, h2.flushed.trans h1.flushed,
    fun s ha => h2.agrees s (h1.agrees s ha)⟩

theorem subst_rd {σ : St} {y y' : Sym} (hy : y.isOff = true) (r : Reg) :
    (σ.subst y y').rd r = if σ.rd r = y then y' else σ.rd r := by
  unfold St.rd St.subst
  by_cases h0 : r = 0
  · simp only [h0, ite_true]
    split
    · rename_i h; subst h; simp [Sym.isOff] at hy
    · rfl
  · simp [h0]

theorem force_ok {σ σ' : St} {y : Sym} (h : OkInv cfg inp σ) (hy : y.Ok (σ.b.vals inp))
    (hf : σ.force y = some σ') : Forced cfg s0 P0 inp σ σ' := by
  unfold St.force at hf
  split at hf
  · rename_i hoff
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    have r := force_res (s0 := s0) h.nin hp hy
    obtain ⟨t, ht⟩ := r.1.vals (inp := inp)
    have h1 := h.ext r.1
    have hsym : ∀ z : Sym, z.Ok (σ.b.vals inp) →
        (if z = y then p.2 else z).Ok (p.1.vals inp) ∧
          (if z = y then p.2 else z).val s0 (p.1.vals inp) = z.val s0 (σ.b.vals inp) := by
      intro z hz
      split
      · rename_i hzy; subst hzy; exact ⟨r.2.1, r.2.2⟩
      · rw [ht]; exact Sym.ok_append t hz
    let φ : Rec Sym → Rec Sym := fun e => if e.y = y then { e with y := p.2 } else e
    have hlog : ∀ e : Rec Sym, (φ e).a = e.a ∧ (φ e).w = e.w ∧ (φ e).y = if e.y = y then p.2 else e.y := by
      intro e; simp only [φ]; split <;> simp
    refine ⟨⟨h1.nin, fun r' => ?_, fun e he => ?_, fun z hz => ?_, h1.conds, h1.pend, h1.nport, h1.acc,
        h1.unflushed, h1.carry⟩,
      ⟨r.1, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩,
        fun e he => .inl ⟨φ e, List.mem_map_of_mem he, ?_⟩, ⟨[], by simp [St.subst]⟩, ⟨[], by simp [St.subst]⟩, id⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s ha => ?_⟩
    · show ((σ.subst y p.2).rd r').Ok (p.1.vals inp)
      rw [subst_rd hoff]; exact (hsym _ (h.regs r')).1
    · simp only [St.subst, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      have := (hlog e0).2.2; simp only [φ] at this; rw [this]; exact (hsym _ (h.log e0 he0)).1
    · simp only [St.subst, Array.toList_map, List.mem_map] at hz
      obtain ⟨z0, hz0, rfl⟩ := hz
      exact (hsym _ (h.out z0 hz0)).1
    · have := hlog e; simp only [Rec.within, this.1, this.2.1, BitVec.sub_self]; simp
    · refine ⟨ha.running, ha.pc, fun r' => ?_, ?_, ha.input, ?_⟩
      · rw [ha.regs r']
        show _ = ((σ.subst y p.2).rd r').val s0 (p.1.vals inp)
        rw [subst_rd hoff]; exact (hsym _ (h.regs r')).2.symm
      · rw [ha.base]
        show _ = storeMem (baseMem s0 P0 inp { σ.subst y p.2 with b := p.1 }) (Sym.val s0 (p.1.vals inp)) (σ.log.map φ)
        rw [baseMem_congr (σ' := { σ.subst y p.2 with b := p.1 }) h r.1 rfl rfl]
        refine (storeMem_map _ _ _ φ σ.log (fun e he => ⟨(hlog e).1, (hlog e).2.1, ?_⟩)).symm
        rw [(hlog e).2.2]; exact (hsym _ (h.log e he)).2
      · rw [ha.output]
        show _ = s0.output ++ (σ.out.map fun z => if z = y then p.2 else z).toList.map
          fun z => (z.val s0 (p.1.vals inp)).setWidth 8
        rw [Array.toList_map, List.map_map]
        congr 1; apply List.map_congr_left; intro z hz
        simp only [Function.comp]; rw [(hsym _ (h.out z hz)).2]
  · simp only [Option.some.injEq] at hf; subst hf; exact Forced.refl h

theorem forceRegs_ok : ∀ (rs : List Reg) {σ σ' : St}, OkInv cfg inp σ → σ.forceRegs rs = some σ' →
    Forced cfg s0 P0 inp σ σ'
  | [], σ, σ', h, hf => by
    simp only [St.forceRegs, Option.some.injEq] at hf; subst hf; exact Forced.refl h
  | r :: rs, σ, σ', h, hf => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
    have f1 := force_ok (s0 := s0) (P0 := P0) h (h.regs r) h1
    exact f1.trans (forceRegs_ok rs f1.ok h2)

theorem forceLog_ok : ∀ (n k : Nat) {σ σ' : St}, OkInv cfg inp σ → σ.forceLog n k = some σ' →
    Forced cfg s0 P0 inp σ σ'
  | 0, k, σ, σ', h, hf => by
    simp only [St.forceLog, Option.some.injEq] at hf; subst hf; exact Forced.refl h
  | n + 1, k, σ, σ', h, hf => by
    simp only [St.forceLog] at hf
    split at hf
    · rename_i e he
      obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
      have f1 := force_ok (s0 := s0) (P0 := P0) h (h.log e (List.mem_of_getElem? he)) h1
      exact f1.trans (forceLog_ok n (k + 1) f1.ok h2)
    · simp only [Option.some.injEq] at hf; subst hf; exact Forced.refl h

/-! ## Writing the stores into the port -/

/-- `σ'` is `σ` with ops, read-only reads and port accesses added, and nothing else the
invariants read changed. -/
structure St.Port (σ σ' : St) : Prop where
  pc : σ'.pc = σ.pc
  regs : σ'.regs = σ.regs
  log : σ'.log = σ.log
  conds : σ'.conds = σ.conds
  pend : σ'.pend = σ.pend
  pcs : σ'.pcs = σ.pcs
  out : σ'.out = σ.out
  flushed : σ'.flushed = σ.flushed
  roms : ∃ tr, σ'.roms.toList = σ.roms.toList ++ tr

theorem St.Port.refl (σ : St) : σ.Port σ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], by simp⟩

theorem St.Port.trans {a b c : St} (h1 : a.Port b) (h2 : b.Port c) : a.Port c := by
  obtain ⟨t1, e1⟩ := h1.roms
  obtain ⟨t2, e2⟩ := h2.roms
  exact ⟨h2.pc.trans h1.pc, h2.regs.trans h1.regs, h2.log.trans h1.log, h2.conds.trans h1.conds,
    h2.pend.trans h1.pend, h2.pcs.trans h1.pcs, h2.out.trans h1.out, h2.flushed.trans h1.flushed,
    t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩

/-- **One record into the port** (`St.flushOne`): the access reads the record's cell and writes it
with the record's bytes merged in, which is the record's store (`write64_merge`); the record's
bytes lie in a cell with no byte `Cfg.ro`. -/
theorem flushOne_ok {σ σ' : St} {r : Rec Sym} (hl : inp.length = σ.b.nin)
    (hn : σ.b.nin = cfg.srcs.length + cfg.nport) (hr : r.y.Ok (σ.b.vals inp)) (hf : σ.flushOne cfg r = some σ') :
    σ.b.Ext σ'.b ∧ σ.Port σ' ∧
      (∃ x, σ'.acc = σ.acc.push x ∧ AccOk cfg (σ'.b.vals inp) x ∧
        ∀ M : Mem, PortRun (cellFree cfg) M [PA.val (σ'.b.vals inp) x] →
          portMem M [PA.val (σ'.b.vals inp) x] = r.w.store M r.a (r.y.val s0 (σ.b.vals inp))) ∧
      ∀ z, r.covers z = true → cfg.ro z = false := by
  unfold St.flushOne at hf
  split at hf
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hna, hd⟩, hfree⟩ := hc
    obtain ⟨⟨b1, k⟩, hk, hf2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨e1, lk, vk⟩ := portKey_res (s0 := s0) hl hk (base := .const (r.a &&& ~~~7)) trivial
    have hl1 : inp.length = b1.nin := by rw [e1.1]; exact hl
    have hrdl : cfg.srcs.length + σ.acc.size < (b1.vals inp).length := by
      rw [B.vals_length hl1, e1.1, hn]; omega
    obtain ⟨⟨b2, wi⟩, hm, he⟩ := Option.map_eq_some_iff.1 hf2
    subst he
    have ov := Sym.ok_ext (s0 := s0) e1 hr
    obtain ⟨e2, lw, vw⟩ := merge_res (s0 := s0) hl1 hm hrdl ov.1
    obtain ⟨u2, hu2⟩ := e2.vals (inp := inp)
    refine ⟨e1.trans e2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, [], by simp⟩,
      ⟨⟨k, cfg.srcs.length + σ.acc.size, some wi⟩, rfl, ?_, fun M hM => ?_⟩, fun z hz => ?_⟩
    · have : (b1.vals inp).length ≤ (b2.vals inp).length := by rw [hu2, List.length_append]; omega
      simp only [AccOk, Option.getD_some]; omega
    · obtain ⟨-, -, hrd, -⟩ := hM
      simp only [PA.val, Option.getD_some] at hrd ⊢
      have hk2 : (b2.vals inp).getD k 0 = r.a &&& ~~~7 := by
        rw [hu2, getD_append_lt lk, vk]; simp [Sym.val]
      have hr2 : (b2.vals inp).getD (cfg.srcs.length + σ.acc.size) 0 =
          (b1.vals inp).getD (cfg.srcs.length + σ.acc.size) 0 := by rw [hu2, getD_append_lt hrdl]
      rw [hk2, hr2] at hrd
      show M.write64 _ _ = _
      rw [hk2, vw, hrd, ov.2, write64_merge _ _ _ _ _ hd, ofNat_toNat64, split7]
    · simp only [Rec.covers, decide_eq_true_eq] at hz
      simp only [cellFree, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hfree
      have := hfree _ (show (r.a &&& 7).toNat + (z - r.a).toNat < 8 by omega)
      rwa [cell_byte] at this
  · simp at hf

/-- **The log into the port** (`St.flushRecs`), oldest first: the accesses' writes are the
records' stores, in order. -/
theorem flushRecs_ok : ∀ (rs : List (Rec Sym)) {σ σ' : St}, inp.length = σ.b.nin →
    σ.b.nin = cfg.srcs.length + cfg.nport → (∀ r ∈ rs, r.y.Ok (σ.b.vals inp)) →
    (∀ x ∈ σ.acc.toList, AccOk cfg (σ.b.vals inp) x) → St.flushRecs cfg rs σ = some σ' →
    σ.b.Ext σ'.b ∧ σ.Port σ' ∧ (∀ x ∈ σ'.acc.toList, AccOk cfg (σ'.b.vals inp) x) ∧
      (∀ r ∈ rs, ∀ z, r.covers z = true → cfg.ro z = false) ∧
      ∃ t, σ'.acc.toList = σ.acc.toList ++ t ∧ ∀ M : Mem, PortRun (cellFree cfg) M (t.map (PA.val (σ'.b.vals inp))) →
        portMem M (t.map (PA.val (σ'.b.vals inp))) = storeMem M (Sym.val s0 (σ.b.vals inp)) rs
  | [], σ, σ', _, _, _, hacc, hf => by
    simp only [St.flushRecs, Option.some.injEq] at hf; subst hf
    exact ⟨B.Ext.refl _, St.Port.refl _, hacc, fun _ h => (by cases h), [], by simp, fun _ _ => rfl⟩
  | r :: rs, σ, σ', hl, hn, hrs, hacc, hf => by
    simp only [St.flushRecs] at hf
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨e1, pt1, ⟨x, hx1, ax, px⟩, fr⟩ := flushOne_ok (s0 := s0) hl hn (hrs r (List.mem_cons_self ..)) h1
    have hl1 : inp.length = σ1.b.nin := by rw [e1.1]; exact hl
    have hn1 : σ1.b.nin = cfg.srcs.length + cfg.nport := by rw [e1.1]; exact hn
    obtain ⟨u1, hu1⟩ := e1.vals (inp := inp)
    have hacc1 : ∀ y ∈ σ1.acc.toList, AccOk cfg (σ1.b.vals inp) y := by
      rw [hx1]; intro y hy
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have := (hacc y hy).append u1; rw [← hu1] at this; exact this
      · exact ax
    obtain ⟨e2, pt2, acc2, fr2, t, ht, pm⟩ := flushRecs_ok rs hl1 hn1
      (fun r' hr' => by rw [hu1]; exact Sym.ok_append_ok u1 (hrs r' (List.mem_cons_of_mem _ hr'))) hacc1 h2
    obtain ⟨u2, hu2⟩ := e2.vals (inp := inp)
    refine ⟨e1.trans e2, pt1.trans pt2, acc2, fun r' hr' => ?_, x :: t, by rw [ht, hx1]; simp, fun M hM => ?_⟩
    · rcases List.mem_cons.1 hr' with rfl | hr'
      · exact fr
      · exact fr2 r' hr'
    · have hxv : PA.val (σ'.b.vals inp) x = PA.val (σ1.b.vals inp) x := by rw [hu2]; exact PA.val_append u2 ax
      simp only [List.map_cons] at hM ⊢
      rw [hxv] at hM ⊢
      have hM' : PortRun (cellFree cfg) M ([PA.val (σ1.b.vals inp) x] ++ t.map (PA.val (σ'.b.vals inp))) := hM
      obtain ⟨hM1, hM2⟩ := PortRun.append.1 hM'
      show portMem M ([PA.val (σ1.b.vals inp) x] ++ t.map (PA.val (σ'.b.vals inp))) = _
      rw [portMem_append, pm _ hM2, px M hM1]
      show _ = storeMem (r.w.store M r.a (r.y.val s0 (σ.b.vals inp))) (Sym.val s0 (σ.b.vals inp)) rs
      rw [hu1]
      exact storeMem_congr _ _ _ _ fun r' hr' => (Sym.ok_append u1 (hrs r' (List.mem_cons_of_mem _ hr'))).2

/-- The bytes `St.entryVal` reads are the entry memory's. -/
theorem entryVal_ok (hinp : Entry cfg s0 P0 inp) {σ σ' : St} {a : Word} {n : Nat} {v : Sym}
    (hl : inp.length = σ.b.nin) (hn : n ≤ 8) (he : σ.entryVal cfg a n = some (σ', v)) :
    σ' = { σ with roms := σ'.roms } ∧ (∃ t, σ'.roms.toList = σ.roms.toList ++ t) ∧ v.Ok (σ.b.vals inp) ∧
      (RomOk cfg s0 σ' → ∀ i < n, byteOf (v.val s0 (σ.b.vals inp)) i = s0.mem (a + BitVec.ofNat 64 i)) := by
  unfold St.entryVal at he
  split at he
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, ⟨(List.range n).map fun i => a + BitVec.ofNat 64 i, by simp⟩, trivial, fun hrom i hi => ?_⟩
    show byteOf (cfg.romWord a) i = _
    rw [Cfg.romWord, byte_read64 _ _ i (by omega)]
    exact (hrom _ (by simp; exact Or.inr ⟨i, hi, rfl⟩)).symm
  · split at he
    · rename_i hsrc
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨o1, o2⟩ := input_val hinp hl hsrc
      refine ⟨rfl, ⟨[], by simp⟩, o1, fun _ i hi => ?_⟩
      rw [o2, srcVal, byte_read64 _ _ i (by omega)]
    · simp at he

/-- **The carried stores into the port** (`St.flushCarry`): each carried range is written with
its bytes at the region's entry, so the port's cells after them are the entry memory, when they
were outside the carried ranges before. -/
theorem flushCarry_ok (hinp : Entry cfg s0 P0 inp) : ∀ (ps : List (Word × SWidth)) {σ σ' : St},
    inp.length = σ.b.nin → σ.b.nin = cfg.srcs.length + cfg.nport →
    (∀ x ∈ σ.acc.toList, AccOk cfg (σ.b.vals inp) x) → St.flushCarry cfg ps σ = some σ' →
    σ.b.Ext σ'.b ∧ σ.Port σ' ∧ (∀ x ∈ σ'.acc.toList, AccOk cfg (σ'.b.vals inp) x) ∧
      (∀ p ∈ ps, ∀ z, (z - p.1).toNat < p.2.bytes → cfg.ro z = false) ∧
      ∃ t, σ'.acc.toList = σ.acc.toList ++ t ∧ ∀ M : Mem, RomOk cfg s0 σ' →
        PortRun (cellFree cfg) M (t.map (PA.val (σ'.b.vals inp))) →
        (∀ z, (∀ p ∈ ps, ¬ (z - p.1).toNat < p.2.bytes) → M z = s0.mem z) →
        portMem M (t.map (PA.val (σ'.b.vals inp))) = s0.mem
  | [], σ, σ', _, _, hacc, hf => by
    simp only [St.flushCarry, Option.some.injEq] at hf; subst hf
    exact ⟨B.Ext.refl _, St.Port.refl _, hacc, fun _ h => (by cases h), [], by simp,
      fun M _ _ hM => funext fun z => hM z (fun _ h => by cases h)⟩
  | (a, w) :: ps, σ, σ', hl, hn, hacc, hf => by
    simp only [St.flushCarry] at hf
    obtain ⟨⟨σa, v⟩, he, hf2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hf2
    obtain ⟨ea, ⟨tra, htra⟩, ov, bv⟩ := entryVal_ok hinp hl (bytes_le8 w) he
    have eab : σa.b = σ.b := by rw [ea]
    have hla : inp.length = σa.b.nin := by rw [eab]; exact hl
    have hna : σa.b.nin = cfg.srcs.length + cfg.nport := by rw [eab]; exact hn
    have ova : v.Ok (σa.b.vals inp) := by rw [eab]; exact ov
    have hacca : ∀ x ∈ σa.acc.toList, AccOk cfg (σa.b.vals inp) x := by rw [ea]; exact hacc
    have pta : σ.Port σa := by rw [ea]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, tra, by rw [← htra, ← ea]⟩
    obtain ⟨e1, pt1, ⟨x, hx1, ax, px⟩, fr⟩ := flushOne_ok (s0 := s0) hla hna ova h1
    have hl1 : inp.length = σ1.b.nin := by rw [e1.1]; exact hla
    have hn1 : σ1.b.nin = cfg.srcs.length + cfg.nport := by rw [e1.1]; exact hna
    obtain ⟨u1, hu1⟩ := e1.vals (inp := inp)
    have hacc1 : ∀ y ∈ σ1.acc.toList, AccOk cfg (σ1.b.vals inp) y := by
      rw [hx1]; intro y hy
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have := (hacca y hy).append u1; rw [← hu1] at this; exact this
      · exact ax
    obtain ⟨e2, pt2, acc2, fr2, t, ht, pm⟩ := flushCarry_ok hinp ps hl1 hn1 hacc1 h2
    obtain ⟨u2, hu2⟩ := e2.vals (inp := inp)
    refine ⟨(eab ▸ e1).trans e2, pta.trans (pt1.trans pt2), acc2, fun p hp z hz => ?_, x :: t,
      by rw [ht, hx1, show σa.acc = σ.acc by rw [ea]]; simp, fun M hrom hM hz => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact fr z (by simp only [Rec.covers, decide_eq_true_eq]; exact hz)
      · exact fr2 p hp z hz
    · have hxv : PA.val (σ'.b.vals inp) x = PA.val (σ1.b.vals inp) x := by rw [hu2]; exact PA.val_append u2 ax
      simp only [List.map_cons] at hM ⊢
      rw [hxv] at hM ⊢
      have hM' : PortRun (cellFree cfg) M ([PA.val (σ1.b.vals inp) x] ++ t.map (PA.val (σ'.b.vals inp))) := hM
      obtain ⟨hM1, hM2⟩ := PortRun.append.1 hM'
      show portMem M ([PA.val (σ1.b.vals inp) x] ++ t.map (PA.val (σ'.b.vals inp))) = _
      rw [portMem_append]
      rw [px M hM1] at hM2 ⊢
      refine pm _ hrom hM2 fun z hz' => ?_
      have hroma : RomOk cfg s0 σa := fun y hy => hrom y (by
        obtain ⟨tr1, htr1⟩ := pt1.roms; obtain ⟨tr2, htr2⟩ := pt2.roms
        rw [htr2, htr1]; exact List.mem_append_left _ (List.mem_append_left _ hy))
      show w.store M a (v.val s0 (σa.b.vals inp)) z = s0.mem z
      rw [store_apply]
      split
      · rename_i hin
        rw [eab, bv hroma _ hin, add_sub_toNat]
      · rename_i hout
        exact hz z fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hout
          · exact hz' p hp

/-- **Writing the stores into the port** (`St.flush`): the same machine values, the log empty and
the memory the port's cells. Before the first flush the memory under the log is the entry memory;
the carried stores' accesses make the port's cells the entry memory (`flushCarry_ok`, the port
memory at entry being the entry memory outside the carried stores), and the log's accesses make
them the memory after the log (`flushRecs_ok`). -/
theorem flush_ok (hinp : Entry cfg s0 P0 inp) {σ σ' : St} (h : OkInv cfg inp σ) (hf : σ.flush cfg = some σ') :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧ σ'.pc = σ.pc ∧ σ'.conds = σ.conds ∧ σ'.pend = σ.pend ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' s := by
  unfold St.flush at hf
  obtain ⟨σ0, h0, hf1⟩ := Option.bind_eq_some_iff.1 hf
  have f0 := forceLog_ok (s0 := s0) (P0 := P0) _ _ h h0
  have ok0 := f0.ok
  obtain ⟨σ1, h1, hf2⟩ := Option.bind_eq_some_iff.1 hf1
  obtain ⟨σ2, h2, rfl⟩ := Option.map_eq_some_iff.1 hf2
  -- after the carried stores
  have H1 : σ0.b.Ext σ1.b ∧ σ0.Port σ1 ∧ (∀ x ∈ σ1.acc.toList, AccOk cfg (σ1.b.vals inp) x) ∧ CarryFree cfg ∧
      (∃ t, σ1.acc.toList = σ0.acc.toList ++ t) ∧
      (RomOk cfg s0 σ1 → PortRun (cellFree cfg) P0 (σ1.acc.toList.map (PA.val (σ1.b.vals inp))) →
        portMem P0 (σ1.acc.toList.map (PA.val (σ1.b.vals inp))) = baseMem s0 P0 inp σ0) := by
    split at h1
    · rename_i hfl
      simp only [Option.some.injEq] at h1; subst h1
      refine ⟨B.Ext.refl _, St.Port.refl _, ok0.acc, ok0.carry hfl, ⟨[], by simp⟩, fun _ _ => ?_⟩
      unfold baseMem; rw [if_pos hfl]
    · rename_i hfl
      have hfl' : σ0.flushed = false := by simpa using hfl
      obtain ⟨e, pt, acc1, fr, t, ht, pm⟩ := flushCarry_ok hinp cfg.carry ok0.nin ok0.nport ok0.acc h1
      refine ⟨e, pt, acc1, fr, ⟨t, ht⟩, fun hrom hp => ?_⟩
      have h00 : σ0.acc.toList = [] := by rw [ok0.unflushed hfl']
      rw [ht, h00, List.nil_append] at hp ⊢
      unfold baseMem; rw [if_neg (by simp [hfl'])]
      exact pm P0 hrom hp (fun z hz => (hinp.port z hz).symm)
  obtain ⟨e1, pt1, acc1, cf, ⟨t1, ht1⟩, pm1⟩ := H1
  have hl1 : inp.length = σ1.b.nin := by rw [e1.1]; exact ok0.nin
  have hn1 : σ1.b.nin = cfg.srcs.length + cfg.nport := by rw [e1.1]; exact ok0.nport
  obtain ⟨u1, hu1⟩ := e1.vals (inp := inp)
  obtain ⟨e2, pt2, acc2, fr2, t2, ht2, pm2⟩ := flushRecs_ok (s0 := s0) σ1.log hl1 hn1
    (fun r hr => by rw [hu1]; rw [pt1.log] at hr; exact Sym.ok_append_ok u1 (ok0.log r hr)) acc1 h2
  have E := e1.trans e2
  obtain ⟨u, hu⟩ := E.vals (inp := inp)
  have pt := pt1.trans pt2
  have ok' : ∀ {z : Sym}, z.Ok (σ0.b.vals inp) → z.Ok (σ2.b.vals inp) := fun hz => by
    rw [hu]; exact Sym.ok_append_ok u hz
  have hroms : ∃ tr, σ2.roms.toList = σ0.roms.toList ++ tr := pt.roms
  refine ⟨⟨by rw [E.1]; exact ok0.nin, fun r => ?_, fun e he => (by cases he), fun z hz => ?_, fun q hq => ?_,
      fun e he => ?_, by rw [E.1]; exact ok0.nport, acc2, fun hf => (by cases hf), fun _ => cf⟩,
    f0.le.trans ⟨E, ⟨[], by rw [pt.conds]; simp⟩, ⟨[], by rw [pt.pcs]; simp⟩, ⟨[], by rw [pt.pend]; simp⟩,
      fun r hr => .inr ⟨rfl, fr2 r (by rw [pt1.log]; exact hr)⟩, hroms,
      ⟨t1 ++ t2, by show σ2.acc.toList = _; rw [ht2, ht1, List.append_assoc]⟩, fun _ => rfl⟩,
    by show σ2.pcs = σ.pcs; rw [pt.pcs, f0.pcs], by show σ2.pc = σ.pc; rw [pt.pc, f0.pc],
    by show σ2.conds = σ.conds; rw [pt.conds, f0.conds], by show σ2.pend = σ.pend; rw [pt.pend, f0.pend],
    fun s ha hrom hp => ?_⟩
  · show (σ2.rd r).Ok _
    rw [show σ2.rd r = σ0.rd r by simp only [St.rd, pt.regs]]; exact ok' (ok0.regs r)
  · rw [show σ2.out = σ0.out from pt.out] at hz; exact ok' (ok0.out z hz)
  · rw [show σ2.conds = σ0.conds from pt.conds] at hq
    have := ok0.conds q hq; show q < (σ2.b.vals inp).length; rw [hu, List.length_append]; omega
  · rw [show σ2.pend = σ0.pend from pt.pend] at he; exact ok' (ok0.pend e he)
  · have a0 := f0.agrees s ha
    have hrom1 : RomOk cfg s0 σ1 := fun y hy => hrom y (by
      obtain ⟨tr2, htr2⟩ := pt2.roms; show y ∈ σ2.roms.toList; rw [htr2]; exact List.mem_append_left _ hy)
    have hmem : s.mem = portMem P0 (σ2.acc.toList.map (PA.val (σ2.b.vals inp))) := by
      obtain ⟨u2, hu2⟩ := e2.vals (inp := inp)
      have hA : σ1.acc.toList.map (PA.val (σ2.b.vals inp)) = σ1.acc.toList.map (PA.val (σ1.b.vals inp)) := by
        rw [hu2, accW_append u2 acc1]
      have hp' : PortRun (cellFree cfg) P0 (σ1.acc.toList.map (PA.val (σ1.b.vals inp)) ++
          t2.map (PA.val (σ2.b.vals inp))) := by
        have : PortRun (cellFree cfg) P0 (σ2.acc.toList.map (PA.val (σ2.b.vals inp))) := hp
        rw [ht2, List.map_append, hA] at this; exact this
      obtain ⟨hq1, hq2⟩ := PortRun.append.1 hp'
      have hb := pm1 hrom1 hq1
      rw [hb] at hq2
      rw [ht2, List.map_append, hA, portMem_append, hb, pm2 _ hq2, a0.base, pt1.log, hu1]
      exact storeMem_congr _ _ _ _ fun e he => (Sym.ok_append u1 (ok0.log e he)).2.symm
    refine ⟨a0.running, by rw [a0.pc]; exact pt.pc.symm, fun r => ?_, by rw [hmem]; rfl, a0.input, ?_⟩
    · rw [a0.regs r]
      show _ = (σ2.rd r).val s0 (σ2.b.vals inp)
      rw [show σ2.rd r = σ0.rd r by simp only [St.rd, pt.regs], hu, (Sym.ok_append u (ok0.regs r)).2]
    · show s.output = s0.output ++ σ2.out.toList.map fun y => (y.val s0 (σ2.b.vals inp)).setWidth 8
      rw [a0.output, pt.out, hu]; congr 1; apply List.map_congr_left; intro y hy
      rw [(Sym.ok_append u (ok0.out y hy)).2]
theorem mkOff_ok {vs : List Word} {r : Nat} {m c : Word} {w : Bool} (h : (Sym.reg r m).Ok vs) :
    (mkOff r m c w).Ok vs ∧ (mkOff r m c w).val s0 vs = offVal (vs.getD r 0) c w := by
  unfold mkOff
  split
  · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; exact ⟨h, by simp [Sym.val, offVal]⟩
  · exact ⟨h, rfl⟩

theorem agrees_jump {σ : St} {s s' : State} {pc' : Word} {P : List (Nat × Word × Word × Bool)}
    (ha : Agrees s0 P0 inp σ s) (hef : Effect s s' 0 0 pc') : Agrees s0 P0 inp { σ with pc := pc', pend := P } s' := by
  obtain ⟨hpc, hreg, hmem, hin, hout, hst⟩ := hef
  refine ⟨by rw [hst]; exact ha.running, hpc, fun r => ?_, by rw [hmem]; exact ha.mem,
    by rw [hin]; exact ha.input, by rw [hout]; exact ha.output⟩
  rw [hreg r, if_r0]
  exact ha.regs r

/-- An instruction the lifter reads lazily (`St.lazy`): adding a constant to a register or a lazy
sum, or a branch on a lazy sum being nonzero. -/
theorem and1_cases (x : Word) : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by
  rcases Bool.eq_false_or_eq_true (x.getLsbD 0) with h | h
  · right; ext i hi; by_cases hi0 : i = 0 <;> simp_all [BitVec.getElem_and, BitVec.getLsbD_eq_getElem]
  · left; ext i hi; by_cases hi0 : i = 0 <;> simp_all [BitVec.getElem_and, BitVec.getLsbD_eq_getElem]

theorem bits_len (b : B) (r : Nat) : ∀ ps : List Nat, (b.bits r ps).2.length = ps.length
  | [] => rfl
  | p :: ps => by simp only [B.bits, List.length_cons, bits_len _ r ps]

/-- **A table lookup** (`St.lookup`): the program's register holds the load's value at
`base + x` for the value `x` of register `r`. -/
theorem lookup_ok (hinp : Entry cfg s0 P0 inp) {σ σ1 : St} {r : Nat} {m base : Word} {op : LOp} {y : Sym}
    (h : OkInv cfg inp σ)
    (hr : (Sym.reg r m).Ok (σ.b.vals inp)) (hl : σ.lookup cfg r m base op = some (σ1, y)) :
    σ1 = { σ with b := σ1.b, roms := σ1.roms } ∧ σ.b.Ext σ1.b ∧ (∃ t, σ1.roms.toList = σ.roms.toList ++ t) ∧
      y.Ok (σ1.b.vals inp) ∧
      ∀ s, Agrees s0 P0 inp σ s → RomOk cfg s0 σ1 → PortOk cfg P0 inp σ →
        op.load s.mem (base + (σ.b.vals inp).getD r 0) = y.val s0 (σ1.b.vals inp) := by
  unfold St.lookup at hl
  dsimp only at hl
  split at hl
  · rename_i hc1
    split at hl
    · rename_i hc2
      simp only [Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, ne_eq] at hc1 hc2
      obtain ⟨⟨hwf, hne⟩, hchk⟩ := hc2
      obtain ⟨-, hmem⟩ := hc1
      generalize hv : (σ.b.vals inp).getD r 0 = v
      obtain ⟨b1, b2, b3, b4⟩ := bits_res h.nin hr.1 (posOf m)
      have hlenb := bits_len σ.b r (posOf m)
      obtain ⟨k1, k2, k3⟩ := block_res (b := (σ.b.bits r (posOf m)).1) (by rw [b1.1]; exact h.nin) b2
        (by rw [hlenb]; exact hwf) hne
      rw [b3, hv, hlenb] at k3
      have hbits : bitsOf v (posOf m) ∈ bitList (posOf m).length := by
        have := mem_bitList (bitsOf v (posOf m)) (fun x hx => by
          simp only [bitsOf, List.mem_map] at hx; obtain ⟨p, -, rfl⟩ := hx; exact and1_cases _)
        simpa [bitsOf] using this
      have hT := hchk _ hbits
      have hasm := assemble_bits v m (by rw [← hv]; exact hr.2)
      refine ⟨rfl, b1.trans k1, ⟨_, by rw [Array.toList_append, List.toList_toArray]⟩, ⟨k2, mask_ones _⟩,
        fun s ha hrom hp => ?_⟩
      simp only [Sym.val]
      rw [k3, hT, hasm]
      obtain ⟨hall, hnone⟩ := hmem _ hbits
      rw [hasm] at hall hnone
      rw [ha.base, load_storeMem_none op _ _ _ _ (Option.isNone_iff_eq_none.1 hnone)]
      have := load_of_bytes op (baseMem s0 P0 inp σ) (base + v) (cfg.romWord (base + v)) 0 (fun i hi => by
        have hi8 : i < 8 := Nat.lt_of_lt_of_le hi (bytes_le8 _)
        rw [base_ro hinp h hp (romOk_ro (hall i (List.mem_range.2 hi))).2]
        rw [Nat.zero_add, Cfg.romWord, byte_read64 _ _ i hi8]
        refine hrom _ ?_
        simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range]
        right
        exact ⟨bitsOf v (posOf m), hbits, i, hi, by rw [hasm]⟩)
      simpa using this
    · simp at hl
  · simp at hl

/-- `B.root` names the same value, in a register of the program. -/
theorem root_val {b : B} (hl : inp.length = b.nin) : ∀ (n r : Nat) (c : Word), r < (b.vals inp).length →
    (b.root n r c).1 < (b.vals inp).length ∧
      (b.vals inp).getD (b.root n r c).1 0 + (b.root n r c).2 = (b.vals inp).getD r 0 + c
  | 0, _, _, h => ⟨h, rfl⟩
  | n + 1, r, c, h => by
    unfold B.root
    split
    · rename_i i d _
      split
      · rename_i hh
        obtain ⟨-, hv⟩ := B.holds_get hl hh
        have hw : i < r := by
          simp only [B.holds, Bool.and_eq_true, decide_eq_true_eq] at hh; exact hh.2
        obtain ⟨h1, h2⟩ := root_val hl n i (c + d) (by omega)
        refine ⟨h1, h2.trans ?_⟩
        rw [hv]
        show _ = (b.vals inp).getD i 0 + d + c
        rw [BitVec.add_assoc, BitVec.add_comm d c]
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩

/-- `neOff` says when two values differ. -/
theorem neOff_ne {vs : List Word} {x y : Sym} {p : Nat × Word × Bool} (h : neOff x y = some p) (hx : x.Ok vs) (hy : y.Ok vs) :
    p.1 < vs.length ∧ (offVal (vs.getD p.1 0) p.2.1 p.2.2 ≠ 0 → x.val s0 vs ≠ y.val s0 vs) := by
  unfold neOff at h
  split at h
  · rename_i r m c w k
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hx.1, fun hn => by simp only [Sym.val, hk]; exact hn⟩
    · split at h
      · cases h
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        refine ⟨hx.1, fun hn he => hn ?_⟩
        simp only [Bool.not_eq_true] at hw
        simp only [Sym.val, offVal, hw, Bool.false_eq_true, ite_false] at he ⊢
        bv_omega
  · rename_i k r m c
    simp only [Option.some.injEq] at h; subst h
    refine ⟨hy.1, fun hn he => hn ?_⟩
    simp only [Sym.val, offVal, Bool.false_eq_true, ite_false] at he ⊢
    bv_omega
  · cases h

theorem lazy_ok (hinp : Entry cfg s0 P0 inp) {len : Word} {σ σ' : St} {i : Instr} {dirs dirs' : List Bool} (h : OkInv cfg inp σ)
    (hl : σ.lazy cfg len i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 P0 inp σ s → FetchedLen s i len → (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) →
        RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' (step s) := by
  unfold St.lazy at hl
  split at hl
  · -- add with a constant
    rename_i rd rs1 rs2
    have key : ∀ (y : Sym), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 P0 inp σ s → y.val s0 (σ.b.vals inp) = s.reg rs1 + s.reg rs2) →
        some (σ.wr len rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 P0 inp σ s → FetchedLen s (.rtype .add rd rs1 rs2) len →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' (step s) := by
      intro y hy hv he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + len) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ _ _ => ?_⟩
      have he := step_rtype hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha]; exact he
    split at hl
    · rename_i c r m h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs2; rw [h2] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp [Sym.val, offVal, BitVec.add_comm]
    · rename_i r m c h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [h1] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp [Sym.val, offVal]
    · rename_i c r m c' h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs2; rw [h2] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c' + c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp only [Sym.val, offVal, Bool.false_eq_true, ite_false]; bv_omega
    · rename_i r m c' c h1 h2
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [h1] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c' + c) (w := false) hrk
      refine key _ o1 (fun s ha => ?_) hl
      rw [o2, ha.regs rs1, ha.regs rs2, h1, h2]; simp only [Sym.val, offVal, Bool.false_eq_true, ite_false]; bv_omega
    · simp at hl
  · -- a load from a read-only table
    rename_i op rd rs1 imm
    split at hl
    · rename_i r m c hc
      obtain ⟨⟨σ1, y⟩, hlk, he⟩ := Option.map_eq_some_iff.1 hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hc] at this; exact this
      obtain ⟨e1, ext1, ⟨tr, htr⟩, hy, hval⟩ := lookup_ok hinp h hrk hlk
      have h1 : OkInv cfg inp σ1 := by
        have := h.ext ext1; rw [e1]; exact ok_roms this
      have hres : Res (s0 := s0) inp σ1.b (σ1.b, y) (y.val s0 (σ1.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ1.pc + len) h1 hres
      have le1 : St.Le cfg σ σ1 := by
        rw [e1]; exact ⟨ext1, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq rfl, ⟨tr, by rw [← htr, e1]⟩,
          ⟨[], by simp⟩, id⟩
      have hpcs : σ1.pcs = σ.pcs := by rw [e1]
      have hpc1 : σ1.pc = σ.pc := by rw [e1]
      refine ⟨k1, le1.trans k2, by simp only [St.wr, wrTo_pcs, hpcs], fun s ha hf _ hrom hpo => ?_⟩
      have a1 : Agrees s0 P0 inp σ1 s := by
        have := ha.ext h ext1; rw [e1]; exact agrees_roms this
      have hrom1 : RomOk cfg s0 σ1 := fun x hx => hrom x (by simpa [St.wr] using hx)
      have he := step_load hf
      have hx : s.reg rs1 + imm.signExtend 64 = (c + imm.signExtend 64) + (σ.b.vals inp).getD r 0 := by
        rw [ha.regs rs1, hc]; simp only [Sym.val, offVal, Bool.false_eq_true, ite_false]; bv_omega
      rw [hx, hval s ha hrom1 (PortOk.of_le h (le1.trans k2) hpo), ha.pc, ← hpc1] at he
      exact wrTo_agrees a1 h1 hres he
    · simp at hl
  · -- addi
    rename_i rd rs1 imm
    have key : ∀ (y : Sym) (g : Word → Word), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 P0 inp σ s → y.val s0 (σ.b.vals inp) = g (s.reg rs1) + imm.signExtend 64) →
        (∀ x, g x = x) →
        some (σ.wr len rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 P0 inp σ s → FetchedLen s (.itype .addi rd rs1 imm) len →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' (step s) := by
      intro y g hy hv hg he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + len) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ _ _ => ?_⟩
      have he := step_itype hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha, hg]; exact he
    split at hl
    · rename_i r m hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := imm.signExtend 64) (w := false) hrk
      refine key _ id o1 (fun s ha => ?_) (fun _ => rfl) hl
      rw [o2, ha.regs rs1, hr]; rfl
    · rename_i r m c hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      obtain ⟨o1, o2⟩ := mkOff_ok (s0 := s0) (c := c + imm.signExtend 64) (w := false) hrk
      refine key _ id o1 (fun s ha => ?_) (fun _ => rfl) hl
      rw [o2, ha.regs rs1, hr]; simp [Sym.val, offVal, BitVec.add_assoc]
    · simp at hl
  · -- addiw
    rename_i rd rs1 imm
    have key : ∀ (y : Sym), y.Ok (σ.b.vals inp) →
        (∀ s, Agrees s0 P0 inp σ s → y.val s0 (σ.b.vals inp) = addiwEval (s.reg rs1) imm) →
        some (σ.wr len rd σ.b y, dirs) = some (σ', dirs') →
        OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
          ∀ s, Agrees s0 P0 inp σ s → FetchedLen s (.addiw rd rs1 imm) len →
            (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' → Agrees s0 P0 inp σ' (step s) := by
      intro y hy hv he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      have hres : Res (s0 := s0) inp σ.b (σ.b, y) (y.val s0 (σ.b.vals inp)) := Res.self hy rfl
      obtain ⟨k1, k2⟩ := wrTo_ok (rd := rd) (pc' := σ.pc + len) h hres
      refine ⟨k1, k2, wrTo_pcs .., fun s ha hf _ _ _ => ?_⟩
      have he := step_addiw hf
      rw [ha.pc] at he
      refine wrTo_agrees ha h hres ?_
      rw [hv s ha]; exact he
    split at hl
    · rename_i r m hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      refine key _ (show (Sym.off r m (imm.signExtend 64) true).Ok _ from hrk) (fun s ha => ?_) hl
      rw [ha.regs rs1, hr]
      simp only [Sym.val]
      rw [show addiwEval ((σ.b.vals inp).getD r 0) imm =
        addiwEval (offVal ((σ.b.vals inp).getD r 0) 0 false) imm by simp [offVal], addiw_offVal]
      simp
    · rename_i r m c w hr
      have hrk : (Sym.reg r m).Ok (σ.b.vals inp) := by have := h.regs rs1; rw [hr] at this; exact this
      refine key _ (show (Sym.off r m (c + imm.signExtend 64) true).Ok _ from hrk) (fun s ha => ?_) hl
      rw [ha.regs rs1, hr]
      simp only [Sym.val]
      rw [addiw_offVal]
    · simp at hl
  · -- a branch on a lazy sum
    rename_i op rs1 rs2 imm
    split at hl
    · rename_i d dirs''
      split at hl
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨hne, hal⟩ := hc
        obtain ⟨⟨r, c, w⟩, hoff, he⟩ := Option.map_eq_some_iff.1 hl
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hr, hdiff⟩ := neOff_ne (s0 := s0) hoff (h.regs rs1) (h.regs rs2)
        obtain ⟨hq, hqv⟩ := root_val h.nin σ.b.ops.size r c hr
        generalize hqe : σ.b.root σ.b.ops.size r c = q at hq hqv ⊢
        refine ⟨⟨h.nin, h.regs, h.log, h.out, h.conds, fun e he => ?_, h.nport, h.acc, h.unflushed, h.carry⟩,
          ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[(q.1, ones, q.2, w)], rfl⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩,
            ⟨[], by simp⟩, id⟩, rfl,
          fun s ha hf hp _ _ => ?_⟩
        · rcases List.mem_append.1 he with he | he
          · exact h.pend e he
          · rw [List.mem_singleton.1 he]; exact ⟨hq, by simp [ones]⟩
        · have hv := hp (q.1, ones, q.2, w) (by simp)
          have hv' : offVal ((σ.b.vals inp).getD r 0) c w ≠ 0 := by
            intro h0; apply hv
            show offVal ((σ.b.vals inp).getD q.1 0) q.2 w = 0
            unfold offVal at h0 ⊢; rw [hqv]; exact h0
          have hx : s.reg rs1 ≠ s.reg rs2 := by rw [ha.regs rs1, ha.regs rs2]; exact hdiff hv'
          have hcd : op.cond (s.reg rs1) (s.reg rs2) = d := by
            unfold neDir at hne
            cases op <;> cases d <;> simp_all [BOp.cond]
          have hef := step_branch hf (fun hcnd => by
            rw [hcd] at hcnd; subst hcnd; rw [ha.pc]; simpa using hal)
          rw [hcd, ha.pc] at hef
          exact agrees_jump ha hef
      · simp at hl
    · simp at hl
  · simp at hl


/-- **One instruction**: lazily, or with its operands written and then as `liftCore` says, or,
when that does not lift, after the stores were written into the port (`flush_ok`). -/
theorem liftInstr_ok (hinp : Entry cfg s0 P0 inp) {len : Word} {σ σ' : St} {i : Instr} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftInstr cfg σ len i dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ'.pcs = σ.pcs ∧
      ∀ s, Agrees s0 P0 inp σ s → FetchedLen s i len → (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' →
        Agrees s0 P0 inp σ' (step s) := by
  unfold liftInstr at hl
  split at hl
  · rename_i p hp
    simp only [Option.some.injEq] at hl; subst hl
    obtain ⟨k1, k2, k3, k4⟩ := lazy_ok hinp h hp
    exact ⟨k1, k2, k3, fun s ha hf _ hpd hr hpo => k4 s ha hf hpd hr hpo⟩
  · obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    have f := forceRegs_ok (s0 := s0) (P0 := P0) _ h h1
    split at h2
    · rename_i p hp
      simp only [Option.some.injEq] at h2; subst h2
      obtain ⟨k1, k2, k3, k4⟩ := liftCore_ok hinp f.ok hp
      exact ⟨k1, f.le.trans k2, k3.trans f.pcs, fun s ha hf hc _ hr hpo => k4 s (f.agrees s ha) hf hc hr hpo⟩
    · split at h2
      · obtain ⟨σ2, hfl, h3⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨l1, l2, l3, -, -, -, l7⟩ := flush_ok hinp f.ok hfl
        obtain ⟨k1, k2, k3, k4⟩ := liftCore_ok hinp l1 h3
        refine ⟨k1, f.le.trans (l2.trans k2), by rw [k3, l3, f.pcs], fun s ha hf hc _ hr hpo => ?_⟩
        have hp2 := PortOk.of_le l1 k2 hpo
        have hr2 : RomOk cfg s0 σ2 := fun x hx => hr x (by
          obtain ⟨-, -, -, -, -, ⟨tr, htr⟩, -, -⟩ := k2; rw [htr]; exact List.mem_append_left _ hx)
        exact k4 s (l7 s (f.agrees s ha) hr2 hp2) hf hc hr hpo
      · simp at h2

/-- One instruction fetched at the pc. Its bytes are the entry memory's when no store of the log
covers them and, after a flush, they are bytes no store reaches. -/
theorem liftOne_ok (hinp : Entry cfg s0 P0 inp) {σ σ' : St} {dirs dirs' : List Bool}
    (h : OkInv cfg inp σ) (hl : liftOne cfg σ dirs = some (σ', dirs')) :
    OkInv cfg inp σ' ∧ St.Le cfg σ σ' ∧ σ.pc ∈ σ'.pcs.toList ∧
      ∀ s, Agrees s0 P0 inp σ s → s0.mem.read32 σ.pc = cfg.code σ.pc →
        (∀ i < 4, ∀ r ∈ σ.log, r.covers (σ.pc + BitVec.ofNat 64 i) = false) →
        (σ.flushed = true → ∀ i < 4, cfg.ro (σ.pc + BitVec.ofNat 64 i) = true) →
        (∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1) →
        (∀ e ∈ σ'.pend, PendHolds (σ'.b.vals inp) e) → RomOk cfg s0 σ' → PortOk cfg P0 inp σ' →
        Agrees s0 P0 inp σ' (step s) := by
  unfold liftOne at hl
  split at hl
  · rename_i hal
    split at hl
    · rename_i i len hdec
      have hp : OkInv cfg inp { σ with pcs := σ.pcs.push σ.pc } :=
        ⟨h.nin, h.regs, h.log, h.out, h.conds, h.pend, h.nport, h.acc, h.unflushed, h.carry⟩
      obtain ⟨k1, k2, k3, k4⟩ := liftInstr_ok (s0 := s0) hinp hp hl
      have le0 : St.Le cfg σ { σ with pcs := σ.pcs.push σ.pc } :=
        ⟨B.Ext.refl _, ⟨[], by simp⟩, ⟨[σ.pc], by simp⟩, ⟨[], by simp⟩, LogLe.of_eq (by simp), ⟨[], by simp⟩,
          ⟨[], by simp⟩, id⟩
      refine ⟨k1, le0.trans k2, by rw [k3]; simp,
        fun s ha hcode hcov hro hc hpd hr hpo => k4 s ⟨ha.running, ha.pc, ha.regs, ha.mem, ha.input, ha.output⟩
          ⟨ha.running, by rw [ha.pc]; exact hal, ?_⟩ hc hpd hr hpo⟩
      have hpσ : PortOk cfg P0 inp σ := PortOk.of_le h (le0.trans k2) hpo
      show decodeAt s = some (i, len)
      rw [decodeAt_eq, fetch, ha.pc, read32_congr (m' := s0.mem) (fun j hj => ?_), hcode]
      · exact hdec
      · rw [agrees_byte ha, show σ.log.reverse.find? (·.covers (σ.pc + BitVec.ofNat 64 j)) = none by
          rw [List.find?_eq_none]; intro r hr; simp [hcov j hj r (List.mem_reverse.1 hr)]]
        exact base_ro hinp h hpσ (fun hf => hro hf j hj)
    · simp at hl
  · simp at hl

theorem liftN_le (hinp : Entry cfg s0 P0 inp) :
    ∀ (n : Nat) {σ σf : St} {dirs dirs' : List Bool}, OkInv cfg inp σ → liftN cfg n σ dirs = some (σf, dirs') →
      OkInv cfg inp σf ∧ St.Le cfg σ σf
  | 0, _, _, _, _, h, hl => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨h, St.Le.refl _⟩
  | n + 1, σ, σf, dirs, dirs', h, hl => by
    obtain ⟨⟨σ', d'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨k1, k2, -, -⟩ := liftOne_ok (s0 := s0) (P0 := P0) hinp h h1
    obtain ⟨m1, m2⟩ := liftN_le hinp n k1 h2
    exact ⟨m1, k2.trans m2⟩

theorem runFrom_succ {n k : Nat} {s : State} (h : s.status = .running) :
    runFrom (n + 1) k s = runFrom n (k + 1) (step s) := by
  simp [runFrom, h]

theorem liftN_sound (hinp : Entry cfg s0 P0 inp) :
    ∀ (n : Nat) {σ σf : St} {dirs dirs' : List Bool} (s : State) (k : Nat), OkInv cfg inp σ → Agrees s0 P0 inp σ s →
      liftN cfg n σ dirs = some (σf, dirs') →
      (∀ p ∈ σf.pcs.toList, s0.mem.read32 p = cfg.code p ∧ ∀ r ∈ σf.log, r.overlaps p 4 = false) →
      (σf.flushed = true → ∀ p ∈ σf.pcs.toList, ∀ i < 4, cfg.ro (p + BitVec.ofNat 64 i) = true) →
      (∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
      (∀ e ∈ σf.pend, PendHolds (σf.b.vals inp) e) → RomOk cfg s0 σf → PortOk cfg P0 inp σf →
      Agrees s0 P0 inp σf (runFrom n k s).2 ∧ (runFrom n k s).1 = k + n
  | 0, _, _, _, _, s, k, _, ha, hl, _, _, _, _, _, _ => by
    simp only [liftN, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨ha, rfl⟩
  | n + 1, σ, σf, dirs, dirs', s, k, h, ha, hl, hpc, hro, hc, hpd, hr, hpo => by
    obtain ⟨⟨σ', d'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨k1, k2, k3, k4⟩ := liftOne_ok (s0 := s0) (P0 := P0) hinp h h1
    obtain ⟨-, le⟩ := liftN_le (s0 := s0) (P0 := P0) hinp n k1 h2
    have hle := le
    obtain ⟨e, ⟨tc, hcs⟩, ⟨tp, hps⟩, ⟨tq, hqs⟩, -, ⟨tr, hrs⟩, -, -⟩ := hle
    obtain ⟨-, -, -, -, hls, -, -, hfl⟩ := k2.trans le
    have hpm : σ.pc ∈ σf.pcs.toList := by rw [hps]; exact List.mem_append_left _ k3
    have hp := hpc σ.pc hpm
    have hcov : ∀ i < 4, ∀ r ∈ σ.log, r.covers (σ.pc + BitVec.ofNat 64 i) = false := by
      intro i hi r hr0
      rcases hls r hr0 with ⟨r', hr', hw⟩ | ⟨hf, hfree⟩
      · exact byte_far r σ.pc 4 i hi (by decide) (overlaps_within hw (by decide) (hp.2 r' hr'))
      · cases hcv : r.covers (σ.pc + BitVec.ofNat 64 i)
        · rfl
        · have := hfree _ hcv; rw [hro hf σ.pc hpm i hi] at this; cases this
    have hro' : σ.flushed = true → ∀ i < 4, cfg.ro (σ.pc + BitVec.ofNat 64 i) = true :=
      fun hf => hro (hfl hf) σ.pc hpm
    have hc' : ∀ q ∈ σ'.conds.toList, (σ'.b.vals inp).getD q 0 = 1 := by
      intro q hq
      obtain ⟨t, ht⟩ := e.vals (inp := inp)
      have := hc q (by rw [hcs]; exact List.mem_append_left _ hq)
      rw [ht, getD_append_lt (k1.conds q hq)] at this
      exact this
    have hpd' : ∀ e' ∈ σ'.pend, PendHolds (σ'.b.vals inp) e' := by
      intro e' he'
      obtain ⟨t, ht⟩ := e.vals (inp := inp)
      have := hpd e' (by rw [hqs]; exact List.mem_append_left _ he')
      unfold PendHolds at this ⊢
      rw [ht, getD_append_lt (k1.pend e' he').1] at this
      exact this
    have hr' : RomOk cfg s0 σ' := fun x hx => hr x (by rw [hrs]; exact List.mem_append_left _ hx)
    have a' := k4 s ha hp.1 hcov hro' hc' hpd' hr' (PortOk.of_le k1 le hpo)
    rw [runFrom_succ ha.running]
    obtain ⟨r1, r2⟩ := liftN_sound hinp n (step s) (k + 1) k1 a' h2 hpc hro hc hpd hr hpo
    exact ⟨r1, by rw [r2]; omega⟩

theorem knownOf_spec {cfg : Cfg} {r : Reg} {c : Word} (h : cfg.knownOf r = some c) : (r, c) ∈ cfg.known := by
  unfold Cfg.knownOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_of_find?_eq_some hp
  have he : p.1 = r := by simpa using List.find?_some hp
  rw [← he]; exact this

theorem start_ok (hinp : Entry cfg s0 P0 inp) (hn : inp.length = cfg.srcs.length + cfg.nport) (pc : Word) :
    OkInv cfg inp (St.start cfg pc) ∧ ∀ s, s = s0 → s0.status = .running → s0.pc = pc →
      (∀ p ∈ cfg.known, s0.reg p.1 = p.2) → Agrees s0 P0 inp (St.start cfg pc) s := by
  have hl : inp.length = (St.start cfg pc).b.nin := hn
  refine ⟨⟨hl, fun r => ?_, by simp [St.start], by simp [St.start], by simp [St.start],
    by simp [St.start], rfl, by simp [St.start], fun _ => rfl, fun h => by cases h⟩, ?_⟩
  · simp only [St.rd, St.start]
    split; · trivial
    split; · trivial
    split
    · rename_i _ _ hm
      exact (input_val hinp hl hm).1
    · trivial
  · rintro s rfl hrun hpc hknown
    refine ⟨hrun, hpc, fun r => ?_, rfl, rfl, by simp [St.start]⟩
    simp only [St.rd, St.start]
    split
    · rename_i hr; subst hr; rfl
    split
    · rename_i c hc; exact hknown _ (knownOf_spec hc)
    split
    · rename_i _ _ hm
      exact (input_val hinp hl hm).2.symm
    · rfl

/-- **The region's end.** `St.finish` adds one condition register per check and writes every lazy
sum: the machine values are the same, and if the final condition registers are `1`, so are the
earlier ones and every pending condition holds. -/
theorem finish_ok {σ σf : St} (h : OkInv cfg inp σ) (hf : σ.finish = some σf) :
    OkInv cfg inp σf ∧ σf.pcs = σ.pcs ∧ σf.pc = σ.pc ∧ σ.b.Ext σf.b ∧ σf.roms = σ.roms ∧
      (∀ s, Agrees s0 P0 inp σ s → Agrees s0 P0 inp σf s) ∧
      ((∀ q ∈ σf.conds.toList, (σf.b.vals inp).getD q 0 = 1) →
        (∀ q ∈ σ.conds.toList, (σ.b.vals inp).getD q 0 = 1) ∧ ∀ e ∈ σ.pend, PendHolds (σ.b.vals inp) e) ∧
      σf.acc = σ.acc ∧ σf.flushed = σ.flushed := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · rename_i hck
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hck
    obtain ⟨hcov, hks⟩ := hck
    have hr : ∀ k ∈ checksOf σ.pend, k.r < (σ.b.vals inp).length := by
      intro k hk; rw [B.vals_length h.nin]; exact (hks k hk).2
    obtain ⟨c1, -, c3, c4⟩ := chks_res (checksOf σ.pend) σ.b h.nin hr
    have h1 := h.ext c1
    have ok1 : OkInv cfg inp
        { σ with b := (σ.b.chks (checksOf σ.pend)).1, conds := σ.conds ++ (σ.b.chks (checksOf σ.pend)).2.toArray } := by
      refine ⟨h1.nin, h1.regs, h1.log, h1.out, fun q hq => ?_, h1.pend, h1.nport, h1.acc, h1.unflushed, h1.carry⟩
      simp only [Array.toList_append, List.mem_append, List.toList_toArray] at hq
      rcases hq with hq | hq
      · exact h1.conds q hq
      · exact c3 q hq
    obtain ⟨σ2, h2, hf2⟩ := Option.bind_eq_some_iff.1 hf
    have f2 := forceRegs_ok (s0 := s0) (P0 := P0) _ ok1 h2
    obtain ⟨σ3, h3, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    have f3 := forceLog_ok (s0 := s0) (P0 := P0) _ _ f2.ok h3
    split at hf3
    · simp only [Option.some.injEq] at hf3; subst σ3
      have f := f2.trans f3
      refine ⟨f.ok, f.pcs, f.pc, c1.trans f.le.1, f.roms, fun s ha => f.agrees s ?_, fun hc => ?_, f.acc, f.flushed⟩
      · have a1 := ha.ext h c1
        exact ⟨a1.running, a1.pc, a1.regs, a1.mem, a1.input, a1.output⟩
      · obtain ⟨t, ht⟩ := f.le.1.vals (inp := inp)
        obtain ⟨t1, ht1⟩ := c1.vals (inp := inp)
        have hc1 : ∀ q ∈ σ.conds.toList ++ (σ.b.chks (checksOf σ.pend)).2,
            ((σ.b.chks (checksOf σ.pend)).1.vals inp).getD q 0 = 1 := by
          intro q hq
          have hq' : q ∈ σf.conds.toList := by
            rw [f.conds]; simpa [Array.toList_append] using hq
          have := hc q hq'
          rcases List.mem_append.1 hq with hq | hq
          · rw [ht, getD_append_lt (h1.conds q hq)] at this; exact this
          · rw [ht, getD_append_lt (c3 q hq)] at this; exact this
        refine ⟨fun q hq => ?_, fun e he => ?_⟩
        · have := hc1 q (List.mem_append_left _ hq)
          rw [ht1, getD_append_lt (h.conds q hq)] at this; exact this
        · obtain ⟨k, hk, hcv⟩ := hcov e he
          obtain ⟨q, hq, hv⟩ := c4 k hk
          have h1q := hc1 q (List.mem_append_right _ hq)
          rw [hv] at h1q
          have hult := bit_eq_one h1q
          simp only [Chk.covers, Bool.and_eq_true, beq_iff_eq] at hcv
          obtain ⟨⟨her, hew⟩, hcov2⟩ := hcv
          unfold PendHolds
          rw [her, hew]
          exact chk_sound _ k.a k.K _ k.w (hks k hk).1 hult hcov2
    · simp at hf3
  · simp at hf

end inv

/-- `St.finish` leaves no lazy sum in a register or a stack slot. -/
theorem finish_noOff {σ σf : St} (hf : σ.finish = some σf) :
    (∀ r, (σf.rd r).isOff = false) ∧ (∀ e ∈ σf.log, e.y.isOff = false) ∧ ∀ z ∈ σf.out.toList, z.isOff = false := by
  unfold St.finish at hf
  dsimp only at hf
  split at hf
  · obtain ⟨σ2, -, hf2⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨σ3, -, hf3⟩ := Option.bind_eq_some_iff.1 hf2
    split at hf3
    · rename_i hno
      simp only [Option.some.injEq] at hf3; subst hf3
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hno
      refine ⟨fun r => hno.1.1 r (List.mem_finRange r), hno.1.2, fun z hz => ?_⟩
      have := Array.all_eq_true.1 hno.2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      simpa using this k (by simpa using hk)
    · simp at hf3
  · simp at hf

/-- **The lifter's invariant at a region's end**: for every input list of the program's length
whose first words are the inputs `cfg.srcs` names at some entry state, the final state names
registers of the program, its accesses' reads are the port-read inputs, and before a flush it has
no access. -/
theorem lift_ok {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) {s0 : State} {P0 : Mem} {inp : List Word} (hinp : Entry cfg s0 P0 inp)
    (hn : inp.length = cfg.srcs.length + cfg.nport) : OkInv cfg inp L.fin := by
  unfold lift at hL
  split at hL
  · rename_i σ hσ
    split at hL
    · obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      obtain ⟨o1, -⟩ := start_ok (cfg := cfg) hinp hn pc
      obtain ⟨okσ, -⟩ := liftN_le hinp n o1 hσ
      exact (finish_ok (s0 := s0) (P0 := P0) okσ hfin).1
    · simp at hL
  · simp at hL

/-- Every port access of a lifted region reads a port-read input: input `cfg.srcs.length + j` for
some `j < cfg.nport`. -/
theorem lift_acc_rd {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) :
    ∀ x ∈ L.fin.acc.toList, cfg.srcs.length ≤ x.rd ∧ x.rd < cfg.srcs.length + cfg.nport := by
  let s0 : State := ⟨0, fun _ => 0, fun _ => 0, [], [], .running⟩
  have h := lift_ok hL (s0 := s0) (P0 := s0.mem) (inp := cfg.srcs.map (srcVal s0) ++ List.replicate cfg.nport 0)
    ⟨⟨_, rfl⟩, fun _ _ => rfl⟩ (by simp)
  intro x hx
  exact ⟨(h.acc x hx).2.1, (h.acc x hx).2.2.1⟩

/-- A lifted region that never wrote its stores into the port made no port access. -/
theorem lift_acc_flushed {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (h : L.fin.flushed = false) : L.fin.acc = #[] := by
  let s0 : State := ⟨0, fun _ => 0, fun _ => 0, [], [], .running⟩
  exact (lift_ok hL (s0 := s0) (P0 := s0.mem) (inp := cfg.srcs.map (srcVal s0) ++ List.replicate cfg.nport 0)
    ⟨⟨_, rfl⟩, fun _ _ => rfl⟩ (by simp)).unflushed h

/-- **A lifted region runs as its program says.** For every configuration `cfg`, start `pc`,
length `n`, directions and lifted region `L` (`lift cfg pc n dirs = some L`), and every machine
state `s0` running at `pc`: let `inp` be the input words `cfg.srcs` names at `s0` followed by the
`cfg.nport` port reads `prd`, and `vs` the registers of the program's run on them
(`evalOps inp L.prog.ops`). If every condition register of `L` is `1` in `vs`, the registers
`cfg.known` names hold their values, `s0`'s memory holds `cfg.code` at each pc of the region and
`cfg.rom` at each read-only address it read, the port memory `P0` at entry is `s0`'s memory outside
the carried stores, and the region's port accesses (their words read off `vs`) run against `P0`,
then after `n` steps the machine has executed `n` instructions, runs at `L.fin.pc`, and its
registers, memory (the region's stores over the entry memory, or after a flush over the port's
cells), input and output (the entry output and the bytes the region wrote) are those
`Agrees s0 P0 inp L.fin` reads off `vs`. `lift` itself checks that no store shares a byte with an
instruction the region fetched and that, once the stores went into the port, every fetched byte is
one no store reaches.

Who discharges the hypotheses: `hinp`, the condition registers and the program registers' values
come from the proof of the program's relation (`Dsig.Compiler.Arx.rel_sound`, `lift_out`) with the
input words wired to the machine state's and the port reads to the memory argument's; `hknown`
from the state the region starts in (the stack pointer and return address the code before it set);
`hcode` and `hrom` from the ELF loader (the text and data segments in memory,
`RvLift.Elf.initState`) and from no store having written them; `hP0` and `hport` from the memory
argument that checks the accesses of every region (`RvLift.Arx.PortRun`, discharged from the
memory check's validity by the plan's soundness). -/
theorem lift_sound {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp : List Word) {prd : List Word} (hinp : inp = cfg.srcs.map (srcVal s0) ++ prd) (hprd : prd.length = cfg.nport)
    (hknown : ∀ p ∈ cfg.known, s0.reg p.1 = p.2)
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ L.fin.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hcond : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1)
    (P0 : Mem) (hP0 : ∀ x, (∀ p ∈ cfg.carry, ¬ (x - p.1).toNat < p.2.bytes) → s0.mem x = P0 x)
    (hport : PortRun (cellFree cfg) P0 (L.fin.acc.toList.map (PA.val (evalOps inp L.prog.ops)))) :
    (run n s0).1 = n ∧ Agrees s0 P0 inp L.fin (run n s0).2 := by
  have he : Entry cfg s0 P0 inp := ⟨⟨prd, hinp⟩, hP0⟩
  have hn : inp.length = cfg.srcs.length + cfg.nport := by rw [hinp, List.length_append, List.length_map, hprd]
  unfold lift at hL
  split at hL
  · rename_i σ hσ
    split at hL
    · rename_i hap
      obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      obtain ⟨o1, a1⟩ := start_ok (cfg := cfg) he hn pc
      obtain ⟨okσ, -⟩ := liftN_le (s0 := s0) (P0 := P0) he n o1 hσ
      obtain ⟨-, fpcs, -, fext, froms, fag, fc, facc, -⟩ := finish_ok (s0 := s0) (P0 := P0) okσ hfin
      obtain ⟨hc1, hc2⟩ := fc hcond
      simp only [codeApart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hap
      obtain ⟨hap1, hap2⟩ := hap
      have hap' : ∀ p ∈ σ.pcs.toList, ∀ r ∈ σ.log, r.overlaps p 4 = false := by
        intro p hp r hr
        have := List.all_eq_true.1 hap1 r hr
        rw [← Array.all_toList] at this
        simpa using List.all_eq_true.1 this p hp
      have hro : σ.flushed = true → ∀ p ∈ σ.pcs.toList, ∀ i < 4, cfg.ro (p + BitVec.ofNat 64 i) = true := by
        intro hf p hp i hi
        rcases hap2 with h2 | h2
        · rw [hf] at h2; cases h2
        · have := Array.all_eq_true.1 h2
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          have := this k (by simpa using hk)
          simp only [List.all_eq_true, List.mem_range] at this
          simpa using this i hi
      have hpσ : PortOk cfg P0 inp σ := by
        have hp' : PortOk cfg P0 inp σf := hport
        obtain ⟨u, hu⟩ := fext.vals (inp := inp)
        unfold PortOk at hp' ⊢
        rw [facc, hu, accW_append u okσ.acc] at hp'
        exact hp'
      obtain ⟨r1, r2⟩ := liftN_sound he n s0 0 o1 (a1 s0 rfl hrun hpc hknown) hσ
        (fun p hp => ⟨hcode p (by simp only at hp ⊢; rw [fpcs]; exact hp), hap' p hp⟩) hro hc1 hc2
        (fun x hx => hrom x (by simp only; rw [froms]; exact hx)) hpσ
      exact ⟨by simpa [run] using r2, fag _ r1⟩
    · simp at hL
  · simp at hL

/-! ## In the words an `ArxCo` instance commits -/

/-- A symbol's value read off the program's output words `out`: a register symbol is the output
word that carries it. -/
def Lifted.outVal (L : Lifted) (s0 : State) (out : List Word) : Sym → Word
  | .reg i _ => out.getD (L.prog.outputs.idxOf i) 0
  | y => y.val s0 []

/-- A port access's words read off an instance's words: the key and the written word from the
output words that carry their registers, the word read from the input words (for a read, it is
also the word written). -/
def Lifted.accVal (L : Lifted) (s0 : State) (inp out : List Word) (x : PA) : PW :=
  ⟨L.outVal s0 out (.reg x.key ones), inp.getD x.rd 0,
    match x.wr with
    | some w => L.outVal s0 out (.reg w ones)
    | none => inp.getD x.rd 0⟩

theorem getD_map_idxOf {outs : List Nat} {f : Nat → Word} {i : Nat} (h : i ∈ outs) :
    (outs.map f).getD (outs.idxOf i) 0 = f i := by
  have hi := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp

theorem outVal_eq {L : Lifted} {s0 : State} {inp : List Word} {y : Sym} (hn : y.isOff = false)
    (hy : ∀ i nz, y = .reg i nz → i ∈ L.prog.outputs) :
    L.outVal s0 (L.prog.eval inp) y = y.val s0 (evalOps inp L.prog.ops) := by
  cases y with
  | reg i nz =>
    simp only [Lifted.outVal, Prog.eval, Sym.val]
    exact getD_map_idxOf (hy i nz rfl)
  | off => simp [Sym.isOff] at hn
  | _ => rfl

theorem lift_prog {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) :
    L.prog = ⟨cfg.srcs.length + cfg.nport, L.fin.b.ops.toList, outputsOf L.fin⟩ ∧
      (∀ r, (L.fin.rd r).isOff = false) ∧ (∀ e ∈ L.fin.log, e.y.isOff = false) ∧
      ∀ z ∈ L.fin.out.toList, z.isOff = false := by
  unfold lift at hL
  split at hL
  · split at hL
    · obtain ⟨σf, hfin, rfl⟩ := Option.map_eq_some_iff.1 hL
      exact ⟨rfl, finish_noOff hfin⟩
    · simp at hL
  · simp at hL

/-- **`lift_sound` for committed words.** If an `ArxCo` instance's input, advice and output
words `(inp, adv, out)` are in the relation of the lifted program (`Rel`, which `ArxCo` proves),
its input words are the machine's followed by the port reads (`hinp`, `hprd`, the wiring), its
first `conds.size` output words are `1` (public words the receiver pins), the port memory at entry
is the entry memory outside the carried stores (`hP0`), and the region's accesses, read off the
instance's words (`Lifted.accVal`), run against it (`hport`, the memory argument), then the region
runs as `lift_sound` says with every register, store, access and output byte read off the
instance's words (`Lifted.outVal`). -/
theorem lift_out {cfg : Cfg} {pc : Word} {n : Nat} {dirs : List Bool} {L : Lifted}
    (hL : lift cfg pc n dirs = some L) (s0 : State) (hrun : s0.status = .running) (hpc : s0.pc = pc)
    (inp adv out : List Word) {prd : List Word} (hinp : inp = cfg.srcs.map (srcVal s0) ++ prd) (hprd : prd.length = cfg.nport)
    (hknown : ∀ p ∈ cfg.known, s0.reg p.1 = p.2)
    (hcode : ∀ p ∈ L.fin.pcs.toList, s0.mem.read32 p = cfg.code p)
    (hrom : ∀ x ∈ L.fin.roms.toList, s0.mem x = (cfg.rom x).getD 0)
    (hrel : Rel L.prog inp adv out) (hcond : ∀ q < L.fin.conds.size, out.getD q 0 = 1)
    (P0 : Mem) (hP0 : ∀ x, (∀ p ∈ cfg.carry, ¬ (x - p.1).toNat < p.2.bytes) → s0.mem x = P0 x)
    (hport : PortRun (cellFree cfg) P0 (L.fin.acc.toList.map (L.accVal s0 inp out))) :
    (run n s0).1 = n ∧ (run n s0).2.status = .running ∧ (run n s0).2.pc = L.fin.pc ∧
      (∀ r, (run n s0).2.reg r = L.outVal s0 out (L.fin.rd r)) ∧
      (run n s0).2.mem = storeMem (if L.fin.flushed then portMem P0 (L.fin.acc.toList.map (L.accVal s0 inp out))
        else s0.mem) (L.outVal s0 out) L.fin.log ∧
      (run n s0).2.input = s0.input ∧
      (run n s0).2.output = s0.output ++ L.fin.out.toList.map fun y => (L.outVal s0 out y).setWidth 8 := by
  have hout := rel_sound _ _ _ _ hrel
  obtain ⟨hp, hno1, hno2, hno3⟩ := lift_prog hL
  have hn : inp.length = cfg.srcs.length + cfg.nport := by rw [hinp, List.length_append, List.length_map, hprd]
  have hok := lift_ok hL (s0 := s0) (P0 := P0) ⟨⟨prd, hinp⟩, hP0⟩ hn
  have hcond' : ∀ q ∈ L.fin.conds.toList, (evalOps inp L.prog.ops).getD q 0 = 1 := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have := hcond k (by simpa using hk)
    rw [hout, Prog.eval, hp] at this
    simp only [outputsOf] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (by simpa using hk),
      List.getElem?_eq_getElem hk] at this
    simpa [hp] using this
  -- every register the program's outputs carry
  have hin : ∀ i, (i ∈ ((List.finRange 32).flatMap fun r => symOut (L.fin.rd r)) ++
      L.fin.log.flatMap (fun e => symOut e.y) ++ L.fin.out.toList.flatMap symOut ++
      L.fin.acc.toList.flatMap fun x => x.key :: x.wr.toList) → i ∈ L.prog.outputs := by
    intro i hi
    rw [hp]
    simp only [outputsOf, List.mem_append]
    right
    rw [List.mem_eraseDups]
    exact hi
  have hmem : ∀ y : Sym, (y ∈ (List.finRange 32).map L.fin.rd ∨ y ∈ L.fin.log.map (·.y) ∨ y ∈ L.fin.out.toList) →
      L.outVal s0 out y = y.val s0 (evalOps inp L.prog.ops) := by
    intro y hy
    rw [hout]
    apply outVal_eq
    · rcases hy with hy | hy | hy
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy; exact hno1 r
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy; exact hno2 e he
      · exact hno3 y hy
    intro i nz rfl
    apply hin
    rcases hy with hy | hy | hy
    · obtain ⟨r, -, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨r, List.mem_finRange r, by rw [hr]; simp [symOut]⟩)))
    · obtain ⟨e, he, hr⟩ := List.mem_map.1 hy
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨e, he, by rw [hr]; simp [symOut]⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hy, by simp [symOut]⟩))
  -- the accesses' words
  have hacc : ∀ x ∈ L.fin.acc.toList, L.accVal s0 inp out x = PA.val (evalOps inp L.prog.ops) x := by
    intro x hx
    have hxo : ∀ i ∈ x.key :: x.wr.toList, i ∈ L.prog.outputs := fun i hi =>
      hin i (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hi⟩))
    have hrd : (evalOps inp L.prog.ops).getD x.rd 0 = inp.getD x.rd 0 := by
      obtain ⟨t, ht, -⟩ := evalOps_prefix L.prog.ops inp
      rw [ht, getD_append_lt (by have := (hok.acc x hx).2.2.1; omega)]
    have hreg : ∀ i ∈ x.key :: x.wr.toList, L.outVal s0 out (.reg i ones) = (evalOps inp L.prog.ops).getD i 0 :=
      fun i hi => by rw [hout]; exact outVal_eq rfl (fun j _ e => by cases e; exact hxo i hi)
    unfold Lifted.accVal PA.val
    rw [hreg x.key (List.mem_cons_self ..), hrd]
    congr 1
    rcases hw : x.wr with _ | w
    · simp only [Option.getD_none]; exact hrd.symm
    · simp only [Option.getD_some]
      exact hreg w (by rw [hw]; simp)
  have hacc' : L.fin.acc.toList.map (L.accVal s0 inp out) = L.fin.acc.toList.map (PA.val (evalOps inp L.prog.ops)) :=
    List.map_congr_left hacc
  obtain ⟨r1, a⟩ := lift_sound hL s0 hrun hpc inp hinp hprd hknown hcode hrom hcond' P0 hP0 (by rw [← hacc']; exact hport)
  refine ⟨r1, a.running, a.pc, fun r => ?_, ?_, a.input, ?_⟩
  · rw [a.regs r, hmem _ (Or.inl (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩))]; rw [hp]; rfl
  · rw [a.mem, hacc', show evalOps inp L.prog.ops = L.fin.b.vals inp by rw [hp]; rfl]
    apply storeMem_congr
    intro e he
    rw [hmem _ (Or.inr (Or.inl (List.mem_map.2 ⟨e, he, rfl⟩))), hp]; rfl
  · rw [a.output]; congr 1; apply List.map_congr_left; intro y hy
    rw [hmem _ (Or.inr (Or.inr hy)), hp]; rfl

#assert_std_axioms lift_sound lift_out lift_ok lift_acc_rd lift_acc_flushed liftN_sound liftInstr_ok liftOne_ok
  liftCore_ok lazy_ok force_ok flush_ok flushOne_ok flushRecs_ok flushCarry_ok entryVal_ok finish_ok chks_res
  chk_sound addiw_offVal Op1.sym_res Op2.sym_res Term.sym_ok bytesAt_ok mergeByte_res mergeByte_byte inputAt_spec mergeBytes_ok outByte_ok writeOut_ok
  load_storeMem_some load_storeMem_none write64_merge portMem_reads portMem_ro base_ro
  add_res sub_res or_res and_res cond_res srliw_eq slliw_eq sraiw_eq sext_lo ext_res lookup_ok assemble_bits
  block_res bits_res

end RvLift.Arx
