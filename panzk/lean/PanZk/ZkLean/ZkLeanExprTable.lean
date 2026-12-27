import PanZk.ZkLean.ZkLeanRegionsExpr

/-!
# `PanZk.ZkLean.ZkLeanExprTable`: what the certified expression table means

`exprAt` reads an expression off the table by recursion on the handle. An opaque subterm has no
row of its own to read: the table holds only its hash, and `opq` says which expression the
environment commits under that hash. `exprTable_sound` turns the row checks of `R_6` and `R_7`
into `ExprDenotes`: the stored hash is a hash of the expression, and each summary field is the
property of the expression that the fact regions use it for.
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

/-- The expression table's data record and hash record of slot `i`. -/
abbrev exprD (mem : Heap) (b : BitVec 64) (i : Nat) : Hash256 := readHash4 mem (exprPtr mem b (BitVec.ofNat 64 i))
abbrev exprH (mem : Heap) (b : BitVec 64) (i : Nat) : Hash256 :=
  readHash4 mem (exprPtr mem b (BitVec.ofNat 64 i) + 2#64)
abbrev exprT (mem : Heap) (b : BitVec 64) (i : Nat) : Nat := (eTag (exprD mem b i).1).toNat
abbrev exprC1 (mem : Heap) (b : BitVec 64) (i : Nat) : Nat := (lo32 (exprD mem b i).2.2.1).toNat
abbrev exprC2 (mem : Heap) (b : BitVec 64) (i : Nat) : Nat := (hi32 (exprD mem b i).2.2.1).toNat
abbrev exprC3 (mem : Heap) (b : BitVec 64) (i : Nat) : Nat := (lo32 (exprD mem b i).2.2.2).toNat
/-- The level (or level-list) handle of a `sort` or `const` row, and the field of a `proj` row. -/
abbrev exprX (mem : Heap) (b : BitVec 64) (i : Nat) : Nat := (hi32 (exprD mem b i).2.2.2).toNat

/-- Every slot of the expression table is a row whose children are slots of the tables. -/
def ExprTableOk (H : Sponge64) (Q : Block64 → Prop) (Leaf : Block64 → Prop) (mem : Heap) (b : BitVec 64) : Prop :=
  ∀ i : Nat, i < nExpr mem b →
    ExprRow H Q (fun c p => c.toNat < nExpr mem b ∧ p = exprPtr mem b c)
      (fun c p => c.toNat < nLvl mem b ∧ p = lvlPtr mem b c) Leaf mem i (exprD mem b i) (exprH mem b i)

section Read
variable (opq : Hash256 → Expr) (mem : Heap) (b : BitVec 64)

/-- The expression at handle `i` (children are earlier; anything else reads as `bvar 0`). -/
def exprAt (i : Nat) : Expr :=
  if exprT mem b i = 0 then .bvar (exprD mem b i).2.1.toNat
  else if exprT mem b i = 1 then .fvar (exprD mem b i).2.1.toNat
  else if exprT mem b i = 2 then .sort (lvlAt mem b (exprX mem b i))
  else if exprT mem b i = 3 then .const (exprD mem b i).2.1.toNat (lvlsAt mem b (exprX mem b i))
  else if exprT mem b i = 4 then
    .app (if exprC1 mem b i < i then exprAt (exprC1 mem b i) else .bvar 0)
      (if exprC2 mem b i < i then exprAt (exprC2 mem b i) else .bvar 0)
  else if exprT mem b i = 5 then
    .lam (if exprC1 mem b i < i then exprAt (exprC1 mem b i) else .bvar 0)
      (if exprC2 mem b i < i then exprAt (exprC2 mem b i) else .bvar 0)
  else if exprT mem b i = 6 then
    .forallE (if exprC1 mem b i < i then exprAt (exprC1 mem b i) else .bvar 0)
      (if exprC2 mem b i < i then exprAt (exprC2 mem b i) else .bvar 0)
  else if exprT mem b i = 7 then
    .letE (if exprC1 mem b i < i then exprAt (exprC1 mem b i) else .bvar 0)
      (if exprC2 mem b i < i then exprAt (exprC2 mem b i) else .bvar 0)
      (if exprC3 mem b i < i then exprAt (exprC3 mem b i) else .bvar 0)
  else if exprT mem b i = 8 then .lit (.natVal (exprD mem b i).2.1.toNat)
  else if exprT mem b i = 9 then
    .proj (exprD mem b i).2.1.toNat (exprX mem b i) (if exprC1 mem b i < i then exprAt (exprC1 mem b i) else .bvar 0)
  else opq (exprH mem b i)
termination_by i
decreasing_by all_goals assumption

variable {opq mem b} {i : Nat}

theorem exprAt_bvar (h : exprT mem b i = 0)  :
    exprAt opq mem b i = .bvar (exprD mem b i).2.1.toNat := by
  rw [exprAt]; simp (config := { decide := true }) only [h, ↓reduceIte]

theorem exprAt_fvar (h : exprT mem b i = 1)  :
    exprAt opq mem b i = .fvar (exprD mem b i).2.1.toNat := by
  rw [exprAt]; simp (config := { decide := true }) only [h, ↓reduceIte]

theorem exprAt_sort (h : exprT mem b i = 2)  :
    exprAt opq mem b i = .sort (lvlAt mem b (exprX mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, ↓reduceIte]

theorem exprAt_const (h : exprT mem b i = 3)  :
    exprAt opq mem b i = .const (exprD mem b i).2.1.toNat (lvlsAt mem b (exprX mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, ↓reduceIte]

theorem exprAt_app (h : exprT mem b i = 4) (h1 : exprC1 mem b i < i) (h2 : exprC2 mem b i < i) :
    exprAt opq mem b i = .app (exprAt opq mem b (exprC1 mem b i)) (exprAt opq mem b (exprC2 mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, h1, h2, ↓reduceIte]

theorem exprAt_lam (h : exprT mem b i = 5) (h1 : exprC1 mem b i < i) (h2 : exprC2 mem b i < i) :
    exprAt opq mem b i = .lam (exprAt opq mem b (exprC1 mem b i)) (exprAt opq mem b (exprC2 mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, h1, h2, ↓reduceIte]

theorem exprAt_forallE (h : exprT mem b i = 6) (h1 : exprC1 mem b i < i) (h2 : exprC2 mem b i < i) :
    exprAt opq mem b i = .forallE (exprAt opq mem b (exprC1 mem b i)) (exprAt opq mem b (exprC2 mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, h1, h2, ↓reduceIte]

theorem exprAt_letE (h : exprT mem b i = 7) (h1 : exprC1 mem b i < i) (h2 : exprC2 mem b i < i) (h3 : exprC3 mem b i < i) :
    exprAt opq mem b i = .letE (exprAt opq mem b (exprC1 mem b i)) (exprAt opq mem b (exprC2 mem b i)) (exprAt opq mem b (exprC3 mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, h1, h2, h3, ↓reduceIte]

theorem exprAt_lit (h : exprT mem b i = 8)  :
    exprAt opq mem b i = .lit (.natVal (exprD mem b i).2.1.toNat) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, ↓reduceIte]

theorem exprAt_proj (h : exprT mem b i = 9) (h1 : exprC1 mem b i < i) :
    exprAt opq mem b i = .proj (exprD mem b i).2.1.toNat (exprX mem b i) (exprAt opq mem b (exprC1 mem b i)) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, h1, ↓reduceIte]

theorem exprAt_opaque (h : exprT mem b i = 10)  :
    exprAt opq mem b i = opq (exprH mem b i) := by
  rw [exprAt]; simp (config := { decide := true }) only [h, ↓reduceIte]

end Read

/-- What the environment's leaves say, as far as the expression table asks. -/
structure EnvLeafSound (H : Sponge64) (Q : Block64 → Prop) (env : Env) (opq : Hash256 → Expr)
    (Leaf : Block64 → Prop) : Prop where
  ctor : ∀ (c : BitVec 64) (x : Hash256),
    Leaf (domEnvLeaf, 0#64, c, 0x300#64, x.1, x.2.1, x.2.2.1, x.2.2.2) → isCtorConst env c.toNat = true
  closedLeaf : ∀ (w : BitVec 64) (h : Hash256),
    Leaf (domEnvLeaf, 4#64, 0#64, w, h.1, h.2.1, h.2.2.1, h.2.2.2) →
      HashOf H Q (opq h) h ∧ (opq h).bvarRange = 0 ∧ (opq h).hasFVar = false ∧
        ∀ l ∈ (opq h).levels, Level.params l = []

/-- What the record at `p` (and its hash at `p + 2`) says of the expression `e`. -/
structure ExprDenotes (H : Sponge64) (Q : Block64 → Prop) (env : Env) (mem : Heap) (p : BitVec 64) (e : Expr) : Prop where
  hash : HashOf H Q e (readHash4 mem (p + 2#64))
  rng : e.bvarRange = (eRng (mem p).1).toNat
  fv : eFv (mem p).1 = 0#64 → e.hasFVar = false
  fvb : exprFvBound e = (eFvb (mem p).1).toNat
  lp : eLp (mem p).1 = 0#64 → ∀ l ∈ e.levels, Level.params l = []
  nf : eNf (mem p).1 ≠ 0#64 → isCtorNF env e = true

theorem toNat_decW (x : BitVec 64) : (decW x).toNat = x.toNat - 1 := by
  unfold decW
  split
  · rename_i h
    have h0 : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    rw [BitVec.toNat_sub]
    have := x.isLt
    change (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = _
    omega
  · rename_i h
    rw [Classical.not_not.mp h]; rfl

theorem toNat_succW {x : BitVec 64} (h : x.toNat < 2 ^ 64 - 1) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; change (x.toNat + 1) % 2 ^ 64 = _; omega

theorem and_bit_ne {a b : BitVec 64} (h : a &&& b ≠ 0#64) : a ≠ 0#64 ∧ b ≠ 0#64 :=
  ⟨fun h' => h (by rw [h', BitVec.zero_and]), fun h' => h (by rw [h', BitVec.and_zero])⟩

/-- The hashed summary word keeps the row's tag. -/
theorem tag_mod {w t : BitVec 64} (h : eTag w = t) : (w &&& 0xFFFFFFFF#64).toNat % 256 = t.toNat := by
  rw [← h]
  simp only [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
    show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem ENode.expr {H : Sponge64} {Q : Block64 → Prop} {w w2 w3 w4 w5 w6 w7 t : BitVec 64} {h : Hash256}
    (hn : ENode H Q w w2 w3 w4 w5 w6 w7 h) (ht : eTag w = t) :
    ExprNode H Q t.toNat (w &&& 0xFFFFFFFF#64) w2 w3 w4 w5 w6 w7 h :=
  ⟨⟨tag_mod ht, lo32_bound w⟩, hn.1, hn.2⟩

/-- The list opened by a constant row. Its hash, parameter bit and length
all refer to the same certified `R_5` record. -/
theorem LvlsHashed.of_table {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {b c p : BitVec 64}
    (hL : LvlTableOk H Q mem b) (op : c.toNat < nLvl mem b ∧ p = lvlPtr mem b c)
    (tag : recTag mem p = 5#64 ∨ recTag mem p = 6#64) :
    LvlsHashed H Q (lvlsAt mem b c.toNat) (readHash4 mem (p + 2#64)) ∧
    (recHp mem p = 0#64 → ∀ l ∈ lvlsAt mem b c.toNat, Level.params l = []) ∧
    (lvlsAt mem b c.toNat).length = (recVal mem p).toNat := by
  have hd := (lvlTable_sound hL c.toNat op.1).2
  simp only [lvlTag', bv64_ofNat_toNat, ← op.2] at hd
  have ht : (recTag mem p).toNat = 5 ∨ (recTag mem p).toNat = 6 := by
    rcases tag with h | h <;> rw [h] <;> decide
  have hl := hd ht
  exact ⟨⟨hl.hash, hl.blocks, hl.bounded⟩, hl.closed, hl.length⟩

/-- **The certified expression table means what it says.** -/
theorem exprTable_sound {H : Sponge64} {Q : Block64 → Prop} {env : Env} {opq : Hash256 → Expr}
    {Leaf : Block64 → Prop} {mem : Heap} {b : BitVec 64}
    (hEnv : EnvLeafSound H Q env opq Leaf) (hL : LvlTableOk H Q mem b) (hE : ExprTableOk H Q Leaf mem b) :
    ∀ i : Nat, i < nExpr mem b →
      ExprDenotes H Q env mem (exprPtr mem b (BitVec.ofNat 64 i)) (exprAt opq mem b i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro hi
  have child : ∀ (c p : BitVec 64), c.toNat < i → (c.toNat < nExpr mem b ∧ p = exprPtr mem b c) →
      ExprDenotes H Q env mem p (exprAt opq mem b c.toNat) := by
    intro c p hc hp
    have h := ih c.toNat hc hp.1
    rw [bv64_ofNat_toNat] at h
    rw [hp.2]; exact h
  have lvl : ∀ (c p : BitVec 64), (c.toNat < nLvl mem b ∧ p = lvlPtr mem b c) →
      (recTag mem p).toNat < 5 → LvlDenotes H Q mem p (lvlAt mem b c.toNat) := by
    intro c p hp
    have h := (lvlTable_sound hL c.toNat hp.1).1
    simp only [lvlTag', bv64_ofNat_toNat, ← hp.2] at h
    exact h
  have nfz : ∀ e : Expr, eNf (exprD mem b i).1 = 0#64 →
      eNf (mem (exprPtr mem b (BitVec.ofNat 64 i))).1 ≠ 0#64 → isCtorNF env e = true :=
    fun _ h h' => absurd h h'
  cases hE i hi with
  | bvar tag lt sums nf node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    rw [exprAt_bvar (congrArg BitVec.toNat tag)]
    refine ⟨⟨(exprD mem b i).2.1.isLt, (exprD mem b i).1 &&& 0xFFFFFFFF#64, ?_⟩, ?_, fun _ => rfl, (congrArg BitVec.toNat s3).symm,
      fun _ l hl => by simp [Expr.levels] at hl, nfz _ nf⟩
    · rw [bv64_ofNat_toNat]; exact node.expr tag
    · refine Eq.trans ?_ (congrArg BitVec.toNat s1).symm
      rw [toNat_succW (by omega)]; rfl
  | fvar tag lt sums nf node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    rw [exprAt_fvar (congrArg BitVec.toNat tag)]
    refine ⟨⟨(exprD mem b i).2.1.isLt, (exprD mem b i).1 &&& 0xFFFFFFFF#64, ?_⟩, (congrArg BitVec.toNat s1).symm,
      fun h => absurd (s2.symm.trans h) (by decide), ?_,
      fun _ l hl => by simp [Expr.levels] at hl, nfz _ nf⟩
    · rw [bv64_ofNat_toNat]; exact node.expr tag
    · refine Eq.trans ?_ (congrArg BitVec.toNat s3).symm
      rw [toNat_succW (by omega)]; rfl
  | sort p tag op hl sums nf node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    have hd := lvl _ p op hl
    rw [exprAt_sort (congrArg BitVec.toNat tag)]
    refine ⟨⟨_, _, ⟨hd.hash, hd.blocks, hd.bounded⟩, node.expr tag⟩, (congrArg BitVec.toNat s1).symm, fun _ => rfl,
      (congrArg BitVec.toNat s3).symm, fun h l hl => ?_, nfz _ nf⟩
    simp only [Expr.levels, List.mem_singleton] at hl
    rw [hl]; exact (hd.closed (s4.symm.trans h)).1
  | const p tag op lst sums nf node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    obtain ⟨hashed, closed, len⟩ := LvlsHashed.of_table hL op lst
    rw [exprAt_const (congrArg BitVec.toNat tag)]
    refine ⟨⟨(exprD mem b i).2.1.isLt, (exprD mem b i).1 &&& 0xFFFFFFFF#64, recVal mem p,
      readHash4 mem (p + 2#64), hashed, ?_⟩,
      (congrArg BitVec.toNat s1).symm, fun _ => rfl,
      (congrArg BitVec.toNat s3).symm, fun h l hl => closed (s4.symm.trans h) l hl, fun h => ?_⟩
    · rw [bv64_ofNat_toNat]; exact node.expr tag
    · rcases nf with nf | ⟨hz, x, hx⟩
      · exact absurd nf h
      · rw [hz] at len
        rw [List.eq_nil_of_length_eq_zero len]
        exact hEnv.ctor _ x hx
  | lit tag sums nf node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    rw [exprAt_lit (congrArg BitVec.toNat tag)]
    refine ⟨⟨(exprD mem b i).2.1.isLt, (exprD mem b i).1 &&& 0xFFFFFFFF#64, ?_⟩, (congrArg BitVec.toNat s1).symm, fun _ => rfl,
      (congrArg BitVec.toNat s3).symm, fun _ l hl => by simp [Expr.levels] at hl, nfz _ nf⟩
    rw [bv64_ofNat_toNat]; exact node.expr tag
  | closedLeaf tag sums nf leaf =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    obtain ⟨a1, a2, a3, a4⟩ := hEnv.closedLeaf _ _ leaf
    rw [exprAt_opaque (congrArg BitVec.toNat tag)]
    exact ⟨a1, a2.trans (congrArg BitVec.toNat s1).symm, fun _ => a3,
      (exprFvBound_of_hasFVar_false _ a3).trans (congrArg BitVec.toNat s3).symm, fun _ => a4, nfz _ nf⟩
  | app p q tag lt₁ lt₂ op₁ op₂ sums nf pair node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    have hp := child _ p lt₁ op₁
    have hq := child _ q lt₂ op₂
    rw [exprAt_app (congrArg BitVec.toNat tag) lt₁ lt₂]
    refine ⟨⟨_, _, _, hp.hash, hq.hash, pair, (node _ rfl).expr tag⟩, ?_, fun h => ?_, ?_, fun h l hl => ?_, fun h => ?_⟩
    · refine Eq.trans ?_ (congrArg BitVec.toNat s1).symm
      rw [toNat_maxW, ← hp.rng, ← hq.rng]; rfl
    · obtain ⟨h1, h2⟩ := or_bit_zero (s2.symm.trans h)
      simp only [Expr.hasFVar, hp.fv h1, hq.fv h2, Bool.or_self]
    · refine Eq.trans ?_ (congrArg BitVec.toNat s3).symm
      rw [toNat_maxW, ← hp.fvb, ← hq.fvb]; rfl
    · obtain ⟨h1, h2⟩ := or_bit_zero (s4.symm.trans h)
      rcases List.mem_append.mp hl with hl | hl
      · exact hp.lp h1 l hl
      · exact hq.lp h2 l hl
    · obtain ⟨h1, h2⟩ := and_bit_ne (fun h' => h (nf.trans h'))
      simp only [isCtorNF, hp.nf h1, hq.nf h2, Bool.and_self]
  | binder pi p q tag lt₁ lt₂ op₁ op₂ sums nf pair node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    have hp := child _ p lt₁ op₁
    have hq := child _ q lt₂ op₂
    have r1 : max (exprAt opq mem b (exprC1 mem b i)).bvarRange ((exprAt opq mem b (exprC2 mem b i)).bvarRange - 1) =
        (eRng (mem (exprPtr mem b (BitVec.ofNat 64 i))).1).toNat := by
      refine Eq.trans ?_ (congrArg BitVec.toNat s1).symm
      rw [toNat_maxW, toNat_decW, ← hp.rng, ← hq.rng]
    have r2 : eFv (mem (exprPtr mem b (BitVec.ofNat 64 i))).1 = 0#64 →
        ((exprAt opq mem b (exprC1 mem b i)).hasFVar || (exprAt opq mem b (exprC2 mem b i)).hasFVar) = false := by
      intro h
      obtain ⟨h1, h2⟩ := or_bit_zero (s2.symm.trans h)
      rw [hp.fv h1, hq.fv h2]; rfl
    have r3 : max (exprFvBound (exprAt opq mem b (exprC1 mem b i))) (exprFvBound (exprAt opq mem b (exprC2 mem b i))) =
        (eFvb (mem (exprPtr mem b (BitVec.ofNat 64 i))).1).toNat := by
      refine Eq.trans ?_ (congrArg BitVec.toNat s3).symm
      rw [toNat_maxW, ← hp.fvb, ← hq.fvb]
    have r4 : eLp (mem (exprPtr mem b (BitVec.ofNat 64 i))).1 = 0#64 →
        ∀ l ∈ (exprAt opq mem b (exprC1 mem b i)).levels ++ (exprAt opq mem b (exprC2 mem b i)).levels,
          Level.params l = [] := by
      intro h l hl
      obtain ⟨h1, h2⟩ := or_bit_zero (s4.symm.trans h)
      rcases List.mem_append.mp hl with hl | hl
      · exact hp.lp h1 l hl
      · exact hq.lp h2 l hl
    cases pi
    · rw [exprAt_lam (congrArg BitVec.toNat tag) lt₁ lt₂]
      exact ⟨⟨_, _, _, hp.hash, hq.hash, pair, (node _ rfl).expr tag⟩, r1, r2, r3, r4, nfz _ nf⟩
    · rw [exprAt_forallE (congrArg BitVec.toNat tag) lt₁ lt₂]
      exact ⟨⟨_, _, _, hp.hash, hq.hash, pair, (node _ rfl).expr tag⟩, r1, r2, r3, r4, nfz _ nf⟩
  | letE p q r tag lt₁ lt₂ lt₃ op₁ op₂ op₃ sums nf pair pair' node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    have hp := child _ p lt₁ op₁
    have hq := child _ q lt₂ op₂
    have hr := child _ r lt₃ op₃
    rw [exprAt_letE (congrArg BitVec.toNat tag) lt₁ lt₂ lt₃]
    refine ⟨⟨_, _, _, _, hp.hash, hq.hash, hr.hash, pair, pair' _ rfl, (node _ rfl).expr tag⟩, ?_, fun h => ?_, ?_,
      fun h l hl => ?_, nfz _ nf⟩
    · refine Eq.trans ?_ (congrArg BitVec.toNat s1).symm
      rw [toNat_maxW, toNat_maxW, toNat_decW, ← hp.rng, ← hq.rng, ← hr.rng]; rfl
    · obtain ⟨h12, h3⟩ := or_bit_zero (s2.symm.trans h)
      obtain ⟨h1, h2⟩ := or_bit_zero h12
      simp only [Expr.hasFVar, hp.fv h1, hq.fv h2, hr.fv h3, Bool.or_self]
    · refine Eq.trans ?_ (congrArg BitVec.toNat s3).symm
      rw [toNat_maxW, toNat_maxW, ← hp.fvb, ← hq.fvb, ← hr.fvb]; rfl
    · obtain ⟨h12, h3⟩ := or_bit_zero (s4.symm.trans h)
      obtain ⟨h1, h2⟩ := or_bit_zero h12
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact hp.lp h1 l hl
        · exact hq.lp h2 l hl
      · exact hr.lp h3 l hl
  | proj p tag lt₁ op₁ sums nf node =>
    obtain ⟨s1, s2, s3, s4⟩ := sums
    have hp := child _ p lt₁ op₁
    rw [exprAt_proj (congrArg BitVec.toNat tag) lt₁]
    refine ⟨⟨(exprD mem b i).2.1.isLt, (hi32 (exprD mem b i).2.2.2).isLt, (exprD mem b i).1 &&& 0xFFFFFFFF#64, readHash4 mem (p + 2#64), hp.hash, ?_⟩,
      hp.rng.trans (congrArg BitVec.toNat s1).symm, fun h => hp.fv (s2.symm.trans h),
      hp.fvb.trans (congrArg BitVec.toNat s3).symm, fun h => hp.lp (s4.symm.trans h), nfz _ nf⟩
    rw [bv64_ofNat_toNat, bv64_ofNat_toNat]; exact node.expr tag

/-! ## Reading a row by its tag -/

section Tags
variable {H : Sponge64} {Q : Block64 → Prop} {opq : Hash256 → Expr} {Leaf : Block64 → Prop} {mem : Heap} {b : BitVec 64}

/-- The children of a row are earlier, whatever its tag uses them for. -/
theorem exprTable_children (hE : ExprTableOk H Q Leaf mem b) {i : Nat} (hi : i < nExpr mem b) :
    ((exprT mem b i = 4 ∨ exprT mem b i = 5 ∨ exprT mem b i = 6 ∨ exprT mem b i = 7) →
      exprC1 mem b i < i ∧ exprC2 mem b i < i) ∧
    (exprT mem b i = 7 → exprC3 mem b i < i) ∧ (exprT mem b i = 9 → exprC1 mem b i < i) := by
  have no : ∀ t : BitVec 64, eTag (exprD mem b i).1 = t → exprT mem b i = t.toNat := fun _ h => congrArg BitVec.toNat h
  cases hE i hi with
  | bvar tag => have h := no _ tag; refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; simp at h')
  | fvar tag => have h := no _ tag; refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; simp at h')
  | sort _ tag => have h := no _ tag; refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; simp at h')
  | const _ tag => have h := no _ tag; refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; simp at h')
  | lit tag => have h := no _ tag; refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; simp at h')
  | closedLeaf tag => have h := no _ tag; refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; simp at h')
  | app _ _ tag lt₁ lt₂ =>
    have h := no _ tag
    exact ⟨fun _ => ⟨lt₁, lt₂⟩, fun h' => by rw [h] at h'; simp at h', fun h' => by rw [h] at h'; simp at h'⟩
  | binder pi _ _ tag lt₁ lt₂ =>
    have h := no _ tag
    refine ⟨fun _ => ⟨lt₁, lt₂⟩, fun h' => ?_, fun h' => ?_⟩ <;> (rw [h] at h'; cases pi <;> simp at h')
  | letE _ _ _ tag lt₁ lt₂ lt₃ =>
    have h := no _ tag
    exact ⟨fun _ => ⟨lt₁, lt₂⟩, fun _ => lt₃, fun h' => by rw [h] at h'; simp at h'⟩
  | proj _ tag lt₁ =>
    have h := no _ tag
    exact ⟨fun h' => by rw [h] at h'; simp at h', fun h' => by rw [h] at h'; simp at h', fun _ => lt₁⟩

end Tags

/-- `R_12` opened a handle without the level flag: a slot of the expression table. -/
theorem openExpr {H : Sponge64} {Q : Block64 → Prop} {env : Env} {opq : Hash256 → Expr} {Leaf : Block64 → Prop}
    {mem : Heap} {b i p : BitVec 64} (hEnv : EnvLeafSound H Q env opq Leaf) (hL : LvlTableOk H Q mem b)
    (hE : ExprTableOk H Q Leaf mem b) (h : OpenEntrySpec mem i b p) (h0 : hi32 i = 0#64) :
    i.toNat < nExpr mem b ∧ exprD mem b i.toNat = readHash4 mem p ∧ exprH mem b i.toNat = readHash4 mem (p + 2#64) ∧
      ExprDenotes H Q env mem p (exprAt opq mem b i.toNat) := by
  have hlt : i.toNat < 2 ^ 32 := by
    have := congrArg BitVec.toNat h0
    change (i >>> 32).toNat = 0 at this
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    omega
  obtain ⟨hi, hp⟩ := h.2.1 h0
  rw [lo32_of_lt hlt] at hi hp
  have hd := exprTable_sound hEnv hL hE i.toNat hi
  rw [bv64_ofNat_toNat, ← hp] at hd
  refine ⟨hi, ?_, ?_, hd⟩ <;> simp only [exprD, exprH, bv64_ofNat_toNat, ← hp]

/-- `R_12` opened a level handle: a slot of the level table. -/
theorem openLvl {mem : Heap} {b i p : BitVec 64} (h : OpenEntrySpec mem (lvlArg i) b p) (hi : i.toNat < 2 ^ 32) :
    i.toNat < nLvl mem b ∧ p = lvlPtr mem b i := by
  have h1 : lvlArg i = packW i 1#64 := by
    show i ||| 0x100000000#64 = (i &&& 0xFFFFFFFF#64) ||| (1#64 <<< 32)
    have : i &&& 0xFFFFFFFF#64 = i := lo32_of_lt hi
    rw [this]; rfl
  obtain ⟨u1, u2⟩ := pack32_unpack i 1#64
  have hhi : hi32 (lvlArg i) ≠ 0#64 := by
    rw [h1]; show (packW i 1#64) >>> 32 ≠ _; rw [u2]; decide
  have hlo : lo32 (lvlArg i) = i := by
    rw [h1]; show (packW i 1#64) &&& 0xFFFFFFFF#64 = _; rw [u1]; exact lo32_of_lt hi
  have := h.2.2 hhi
  rwa [hlo] at this

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.exprTable_sound
  PanZk.ZkLean.SemVmBookSound.exprTable_children
  PanZk.ZkLean.SemVmBookSound.openExpr
  PanZk.ZkLean.SemVmBookSound.openLvl
