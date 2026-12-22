import PanZk.ZkLean.ZkLeanRun
import PanZk.ZkLean.ZkLeanRegionsRoot

/-!
# `PanZk.ZkLean.ZkLeanTablesOk`: an accepted root certifies the tables and names the environment

`R_0` calls the table builder at the bundle's depths, and the builder calls a certifying region at
every slot below the table's count and compares what it returns with the slot. So every slot of the
level and expression tables is a checked row (`lvlTable_ok`, `exprTable_ok`), every slot of the cut
table is the record of some fact region (`cuts_derived`), and every environment leaf the run opened is
an entry of the tree that the header's root commits to (`envLeafSound_of_tree`).
-/

namespace PanZk.ZkLean.SemVmBookSound

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Rows, over another relation of opened handles -/

theorem LvlRow.mono {H : Sponge64} {Q : Block64 → Prop} {Open Open' : BitVec 64 → BitVec 64 → Prop} {mem : Heap}
    {idx : Nat} {D h : Hash256} (hO : ∀ c p, c.toNat < 2 ^ 32 → Open c p → Open' c p) (r : LvlRow H Q Open mem idx D h) :
    LvlRow H Q Open' mem idx D h := by
  cases r with
  | zero t a b n => exact .zero t a b n
  | succ p t l o v a b n => exact .succ p t l (hO _ _ (lo32_bound _) o) v a b n
  | bin im p q t l1 l2 o1 o2 v1 v2 a b pr n =>
    exact .bin im p q t l1 l2 (hO _ _ (lo32_bound _) o1) (hO _ _ (hi32_bound _) o2) v1 v2 a b pr n
  | param t a n => exact .param t a n
  | nil t a b n => exact .nil t a b n
  | cons p q t l1 l2 o1 o2 v1 v2 a b pr n =>
    exact .cons p q t l1 l2 (hO _ _ (lo32_bound _) o1) (hO _ _ (hi32_bound _) o2) v1 v2 a b pr n

theorem ExprRow.mono {H : Sponge64} {Q : Block64 → Prop} {Open Open' OpenL OpenL' : BitVec 64 → BitVec 64 → Prop}
    {Leaf : Block64 → Prop} {mem : Heap} {idx : Nat} {D h : Hash256}
    (hO : ∀ c p, c.toNat < 2 ^ 32 → Open c p → Open' c p) (hL : ∀ c p, c.toNat < 2 ^ 32 → OpenL c p → OpenL' c p)
    (r : ExprRow H Q Open OpenL Leaf mem idx D h) : ExprRow H Q Open' OpenL' Leaf mem idx D h := by
  cases r with
  | bvar a b c d e => exact .bvar a b c d e
  | fvar a b c d e => exact .fvar a b c d e
  | sort p a o b c d e => exact .sort p a (hL _ _ (hi32_bound _) o) b c d e
  | const p a o b c d e => exact .const p a (hL _ _ (hi32_bound _) o) b c d e
  | lit a b c d => exact .lit a b c d
  | closedLeaf a b c d => exact .closedLeaf a b c d
  | app p q a l1 l2 o1 o2 s n pr nd =>
    exact .app p q a l1 l2 (hO _ _ (lo32_bound _) o1) (hO _ _ (hi32_bound _) o2) s n pr nd
  | binder pi p q a l1 l2 o1 o2 s n pr nd =>
    exact .binder pi p q a l1 l2 (hO _ _ (lo32_bound _) o1) (hO _ _ (hi32_bound _) o2) s n pr nd
  | letE p q r a l1 l2 l3 o1 o2 o3 s n pr pr' nd =>
    exact .letE p q r a l1 l2 l3 (hO _ _ (lo32_bound _) o1) (hO _ _ (hi32_bound _) o2) (hO _ _ (lo32_bound _) o3) s n pr pr' nd
  | proj p a l1 o1 s n nd => exact .proj p a l1 (hO _ _ (lo32_bound _) o1) s n nd

theorem hi32_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) : hi32 x = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  show (x >>> 32).toNat = 0
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

/-- `nLvl`, `nExpr` and `nCut` are 16-bit counts. -/
theorem cnt16_lt (x : BitVec 64) : (x &&& 0xFFFF#64).toNat < 65536 := by
  rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

section Tables
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {b : BitVec 64}

/-- A derivable record without a trap carries nothing: it is a call in the sense of `Called`. -/
theorem ran_called {c : SRec} (h : Ran H Q mem c) (hs : c.status = 0#64) :
    Called (Ran H Q mem) c.region c.arg0 c.arg1 c.ret := by
  obtain ⟨r, a0, a1, f, ret, f', st, cs⟩ := c
  dsimp only at hs ⊢
  subst hs
  have hcs : cs = [] := by
    cases h with
    | mk _ calls hruns _ =>
      obtain ⟨src, hsrc, _, hcl, _⟩ := hruns
      have hnc : src.ncarry = 0 := by simpa using List.all_eq_true.mp zkLeanSemBook_ncarry src hsrc
      exact List.eq_nil_of_length_eq_zero (hcl.trans hnc)
  subst hcs
  exact ⟨f, f', h⟩

/-- Every slot of table `kind` below its count is certified by a call the run made. -/
theorem slots_certified (kind : Nat) (hk : kind < 4) {ret : BitVec 64} (depth cnt : Nat)
    (hD : depth = if kind = 0 then (((mem (b + 10#64)).1 >>> 8) &&& 0xFF#64).toNat
      else if kind = 1 then (((mem (b + 10#64)).1 >>> 16) &&& 0xFF#64).toNat
      else if kind = 2 then (((mem (b + 10#64)).1 >>> 24) &&& 0xFF#64).toNat
      else (((mem (b + 10#64)).1 >>> 32) &&& 0xFF#64).toNat)
    (hC : cnt = if kind = 0 then ((mem (b + 10#64)).2 &&& 0xFFFF#64).toNat
      else if kind = 1 then (((mem (b + 10#64)).2 >>> 16) &&& 0xFFFF#64).toNat
      else if kind = 2 then (((mem (b + 10#64)).2 >>> 32) &&& 0xFFFF#64).toNat
      else ((mem (b + 10#64)).2 >>> 48).toNat)
    (h : Called (Ran H Q mem) 4#64 (BitVec.ofNat 64 kind ||| (BitVec.ofNat 64 depth) <<< 8) b ret) :
    ∀ i < cnt, ZkLeanTableSlotCertified mem b (Ran H Q mem) kind cnt i 0#64 := by
  have hfz := (zlBuildTableTree_freezes_certifiedTable mem b (Ran H Q mem)
    (fun c hr hs hc => by
      have hc' := ran_called hc hs
      rw [hr] at hc'
      exact ran_tree hc')
    0#64 kind hk (mem (b + 10#64)).1 (mem (b + 10#64)).2 rfl depth cnt hD hC (ran_tree h)).2.2
  exact fun i hi => hfz i hi

theorem lvlTable_ok (h : nLvl mem b ≠ 0 →
    ∃ r, Called (Ran H Q mem) 4#64 ((((mem (b + 10#64)).1 >>> 8) &&& 0xFF#64) <<< 8) b r) : LvlTableOk H Q mem b := by
  intro i hi
  obtain ⟨r, hr⟩ := h (by omega)
  have hs := slots_certified (H := H) (Q := Q) 0 (by decide) (((mem (b + 10#64)).1 >>> 8) &&& 0xFF#64).toNat (nLvl mem b) rfl rfl
    (by rw [bv64_ofNat_toNat, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.zero_or]; exact hr) i hi hi
  obtain ⟨hreg, hix, f1, cp, f2, hc, _, hD, hH⟩ := hs.1 rfl
  rw [hreg] at hc
  have hcert := ran_lvl ⟨f1, f2, hc⟩
  unfold LvlCert at hcert
  have hidx : (lo32 (mem (mem ((mem (mem (b + 11#64)).1).1 + BitVec.ofNat 64 i)).2).1).toNat = i := by
    have : i < 65536 := Nat.lt_trans hi (cnt16_lt _)
    refine (congrArg BitVec.toNat hix).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [↓reduceIte] at hcert hD hH
  rw [hidx, hD, hH] at hcert
  exact hcert.mono fun c p hlt hop => openLvl (ran_openEntry hop) hlt

theorem exprTable_ok (h : ∃ r, Called (Ran H Q mem) 4#64 (1#64 ||| (((mem (b + 10#64)).1 >>> 16) &&& 0xFF#64) <<< 8) b r) :
    ExprTableOk H Q (EnvLeaf H Q (Ran H Q mem) mem b) mem b := by
  intro i hi
  obtain ⟨r, hr⟩ := h
  have hs := slots_certified (H := H) (Q := Q) 1 (by decide) (((mem (b + 10#64)).1 >>> 16) &&& 0xFF#64).toNat (nExpr mem b) rfl rfl
    (by rw [bv64_ofNat_toNat]; exact hr) i hi hi
  obtain ⟨hreg, hix, f1, cp, f2, hc, _, hD, hH⟩ := hs.2.1 rfl
  have hcert : ExprCert H Q (Ran H Q mem) mem (mem ((mem (mem (b + 11#64)).1).2 + BitVec.ofNat 64 i)).2 b cp := by
    rcases hreg with hreg | hreg <;> rw [hreg] at hc
    · exact ran_leaf ⟨f1, f2, hc⟩
    · exact ran_node ⟨f1, f2, hc⟩
  unfold ExprCert at hcert
  have hidx : (lo32 (mem (mem ((mem (mem (b + 11#64)).1).2 + BitVec.ofNat 64 i)).2).1).toNat = i := by
    have : i < 65536 := Nat.lt_trans hi (cnt16_lt _)
    refine (congrArg BitVec.toNat hix).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hidx] at hcert
  replace hcert := hD ▸ hH ▸ hcert
  refine hcert.mono (fun c p hlt hop => ?_) (fun c p hlt hop => openLvl (ran_openEntry hop) hlt)
  have := (ran_openEntry hop).2.1 (hi32_of_lt hlt)
  rwa [lo32_of_lt hlt] at this

/-- A fact record the run derived: some fact region returned it. -/
def Derived (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (b : BitVec 64) (r : Hash256) : Prop :=
  ∃ reg adv ret, FactRegion reg ∧ Called (Ran H Q mem) reg adv b ret ∧ readHash4 mem ret = r

/-- **Every slot of the cut table holds a derived record.** -/
theorem cuts_derived (h : nCut mem b ≠ 0 →
      ∃ r, Called (Ran H Q mem) 4#64 (2#64 ||| (((mem (b + 10#64)).1 >>> 24) &&& 0xFF#64) <<< 8) b r) :
    ∀ i : BitVec 64, i.toNat < nCut mem b → Derived H Q mem b (readHash4 mem (cutPtr mem b i)) := by
  intro i hi
  obtain ⟨r, hr⟩ := h (by omega)
  have hs := slots_certified (H := H) (Q := Q) 2 (by decide) (((mem (b + 10#64)).1 >>> 24) &&& 0xFF#64).toNat (nCut mem b) rfl rfl
    (by rw [bv64_ofNat_toNat]; exact hr) i.toNat hi hi
  obtain ⟨hreg, f1, fp, f2, hc, _, hF⟩ := hs.2.2 rfl
  simp only [bv64_ofNat_toNat] at hF
  exact ⟨_, _, fp, hreg, ⟨f1, f2, hc⟩, hF⟩

end Tables

/-! ## The environment -/

theorem meta_unpack {x y : BitVec 64} (hx : x.toNat < 256) :
    (x ||| (y &&& 0xFF#64) <<< 8) &&& 0xFF#64 = x ∧ (x ||| (y &&& 0xFF#64) <<< 8) >>> 8 = y &&& 0xFF#64 := by
  have hm8 : (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := by decide
  have hxb : ∀ i, 8 ≤ i → x.getLsbD i = false := by
    intro i hi
    rw [← bv64_ofNat_toNat x]
    by_cases h64 : i < 64
    · exact getLsbD_ofNat_false_of_lt h64 (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) hi : 2 ^ 8 ≤ 2 ^ i))
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hm8]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_mask_pow2 8 i (by decide) hi]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, hxb i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [getLsbD_ushiftRight_add, hm8]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, Nat.add_sub_cancel,
      getLsbD_mask_pow2 8 i (by decide) hi, hxb (i + 8) (by omega), Bool.false_or]
    by_cases h8 : i < 8
    · have h1 : i + 8 < 64 := by omega
      have h2 : ¬ i + 8 < 8 := by omega
      simp [h8, h1, h2]
    · simp [h8]

theorem meta_inj {x x' y y' : BitVec 64} (hx : x.toNat < 256) (hx' : x'.toNat < 256)
    (h : x ||| (y &&& 0xFF#64) <<< 8 = x' ||| (y' &&& 0xFF#64) <<< 8) : x = x' ∧ y &&& 0xFF#64 = y' &&& 0xFF#64 := by
  obtain ⟨a1, a2⟩ := meta_unpack (y := y) hx
  obtain ⟨b1, b2⟩ := meta_unpack (y := y') hx'
  exact ⟨by rw [← a1, h, b1], by rw [← a2, h, b2]⟩

theorem arity_toNat {n : Nat} (h : n < 256) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

open Classical in
/-- The closed library subterm that the environment commits under the hash `h`. -/
noncomputable def subAt (entries : List EnvEntry) (h : Hash256) : Expr :=
  if hx : ∃ e, EnvEntry.sub e h ∈ entries then hx.choose else .bvar 0

/-- **The leaves a run opened say what the expression table needs of them.** -/
theorem envLeafSound_of_tree {H : Sponge64} {Q : Block64 → Prop} {env : Env} {entries : List EnvEntry}
    {Leaf : Block64 → Prop} (hOk : ∀ en ∈ entries, en.Ok H Q env)
    (hLeaf : ∀ x, Leaf x → ∃ en ∈ entries, en.block H = some x) :
    EnvLeafSound H Q env (subAt entries) Leaf := by
  constructor
  · intro c x hx
    obtain ⟨en, hmem, hb⟩ := hLeaf _ hx
    have hok := (hOk en hmem).1
    cases en with
    | typing c' kind ci bd =>
      simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨_, _, hc, hm, _⟩ := hb
      obtain ⟨hc64, _, ⟨_, har, _⟩, hctor⟩ := hok
      have hm' : BitVec.ofNat 64 bd.arity ||| (kind &&& 0xFF#64) <<< 8 = 0#64 ||| (3#64 &&& 0xFF#64) <<< 8 := hm.trans (by decide)
      have h3 := (meta_inj (by rw [arity_toNat har]; exact har) (by decide) hm').2
      rw [← hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
      exact hctor (h3.trans (by decide))
    | pad => simp [EnvEntry.block] at hb
    | delta => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
    | schema => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
    | nat => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
    | sub => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
  · intro w h hx
    obtain ⟨en, hmem, hb⟩ := hLeaf _ hx
    cases en with
    | sub e h' =>
      simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb
      have he : h' = h := hash256_of_words hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2
      subst he
      have hex : ∃ e, EnvEntry.sub e h' ∈ entries := ⟨e, hmem⟩
      have hs : subAt entries h' = hex.choose := by unfold subAt; rw [dite_eq_left hex]
      rw [hs]
      exact (hOk _ hex.choose_spec).1
    | pad => simp [EnvEntry.block] at hb
    | typing => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
    | delta => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
    | schema => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)
    | nat => simp only [EnvEntry.block, Option.some.injEq, Prod.mk.injEq] at hb; exact absurd hb.2.1 (by decide)

end PanZk.ZkLean.SemVmBookSound

#assert_std_axioms
  PanZk.ZkLean.SemVmBookSound.lvlTable_ok
  PanZk.ZkLean.SemVmBookSound.exprTable_ok
  PanZk.ZkLean.SemVmBookSound.cuts_derived
  PanZk.ZkLean.SemVmBookSound.envLeafSound_of_tree
