-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Follow
import SolanaLift.Vault.Claims
import SolanaLift.Vault.System

/-!
# From a leaf to the root of a map in which no two keys share a place

What `Crossing.rise` leaves (`climbing_ok`): from the digest at `xNode` and the place at `zHome`, by the trees that the data have, the root that the ledger's own `climbs` comes to. The data say how many trees there are, one to eight
(`countAt_`); the undermost comes first (`treesAt`), and a tree under another is a leaf of it by its digest after zeros. `level_ok` is one level of one tree, `tree_ok` one tree.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (Book.placeOf Book.climb)

set_option autoImplicit false

section
variable {S : Runtime} {n d : Nat} {g m m' : GuestMem}

/-! ## Digests in memory -/

/-- Where the hashing of an opening writes, and with where the data is read on from. -/
def leafW : List (Nat × Nat) := [(lanes, 448), (xNode, 32), (xDigest, 32), (zOpening, 8), (zPlace, 8), (zLevel, 8), (zOne, 8), (zHome, 32), (zSibs, 8), (zTree, 8)]
def openedW : List (Nat × Nat) := (xAt, 8) :: (xLeft, 8) :: leafW
/-- Where one tree's levels write, and all of them. -/
def levelW : List (Nat × Nat) := [(lanes, 448), (xNode, 32), (zLevel, 8), (zOne, 8)]
def riseW : List (Nat × Nat) := [(xAt, 8), (xLeft, 8), (lanes, 448), (xNode, 32), (xDigest, 32), (zPlace, 8), (zLevel, 8), (zOne, 8), (zSibs, 8), (zTree, 8)]

theorem Keeps.dg4At {W : List (Nat × Nat)} (K : Keeps W g m) (F : Flat g) {p : Nat} (hp : p + 32 ≤ 2 ^ 64) (o : Off W p 32) : dgAt4 m (.ofNat p) = dgAt4 g (.ofNat p) := by
  have one : ∀ j, j < 4 → m.load .b8 (.ofNat p + .ofNat (8 * j)) = g.load .b8 (.ofNat p + .ofNat (8 * j)) := fun j hj => by
    refine K.load F fun w hw => ?_
    have := o w hw
    rw [ofNat_add, lit_toNat (by omega)]; simp only [size]; omega
  have h0 := one 0 (by decide)
  rw [show UInt64.ofNat p + UInt64.ofNat (8 * 0) = UInt64.ofNat p by simp] at h0
  unfold dgAt4
  rw [h0, show m.load .b8 (UInt64.ofNat p + 8) = _ from one 1 (by decide), show m.load .b8 (UInt64.ofNat p + 16) = _ from one 2 (by decide), show m.load .b8 (UInt64.ofNat p + 24) = _ from one 3 (by decide)]; rfl

/-- One block, into `xNode`. -/
theorem node_up {a b : E} {oa ob A B : Nat} (F : Flat m) (ha : ∀ q, Keeps [(lanes, 448)] m q → a.val q = some (.ofNat A)) (hb : ∀ q, Keeps [(lanes, 448)] m q → b.val q = some (.ofNat B))
    (la : oa < 32000 ∧ A + oa < 2 ^ 42) (lb : ob < 32000 ∧ B + ob < 2 ^ 42) (wa : Off [(lanes, 448)] (A + oa) 32) (wb : Off [(lanes, 448)] (B + ob) 32)
    (h : (compress fPermute (lit xNode) a b 0 oa ob).eval S statements (n + 1) d m = .ok m') :
    dgAt4 m' (.ofNat xNode) = turbo (dgAt4 m (.ofNat (A + oa))) (dgAt4 m (.ofNat (B + ob))) ∧ Keeps [(lanes, 448), (xNode, 32)] m m' := by
  have e0 : UInt64.ofNat xNode + off (.ofNat 0) = .ofNat xNode := by rw [off_zero, UInt64.add_zero]
  have ea : UInt64.ofNat A + off (.ofNat oa) = .ofNat (A + oa) := ofNat_off _ (by omega)
  have eb : UInt64.ofNat B + off (.ofNat ob) = .ofNat (B + ob) := ofNat_off _ (by omega)
  have xn : (UInt64.ofNat xNode).toNat = xNode := by decide
  have ta : (UInt64.ofNat (A + oa)).toNat = A + oa := lit_toNat (by omega)
  have tb : (UInt64.ofNat (B + ob)).toNat = B + ob := lit_toNat (by omega)
  obtain ⟨r, k⟩ := compress_ok (fs := statements) (fRound := fRound) (fPermute := fPermute) (O := .ofNat xNode) rfl rfl F (fun _ _ => rfl) ha hb (by omega) (by omega) (by omega)
    (by rw [e0]; decide) (by rw [ea, ta]; omega) (by rw [eb, tb]; omega) (by rw [e0]; decide) (by rw [ea, ta]; exact wa) (by rw [eb, tb]; exact wb) h
  rw [e0, ea, eb] at r
  rw [e0, xn] at k
  exact ⟨r, k⟩

/-- A place of the input is none of the heap's. -/
theorem off_leaf {p k : Nat} (h : input ≤ p) : Off leafW p k := fun w hw => by
  have : ∀ w ∈ leafW, w.1 + w.2 ≤ input := by decide
  have := this w hw; omega
/-- Nor is it one of the climbing's. -/
theorem off_level {p k : Nat} (h : input ≤ p) : Off levelW p k := fun w hw => by
  have : ∀ w ∈ levelW, w.1 + w.2 ≤ input := by decide
  have := this w hw; omega
theorem off_rise {p k : Nat} (h : input ≤ p) : Off riseW p k := fun w hw => by
  have : ∀ w ∈ riseW, w.1 + w.2 ≤ input := by decide
  have := this w hw; omega

/-- Four words that are known. -/
theorem dgAt4_of {p : Nat} {a b c e : UInt64} (h0 : wd g p = some a) (h1 : wd g (p + 8) = some b) (h2 : wd g (p + 16) = some c) (h3 : wd g (p + 24) = some e) :
    dgAt4 g (.ofNat p) = ⟨a.toBitVec, b.toBitVec, c.toBitVec, e.toBitVec⟩ := by
  unfold dgAt4
  rw [show g.load .b8 (.ofNat p) = _ from h0, show UInt64.ofNat p + 8 = .ofNat (p + 8) from ofNat_add p 8, show UInt64.ofNat p + 16 = .ofNat (p + 16) from ofNat_add p 16,
    show UInt64.ofNat p + 24 = .ofNat (p + 24) from ofNat_add p 24, show g.load .b8 (.ofNat (p + 8)) = _ from h1, show g.load .b8 (.ofNat (p + 16)) = _ from h2, show g.load .b8 (.ofNat (p + 24)) = _ from h3]
  rfl

theorem zeros_ok {p : Nat} (hp : p + 32 < 2 ^ 42) (F : Flat m) (h : (zero 32 (lit p)).eval S statements (n + 1) d m = .ok m') :
    (∀ i, i < 4 → wd m' (p + 8 * i) = some 0) ∧ Keeps [(p, 32)] m m' := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  have one : ∀ {a b : GuestMem} (i : Nat), i < 4 → Flat a → (Stm.st .b8 (lit p) (0 + 8 * i) 0).eval S statements (n + 1) d a = .ok b → wd b (p + 8 * i) = some 0 ∧ Keeps [(p + 8 * i, 8)] a b := fun i hi Fa e => by
    obtain ⟨v, hv, l, k⟩ := put_ok Fa e
    cases hv
    rw [off_nat (by omega), ofNat_add, Nat.zero_add] at l k
    rw [lit_toNat (by omega)] at k
    exact ⟨l, k⟩
  obtain ⟨a0, k0⟩ := one 0 (by decide) F h1
  obtain ⟨a1, k1⟩ := one 1 (by decide) k0.flat h2
  obtain ⟨a2, k2⟩ := one 2 (by decide) k1.flat h3
  obtain ⟨a3, k3⟩ := one 3 (by decide) k2.flat h4
  have still : ∀ {a b : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat a → Keeps [(p + 8 * j, 8)] a b → wd b (p + 8 * i) = wd a (p + 8 * i) := fun hi hj ne Fa k =>
    k.wd Fa (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have wide : ∀ {a b : GuestMem} {j : Nat}, j < 4 → Keeps [(p + 8 * j, 8)] a b → Keeps [(p, 32)] a b := fun hj k =>
    k.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  refine ⟨fun i hi => ?_, (((wide (by decide) k0).trans (wide (by decide) k1)).trans (wide (by decide) k2)).trans (wide (by decide) k3)⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [still (by decide) (by decide) (by decide) k2.flat k3, still (by decide) (by decide) (by decide) k1.flat k2, still (by decide) (by decide) (by decide) k0.flat k1, a0]
  · rw [still (by decide) (by decide) (by decide) k2.flat k3, still (by decide) (by decide) (by decide) k1.flat k2, a1]
  · rw [still (by decide) (by decide) (by decide) k2.flat k3, a2]
  · exact a3
/-! ## One tree -/

/-- The 32 siblings at `p`. -/
def sibsAt (g : GuestMem) (p : Nat) : List Dg := (List.range 32).map fun l => dgAt4 g (.ofNat (p + 32 * l))
theorem sibsAt_length (g : GuestMem) (p : Nat) : (sibsAt g p).length = 32 := by simp [sibsAt]

/-- Between two levels: `l` of them are done. -/
structure Level (g m : GuestMem) (o pl l : Nat) (top : Dg) : Prop where
  keeps : Keeps levelW g m
  sibs : wd m zSibs = some (.ofNat o)
  place : wd m zPlace = some (.ofNat pl)
  level : wd m zLevel = some (.ofNat l)
  node : climb turbo ((sibsAt g o).drop l) (pl / 2 ^ l) (dgAt4 m (.ofNat xNode)) = top

theorem level_ok (F : Flat g) {o pl l : Nat} {top : Dg} (ho : input ≤ o ∧ o < 2 ^ 41 + 2 ^ 20) (hp : pl < 2 ^ 32) (hl : l < 32) (I : Level g m o pl l top) (h : level.eval S statements (n + 1) d m = .ok m') :
    Level g m' o pl (l + 1) top := by
  have i0 : input = 17179869184 := rfl
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h4⟩ := all_ok h
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) I.keeps.flat h1
  have pv : (at_ zPlace).val m = some (.ofNat pl) := by rw [at_val]; exact I.place
  have lv : (at_ zLevel).val m = some (.ofNat l) := by rw [at_val]; exact I.level
  have hv : v = .ofNat (pl / 2 ^ l % 2) := by
    have : some ((UInt64.ofNat pl >>> (UInt64.ofNat l &&& 63)) &&& 1) = some v := by
      rw [← hv]; show _ = (((at_ zPlace).val m).bind fun a => ((at_ zLevel).val m).map fun b => a >>> (b &&& 63)).bind fun a => some (a &&& 1)
      rw [pv, lv]; rfl
    rw [← Option.some.inj this]
    apply UInt64.toNat_inj.mp
    have s : ∀ l, l < 32 → (l &&& (63 : UInt64).toNat) % 64 = l := by decide
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_and, lit_toNat (show pl < 2 ^ 64 by omega), lit_toNat (show l < 2 ^ 64 by omega), s l hl, Nat.shiftRight_eq_div_pow,
      show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, lit_toNat (by omega)]
  subst hv
  have K1 : Keeps levelW g m1 := I.keeps.trans (k1.mono (by decide))
  have o1 : wd m1 zSibs = some (.ofNat o) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.sibs
  have l1 : wd m1 zLevel = some (.ofNat l) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.level
  have n1 : dgAt4 m1 (.ofNat xNode) = dgAt4 m (.ofNat xNode) := k1.dg4At I.keeps.flat (by decide) (by decide)
  -- The sibling.
  have sv : ∀ {a : GuestMem}, wd a zSibs = some (.ofNat o) → wd a zLevel = some (.ofNat l) → Flat a → ∀ q, Keeps [(lanes, 448)] a q →
      (at_ zSibs + E.bin .lsh (at_ zLevel) 5).val q = some (.ofNat (o + 32 * l)) := fun {a} ea la Fa q k => by
    show (((at_ zSibs).val q).bind fun x => (((at_ zLevel).val q).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, at_val, k.wd Fa (by decide) (by decide), k.wd Fa (by decide) (by decide), ea, la]
    have : UInt64.ofNat l <<< ((5 : UInt64) &&& 63) = .ofNat (32 * l) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
    simp only [Option.bind_some, Option.map_some, this, ofNat_add]
  have sib : ∀ {a : GuestMem}, Keeps levelW g a → dgAt4 a (.ofNat (o + 32 * l)) = dgAt4 g (.ofNat (o + 32 * l)) := fun k => k.dg4At F (by omega) (off_level (by omega))
  have offs : Off [(lanes, 448)] (o + 32 * l + 0) 32 := fun w hw => by
    cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide
    dsimp only; omega
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps levelW a b := fun k => k.mono (by decide)
  have oneV : ∀ {a : GuestMem} (z : Nat), wd a zOne = some (.ofNat (pl / 2 ^ l % 2)) → z < 2 → ∀ {b}, (Kit.ne (at_ zOne) (.lit (.ofNat z))).val a = some b → b = (pl / 2 ^ l % 2 != z) := fun {a} z e hz b h => by
    simp only [Test.val, Kit.ne, at_val, e, E.val, Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64] at h
    rw [← h]
    rcases (by omega : pl / 2 ^ l % 2 = 0 ∨ pl / 2 ^ l % 2 = 1) with q | q <;> rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> rw [q] <;> decide
  have dropped : (sibsAt g o).drop l = dgAt4 g (.ofNat (o + 32 * l)) :: (sibsAt g o).drop (l + 1) := by
    rw [List.drop_eq_getElem_cons (show l < (sibsAt g o).length by simp only [sibsAt, List.length_map, List.length_range]; exact hl)]
    simp only [sibsAt, List.getElem_map, List.getElem_range]
  have half : pl / 2 ^ (l + 1) = pl / 2 ^ l / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have top' := I.node
  rw [dropped, climb] at top'
  -- After either.
  have mid : Keeps levelW g m3 ∧ wd m3 zSibs = some (.ofNat o) ∧ wd m3 zLevel = some (.ofNat l) ∧ wd m3 zPlace = some (.ofNat pl) ∧
      dgAt4 m3 (.ofNat xNode) = if pl / 2 ^ l % 2 = 1 then turbo (dgAt4 g (.ofNat (o + 32 * l))) (dgAt4 m (.ofNat xNode)) else turbo (dgAt4 m (.ofNat xNode)) (dgAt4 g (.ofNat (o + 32 * l))) := by
    have p1 : wd m1 zPlace = some (.ofNat pl) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.place
    have xo : Off [(lanes, 448)] (xNode + 0) 32 := by decide
    rcases (by omega : pl / 2 ^ l % 2 = 0 ∨ pl / 2 ^ l % 2 = 1) with q | q
    · rcases unless_ok h2 with ⟨t, -⟩ | ⟨-, h2⟩
      · have := oneV 0 w1 (by decide) t; rw [q] at this; cases this
      obtain ⟨r, k⟩ := node_up (A := xNode) K1.flat (fun _ _ => rfl) (sv o1 l1 K1.flat) (by decide) (by omega) xo offs h2
      have w2 : wd m2 zOne = some (.ofNat (pl / 2 ^ l % 2)) := by rw [k.wd K1.flat (by decide) (by decide)]; exact w1
      rcases unless_ok h3 with ⟨-, rfl⟩ | ⟨t, -⟩
      · refine ⟨K1.trans (two k), by rw [k.wd K1.flat (by decide) (by decide)]; exact o1, by rw [k.wd K1.flat (by decide) (by decide)]; exact l1, by rw [k.wd K1.flat (by decide) (by decide)]; exact p1, ?_⟩
        rw [ite_eq_right (by omega), r, Nat.add_zero, Nat.add_zero, n1, sib K1]
      · have := oneV 1 w2 (by decide) t; rw [q] at this; cases this
    · rcases unless_ok h2 with ⟨-, rfl⟩ | ⟨t, -⟩
      · rcases unless_ok h3 with ⟨t, -⟩ | ⟨-, h3⟩
        · have := oneV 1 w1 (by decide) t; rw [q] at this; cases this
        obtain ⟨r, k⟩ := node_up (B := xNode) K1.flat (sv o1 l1 K1.flat) (fun _ _ => rfl) (by omega) (by decide) offs xo h3
        refine ⟨K1.trans (two k), by rw [k.wd K1.flat (by decide) (by decide)]; exact o1, by rw [k.wd K1.flat (by decide) (by decide)]; exact l1, by rw [k.wd K1.flat (by decide) (by decide)]; exact p1, ?_⟩
        rw [ite_eq_left q, r, Nat.add_zero, Nat.add_zero xNode, n1, sib K1]
      · have := oneV 0 w1 (by decide) t; rw [q] at this; cases this
  obtain ⟨K3, o3, l3, p3, r3⟩ := mid
  obtain ⟨v, hv, w4, k4⟩ := put_word (by decide) K3.flat h4
  have hv : v = .ofNat (l + 1) := by
    have : some (UInt64.ofNat l + 1) = some v := by rw [← hv]; show _ = ((at_ zLevel).val m3).bind fun a => some (a + 1); rw [at_val, l3]; rfl
    rw [← Option.some.inj this, show (1 : UInt64) = .ofNat 1 from rfl, ofNat_add]
  subst hv
  exact ⟨K3.trans (k4.mono (by decide)), by rw [k4.wd K3.flat (by decide) (by decide)]; exact o3, by rw [k4.wd K3.flat (by decide) (by decide)]; exact p3, w4,
    by rw [half, k4.dg4At K3.flat (by decide) (by decide), r3]; exact top'⟩

theorem levels_ok (F : Flat g) {o pl : Nat} {top : Dg} (ho : input ≤ o ∧ o < 2 ^ 41 + 2 ^ 20) (hp : pl < 2 ^ 32) : ∀ (n d l : Nat) {m : GuestMem}, l < 32 → Level g m o pl l top →
    (Stm.loop level (Kit.lt (at_ zLevel) 32)).eval S statements n d m = .ok m' → Level g m' o pl 32 top
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, l, m, hl, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := level_ok F ho hp hl I h1
    have tv : (Kit.lt (at_ zLevel) 32).val u = some (decide (l + 1 < 32)) := by
      simp only [Test.val, Kit.lt, at_val, J.level, Option.bind_some]
      exact congrArg some (decide_eq_decide.mpr (by rw [UInt64.lt_iff_toNat_lt, lit_toNat (by omega)]; exact Iff.rfl))
    rw [tv] at h2
    by_cases c : l + 1 < 32
    · rw [decide_eq_true c] at h2; exact levels_ok F ho hp n d (l + 1) c J h2
    · rw [decide_eq_false c] at h2; cases h2
      rwa [show l + 1 = 32 by omega] at J

/-! ## A digit of the place -/

/-- The lower half of a word, and the upper. -/
theorem slot_low (F : Flat g) {p : Nat} {x pl : UInt64} (h8 : g.load .b8 (.ofNat p) = some x) (h4 : g.load .b4 (.ofNat p) = some pl) : pl.toNat = x.toNat % 2 ^ 32 := by
  rw [(load_some F h8).2, (load_some F h4).2, word_nat]
  show (UInt32.toUInt64 _).toNat = _
  rw [UInt32.toNat_toUInt64, half_nat]
  have := ((memOf g).byte (.ofNat p)).toNat_lt; have := ((memOf g).byte (.ofNat p + 1)).toNat_lt; have := ((memOf g).byte (.ofNat p + 2)).toNat_lt; have := ((memOf g).byte (.ofNat p + 3)).toNat_lt
  omega
theorem slot_high (F : Flat g) {p : Nat} {x pl : UInt64} (h8 : g.load .b8 (.ofNat p) = some x) (h4 : g.load .b4 (.ofNat (p + 4)) = some pl) : pl.toNat = x.toNat / 2 ^ 32 := by
  have e4 : UInt64.ofNat (p + 4) = .ofNat p + 4 := (ofNat_add p 4).symm
  have e : ∀ a b c : UInt64, a + b = c → UInt64.ofNat p + a + b = .ofNat p + c := fun a b c h => by rw [UInt64.add_assoc, h]
  rw [(load_some F h8).2, (load_some F h4).2, word_nat, e4]
  show (UInt32.toUInt64 _).toNat = _
  rw [UInt32.toNat_toUInt64, half_nat, e 4 1 5 rfl, e 4 2 6 rfl, e 4 3 7 rfl]
  have := ((memOf g).byte (.ofNat p)).toNat_lt; have := ((memOf g).byte (.ofNat p + 1)).toNat_lt; have := ((memOf g).byte (.ofNat p + 2)).toNat_lt; have := ((memOf g).byte (.ofNat p + 3)).toNat_lt
  omega

/-- The digit number `k` of a digest is its four bytes from `4 k` on. -/
theorem digit_at (F : Flat g) {p k : Nat} {x : Nat → UInt64} (hx : ∀ i, i < 4 → wd g (p + 8 * i) = some (x i)) (hk : k < 8) {pl : UInt64} (h : g.load .b4 (.ofNat (p + 4 * k)) = some pl) :
    pl.toNat = digit k (dgAt4 g (.ofNat p)).nat := by
  have e : dgAt4 g (.ofNat p) = ⟨(x 0).toBitVec, (x 1).toBitVec, (x 2).toBitVec, (x 3).toBitVec⟩ := dgAt4_of (hx 0 (by decide)) (hx 1 (by decide)) (hx 2 (by decide)) (hx 3 (by decide))
  have low : ∀ i, i < 4 → k = 2 * i → pl.toNat = (x i).toNat % 2 ^ 32 := fun i hi e => slot_low F (hx i hi) (by rw [← h]; congr 2; omega)
  have high : ∀ i, i < 4 → k = 2 * i + 1 → pl.toNat = (x i).toNat / 2 ^ 32 := fun i hi e => slot_high F (hx i hi) (by rw [← h]; congr 2; omega)
  have l0 := (x 0).toNat_lt; have l1 := (x 1).toNat_lt; have l2 := (x 2).toNat_lt; have l3 := (x 3).toNat_lt
  have v : (dgAt4 g (.ofNat p)).nat = (x 0).toNat + 2 ^ 64 * ((x 1).toNat + 2 ^ 64 * ((x 2).toNat + 2 ^ 64 * (x 3).toNat)) := by rw [e]; rfl
  rw [v]; unfold digit
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [low 0 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [high 0 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [low 1 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [high 1 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [low 2 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [high 2 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [low 3 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega
  · rw [high 3 (by decide) rfl]; simp only [Nat.reducePow, Nat.reduceMul] at *; omega

/-! ## The trees -/

/-- How many trees the data at `a` say, and the siblings in each: that of the lowest digit first, which the data have last. -/
def countAt_ (g : GuestMem) (a : Nat) : Nat := min 8 ((wd g a).getD 0).toNat
def treesAt (g : GuestMem) (a k : Nat) : List (List Dg) := (List.range k).reverse.map fun t => sibsAt g (a + 8 + 1024 * t)

theorem treesAt_drop {a M k : Nat} (h : k < M) : (treesAt g a M).drop k = sibsAt g (a + 8 + 1024 * (M - 1 - k)) :: (treesAt g a M).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (show k < (treesAt g a M).length by simpa [treesAt] using h)]
  simp [treesAt, List.getElem_reverse]
theorem treesAt_all {a M : Nat} : ∀ s ∈ treesAt g a M, s.length = 32 := fun s hs => by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs; exact sibsAt_length ..

theorem climb_is (H : Comp) : ∀ (l : List Dg) (i : Nat) (v : Dg), Book.climb H l i v = climb H l i v
  | [], _, _ => rfl
  | _ :: l, _, _ => climb_is H l _ _

/-- One tree more, above those that are climbed. -/
theorem climbs_more {i q : Nat} {v : Dg} {s : List Dg} {l : List (List Dg)} :
    climbs turbo i v q (s :: l) = climb turbo s (digit q (Book.placeOf turbo i)) (match l with | [] => v | _ :: _ => turbo Dg.zero (climbs turbo i v (q + 1) l)) := by
  cases l with
  | nil => exact climb_is ..
  | cons t l => exact climb_is ..

theorem less_twice (x y z : UInt64) : x - y - z = x - (y + z) := by
  have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt
  apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_sub, UInt64.toNat_add]; omega

/-- Some bytes of the data. -/
theorem bytes_next {r out N a : Nat} (F : Flat m) (ho : out < 2 ^ 63 ∧ Off [(out, 8)] xAt 8 ∧ Off [(out, 8)] xLeft 8) (oo : Off [(xAt, 8), (xLeft, 8)] out 8) (hN : N < 2 ^ 63) (ha : wd m xAt = some (.ofNat a))
    (h : (Crossing.next r out N).eval S statements (n + 1) d m = .ok m') :
    wd m' out = some (.ofNat a) ∧ wd m' xAt = some (.ofNat (a + N)) ∧ (∃ e, wd m xLeft = some e ∧ N ≤ e.toNat ∧ wd m' xLeft = some (e - .ofNat N)) ∧ Keeps [(out, 8), (xAt, 8), (xLeft, 8)] m m' := by
  obtain ⟨u1, q1, q⟩ := all_ok h
  obtain ⟨le, rfl⟩ := must_ok q1
  obtain ⟨u2, q2, q⟩ := all_ok q
  obtain ⟨u3, q3, q4⟩ := all_ok q
  obtain ⟨v, hv, w1, k1⟩ := put_word (by omega) F q2
  rw [at_val, ha] at hv; cases hv
  obtain ⟨v2, hv2, w2, k2⟩ := put_word (by decide) k1.flat q3
  obtain ⟨v3, hv3, w3, k3⟩ := put_word (by decide) k2.flat q4
  obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some hv2
  rw [at_val, k1.wd F (by decide) ho.2.1, ha] at hx
  cases hx; cases hy
  obtain ⟨x, y, hx, hy, rfl⟩ := E.bin_some hv3
  rw [at_val, k2.wd k1.flat (by decide) (by decide), k1.wd F (by decide) ho.2.2] at hx
  cases hy
  obtain ⟨p, q, hp, hq, ge⟩ := Test.held le
  have hp : (at_ xLeft).val u1 = some p := hp
  rw [at_val, hx] at hp; cases hp; cases hq
  have ge : UInt64.ofNat N ≤ x := of_decide_eq_true ge
  rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)] at ge
  have a1 : Off [(xAt, 8)] out 8 := fun w hw => oo w (by cases List.mem_singleton.1 hw; simp)
  have a2 : Off [(xLeft, 8)] out 8 := fun w hw => oo w (by cases List.mem_singleton.1 hw; simp)
  exact ⟨by rw [k3.wd k2.flat (by omega) a2, k2.wd k1.flat (by omega) a1]; exact w1, by rw [k3.wd k2.flat (by decide) (by decide), w2]; exact congrArg some (ofNat_add a N), ⟨x, hx, ge, w3⟩,
    ((k1.mono (by simp)).trans (k2.mono (by simp))).trans (k3.mono (by simp))⟩

/-- `k` trees are still to climb: `M` there are, whose count is at `a`, from the digest `v` of the key numbered `i`. -/
structure Climbing (g m : GuestMem) (a M i : Nat) (v : Dg) (k : Nat) : Prop where
  keeps : Keeps riseW g m
  tree : wd m zTree = some (.ofNat k)
  at_ : wd m xAt = some (.ofNat (a + 8 + 1024 * (M - k)))
  left : ∀ e, wd g xLeft = some e → wd m xLeft = some (e - .ofNat (8 + 1024 * (M - k)))
  node : dgAt4 m (.ofNat xNode) = if k = M then v else if k = 0 then climbs turbo i v 0 (treesAt g a M) else turbo Dg.zero (climbs turbo i v k ((treesAt g a M).drop k))

theorem tree_ok (F : Flat g) {a M i k : Nat} {v : Dg} (ha : input ≤ a ∧ a < 2 ^ 41 + 2 ^ 19) (hM : M ≤ 8) (hk : k < M) {x : Nat → UInt64} (hx : ∀ i, i < 4 → wd g (zHome + 8 * i) = some (x i))
    (home : (dgAt4 g (.ofNat zHome)).nat = Book.placeOf turbo i) (I : Climbing g m a M i v (k + 1)) (h : tree.eval S statements (n + 1) d m = .ok m') : Climbing g m' a M i v k := by
  have i0 : input = 17179869184 := rfl
  have ch : zHome = 12884904992 := rfl
  have Fm := I.keeps.flat
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h6⟩ := all_ok h
  -- Which tree.
  obtain ⟨y, hy, w1, k1⟩ := put_word (by decide) Fm h1
  have hy : y = .ofNat k := by
    have e : some (UInt64.ofNat (k + 1) - 1) = some y := by rw [← hy]; show _ = ((at_ zTree).val m).bind fun a => some (a - 1); rw [at_val, I.tree]; rfl
    rw [← Option.some.inj e, show (1 : UInt64) = .ofNat 1 from rfl, ← ofNat_add, UInt64.add_sub_cancel]
  subst hy
  -- Its siblings.
  obtain ⟨s2, a2, ⟨e, e1, -, e2⟩, k2⟩ := bytes_next (out := zSibs) k1.flat (by decide) (by decide) (by decide) ((k1.wd Fm (by decide) (by decide)).trans I.at_) h2
  have K2 : Keeps riseW g m2 := (I.keeps.trans (k1.mono (by decide))).trans (k2.mono (by decide))
  have t2 : wd m2 zTree = some (.ofNat k) := (k2.wd k1.flat (by decide) (by decide)).trans w1
  -- Its digit.
  obtain ⟨pl, hp, w3, k3⟩ := put_word (by decide) k2.flat h3
  have hp : m2.load .b4 (.ofNat (zHome + 4 * k)) = some pl := by
    rw [← hp]
    show _ = ((((at_ zTree).val m2).bind fun a => some (a <<< ((2 : UInt64) &&& 63))).map fun b => UInt64.ofNat zHome + b).bind fun a => m2.load .b4 (a + off (.ofNat 0))
    rw [at_val, t2]
    have : UInt64.ofNat k <<< ((2 : UInt64) &&& 63) = .ofNat (4 * k) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, show ((2 : UInt64) &&& 63).toNat % 64 = 2 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
    show _ = m2.load .b4 (UInt64.ofNat zHome + UInt64.ofNat k <<< ((2 : UInt64) &&& 63) + off (.ofNat 0))
    rw [this, off_zero, UInt64.add_zero, ofNat_add]
  have hx2 : ∀ i, i < 4 → wd m2 (zHome + 8 * i) = some (x i) := fun i hi => by
    rw [K2.wd F (by omega) (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide)]; exact hx i hi
  have pd : pl.toNat = digit k (Book.placeOf turbo i) := by rw [digit_at k2.flat hx2 (by omega) hp, K2.dg4At F (by decide) (by decide), home]
  obtain ⟨z, hz, w4, k4⟩ := put_word (by decide) k3.flat h4
  cases hz
  have k24 : Keeps [(zPlace, 8), (zLevel, 8)] m2 m4 := (k3.mono (by simp)).trans (k4.mono (by simp))
  have K4 : Keeps riseW g m4 := K2.trans (k24.mono (by decide))
  -- Up its levels.
  have low : input ≤ a + 8 + 1024 * (M - (k + 1)) ∧ a + 8 + 1024 * (M - (k + 1)) < 2 ^ 41 + 2 ^ 20 := by omega
  obtain ⟨top, etop⟩ : ∃ top, top = climb turbo (sibsAt m4 (a + 8 + 1024 * (M - (k + 1)))) pl.toNat (dgAt4 m4 (.ofNat xNode)) := ⟨_, rfl⟩
  have J := levels_ok (g := m4) (o := a + 8 + 1024 * (M - (k + 1))) (pl := pl.toNat) (top := top) k4.flat ⟨low.1, by omega⟩ (by rw [pd]; exact digit_lt _ _) _ _ 0 (by decide)
    ⟨(Keeps.refl (W := []) k4.flat).mono (by simp), (k24.wd k2.flat (by decide) (by decide)).trans s2, by rw [k4.wd k3.flat (by decide) (by decide), UInt64.ofNat_toNat]; exact w3, w4,
      by rw [Nat.pow_zero, Nat.div_one, etop]; rfl⟩ h5
  have n5 : dgAt4 m5 (.ofNat xNode) = top := by
    have := J.node; rwa [List.drop_eq_nil_of_le (by simp [sibsAt])] at this
  have same : sibsAt m4 (a + 8 + 1024 * (M - (k + 1))) = sibsAt g (a + 8 + 1024 * (M - 1 - k)) := by
    rw [show M - (k + 1) = M - 1 - k by omega]
    exact List.map_congr_left fun l hl => K4.dg4At F (by have := List.mem_range.1 hl; omega) (off_rise (by omega))
  have node4 : dgAt4 m4 (.ofNat xNode) = dgAt4 m (.ofNat xNode) := by
    rw [k24.dg4At k2.flat (by decide) (by decide), k2.dg4At k1.flat (by decide) (by decide), k1.dg4At Fm (by decide) (by decide)]
  have top_ : top = climbs turbo i v k ((treesAt g a M).drop k) := by
    rw [etop, same, node4, pd, I.node, treesAt_drop hk, climbs_more]
    by_cases c : k + 1 = M
    · rw [ite_eq_left c, List.drop_eq_nil_of_le (by simp [treesAt]; omega)]
    · rw [ite_eq_right c, ite_eq_right (by omega), treesAt_drop (g := g) (a := a) (show k + 1 < M by omega)]
  have K5 : Keeps riseW g m5 := K4.trans (J.keeps.mono (by decide))
  have t5 : wd m5 zTree = some (.ofNat k) := by rw [J.keeps.wd k4.flat (by decide) (by decide), k24.wd k2.flat (by decide) (by decide)]; exact t2
  have a5 : wd m5 xAt = some (.ofNat (a + 8 + 1024 * (M - k))) := by
    rw [J.keeps.wd k4.flat (by decide) (by decide), k24.wd k2.flat (by decide) (by decide), a2]; exact congrArg (some ∘ UInt64.ofNat) (by omega)
  have l5 : ∀ e, wd g xLeft = some e → wd m5 xLeft = some (e - .ofNat (8 + 1024 * (M - k))) := fun e' he => by
    have := I.left e' he
    rw [k1.wd Fm (by decide) (by decide), this] at e1
    rw [J.keeps.wd k4.flat (by decide) (by decide), k24.wd k2.flat (by decide) (by decide), e2, ← Option.some.inj e1]
    rw [show 8 + 1024 * (M - k) = 8 + 1024 * (M - (k + 1)) + 1024 by omega, ← ofNat_add (8 + 1024 * (M - (k + 1))) 1024]
    exact congrArg some (less_twice ..)
  have ez : ∀ {b : Bool}, (Kit.eq (at_ zTree) 0).val m5 = some b → b = decide (k = 0) := fun {b} h => by
    simp only [Kit.eq, Test.val, at_val, t5, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    cases hy
    show (UInt64.ofNat k == 0) = _
    rw [Bool.beq_eq_decide_eq]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    have := congrArg UInt64.toNat h; rwa [lit_toNat (by omega)] at this
  rcases unless_ok h6 with ⟨t, e⟩ | ⟨t, h6⟩
  · have k0 : k = 0 := of_decide_eq_true (ez t).symm
    subst k0
    rw [e]
    exact ⟨K5, t5, a5, l5, by rw [n5, top_, ite_eq_right (by omega), ite_eq_left rfl, List.drop_zero]⟩
  · have k0 : k ≠ 0 := of_decide_eq_false (ez t).symm
    obtain ⟨m6, h7, h8⟩ := all_ok h6
    obtain ⟨z, k6⟩ := zeros_ok (p := xDigest) (by decide) J.keeps.flat h7
    obtain ⟨r, k7⟩ := node_up (A := xDigest) (B := xNode) k6.flat (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h8
    have k57 : Keeps [(lanes, 448), (xNode, 32), (xDigest, 32)] m5 m' := (k6.mono (by simp)).trans (k7.mono (by simp))
    refine ⟨K5.trans (k57.mono (by decide)), (k57.wd J.keeps.flat (by decide) (by decide)).trans t5, (k57.wd J.keeps.flat (by decide) (by decide)).trans a5,
      fun e he => (k57.wd J.keeps.flat (by decide) (by decide)).trans (l5 e he), ?_⟩
    rw [r, ite_eq_right (by omega), ite_eq_right k0, Nat.add_zero xDigest, Nat.add_zero xNode, k6.dg4At (p := xNode) J.keeps.flat (by decide) (by decide), n5, top_,
      dgAt4_of (p := xDigest) (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))]; rfl

theorem trees_ok (F : Flat g) {a M i : Nat} {v : Dg} (ha : input ≤ a ∧ a < 2 ^ 41 + 2 ^ 19) (hM : M ≤ 8) {x : Nat → UInt64} (hx : ∀ i, i < 4 → wd g (zHome + 8 * i) = some (x i))
    (home : (dgAt4 g (.ofNat zHome)).nat = Book.placeOf turbo i) : ∀ (n d k : Nat) {m : GuestMem}, k < M → Climbing g m a M i v (k + 1) →
    (Stm.loop tree (Kit.ne (at_ zTree) 0)).eval S statements n d m = .ok m' → Climbing g m' a M i v 0
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, d, k, m, hk, I, h => by
    obtain ⟨u, h1, h2⟩ := Res.bind_ok h
    have J := tree_ok F ha hM hk hx home I h1
    have tv : (Kit.ne (at_ zTree) 0).val u = some (decide (k ≠ 0)) := by
      simp only [Test.val, Kit.ne, at_val, J.tree, Option.bind_some]
      refine congrArg some ?_
      show (UInt64.ofNat k != 0) = _
      rw [bne, Bool.beq_eq_decide_eq, ← decide_not]
      refine decide_eq_decide.mpr (not_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩)
      have := congrArg UInt64.toNat h; rwa [lit_toNat (by omega)] at this
    rw [tv] at h2
    cases k with
    | zero => cases h2; exact J
    | succ k => exact trees_ok F ha hM hx home n d k (by omega) J h2

/-- **What climbing leaves**: the root that the ledger's `climbs` comes to from the digest at `xNode`, by one to eight trees of the data; where the data go on; and how much of them is left. -/
theorem climbing_ok (F : Flat g) {a i : Nat} (ha : input ≤ a ∧ a < 2 ^ 41 + 2 ^ 19) (at_a : wd g xAt = some (.ofNat a)) {x : Nat → UInt64} (hx : ∀ i, i < 4 → wd g (zHome + 8 * i) = some (x i))
    (home : (dgAt4 g (.ofNat zHome)).nat = Book.placeOf turbo i) (h : rise.eval S statements (n + 1) d g = .ok m') :
    Keeps riseW g m' ∧ 1 ≤ countAt_ g a ∧ wd g a = some (.ofNat (countAt_ g a)) ∧ wd m' xAt = some (.ofNat (a + 8 + 1024 * countAt_ g a)) ∧ (∀ e, wd g xLeft = some e → wd m' xLeft = some (e - .ofNat (8 + 1024 * countAt_ g a))) ∧
      dgAt4 m' (.ofNat xNode) = climbs turbo i (dgAt4 g (.ofNat xNode)) 0 (treesAt g a (countAt_ g a)) := by
  have i0 : input = 17179869184 := rfl
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h5⟩ := all_ok h
  obtain ⟨t1, a1, ⟨e, e1, -, e2⟩, k1⟩ := bytes_next (out := zTree) F (by decide) (by decide) (by decide) at_a h1
  obtain ⟨c, hc, w2, k2⟩ := put_word (by decide) k1.flat h2
  have K1 : Keeps riseW g m1 := k1.mono (by decide)
  have hc : wd g a = some c := by
    rw [← hc, show (w8 (at_ zTree)).val m1 = _ from ld_at t1 .b8 0, off_zero, UInt64.add_zero]
    exact (K1.wd F (by omega) (off_rise ha.1)).symm
  obtain ⟨n3, e3⟩ := must_ok h3
  subst e3
  obtain ⟨n4, e4⟩ := must_ok h4
  subst e4
  obtain ⟨y, z, hy, hz, ne⟩ := ne_held n3
  rw [at_val, w2] at hy; cases hy; cases hz
  obtain ⟨y, z, hy, hz, le⟩ := Test.held n4
  have hy : (at_ zTree).val m4 = some y := hy
  rw [at_val, w2] at hy; cases hy; cases hz
  have le : c ≤ 8 := of_decide_eq_true le
  have le : c.toNat ≤ 8 := UInt64.le_iff_toNat_le.1 le
  have pos : c.toNat ≠ 0 := fun e => ne (UInt64.toNat_inj.mp e)
  have ec : countAt_ g a = c.toNat := by unfold countAt_; rw [hc, Option.getD_some]; omega
  rw [ec]
  have K2 : Keeps riseW g m4 := K1.trans (k2.mono (by decide))
  obtain ⟨M, eM⟩ : ∃ M, c.toNat = M := ⟨_, rfl⟩
  have c_ : c = .ofNat M := by rw [← eM, UInt64.ofNat_toNat]
  rw [eM]
  rw [eM] at pos le
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have R := trees_ok (S := S) (m' := m') F ha le hx home _ _ k (Nat.lt_succ_self k) (v := dgAt4 g (.ofNat xNode)) (m := m4)
    ⟨K2, by rw [w2, c_], by rw [k2.wd k1.flat (by decide) (by decide), a1, Nat.sub_self], fun e' he => by
      rw [he] at e1; cases e1; rw [k2.wd k1.flat (by decide) (by decide), e2, Nat.sub_self], by rw [ite_eq_left rfl, k2.dg4At k1.flat (by decide) (by decide), k1.dg4At F (by decide) (by decide)]⟩ h5
  exact ⟨R.keeps, by omega, by rw [hc, c_], by rw [R.at_, Nat.sub_zero], fun e he => by rw [R.left e he, Nat.sub_zero], by rw [R.node, ite_eq_right (by omega), ite_eq_left rfl]⟩
end

/-! ## What was hashed -/

/-- Which blocks climbing hashes. -/
def risen (H : Comp) (i : Nat) (v : Dg) : Nat → List (List Dg) → List (Dg × Dg)
  | _, [] => []
  | q, [s] => climbed H s (digit q (Book.placeOf H i)) v
  | q, s :: t :: l => (Dg.zero, climbs H i v (q + 1) (t :: l)) :: (climbed H s (digit q (Book.placeOf H i)) (H Dg.zero (climbs H i v (q + 1) (t :: l))) ++ risen H i v (q + 1) (t :: l))

theorem climbed_in {H : Comp} {Q : Asked} : ∀ {l : List Dg} {i : Nat} {v : Dg}, (∀ b ∈ climbed H l i v, Q b.1 b.2) → ClimbIn H Q l i v
  | [], _, _, _ => trivial
  | s :: l, i, v, h => by
    have h0 := h _ List.mem_cons_self
    refine ⟨?_, climbed_in fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    split <;> rename_i c <;> simp only [c, ite_true, ite_false] at h0 <;> exact h0

theorem risen_in {H : Comp} {Q : Asked} {i : Nat} {v : Dg} : ∀ {l : List (List Dg)} {q : Nat}, l ≠ [] → (∀ s ∈ l, s.length = 32) → (∀ b ∈ risen H i v q l, Q b.1 b.2) → ClimbsIn H Q i v q l
  | [], _, ne, _, _ => absurd rfl ne
  | [s], _, _, len, h => ⟨len s (by simp), climbed_in h⟩
  | s :: t :: l, _, _, len, h => ⟨len s (by simp), h _ List.mem_cons_self, climbed_in fun b hb => h b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)),
      risen_in (by simp) (fun s hs => len s (List.mem_cons_of_mem _ hs)) fun b hb => h b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))⟩

#assert_std_axioms climbing_ok risen_in
end SolanaLift.Vault
