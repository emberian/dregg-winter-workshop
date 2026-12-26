-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Claims
import SolanaLift.Vault.System

/-!
# An account out of the last state of a dead vault, and what that writes

`escape_acts`: an escape that goes through is the model's (`Moves.escape`) for a Solana account of the settled state, which is paid at its own address and asks for nothing else (`Takes.itself`).

* `account_ok`: what `accountF` hashes. The compression is the ledger's own (`compress_ok`), so the root it comes to is the model's of the record at its place, and `opens_ok` has the model's `Opens` for
  every `Q` that holds the blocks that were hashed (`openBlocks`, a list of them).
* `escape_opens`, `escape_marks`: the handler up to the opening, and up to the place's bit, whose record is there or is made now (`create_ok` of `System`).
* `set_ok`: a bit at a place that is not known, which was not set and is.
* `Places`: an account is the record of the places of a block that the port paid.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-! ## The account that an opening shows -/

section
variable {S : Runtime} {n d : Nat} {g m m' : GuestMem}

/-- Where the hashing of an opening writes, and with where the data is read on from. -/
def leafW : List (Nat × Nat) := [(lanes, 448), (xNode, 32), (xDigest, 32), (zOpening, 8), (zPlace, 8), (zLevel, 8), (zOne, 8)]
def openedW : List (Nat × Nat) := (xAt, 8) :: (xLeft, 8) :: leafW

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

/-- The siblings of an opening that begins at `o`. -/
def openSibs (g : GuestMem) (o : Nat) : List Dg := (List.range 32).map fun l => dgAt4 g (.ofNat (o + 288 + 32 * l))
/-- The six blocks of its record. -/
def openRec (g : GuestMem) (o : Nat) : List Dg := (List.range 6).map fun i => dgAt4 g (.ofNat (o + 96 + 32 * i))

theorem lanes_leaf {a b : GuestMem} (K : Keeps [(lanes, 448)] a b) : Keeps leafW a b := K.mono (by decide)

/-- Between two levels: `l` of them are done. -/
structure Level (g m : GuestMem) (o pl l : Nat) (top : Dg) : Prop where
  keeps : Keeps leafW g m
  opening : wd m zOpening = some (.ofNat o)
  place : wd m zPlace = some (.ofNat pl)
  level : wd m zLevel = some (.ofNat l)
  node : climb turbo ((openSibs g o).drop l) (pl / 2 ^ l) (dgAt4 m (.ofNat xNode)) = top

def levelStm : Stm :=
  let s := at_ zOpening + 288 + .bin .lsh (at_ zLevel) 5
  .all [
    put zOne (.bin .and (.bin .rsh (at_ zPlace) (at_ zLevel)) 1),
    .unless (Kit.ne (at_ zOne) 0) <| compress fPermute (lit xNode) (lit xNode) s,
    .unless (Kit.ne (at_ zOne) 1) <| compress fPermute (lit xNode) s (lit xNode),
    put zLevel (at_ zLevel + 1)]

theorem level_ok (F : Flat g) {o pl l : Nat} {top : Dg} (ho : input ≤ o ∧ o < 2 ^ 41) (hp : pl < 2 ^ 32) (hl : l < 32) (I : Level g m o pl l top) (h : levelStm.eval S statements (n + 1) d m = .ok m') :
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
  have K1 : Keeps leafW g m1 := I.keeps.trans (k1.mono (by decide))
  have o1 : wd m1 zOpening = some (.ofNat o) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.opening
  have l1 : wd m1 zLevel = some (.ofNat l) := by rw [k1.wd I.keeps.flat (by decide) (by decide)]; exact I.level
  have n1 : dgAt4 m1 (.ofNat xNode) = dgAt4 m (.ofNat xNode) := k1.dg4At I.keeps.flat (by decide) (by decide)
  -- The sibling.
  have sv : ∀ {a : GuestMem}, wd a zOpening = some (.ofNat o) → wd a zLevel = some (.ofNat l) → Flat a → ∀ q, Keeps [(lanes, 448)] a q →
      (at_ zOpening + 288 + E.bin .lsh (at_ zLevel) 5).val q = some (.ofNat (o + 288 + 32 * l)) := fun {a} ea la Fa q k => by
    show ((((at_ zOpening).val q).bind fun x => some (x + 288)).bind fun x => (((at_ zLevel).val q).bind fun y => some (y <<< ((5 : UInt64) &&& 63))).map (x + ·)) = _
    rw [at_val, at_val, k.wd Fa (by decide) (by decide), k.wd Fa (by decide) (by decide), ea, la]
    have : UInt64.ofNat l <<< ((5 : UInt64) &&& 63) = .ofNat (32 * l) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftLeft, show ((5 : UInt64) &&& 63).toNat % 64 = 5 from by decide, lit_toNat (by omega), lit_toNat (by omega), Nat.shiftLeft_eq]; omega
    simp only [Option.bind_some, Option.map_some, this, show (288 : UInt64) = .ofNat 288 from rfl, ofNat_add]
  have sib : ∀ {a : GuestMem}, Keeps leafW g a → dgAt4 a (.ofNat (o + 288 + 32 * l)) = dgAt4 g (.ofNat (o + 288 + 32 * l)) := fun k => k.dg4At F (by omega) (off_leaf (by omega))
  have offs : Off [(lanes, 448)] (o + 288 + 32 * l + 0) 32 := fun w hw => by
    cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide
    dsimp only; omega
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps leafW a b := fun k => k.mono (by decide)
  have oneV : ∀ {a : GuestMem} (z : Nat), wd a zOne = some (.ofNat (pl / 2 ^ l % 2)) → z < 2 → ∀ {b}, (Kit.ne (at_ zOne) (.lit (.ofNat z))).val a = some b → b = (pl / 2 ^ l % 2 != z) := fun {a} z e hz b h => by
    simp only [Test.val, Kit.ne, at_val, e, E.val, Option.bind_some, Option.map_some, Option.some.injEq, evalJcc64] at h
    rw [← h]
    rcases (by omega : pl / 2 ^ l % 2 = 0 ∨ pl / 2 ^ l % 2 = 1) with q | q <;> rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> rw [q] <;> decide
  have dropped : (openSibs g o).drop l = dgAt4 g (.ofNat (o + 288 + 32 * l)) :: (openSibs g o).drop (l + 1) := by
    rw [List.drop_eq_getElem_cons (show l < (openSibs g o).length by simp only [openSibs, List.length_map, List.length_range]; exact hl)]
    simp only [openSibs, List.getElem_map, List.getElem_range]
  have half : pl / 2 ^ (l + 1) = pl / 2 ^ l / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have top' := I.node
  rw [dropped, climb] at top'
  -- After either.
  have mid : Keeps leafW g m3 ∧ wd m3 zOpening = some (.ofNat o) ∧ wd m3 zLevel = some (.ofNat l) ∧ wd m3 zPlace = some (.ofNat pl) ∧
      dgAt4 m3 (.ofNat xNode) = if pl / 2 ^ l % 2 = 1 then turbo (dgAt4 g (.ofNat (o + 288 + 32 * l))) (dgAt4 m (.ofNat xNode)) else turbo (dgAt4 m (.ofNat xNode)) (dgAt4 g (.ofNat (o + 288 + 32 * l))) := by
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

theorem levels_ok (F : Flat g) {o pl : Nat} {top : Dg} (ho : input ≤ o ∧ o < 2 ^ 41) (hp : pl < 2 ^ 32) : ∀ (n d l : Nat) {m : GuestMem}, l < 32 → Level g m o pl l top →
    (Stm.loop levelStm (Kit.lt (at_ zLevel) 32)).eval S statements n d m = .ok m' → Level g m' o pl 32 top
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

/-- The accounts' root that an opening at `o` gives, for the place `pl`. -/
def openAcc (g : GuestMem) (o pl : Nat) : Dg := climb turbo (openSibs g o) pl (chain turbo (openRec g o))

theorem record_ok (F : Flat g) {o : Nat} (ho : input ≤ o ∧ o < 2 ^ 41) : ∀ (k i : Nat) {a b : GuestMem}, i + (k + 1) = 6 → Keeps leafW g a → wd a zOpening = some (.ofNat o) →
    (Stm.all ((List.range' i (k + 1)).map fun i => compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i))).eval S statements (n + 1) d a = .ok b →
    Keeps leafW g b ∧ wd b zOpening = some (.ofNat o) ∧ dgAt4 b (.ofNat xNode) = ((List.range' i (k + 1)).map fun i => dgAt4 g (.ofNat (o + 96 + 32 * i))).foldl turbo (dgAt4 a (.ofNat xNode)) := by
  have i0 : input = 17179869184 := rfl
  have at_o : ∀ {a : GuestMem}, Flat a → wd a zOpening = some (.ofNat o) → ∀ q, Keeps [(lanes, 448)] a q → (at_ zOpening).val q = some (.ofNat o) := fun Fa e q k => by
    rw [at_val, k.wd Fa (by decide) (by decide)]; exact e
  have far : ∀ {p : Nat}, input ≤ p → Off [(lanes, 448)] p 32 := fun h w hw => by
    cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide
    dsimp only; omega
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps leafW a b := fun k => k.mono (by decide)
  have given : ∀ {a : GuestMem} {p : Nat}, Keeps leafW g a → input ≤ p → p < 2 ^ 42 → dgAt4 a (.ofNat p) = dgAt4 g (.ofNat p) := fun k h1 h2 => k.dg4At F (by omega) (off_leaf h1)
  intro k
  have one : ∀ {i : Nat} {a b : GuestMem}, i < 6 → Keeps leafW g a → wd a zOpening = some (.ofNat o) → (compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i)).eval S statements (n + 1) d a = .ok b →
      Keeps leafW g b ∧ wd b zOpening = some (.ofNat o) ∧ dgAt4 b (.ofNat xNode) = turbo (dgAt4 a (.ofNat xNode)) (dgAt4 g (.ofNat (o + 96 + 32 * i))) := fun {i a b} hi Ka oa h => by
    obtain ⟨r, k⟩ := node_up (A := xNode) (B := o + 96) Ka.flat (fun _ _ => rfl) (fun q k => by
      show ((at_ zOpening).val q).bind (fun x => some (x + 96)) = _
      rw [at_o Ka.flat oa q k]; show some (UInt64.ofNat o + .ofNat 96) = _; rw [ofNat_add]) (by decide) (by omega) (by decide) (far (by omega)) h
    exact ⟨Ka.trans (two k), by rw [k.wd Ka.flat (by decide) (by decide)]; exact oa, by rw [r, Nat.add_zero xNode, given (p := o + 96 + 32 * i) Ka (by omega) (by omega)]⟩
  induction k with
  | zero => intro i a b hi Ka oa h; exact one (by omega) Ka oa h
  | succ k ih =>
    intro i a b hi Ka oa h
    obtain ⟨u, h1, h2⟩ := all_ok h
    obtain ⟨r1, r2, r3⟩ := one (i := i) (by omega) Ka oa h1
    obtain ⟨s1, s2, s3⟩ := ih (i + 1) (by omega) r1 r2 h2
    exact ⟨s1, s2, by rw [s3, r3]; simp only [List.range'_succ, List.map_cons, List.foldl_cons]⟩

/-- A word of the opening, and the two blocks of words that are hashed over the accounts' root. -/
def openW (g : GuestMem) (o j : Nat) : BitVec 64 := ((wd g (o + j)).getD 0).toBitVec
def openIn (g : GuestMem) (o ib : Nat) : Dg := ⟨openW g o 72, BitVec.ofNat 64 ib, 0, 0⟩
def openEnd (g : GuestMem) (o : Nat) : Dg := ⟨openW g o 64, openW g o 80, openW g o 88, 0⟩

/-- The root of a state over that of its accounts. -/
theorem chains_ok (F : Flat g) {o : Nat} {xi : UInt64} {acc : Dg} (ho : input ≤ o ∧ o < 2 ^ 41) (hb : wd g zInbox = some xi) (K6 : Keeps leafW g m) (o6 : wd m zOpening = some (.ofNat o))
    (n6 : dgAt4 m (.ofNat xNode) = acc) (h : (Stm.all (accountF.list.drop 6)).eval S statements (n + 1) d m = .ok m') : Keeps leafW g m' ∧ wd m' zOpening = some (.ofNat o) ∧
      dgAt4 g (.ofNat zState) = chain turbo [chain turbo [acc, dgAt4 g (.ofNat o), openIn g o xi.toNat], dgAt4 g (.ofNat (o + 32)), openEnd g o] := by
  have i0 : input = 17179869184 := rfl
  have at_o : ∀ {a : GuestMem}, Flat a → wd a zOpening = some (.ofNat o) → ∀ q, Keeps [(lanes, 448)] a q → (at_ zOpening).val q = some (.ofNat o) := fun Fa e q k => by
    rw [at_val, k.wd Fa (by decide) (by decide)]; exact e
  have far : ∀ {p : Nat}, input ≤ p → Off [(lanes, 448)] p 32 := fun h w hw => by
    cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide
    dsimp only; omega
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps leafW a b := fun k => k.mono (by decide)
  have given : ∀ {a : GuestMem} {p : Nat}, Keeps leafW g a → input ≤ p → p < 2 ^ 42 → dgAt4 a (.ofNat p) = dgAt4 g (.ofNat p) := fun k h1 h2 => k.dg4At F (by omega) (off_leaf h1)
  -- The two chains over it.
  have wrd : ∀ {a b : GuestMem} {p : Nat} {e : E}, Keeps leafW g a → wd a zOpening = some (.ofNat o) → (∃ x, xDigest + 8 * x = p ∧ x < 4) → (put p e).eval S statements (n + 1) d a = .ok b →
      ∃ v, e.val a = some v ∧ wd b p = some v ∧ Keeps [(p, 8)] a b ∧ Keeps leafW g b ∧ wd b zOpening = some (.ofNat o) ∧ dgAt4 b (.ofNat xNode) = dgAt4 a (.ofNat xNode) := by
    intro a b p e Ka oa hx h
    obtain ⟨x, rfl, hx⟩ := hx
    have cx : xDigest = 12884904384 := rfl
    have cn : xNode = 12884904416 := rfl
    have co : zOpening = 12884904632 := rfl
    obtain ⟨v, hv, w, k⟩ := put_word (by omega) Ka.flat h
    have wide : Keeps leafW a b := k.widen fun w hw => ⟨(xDigest, 32), by decide, by cases List.mem_singleton.1 hw; dsimp only; omega⟩
    exact ⟨v, hv, w, k, Ka.trans wide, by rw [k.wd Ka.flat (by decide) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega]; exact oa,
      k.dg4At Ka.flat (by decide) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega⟩
  have nx : ∀ {a b : GuestMem} {B ob : Nat} {e : E}, Keeps leafW g a → wd a zOpening = some (.ofNat o) → (∀ q, Keeps [(lanes, 448)] a q → e.val q = some (.ofNat B)) → ob < 32000 ∧ B + ob < 2 ^ 42 →
      Off [(lanes, 448)] (B + ob) 32 → (compress fPermute (lit xNode) (lit xNode) e 0 0 ob).eval S statements (n + 1) d a = .ok b →
      dgAt4 b (.ofNat xNode) = turbo (dgAt4 a (.ofNat xNode)) (dgAt4 a (.ofNat (B + ob))) ∧ Keeps [(lanes, 448), (xNode, 32)] a b ∧ Keeps leafW g b ∧ wd b zOpening = some (.ofNat o) := fun Ka oa he hB wB h => by
    obtain ⟨r, k⟩ := node_up (A := xNode) Ka.flat (fun _ _ => rfl) he (by decide) hB (by decide) wB h
    exact ⟨r, k, Ka.trans (two k), by rw [k.wd Ka.flat (by decide) (by decide)]; exact oa⟩
  -- A block of zeros, the root so far, and 32 bytes of the opening.
  have head : ∀ {a b c e : GuestMem} {ob : Nat}, ob < 100 → Keeps leafW g a → wd a zOpening = some (.ofNat o) → (zero 32 (lit xDigest)).eval S statements (n + 1) d a = .ok b →
      (compress fPermute (lit xNode) (lit xDigest) (lit xNode)).eval S statements (n + 1) d b = .ok c → (compress fPermute (lit xNode) (lit xNode) (at_ zOpening) 0 0 ob).eval S statements (n + 1) d c = .ok e →
      Keeps leafW g e ∧ wd e zOpening = some (.ofNat o) ∧ (∀ i, i < 4 → wd e (xDigest + 8 * i) = some 0) ∧
        dgAt4 e (.ofNat xNode) = chain turbo [dgAt4 a (.ofNat xNode), dgAt4 g (.ofNat (o + ob))] := by
    intro a b c e ob hob Ka oa h1 h2 h3
    obtain ⟨z, k⟩ := zeros_ok (p := xDigest) (by decide) Ka.flat h1
    have Kb := Ka.trans (k.mono (W' := leafW) (by decide))
    obtain ⟨r, k'⟩ := node_up (A := xDigest) (B := xNode) Kb.flat (fun _ _ => rfl) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by decide) h2
    have Kc := Kb.trans (two k')
    have oc : wd c zOpening = some (.ofNat o) := by rw [k'.wd Kb.flat (by decide) (by decide), k.wd Ka.flat (by decide) (by decide)]; exact oa
    obtain ⟨r', k2, Ke, oe⟩ := nx Kc oc (at_o Kc.flat oc) (by omega) (far (by omega)) h3
    refine ⟨Ke, oe, fun i hi => ?_, ?_⟩
    · have cx : xDigest = 12884904384 := rfl
      have o' : Off [(lanes, 448), (xNode, 32)] (xDigest + 8 * i) 8 := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
      rw [k2.wd Kc.flat (by omega) o', k'.wd Kb.flat (by omega) o', z i hi]
    · rw [r', r, Nat.add_zero xDigest, Nat.add_zero xNode, k.dg4At (p := xNode) Ka.flat (by decide) (by decide), given (p := o + ob) Kc (by omega) (by omega),
        dgAt4_of (p := xDigest) (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))]; rfl
  have same_w : ∀ {a b : GuestMem} {i j : Nat}, i < 4 → j < 4 → i ≠ j → Flat a → Keeps [(xDigest + 8 * j, 8)] a b → wd b (xDigest + 8 * i) = wd a (xDigest + 8 * i) := fun hi hj ne Fa k => by
    have cx : xDigest = 12884904384 := rfl
    exact k.wd Fa (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
  have ow : ∀ {a : GuestMem} {j : Nat} {v : UInt64}, Keeps leafW g a → wd a zOpening = some (.ofNat o) → j < 1000 → (w8 (at_ zOpening) j).val a = some v → v.toBitVec = openW g o j := fun {a j v} Ka oa hj h => by
    rw [w8, ld_at oa, off_nat (by omega), ofNat_add, Ka.load F (off_leaf (by rw [lit_toNat (by omega)]; omega))] at h
    unfold openW; rw [show wd g (o + j) = some v from h]; rfl
  obtain ⟨m7, h7, h⟩ := all_ok h
  obtain ⟨m8, h8, h⟩ := all_ok h
  obtain ⟨m9, h9, h⟩ := all_ok h
  obtain ⟨K9, o9, z9, n9⟩ := head (ob := 0) (by decide) K6 o6 h7 h8 h9
  obtain ⟨m10, h10, h⟩ := all_ok h
  obtain ⟨m11, h11, h⟩ := all_ok h
  obtain ⟨a, va, w10, k10, K10, o10, n10⟩ := wrd (p := xDigest + 8 * 0) K9 o9 ⟨0, rfl, by decide⟩ h10
  obtain ⟨b, hb', w11, k11, K11, o11, n11⟩ := wrd (p := xDigest + 8 * 1) K10 o10 ⟨1, rfl, by decide⟩ h11
  rw [at_val, K10.wd F (by decide) (by decide), hb] at hb'; cases hb'
  obtain ⟨m12, h12, h⟩ := all_ok h
  obtain ⟨n12, -, K12, o12⟩ := nx (B := xDigest) (ob := 0) K11 o11 (fun _ _ => rfl) (by decide) (by decide) h12
  rw [n11, n10, n9, n6, Nat.add_zero o, Nat.add_zero xDigest, dgAt4_of (p := xDigest) ((same_w (i := 0) (j := 1) (by decide) (by decide) (by decide) K10.flat k11).trans w10) w11
    ((same_w (i := 2) (j := 1) (by decide) (by decide) (by decide) K10.flat k11).trans ((same_w (i := 2) (j := 0) (by decide) (by decide) (by decide) K9.flat k10).trans (z9 2 (by decide))))
    ((same_w (i := 3) (j := 1) (by decide) (by decide) (by decide) K10.flat k11).trans ((same_w (i := 3) (j := 0) (by decide) (by decide) (by decide) K9.flat k10).trans (z9 3 (by decide))))] at n12
  obtain ⟨m13, h13, h⟩ := all_ok h
  obtain ⟨m14, h14, h⟩ := all_ok h
  obtain ⟨m15, h15, h⟩ := all_ok h
  obtain ⟨K15, o15, z15, n15⟩ := head (ob := 32) (by decide) K12 o12 h13 h14 h15
  obtain ⟨m16, h16, h⟩ := all_ok h
  obtain ⟨m17, h17, h⟩ := all_ok h
  obtain ⟨m18, h18, h⟩ := all_ok h
  obtain ⟨b, vb, w16, k16, K16, o16, n16⟩ := wrd (p := xDigest + 8 * 0) K15 o15 ⟨0, rfl, by decide⟩ h16
  obtain ⟨c, vc, w17, k17, K17, o17, n17⟩ := wrd (p := xDigest + 8 * 1) K16 o16 ⟨1, rfl, by decide⟩ h17
  obtain ⟨e, ve, w18, k18, K18, o18, n18⟩ := wrd (p := xDigest + 8 * 2) K17 o17 ⟨2, rfl, by decide⟩ h18
  obtain ⟨m19, h19, h⟩ := all_ok h
  obtain ⟨n19, -, K19, o19⟩ := nx (B := xDigest) (ob := 0) K18 o18 (fun _ _ => rfl) (by decide) (by decide) h19
  rw [n18, n17, n16, n15, n12, Nat.add_zero xDigest, dgAt4_of (p := xDigest)
    ((same_w (i := 0) (j := 2) (by decide) (by decide) (by decide) K17.flat k18).trans ((same_w (i := 0) (j := 1) (by decide) (by decide) (by decide) K16.flat k17).trans w16))
    ((same_w (i := 1) (j := 2) (by decide) (by decide) (by decide) K17.flat k18).trans w17) w18
    ((same_w (i := 3) (j := 2) (by decide) (by decide) (by decide) K17.flat k18).trans ((same_w (i := 3) (j := 1) (by decide) (by decide) (by decide) K16.flat k17).trans
      ((same_w (i := 3) (j := 0) (by decide) (by decide) (by decide) K15.flat k16).trans (z15 3 (by decide)))))] at n19
  obtain ⟨rfl, sm⟩ := same_words h
  have ei : openIn g o xi.toNat = ⟨a.toBitVec, xi.toBitVec, 0, 0⟩ := by
    unfold openIn; rw [← ow K9 o9 (by decide) va, show BitVec.ofNat 64 xi.toNat = xi.toBitVec from (BitVec.ofNat_toNat _ _).trans (by simp)]
  have ee : openEnd g o = ⟨b.toBitVec, c.toBitVec, e.toBitVec, 0⟩ := by
    unfold openEnd; rw [← ow K15 o15 (by decide) vb, ← ow K16 o16 (by decide) vc, ← ow K17 o17 (by decide) ve]
  refine ⟨K19, o19, ?_⟩
  rw [ei, ee]
  rw [← K19.dg4At F (by decide) (by decide)]
  refine Eq.trans ?_ (n19.trans rfl)
  have wds : ∀ i, i < 4 → ∃ x, wd m' (xNode + 8 * i) = some x ∧ wd m' (zState + 8 * i) = some x := fun i hi => by
    obtain ⟨x, h1, h2⟩ := sm i hi
    refine ⟨x, ?_, ?_⟩
    · have h1 : m'.load .b8 (.ofNat xNode + off (.ofNat (0 + 8 * i))) = some x := h1
      rwa [Nat.zero_add, off_nat (by omega), ofNat_add] at h1
    · have h2 : m'.load .b8 (.ofNat zState + off (.ofNat (0 + 8 * i))) = some x := h2
      rwa [Nat.zero_add, off_nat (by omega), ofNat_add] at h2
  obtain ⟨x0, a0, b0⟩ := wds 0 (by decide)
  obtain ⟨x1, a1, b1⟩ := wds 1 (by decide)
  obtain ⟨x2, a2, b2⟩ := wds 2 (by decide)
  obtain ⟨x3, a3, b3⟩ := wds 3 (by decide)
  rw [dgAt4_of (p := zState) b0 b1 b2 b3, dgAt4_of (p := xNode) a0 a1 a2 a3]

/-- What is read of an opening is in the input. -/
theorem open_same {W : List (Nat × Nat)} (F : Flat g) (K : Keeps W g m) (hW : ∀ {p n : Nat}, input ≤ p → Off W p n) {o ib pl : Nat} (ho : input ≤ o ∧ o < 2 ^ 41) :
    openAcc m o pl = openAcc g o pl ∧ dgAt4 m (.ofNat o) = dgAt4 g (.ofNat o) ∧ openIn m o ib = openIn g o ib ∧ dgAt4 m (.ofNat (o + 32)) = dgAt4 g (.ofNat (o + 32)) ∧ openEnd m o = openEnd g o ∧
      openRec m o = openRec g o ∧ openSibs m o = openSibs g o := by
  have d : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → dgAt4 m (.ofNat p) = dgAt4 g (.ofNat p) := fun h1 h2 => K.dg4At F (by omega) (hW h1)
  have w : ∀ j, j < 1000 → openW m o j = openW g o j := fun j hj => by unfold openW; rw [K.wd F (by omega) (hW (by omega))]
  have r : openRec m o = openRec g o := List.map_congr_left fun i hi => d (by omega) (by have := List.mem_range.1 hi; omega)
  have s : openSibs m o = openSibs g o := List.map_congr_left fun i hi => d (by omega) (by have := List.mem_range.1 hi; omega)
  exact ⟨by unfold openAcc; rw [r, s], d (by omega) (by omega), by unfold openIn; rw [w _ (by decide)], d (by omega) (by omega), by unfold openEnd; rw [w _ (by decide), w _ (by decide), w _ (by decide)], r, s⟩

/-- **What the opening shows**: from the six blocks of the record at its place up to the state that is open. -/
theorem account_ok {o ib : Nat} (F : Flat g) (ho : input ≤ o ∧ o < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib)
    (h : accountF.eval S statements (n + 1) d g = .ok m') : Keeps openedW g m' ∧ wd m' zOpening = some (.ofNat o) ∧ wd m' xAt = some (.ofNat (o + 1312)) ∧
      ∃ pl : UInt64, g.load .b4 (.ofNat (o + 96)) = some pl ∧
        dgAt4 g (.ofNat zState) = chain turbo [chain turbo [openAcc g o pl.toNat, dgAt4 g (.ofNat o), openIn g o ib], dgAt4 g (.ofNat (o + 32)), openEnd g o] := by
  have i0 : input = 17179869184 := rfl
  obtain ⟨xi, hb, bi⟩ := hb
  obtain ⟨m1, h1, hh⟩ := all_ok h
  -- The bytes of the opening.
  obtain ⟨u1, q1, q⟩ := all_ok h1
  obtain ⟨-, rfl⟩ := must_ok q1
  obtain ⟨u2, q2, q⟩ := all_ok q
  obtain ⟨u3, q3, q4⟩ := all_ok q
  obtain ⟨v, hv, w1, k1⟩ := put_word (by decide) F q2
  rw [at_val, ha] at hv; cases hv
  obtain ⟨v2, hv2, w2, k2⟩ := put_word (by decide) k1.flat q3
  obtain ⟨-, -, -, k3⟩ := put_word (by decide) k2.flat q4
  have K1 : Keeps openedW u1 m1 := ((k1.mono (by decide)).trans (k2.mono (by decide))).trans (k3.mono (by decide))
  have F1 := K1.flat
  have o1 : wd m1 zOpening = some (.ofNat o) := by rw [k3.wd k2.flat (by decide) (by decide), k2.wd k1.flat (by decide) (by decide)]; exact w1
  have a1 : wd m1 xAt = some (.ofNat (o + 1312)) := by
    rw [k3.wd k2.flat (by decide) (by decide), w2]
    obtain ⟨x, y, hx, hy, rfl⟩ := Life.bin_some hv2
    rw [at_val, k1.wd F (by decide) (by decide), ha] at hx
    cases hx; cases hy; exact congrArg some (ofNat_add o 1312)
  have b1 : wd m1 zInbox = some xi := by rw [K1.wd F (by decide) (by decide)]; exact hb
  have far : ∀ {p k : Nat}, input ≤ p → Off openedW p k := fun h w hw => by
    simp only [openedW, leafW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have e1 : xAt + 8 ≤ input := by decide
    have e2 : xLeft + 8 ≤ input := by decide
    rcases hw with rfl | rfl | hw
    · exact .inr (Nat.le_trans e1 h)
    · exact .inr (Nat.le_trans e2 h)
    · exact off_leaf h w (by simp only [leafW, List.mem_cons, List.not_mem_nil, or_false]; exact hw)
  obtain ⟨m2, h2, h⟩ := all_ok hh
  obtain ⟨z2, k4⟩ := zeros_ok (p := xNode) (by decide) K1.flat h2
  have K2 : Keeps leafW m1 m2 := k4.mono (W' := leafW) (by decide)
  have o2 : wd m2 zOpening = some (.ofNat o) := by rw [k4.wd K1.flat (by decide) (by decide)]; exact o1
  have n2 : dgAt4 m2 (.ofNat xNode) = Dg.zero := dgAt4_of (z2 0 (by decide)) (z2 1 (by decide)) (z2 2 (by decide)) (z2 3 (by decide))
  obtain ⟨m3, h3, h⟩ := all_ok h
  -- The record.
  have two : ∀ {a b : GuestMem}, Keeps [(lanes, 448), (xNode, 32)] a b → Keeps leafW a b := fun k => k.mono (by decide)
  obtain ⟨K3, o3, n3⟩ := record_ok (g := m1) F1 ho 5 0 rfl K2 o2 h3
  rw [n2] at n3
  -- Its place, and the levels.
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨pl, hp, w4', k5⟩ := put_word (by decide) K3.flat h4
  have hp : m1.load .b4 (.ofNat (o + 96)) = some pl := by
    have e : (w4 rec_).val m3 = m3.load .b4 (.ofNat (o + 96)) := by
      show (((at_ zOpening).val m3).bind fun x => some (x + 96)).bind (fun a => m3.load .b4 (a + off (.ofNat 0))) = _
      rw [at_val, o3]; show m3.load .b4 (UInt64.ofNat o + .ofNat 96 + off (.ofNat 0)) = _; rw [off_zero, UInt64.add_zero, ofNat_add]
    rw [e, K3.load F1 (off_leaf (by rw [lit_toNat (by omega)]; omega))] at hp; exact hp
  have pl32 : pl.toNat < 2 ^ 32 := by
    rw [(load_some F1 hp).2]; exact UInt32.toNat_toUInt64 _ ▸ UInt32.toNat_lt _
  have K4 := K3.trans (k5.mono (W' := leafW) (by decide))
  obtain ⟨z, hz, w5, k6⟩ := put_word (by decide) K4.flat h5
  cases hz
  have K5 := K4.trans (k6.mono (W' := leafW) (by decide))
  have o5 : wd m5 zOpening = some (.ofNat o) := by rw [k6.wd K4.flat (by decide) (by decide), k5.wd K3.flat (by decide) (by decide)]; exact o3
  have n5 : dgAt4 m5 (.ofNat xNode) = chain turbo (openRec m1 o) := by
    rw [k6.dg4At K4.flat (by decide) (by decide), k5.dg4At K3.flat (by decide) (by decide), n3]; rfl
  obtain ⟨m6, h6, h⟩ := all_ok h
  have J := levels_ok (g := m1) (o := o) (pl := pl.toNat) (top := openAcc m1 o pl.toNat) F1 ho pl32 _ _ 0 (by decide)
    ⟨K5, o5, by rw [k6.wd K4.flat (by decide) (by decide), UInt64.ofNat_toNat]; exact w4', w5, by rw [n5, Nat.pow_zero, Nat.div_one]; rfl⟩ h6
  have n6 : dgAt4 m6 (.ofNat xNode) = openAcc m1 o pl.toNat := by
    have := J.node; rwa [List.drop_eq_nil_of_le (by simp [openSibs])] at this
  obtain ⟨r1, r2, r3⟩ := chains_ok (g := m1) F1 ho b1 J.keeps J.opening n6 h
  obtain ⟨s1, s2, s3, s4, s5, -, -⟩ := open_same (ib := xi.toNat) (pl := pl.toNat) F K1 far ho
  refine ⟨K1.trans (r1.mono (by decide)), r2, by rw [r1.wd F1 (by decide) (by decide)]; exact a1, pl, ?_, ?_⟩
  · rw [← hp]; exact (K1.load F (far (by rw [lit_toNat (by omega)]; omega))).symm
  · rw [K1.dg4At (p := zState) F (by decide) (by decide)] at r3
    rw [r3, s1, s2, s3, s4, s5, bi]
end

/-- Which blocks a chain hashes. -/
def chained (H : Comp) : Dg → List Dg → List (Dg × Dg)
  | _, [] => []
  | x, y :: l => (x, y) :: chained H (H x y) l

theorem chained_in {H : Comp} {Q : Asked} : ∀ {l : List Dg} {x : Dg}, (∀ b ∈ chained H x l, Q b.1 b.2) → ChainIn H Q x l
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h _ List.mem_cons_self, chained_in fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- All the blocks that the opening at `o` is hashed in, for the place `pl` and `ib` entries taken in. -/
def openBlocks (g : GuestMem) (o pl ib : Nat) : List (Dg × Dg) :=
  let first := [openAcc g o pl, dgAt4 g (.ofNat o), openIn g o ib]
  chained turbo Dg.zero (openRec g o) ++ climbed turbo (openSibs g o) pl (chain turbo (openRec g o)) ++ chained turbo Dg.zero first ++
    chained turbo Dg.zero [chain turbo first, dgAt4 g (.ofNat (o + 32)), openEnd g o]

theorem slot_low {g : GuestMem} (F : Flat g) {p : Nat} {x pl : UInt64} (h8 : g.load .b8 (.ofNat p) = some x) (h4 : g.load .b4 (.ofNat p) = some pl) : pl.toNat = x.toNat % 2 ^ 32 := by
  rw [(load_some F h8).2, (load_some F h4).2, word_nat]
  show (UInt32.toUInt64 _).toNat = _
  rw [UInt32.toNat_toUInt64, half_nat]
  have := ((memOf g).byte (.ofNat p)).toNat_lt; have := ((memOf g).byte (.ofNat p + 1)).toNat_lt; have := ((memOf g).byte (.ofNat p + 2)).toNat_lt; have := ((memOf g).byte (.ofNat p + 3)).toNat_lt
  omega

/-- **An opening that goes through is the model's `Opens`**, under the root that it comes to. -/
theorem opens_ok {Q : Asked} {g : GuestMem} {o pl ib : Nat} {root : Dg} (hQ : ∀ b ∈ openBlocks g o pl ib, Q b.1 b.2) (hp : pl = slotOf (dgAt4 g (.ofNat (o + 96))))
    (h : root = chain turbo [chain turbo [openAcc g o pl, dgAt4 g (.ofNat o), openIn g o ib], dgAt4 g (.ofNat (o + 32)), openEnd g o]) : Opens turbo Q root pl (openRec g o) := by
  simp only [openBlocks, List.mem_append] at hQ
  refine ⟨_, _, _, _, _, _, rfl, hp, chained_in fun b hb => hQ b (.inl (.inl (.inl hb))), ⟨openSibs g o, by simp [openSibs]; rfl, climb_path _ _ _ ?_ fun b hb => hQ b (.inl (.inl (.inr hb)))⟩,
    chained_in fun b hb => hQ b (.inl (.inr hb)), chained_in fun b hb => hQ b (.inr hb), h⟩
  rw [hp, show (openSibs g o).length = 32 by simp [openSibs]]
  exact Nat.mod_lt _ (by decide)

section
variable {S : Runtime} {g m m' g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- The heap is there as far as the opening's place. -/
theorem account_room {n d : Nat} (F : Flat g) (h : accountF.eval S statements (n + 1) d g = .ok g') : Roomy 2752 g := by
  obtain ⟨m1, h1, -⟩ := all_ok h
  obtain ⟨u1, q1, q⟩ := all_ok h1
  obtain ⟨-, rfl⟩ := must_ok q1
  obtain ⟨u2, q2, -⟩ := all_ok q
  obtain ⟨v, -, w, k⟩ := put_word (by decide) F q2
  exact (roomy_of k.flat (o := 2744) (by decide) w).back k

/-- Some words of the heap, as symbols. -/
def words (ws : List (Nat × V)) : Sym := ⟨ws.map fun x => .word .b8 0 (x.1 - heap) x.2, [], 0⟩

/-- What a run comes to from a memory of which these words are known. -/
theorem ran_known (T : Tidy' S) (w : Walked g c A L D l) (q : Same c A who) (F : Flat m) (len : ∀ i, i < c → aData + ((wd m (A i + aLen)).getD 0).toNat ≤ span (L i)) {ws : List (Nat × V)}
    (hp : ∀ x ∈ ws, heap ≤ x.1 ∧ Says m .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)) {stops : List Nat} {n k : Nat} {ss : List Stm} {outs : List After}
    (e : through (regions c who) statements stops n k ⟨words ws, [], ss⟩ = some outs) (r : Runs S statements ss m g') :
    ∃ o ∈ outs, ∃ ε u, ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = m ∧ Holds ε (regions c who) o.sym u ∧ (∀ x ∈ o.log, x.holds S ε (regions c who)) ∧ Runs S statements o.rest u g' := by
  have few := w.few
  have long : Env.Long ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ (regions c who) := by
    intro r hr h1 h2
    rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
    · omega
    · simp [rData] at h2
    · simp [rProg] at h2
    · show aData + ((m.load .b8 (.ofNat (baseOf A D l (i + 1) + aLen))).getD 0).toNat ≤ extOf L (i + 1)
      rw [base_acct (by omega)]
      unfold extOf rData rProg; rw [ite_eq_right (by omega)]
      exact len i hi
  have H := fresh (ε := ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) F (lay_of w q) (ws := ws.map fun x => (x.1 - heap, x.2)) (fun x hx y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    refine (hp z hz).2 y ?_
    rw [← hy]; dsimp only; rw [show heap + (z.1 - heap) = z.1 by have := (hp z hz).1; omega]; rfl)
  have e' : (⟨(ws.map fun x => (x.1 - heap, x.2)).map fun x => .word .b8 0 x.1 x.2, [], 0⟩ : Sym) = words ws := by simp only [words, List.map_map]; rfl
  rw [e'] at H
  obtain ⟨o, ho, ε, u, e1, e2, e3, H, k, r⟩ := through_sound T k e H long (fun _ h => by cases h) r
  exact ⟨o, ho, ε, u, e1, e2, e3, H, k, r⟩

/-- The address of a name, a key and some bytes, from the words of the memory that the runtime is called with. -/
theorem derived_at (F : Flat g) {k1 k2 pr : Nat} {n2 : UInt64} {name : String} (w0 : wd g slices = some (.ofNat (nameAt 0))) (w1 : wd g (slices + 8) = some 8) (w2 : wd g (slices + 16) = some (.ofNat k1))
    (w3 : wd g (slices + 24) = some 32) (w4 : wd g (slices + 32) = some (.ofNat k2)) (w5 : wd g (slices + 40) = some n2) (nm : wd g (nameAt 0) = some (word name))
    (h : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat pr, .ofNat pdaAt, .ofNat bumpAt] g = some (0, m)) :
    Derived S (dgOf g (.ofNat pr)) [tagB name, dgB (dgOf g (.ofNat k1)), bytesAt g (.ofNat k2) n2.toNat] (dgOf m (.ofNat pdaAt)) := by
  refine ⟨g, m, .ofNat pr, [(.ofNat (nameAt 0), 8), (.ofNat k1, 32), (.ofNat k2, n2)], rfl, fun i y hy => ?_, ?_, h, rfl⟩
  · rw [ofNat_add, ofNat_add]
    match i, hy with
    | 0, hy => cases hy; exact ⟨w0, w1⟩
    | 1, hy => cases hy; exact ⟨w2, w3⟩
    | 2, hy => cases hy; exact ⟨w4, w5⟩
    | i + 3, hy => simp at hy
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨by rw [show (8 : UInt64).toNat = 8 from rfl, bytes_word, wAt_load F nm]; rfl, bytes_dg _ _⟩

theorem leB_take {v : UInt64} : (leB 8 v).take 4 = leB 4 v := by simp only [leB, ← List.map_take, List.take_range]; rfl
theorem bytes_four (F : Flat g) {p : Nat} {v : UInt64} (h : wd g p = some v) : bytesAt g (.ofNat p) 4 = leB 4 v := by
  have := bytes_word g (.ofNat p)
  rw [show (8 : Nat) = 4 + 4 from rfl, bytes_add, wAt_load F h] at this
  rw [← leB_take, ← show (4 + 4 : Nat) = 8 from rfl, ← this, List.take_left' (by simp [bytesAt])]

/-! ## A bit at a place that is not known -/

/-- Bit `j` from the byte at `p` on. -/
def bitOf (g : GuestMem) (p j : Nat) : Bool := ((memOf g).byte (.ofNat (p + j / 8))).toNat.testBit (j % 8)

/-- **A bit that was not set is**: `place` is the byte's address less `o`, and `nth` the bit's number in it. -/
theorem set_ok {n1 d1 n2 d2 r a j o : Nat} {place nth : E} {v : UInt64} (F : Flat m) (ha : input ≤ a ∧ a + o + j < 2 ^ 41) (ho : o < 32768) (pv : place.val m = some (.ofNat (a + j / 8)))
    (nv : nth.val m = some v) (n7 : v.toNat = j % 8) (e1 : (must r (Kit.eq (.bin .and (.bin .rsh (w1 place o) nth) 1) 0)).eval S statements (n1 + 1) d1 m = .ok m)
    (e3 : (Stm.st .b1 place o (.bin .or (w1 place o) (.bin .lsh 1 nth))).eval S statements (n2 + 1) d2 m = .ok m') :
    Keeps [(a + o + j / 8, 1)] m m' ∧ bitOf m (a + o) j = false ∧ ∀ i, i < 2 ^ 20 → bitOf m' (a + o) i = (bitOf m (a + o) i || decide (i = j)) := by
  have n6 : (v &&& 63).toNat % 64 = j % 8 := by rw [UInt64.toNat_and, n7, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have pt : UInt64.ofNat (a + j / 8) + off (.ofNat o) = .ofNat (a + o + j / 8) := by rw [off_nat ho, ofNat_add]; exact congrArg _ (by omega)
  obtain ⟨z, h1, h2⟩ := eq_held (must_ok e1).1
  cases h2
  obtain ⟨y, u, h1, h2, z1⟩ := Life.bin_some h1
  cases h2
  obtain ⟨x, k, hx, hk, rfl⟩ := Life.bin_some h1
  rw [nv] at hk; cases hk
  have lx : m.load .b1 (.ofNat (a + o + j / 8)) = some x := by simp only [w1, E.val, pv, Option.bind_some, pt] at hx; exact hx
  have xb : x = ((memOf m).byte (.ofNat (a + o + j / 8))).toUInt64 := (load_some F lx).2
  have xn : x.toNat = ((memOf m).byte (.ofNat (a + o + j / 8))).toNat := by rw [xb, UInt8.toNat_toUInt64]
  have e3 := Res.of_ok e3
  simp only [E.val, w1, pv, nv, Option.bind_some, pt, lx, Option.map_some] at e3
  have ka := store_keeps F e3
  rw [lit_toNat (by omega)] at ka
  have new : ((memOf m').byte (.ofNat (a + o + j / 8))).toNat = ((memOf m).byte (.ofNat (a + o + j / 8))).toNat ||| 2 ^ (j % 8) := by
    have l := (load_some ka.flat (store_load_low F e3)).2
    rw [Life.low_one] at l
    have l := congrArg UInt64.toNat l
    rw [show wordOf (memOf m').byte _ .b1 = ((memOf m').byte (.ofNat (a + o + j / 8))).toUInt64 from rfl, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at l
    rw [← l, ← xn]
    show ((x ||| 1 <<< (v &&& 63)).toUInt8).toNat = _
    have b8 : 2 ^ (j % 8) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
    have x8 : x.toNat < 2 ^ 8 := by rw [xn]; exact UInt8.toNat_lt _
    rw [UInt64.toNat_toUInt8, UInt64.toNat_or, UInt64.toNat_shiftLeft, n6, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (show 2 ^ (j % 8) < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow x8 b8)
  refine ⟨ka, ?_, fun i hi => ?_⟩
  · unfold bitOf
    rw [← xn, Nat.testBit_eq_decide_div_mod_eq]
    have := congrArg UInt64.toNat z1
    have w : (UInt64.ofNat 0).toNat = x.toNat / 2 ^ (j % 8) % 2 := by
      rw [this]; show ((x >>> (v &&& 63)) &&& 1).toNat = _
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, n6, Nat.shiftRight_eq_div_pow, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have w : 0 = x.toNat / 2 ^ (j % 8) % 2 := w
    rw [← w]; rfl
  · unfold bitOf
    by_cases c : i / 8 = j / 8
    · rw [c, new, Nat.testBit_or, Nat.testBit_two_pow]
      congr 1
      by_cases q : i = j
      · subst q; simp
      · have : j % 8 ≠ i % 8 := by omega
        simp [q, this]
    · have away : ¬ In [(a + o + j / 8, 1)] (UInt64.ofNat (a + o + i / 8)).toNat := fun ⟨w, hw, p1, p2⟩ => by
        cases List.mem_singleton.1 hw; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
      have ne : i ≠ j := fun q => c (by rw [q])
      rw [ka.byte _ away]; simp [ne]
end

namespace Life

/-! ## The escape, on symbols -/

/-- Who has the lamports may be who pays for the record. -/
def selfToo (i : Nat) : Nat := if i = 3 then 0 else i

/-- Up to the opening. -/
def leaveOut (who : Nat → Nat) : After := only (through (regions 5 who) statements [8] 400 20 ⟨start 5 who, [], escape.list.take 17⟩)
def leaveWs (who : Nat → Nat) : List (Nat × V) :=
  [(xLander, .ptr 1 0), (xVault, .ptr 2 0), (xRecord, .ptr 3 0), (xKey, .ptr (who 3 + 1) 0), (dataAt, .ptr rData 0), (idAt, .ptr rProg 0)]
def knows (o : After) (ws : List (Nat × V)) : Bool := ws.all fun x => decide (heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768) && Sym.look .b8 0 (x.1 - heap) o.sym.cells = some x.2

def leaveSays (who : Nat → Nat) (o : After) : Bool :=
  o.rest = [.call 8] && o.sym.cells.all Cell.inHeap && knows o (leaveWs who) && knows o ((xAt, .ptr rData 2) :: (zInbox, was 2 vInbox) :: (List.range 4).map fun j => (zState + 8 * j, was 2 (vState + 8 * j))) &&
  [⟨.eq, .old .b1 2 (aData + vFrozen), .lit 1, true⟩] ∈ o.sym.facts

/-- After it, up to the place's bit: six checks, then two words are noted and the record is there or is made. -/
def openWs (who : Nat → Nat) : List (Nat × V) := (zOpening, .ptr rData 2) :: leaveWs who
def openText : List Stm := (escape.list.drop 17).take 8 ++ leavePlace.list.take 3
def openOuts (who : Nat → Nat) : List After := (through (regions 5 who) statements [4] 400 20 ⟨words (openWs who), [], openText⟩).getD []
def checksOut (who : Nat → Nat) : After := only (through (regions 5 who) statements [4] 400 20 ⟨words (openWs who), [], (escape.list.drop 17).take 6⟩)

def leaves_ : V := .old .b8 rData 170
def placeV : V := .old .b4 rData 98
def seedWs : List (Nat × V) := [(slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, .lit (.ofNat zPlace)), (slices + 40, .lit 4),
  (nameAt 0, .lit (word "SSQESCAP")), (zPlace, .bin .rsh placeV (.lit 11)), (idAt, .ptr rProg 0)]
def nextWs (who : Nat → Nat) : List (Nat × V) := (xAmount, leaves_) :: leaveWs who

def openSays (who : Nat → Nat) (o : After) : Bool :=
  o.sym.cells.all Cell.inHeap && knows o ((zPlaceOut, placeV) :: nextWs who) &&
  [⟨.ne, .old .b8 rData 162, .lit 0, true⟩, ⟨.le, .old .b8 rData 162, .lit 3, true⟩, ⟨.ne, leaves_, .lit 0, true⟩].all (fun f : Fact => [f] ∈ o.sym.facts) &&
  (List.range 4).all (fun j => [⟨.eq, .old .b8 (who 3 + 1) (aKey + 8 * j), .old .b8 rData (98 + 8 * j), true⟩] ∈ o.sym.facts)

def nameStm : Stm := .st .b8 (at_ xRecord) aData (.lit (word "SSQESCAP"))
def newSays (o : After) : Bool :=
  o.rest = [.call 4, nameStm] && knows o seedWs && knows o [(cPayer, .ptr 1 0), (cTarget, .ptr 3 0), (cSeeds, .lit 3), (cLen, .lit 264)]
def ownXor (j : Nat) : V := .bin .xor (.old .b8 3 (aOwner + 8 * j)) (.old .b8 rProg (8 * j))
def thereSays (o : After) : Bool :=
  o.rest = [] && [⟨.ne, .bin .or (.bin .or (ownXor 0) (ownXor 1)) (.bin .or (ownXor 2) (ownXor 3)), .lit 0, false⟩] ∈ o.sym.facts &&
  (List.range 4).all (fun j => [⟨.eq, .old .b8 3 (aKey + 8 * j), .new j, true⟩] ∈ o.sym.facts) &&
  o.log.any fun c => c.name = sysFindPda && c.args = [.lit (.ofNat slices), .lit (.ofNat 3), .ptr rProg 0, .lit (.ofNat pdaAt), .lit (.ofNat bumpAt)] && c.given = 0 && c.cells.all Cell.inHeap &&
    c.notes = (List.range 4).map (fun j => (0, pdaAt - heap + 8 * j)) && knows ⟨⟨c.cells, [], 0⟩, [], []⟩ seedWs

def bothSay (who : Nat → Nat) (l : List After) : Bool := match l with
  | [a, b] => openSays who a && newSays a && openSays who b && thereSays b
  | _ => false

/-- The lamports. -/
def drawnOut (who : Nat → Nat) : After := only (through (regions 5 who) statements [] 400 20 ⟨words (nextWs who), [], escape.list.drop 26⟩)
def drawnSays (who : Nat → Nat) (o : After) : Bool :=
  o.rest = [] && keeps o.sym 2 (fields.erase vEscaped) && Sym.look .b1 2 (aData + vFrozen) o.sym.cells = some (.old .b1 2 (aData + vFrozen)) &&
  Sym.look .b8 2 (aData + vEscaped) o.sym.cells = some (.bin .add (was 2 vEscaped) leaves_) && Sym.look .b8 2 aLamports o.sym.cells = some (.bin .sub (lam 2) leaves_) &&
  Sym.look .b8 (who 3 + 1) aLamports o.sym.cells = some (.bin .add (lam (who 3 + 1)) leaves_) &&
  [⟨.le, was 2 vExited, was 2 vTaken, true⟩, ⟨.le, leaves_, .bin .sub most (was 2 vEscaped), true⟩, ⟨.le, .bin .add (was 2 vEscaped) leaves_, .bin .sub (was 2 vTaken) (was 2 vExited), true⟩,
    ⟨.le, leaves_, lam 2, true⟩, ⟨.le, leaves_, .bin .sub most (lam (who 3 + 1)), true⟩].all (fun f : Fact => [f] ∈ o.sym.facts) &&
  o.sym.cells.all fun c => match c with
    | .word w r o _ => (r == 0 && decide (o + size w ≤ 32768)) || (r == 2 && decide (o + size w ≤ 10328)) || (r == who 3 + 1 && size w == 8 && o == aLamports)
    | _ => false

theorem escape_runs {who : Nat → Nat} (hw : who = id ∨ who = selfToo) :
    (through (regions 5 who) statements [8] 400 20 ⟨start 5 who, [], escape.list.take 17⟩ = some [leaveOut who] ∧ leaveSays who (leaveOut who) = true) ∧
    (through (regions 5 who) statements [4] 400 20 ⟨words (openWs who), [], (escape.list.drop 17).take 6⟩ = some [checksOut who] ∧ (checksOut who).rest = [] ∧ (checksOut who).sym.cells.all Cell.inHeap = true) ∧
    (through (regions 5 who) statements [4] 400 20 ⟨words (openWs who), [], openText⟩ = some (openOuts who) ∧ bothSay who (openOuts who) = true) ∧
    (through (regions 5 who) statements [] 400 20 ⟨words (nextWs who), [], escape.list.drop 26⟩ = some [drawnOut who] ∧ drawnSays who (drawnOut who) = true) ∧ createRuns 1 3 3 (.lit (.ofNat 264)) = true := by
  rcases hw with rfl | rfl
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
end Life

namespace Life

section
variable {S : Runtime} {g0 g m g' : GuestMem} {D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- Five accounts, one after another in the input. -/
theorem five (W : Walked g 5 A L D l) : ∀ i, i < 5 → input ≤ A i ∧ A i + 10328 + L i ≤ D := fun i hi => by
  have := W.walk.low i hi; have t := W.walk.top i hi; have := W.low
  have i0 : input = 17179869184 := rfl
  simp only [span, aData, growth] at t; omega

theorem knows_says {ε : Env} {U : List Nat} {u : GuestMem} {o : After} (H : Holds ε U o.sym u) (h0 : 0 ∈ U) {ws : List (Nat × V)} (k : knows o ws = true) : ∀ x ∈ ws, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says u .b8 x.1 (x.2.val ε) := fun x hx => by
  have := List.all_eq_true.mp k x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a, b⟩, l⟩ := this
  exact ⟨a, b, H.says h0 (by show x.1 - heap + 8 ≤ 32768; omega) l (by rw [H.lay.heap]; omega)⟩

theorem Says.at_ {u : GuestMem} {p N : Nat} {x : UInt64} (h : Says u .b8 p x) (R : Roomy N u) (F : Flat u) (a : heap ≤ p) (b : p + 8 ≤ heap + N) : wd u p = some x := by
  obtain ⟨y, hy⟩ := R.word F a b
  rw [hy, h y hy]

theorem Says.keeps {u v : GuestMem} {W : List (Nat × Nat)} {w : MemWidth} {p : Nat} {x : UInt64} (h : Says u w p x) (K : Keeps W u v) (F : Flat u) (hp : p < 2 ^ 64) (o : Off W p (size w)) : Says v w p x := fun y hy =>
  h y (by rw [← hy]; exact (K.load F (by rw [lit_toNat hp]; exact o)).symm)

/-- What was shown when the opening has been hashed: `m` is the memory then. -/
structure Opened (who : Nat → Nat) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) (pl : UInt64) : Prop where
  keeps : Keeps [(heap, 32768)] g m
  notes : ∀ x ∈ openWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)
  room : Roomy 2752 g
  frozen : ∀ x, g.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some x → x = 1
  place : g.load .b4 (.ofNat (D + 98)) = some pl
  tag : TagSame g m
  opens : ∀ ib, wd g (A 1 + (aData + vInbox)) = some ib → ∀ x : Nat → UInt64, (∀ j, j < 4 → dw g (A 1) (vState + 8 * j) = some (x j)) →
    dg4 x = chain turbo [chain turbo [openAcc g (D + 2) pl.toNat, dgAt4 g (.ofNat (D + 2)), openIn g (D + 2) ib.toNat], dgAt4 g (.ofNat (D + 2 + 32)), openEnd g (D + 2)]

theorem open_same {m : GuestMem} (F : Flat g) (K : Keeps [(heap, 32768)] g m) {o pl ib : Nat} (ho : input ≤ o ∧ o < 2 ^ 41) : openAcc m o pl = openAcc g o pl ∧ dgAt4 m (.ofNat o) = dgAt4 g (.ofNat o) ∧
    openIn m o ib = openIn g o ib ∧ dgAt4 m (.ofNat (o + 32)) = dgAt4 g (.ofNat (o + 32)) ∧ openEnd m o = openEnd g o := by
  have d : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → dgAt4 m (.ofNat p) = dgAt4 g (.ofNat p) := fun a b => K.dg4At F (by omega) (off_heap a)
  have w : ∀ {j : Nat}, j < 1000 → openW m o j = openW g o j := fun hj => by unfold openW; rw [K.wd F (by omega) (off_heap (by omega))]
  refine ⟨?_, d (by omega) (by omega), ?_, d (by omega) (by omega), ?_⟩
  · unfold openAcc
    rw [show openSibs m o = openSibs g o from List.map_congr_left fun i hi => by have := List.mem_range.1 hi; exact d (by omega) (by omega),
      show openRec m o = openRec g o from List.map_congr_left fun i hi => by have := List.mem_range.1 hi; exact d (by omega) (by omega)]
  · unfold openIn; rw [w (by decide)]
  · unfold openEnd; rw [w (by decide), w (by decide), w (by decide)]

theorem escape_opens (T : Tidy' S) (B : Began g0 g 5 A L D l) (hw : who = id ∨ who = selfToo) (q : Same 5 A who) (r : Runs S statements escape.list g g') :
    ∃ m pl, Opened who g m A L D l pl ∧ Runs S statements (escape.list.drop 17) m g' := by
  have W := B.walked
  have F := B.flat
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a1 := five W 1 (by decide)
  have m0 : 0 ∈ regions 5 who := List.mem_cons_self
  obtain ⟨⟨run1, says⟩, -⟩ := escape_runs hw
  obtain ⟨m, r1, r2⟩ := Runs.cut (a := escape.list.take 17) (b := escape.list.drop 17) r
  obtain ⟨ε, v, eb, e0, K1, -, rr⟩ := ran_first T B q run1 r1
  simp only [leaveSays, Bool.and_eq_true, decide_eq_true_eq] at says
  obtain ⟨⟨⟨⟨rest, cells⟩, k1⟩, k2⟩, ff⟩ := says
  rw [rest] at rr
  obtain ⟨n, d, e⟩ := rr.called_claim (b := accountF) rfl
  have Kv := K1.only_heap cells
  rw [e0] at Kv
  have Rv := account_room Kv.flat e
  have s1 := knows_says K1 m0 k1
  have s2 := knows_says K1 m0 k2
  have bd : ε.base rData = D := by rw [eb]; rfl
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have xa : wd v xAt = some (.ofNat (D + 2)) := by
    have := Says.at_ (s2 (xAt, .ptr rData 2) (by simp)).2.2 Rv Kv.flat (by decide) (by decide)
    rw [this]; show some (UInt64.ofNat (ε.base rData + 2)) = _; rw [bd]
  obtain ⟨xi, hxi⟩ := Rv.word Kv.flat (p := zInbox) (by decide) (by decide)
  obtain ⟨ka, oa, -, pl, hp, root⟩ := account_ok (o := D + 2) (ib := xi.toNat) Kv.flat (by omega) xa ⟨xi, hxi, rfl⟩ e
  have Km : Keeps [(heap, 32768)] g m := Kv.trans (ka.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    have : ∀ w ∈ openedW, heap ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768 := by decide
    exact this w hw⟩)
  have tg : TagSame g m := (tag_run K1 m0 e0 (by rcases hw with rfl | rfl <;> decide +kernel)).trans (tag_off ka Kv.flat (by decide +kernel))
  refine ⟨m, pl, ⟨Km, fun x hx => ?_, Rv.back Kv, fun x hx => ?_, ?_, tg, fun ib hib x hx => ?_⟩, r2⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨by decide, by decide, fun y hy => ?_⟩
      rw [show m.load .b8 (.ofNat zOpening) = _ from oa] at hy
      rw [← Option.some.inj hy]; rfl
    · obtain ⟨h1, h2, h3⟩ := s1 x hx
      refine ⟨h1, h2, ?_⟩
      have same : x.2.val ε = x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ ∧ Off openedW x.1 8 := by
        simp only [leaveWs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp only [V.val, Env.at_, eb], by dsimp only; decide⟩
      rw [← same.1]
      exact Says.keeps h3 ka Kv.flat (by omega) same.2
  · have f := K1.fact ff
    simp only [Fact.holds, evalJcc64, beq_iff_eq, V.val] at f
    rw [show ε.at_ 2 (aData + vFrozen) = .ofNat (A 1 + (aData + vFrozen)) by show UInt64.ofNat (ε.base 2 + _) = _; rw [b2], e0, hx] at f
    exact f
  · rw [← hp]; exact (Kv.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))).symm
  · have inb : xi = ib := by
      have := (s2 (zInbox, was 2 vInbox) (by simp)).2.2 xi hxi
      rw [this]; show (ε.g0.load .b8 (.ofNat (ε.base 2 + _))).getD 0 = _; rw [b2, e0, show g.load .b8 _ = _ from hib]; rfl
    subst inb
    have st : ∀ j, j < 4 → wd v (zState + 8 * j) = some (x j) := fun j hj => by
      have cz : zState = 12884904592 := rfl
      have := Says.at_ (s2 (zState + 8 * j, was 2 (vState + 8 * j)) (by simp only [List.mem_cons, List.mem_map, List.mem_range]; exact .inr (.inr ⟨j, hj, rfl⟩))).2.2 Rv Kv.flat (by omega) (by omega)
      rw [this]; show some ((ε.g0.load .b8 (.ofNat (ε.base 2 + _))).getD 0) = _; rw [b2, e0, show g.load .b8 _ = _ from hx j hj]; rfl
    obtain ⟨q1, q2, q3, q4, q5⟩ := open_same (m := v) (pl := pl.toNat) (ib := xi.toNat) F Kv (o := D + 2) (by omega)
    rw [← q1, ← q2, ← q3, ← q4, ← q5, ← root, dgAt4_of (p := zState) (st 0 (by decide)) (st 1 (by decide)) (st 2 (by decide)) (st 3 (by decide))]; rfl
end
end Life

namespace Life

section
variable {S : Runtime} {g0 g m g' : GuestMem} {D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- The address asked for is that of the record of the places around this one. -/
theorem place_seeds (W : Walked g 5 A L D l) {ε : Env} {u v : GuestMem} (eb : ε.base = baseOf A D l) (K : Keeps [(heap, 32768)] g u) (R : Roomy 2856 g) {pl : UInt64} (hp : ε.g0.load .b4 (.ofNat (D + 98)) = some pl)
    (s : ∀ x ∈ seedWs, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says u .b8 x.1 (x.2.val ε)) (h : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] u = some (0, v)) :
    Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (pl.toNat / 2048))] (dgOf v (.ofNat pdaAt)) := by
  have a1 := five W 1 (by decide)
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have w : ∀ x ∈ seedWs, wd u x.1 = some (x.2.val ε) := fun x hx => by
    refine Says.at_ (s x hx).2.2 (R.keeps K) K.flat (s x hx).1 ?_
    have : ∀ x ∈ seedWs, x.1 + 8 ≤ heap + 2856 := by decide
    exact this x hx
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have zp : wd u zPlace = some (.ofNat (pl.toNat / 2048)) := by
    rw [w (zPlace, .bin .rsh placeV (.lit 11)) (by simp [seedWs])]
    have : placeV.val ε = pl := by show (ε.g0.load .b4 (.ofNat (ε.base rData + 98))).getD 0 = _; rw [bd, hp]; rfl
    show some (placeV.val ε >>> ((11 : UInt64) &&& 63)) = _
    rw [this]; refine congrArg some (UInt64.toNat_inj.mp ?_)
    have := pl.toNat_lt
    rw [UInt64.toNat_shiftRight, show ((11 : UInt64) &&& 63).toNat % 64 = 11 from by decide, Nat.shiftRight_eq_div_pow, lit_toNat (by omega)]
  have a := derived_at (S := S) (g := u) (m := v) K.flat (k1 := A 1 + aKey) (k2 := zPlace) (pr := D + l) (n2 := 4) (name := "SSQESCAP") (w _ (List.mem_of_getElem? (l := seedWs) (i := 0) rfl)) (w _ (List.mem_of_getElem? (l := seedWs) (i := 1) rfl))
    (by rw [w (slices + 16, .ptr 2 aKey) (by simp [seedWs])]; show some (UInt64.ofNat (ε.base 2 + _)) = _; rw [b2]) (w _ (List.mem_of_getElem? (l := seedWs) (i := 3) rfl)) (w _ (List.mem_of_getElem? (l := seedWs) (i := 4) rfl))
    (w _ (List.mem_of_getElem? (l := seedWs) (i := 5) rfl)) (w _ (List.mem_of_getElem? (l := seedWs) (i := 6) rfl)) h
  rw [show (4 : UInt64).toNat = 4 from rfl, bytes_four K.flat zp, K.dg (a := .ofNat (D + l)) (by rw [lit_toNat (by omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by omega)]; omega),
    K.dg (a := .ofNat (A 1 + aKey)) (by rw [lit_toNat (by simp only [aKey]; omega)]; exact off_heap (by omega)) (by rw [lit_toNat (by simp only [aKey]; omega)]; simp only [aKey]; omega)] at a
  exact a

/-- The place's record when its bit is asked for: as it was, or just made, and then the payer has less by what the record has more. -/
structure Marks (S : Runtime) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) (pl : UInt64) : Prop where
  keeps : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] g m
  room : Roomy 2864 g
  given : Given' (D + 178) g
  tag : TagSame g m
  kind : ∀ x, wd g (D + 162) = some x → x ≠ 0 ∧ x.toNat ≤ 3
  some_ : ∀ x, wd g (D + 170) = some x → x ≠ 0
  key : ∀ j, j < 4 → ∃ x, wd g (A 3 + (aKey + 8 * j)) = some x ∧ wd g (D + 98 + 8 * j) = some x
  long : ∀ i, i < 5 → aData + ((wd m (A i + aLen)).getD 0).toNat ≤ span (L i)
  place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (pl.toNat / 2048))] (dgOf g (.ofNat (A 2 + aKey)))
  was : ((∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) ∧ (∀ j, j < 2048 → bitOf m (A 2 + (aData + 8)) j = bitOf g (A 2 + (aData + 8)) j) ∧
      wd m (A 2 + aLamports) = wd g (A 2 + aLamports) ∧ wd m (A 0 + aLamports) = wd g (A 0 + aLamports)) ∨
    ((∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0) ∧ (∀ j, j < 2048 → bitOf m (A 2 + (aData + 8)) j = false) ∧
      ((∃ n, Moved g m (A 0) (A 2) n) ∨ wd m (A 2 + aLamports) = wd g (A 2 + aLamports) ∧ wd m (A 0 + aLamports) = wd g (A 0 + aLamports)))

theorem escape_marks (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g 5 A L D l) (hw : who = id ∨ who = selfToo) (q : Same 5 A who) {pl : UInt64} (Z : Opened who g m A L D l pl)
    (r : Runs S statements (escape.list.drop 17) m g') : ∃ m2 m3, Marks S g m2 A L D l pl ∧
      (∀ x ∈ (zPlaceOut, placeV) :: nextWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m2 .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)) ∧
      Runs S statements (leavePlace.list.drop 3) m2 m3 ∧ Runs S statements (escape.list.drop 26) m3 g' := by
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a0 := five W 0 (by decide); have a1 := five W 1 (by decide); have a2 := five W 2 (by decide); have a3 := five W 3 (by decide)
  have m0 : 0 ∈ regions 5 who := List.mem_cons_self
  obtain ⟨-, ⟨run2, rest2, cells2⟩, ⟨run3, says⟩, -, cr⟩ := escape_runs hw
  have Km := Z.keeps
  have lens : ∀ {u : GuestMem}, Keeps [(heap, 32768)] g u → ∀ i, i < 5 → aData + ((wd u (A i + aLen)).getD 0).toNat ≤ span (L i) := fun k i hi => by
    have := five W i hi; have := W.walk.most i hi; simp only [maxLen] at this
    have al : aLen = 80 := rfl
    rw [k.wd F (by omega) (off_heap (by omega)), W.walk.len i hi, Option.getD_some, lit_toNat (by omega)]; unfold span; omega
  have notes := fun x hx => (⟨(Z.notes x hx).1, (Z.notes x hx).2.2⟩ : heap ≤ x.1 ∧ _)
  -- How far the input and the heap can be read.
  have G : Given' (D + 178) g := by
    obtain ⟨n1, d1, u1, e1, r1⟩ := Runs.cons (b := must 607 (Kit.ne (w8 rec_ 64) 0)) (k := escape.list.drop 18) r
    obtain ⟨-, rfl⟩ := must_ok e1
    obtain ⟨n2, d2, u2, e2, r2⟩ := Runs.cons (b := must 607 (Kit.le (w8 rec_ 64) 3)) (k := escape.list.drop 19) r1
    obtain ⟨-, rfl⟩ := must_ok e2
    obtain ⟨n3, d3, u3, e3, -⟩ := Runs.cons (b := must 608 (Kit.ne (w8 rec_ 72) 0)) (k := escape.list.drop 20) r2
    obtain ⟨x, y, h1, -, -⟩ := ne_held (must_ok e3).1
    have zo : wd _ zOpening = some (.ofNat (D + 2)) := Says.at_ (Z.notes (zOpening, .ptr rData 2) (by simp [openWs])).2.2 (Z.room.keeps Km) Km.flat (by decide) (by decide)
    have rd : ∀ {u : GuestMem} {x : UInt64}, wd u zOpening = some (.ofNat (D + 2)) → (w8 rec_ 72).val u = some x → u.load .b8 (.ofNat (D + 170)) = some x := fun {u x} zo h1 => by
      rw [← h1]
      show _ = (((at_ zOpening).val u).bind fun x => some (x + 96)).bind fun a => u.load .b8 (a + off (.ofNat 72))
      rw [at_val, zo]; show _ = u.load .b8 (.ofNat (D + 2) + .ofNat 96 + off (.ofNat 72)); rw [off_nat (by decide), ofNat_add, ofNat_add]
    have h1 := rd zo h1
    exact given_of (p := D + 170) (w := .b8) Km (by omega) h1
  have R : Roomy 2864 g := by
    obtain ⟨u1, r1, r2⟩ := Runs.cut (a := (escape.list.drop 17).take 6) (b := escape.list.drop 23) r
    obtain ⟨o, ho, ε, v, -, -, e0, K1, -, rr⟩ := ran_known T W q Km.flat (lens Km) notes run2 r1
    have ho := List.mem_singleton.1 ho
    rw [ho] at K1 rr
    rw [rest2] at rr; cases rr
    have k1 := K1.only_heap cells2
    rw [e0] at k1
    obtain ⟨n, d, u2, e, -⟩ := Runs.cons (b := put zPlaceOut (w4 rec_)) (k := escape.list.drop 24) r2
    obtain ⟨v, -, w, k2⟩ := put_word (by decide) k1.flat e
    have w : wd u2 (heap + 2856) = some v := w
    exact (((roomy_of k2.flat (o := 2856) (by decide) w).back k2).back k1).back Km
  -- Up to the bit.
  obtain ⟨u1, r1, r2⟩ := Runs.cut (a := (escape.list.drop 17).take 8) (b := leavePlace :: escape.list.drop 26) r
  obtain ⟨m3, r3, rlast⟩ := Runs.cut (a := [leavePlace]) (b := escape.list.drop 26) r2
  obtain ⟨m2, r4, r5⟩ := Runs.cut (a := leavePlace.list.take 3) (b := leavePlace.list.drop 3) r3.list
  suffices h : Marks S g m2 A L D l pl ∧ ∀ x ∈ (zPlaceOut, placeV) :: nextWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m2 .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) from
    ⟨m2, m3, h.1, h.2, r5, rlast⟩
  obtain ⟨o, ho, ε, v, eb, ex, e0, K1, log, rr⟩ := ran_known T W q Km.flat (lens Km) notes run3 (r1.join r4)
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have b4 : ε.base (who 3 + 1) = A 3 := by
    rw [eb, base_acct (by rcases hw with rfl | rfl <;> decide)]; exact (q.first 3 (by decide)).2.2.symm
  have bd : ε.base rData = D := by rw [eb]; rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have ap : ∀ i, i < 5 → i ≠ 2 → A i + 10328 ≤ A 2 ∨ A 2 + 10328 ≤ A i := fun i hi ne => by
    have sm := q.first i hi
    have w2 : who 2 = 2 := by rcases hw with rfl | rfl <;> rfl
    have ne' : who i ≠ 2 := by rcases hw with rfl | rfl <;> simp only [id, selfToo] <;> first | exact ne | (split <;> omega)
    have := q.apart (who i) 2 (by omega) (by decide) sm.2.1 w2 ne'
    rw [← sm.2.2] at this
    have := W.walk.apart i 2 hi (by decide)
    simp only [span, aData, growth] at this; omega
  have grow : (⟨baseOf A D l, extOf L, fun _ => 0, m⟩ : Env).Grows ε 0 := ⟨eb, ex, e0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have to_m : ∀ x ∈ (zPlaceOut, placeV) :: nextWs who, x.2.val ε = x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ := fun x hx => by
    refine grow.val ?_
    simp only [nextWs, leaveWs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have gw : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 42 → m.load w (.ofNat p) = g.load w (.ofNat p) := fun a b => Km.load F (by rw [lit_toNat (by omega)]; exact off_heap a)
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → input ≤ a → a < 2 ^ 41 → o < 32768 → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb h1 h2 h3 e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, gw (by omega) (by omega), e]; rfl
  have acct_ : ∀ {i o : Nat}, i < 5 → o + 8 ≤ 10328 → ∃ x, wd g (A i + o) = some x := fun hi ho => by have := five W _ hi; exact G.load F (w := .b8) (by omega) (by simp only [size]; omega)
  have common : ∀ {o : After}, openSays who o = true → Holds ε (regions 5 who) o.sym v → Keeps [(heap, 32768)] g v ∧ (∀ x, wd g (D + 162) = some x → x ≠ 0 ∧ x.toNat ≤ 3) ∧ (∀ x, wd g (D + 170) = some x → x ≠ 0) ∧
      (∀ j, j < 4 → ∃ x, wd g (A 3 + (aKey + 8 * j)) = some x ∧ wd g (D + 98 + 8 * j) = some x) ∧
      ∀ x ∈ (zPlaceOut, placeV) :: nextWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says v .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) := by
    intro o says K
    simp only [openSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.mem_range, List.all_eq_true (l := List.range 4)] at says
    obtain ⟨⟨⟨cells, kn⟩, f1, f2, f3⟩, fk⟩ := says
    have k := K.only_heap cells
    rw [e0] at k
    refine ⟨Km.trans k, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, fun j hj => ?_, fun x hx => ?_⟩
    · have f := K.fact f1
      simp only [Fact.holds, evalJcc64] at f
      rw [old bd (by omega) (by omega) (by decide) hx] at f
      simpa [V.val] using f
    · have f := K.fact f2
      simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at f
      rw [old bd (by omega) (by omega) (by decide) hx] at f
      exact f
    · have f := K.fact f3
      simp only [Fact.holds, evalJcc64] at f
      rw [show leaves_.val ε = x from old bd (by omega) (by omega) (by decide) hx] at f
      simpa [V.val] using f
    · obtain ⟨x, hx⟩ := acct_ (i := 3) (o := aKey + 8 * j) (by decide) (by simp only [aKey]; omega)
      obtain ⟨y, hy⟩ := G.load F (w := .b8) (p := D + 98 + 8 * j) (by omega) (by simp only [size]; omega)
      have f := K.fact (fk j hj)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
      rw [old b4 (by omega) (by omega) (by simp only [aKey]; omega) hx, old bd (by omega) (by omega) (by omega) (by rw [← Nat.add_assoc]; exact hy)] at f
      exact ⟨x, hx, by rw [f]; exact hy⟩
    · rw [← to_m x hx]; exact knows_says K m0 kn x hx
  have hpl : ε.g0.load .b4 (.ofNat (D + 98)) = some pl := by rw [e0, gw (by omega) (by omega)]; exact Z.place
  have key2 : ∀ {u : GuestMem}, (∀ j, j < 4 → ∃ x, wd g (A 2 + (aKey + 8 * j)) = some x ∧ wAt u (.ofNat (pdaAt + 8 * j)) = x) → dgOf u (.ofNat pdaAt) = dgOf g (.ofNat (A 2 + aKey)) := fun h =>
    dg4_congr fun j hj => by
      obtain ⟨x, h1, h2⟩ := h j hj
      rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load F h1]; exact h2
  have tv : TagSame g v := Z.tag.trans (tag_run K1 m0 e0 (by
    have : (openOuts who).all tagFree = true := by rcases hw with rfl | rfl <;> decide +kernel
    exact List.all_eq_true.mp this o ho))
  unfold bothSay at says
  split at says
  · rename_i a b ab
    simp only [Bool.and_eq_true] at says
    obtain ⟨⟨⟨sa, na⟩, sb⟩, tb⟩ := says
    rw [ab] at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · -- It is made.
      obtain ⟨Kv, h1, h2, h3, h4⟩ := common sa K1
      simp only [newSays, Bool.and_eq_true, decide_eq_true_eq] at na
      obtain ⟨⟨rest, k1⟩, k2⟩ := na
      have s1 := knows_says K1 m0 k1
      have s2 := knows_says K1 m0 k2
      rw [rest] at rr
      obtain ⟨n, d, v2, e, rn⟩ := (Runs.called (b := createF) rfl rr).cons
      obtain ⟨n', d', e'⟩ := rn.single
      have ptr : ∀ {r p : Nat} {u : GuestMem}, Says u .b8 p ((V.ptr r 0).val ε) → Says u .b8 p (.ofNat (baseOf A D l r)) := fun h => by rwa [show (V.ptr _ 0).val ε = .ofNat (baseOf A D l _) by show UInt64.ofNat (ε.base _ + 0) = _; rw [eb]; rfl] at h
      have m13 : 1 ∈ regions 5 who ∧ 3 ∈ regions 5 who ∧ rProg ∈ regions 5 who := by rcases hw with rfl | rfl <;> decide
      have B1 : baseOf A D l 1 = A 0 := base_acct (i := 0) (by decide)
      have B3 : baseOf A D l 3 = A 2 := base_acct (i := 2) (by decide)
      have wv : ∀ {i o : Nat}, i < 5 → o + 8 ≤ 10328 → wd v (A i + o) = wd g (A i + o) := fun hi ho => by have := five W _ hi; exact Kv.wd F (by omega) (off_heap (by omega))
      obtain ⟨made, Kc, again⟩ := create_ok (p := 1) (t := 3) (k := 3) (len := 264) T Y Kv.flat (lay_of W q) m13.1 m13.2.1 m0 m13.2.2 (by decide) (by decide) (by decide) (by rw [B1]; omega) (by rw [B3]; omega)
        (by decide) (ptr (s1 (idAt, .ptr rProg 0) (by simp [seedWs])).2.2) (ptr (s2 (cPayer, .ptr 1 0) (by simp)).2.2) (ptr (s2 (cTarget, .ptr 3 0) (by simp)).2.2) (s2 (cSeeds, .lit 3) (by simp)).2.2
        (s2 (cLen, .lit 264) (by simp)).2.2 (by rw [B1]; exact lens Kv 0 (by decide)) (.inl rfl) cr e
      rw [B1, B3] at made
      have cx : xRecord = 12884904232 := rfl
      have outs : ∀ w ∈ (createOuts 1 3 264).map (·.range (baseOf A D l) (extOf L)), w = (heap + 24, 8) ∨ w = (heap + 304, 848) ∨ w = (heap + 1784, 48) ∨ w = (A 0 + 72, 8) ∨ w = (A 2 + 40, 312) := fun w hw => by
        simp only [createOuts, List.map_cons, List.map_nil, Span.range, Span.cell, Cell.range, B1, B3, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw
      have far : ∀ {p : Nat} {x : UInt64}, heap + 1832 ≤ p ∧ p + 8 ≤ heap + 32768 ∨ p = dataAt → Says v .b8 p x → Says v2 .b8 p x := fun {p x} hp h => by
        have cd : dataAt = 12884901896 := rfl
        have i1 : input = 17179869184 := rfl
        refine Says.keeps h Kc Kv.flat (by omega) fun w hw => ?_
        simp only [size]
        rcases outs w hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      -- The name is written, in the record's own room.
      have rec_at : Says v2 .b8 xRecord (.ofNat (A 2)) := by
        have := (h4 (xRecord, .ptr 3 0) (by simp [nextWs, leaveWs])).2.2
        rw [show (V.ptr 3 0).val (⟨baseOf A D l, extOf L, fun _ => 0, m⟩ : Env) = .ofNat (A 2) by show UInt64.ofNat (baseOf A D l 3 + 0) = _; rw [B3]; rfl] at this
        exact far (p := xRecord) (.inl (by rw [cx, c0]; decide)) this
      have k5 : Keeps [(A 2 + 88, 8)] v2 m2 := by
        have e' := Res.of_ok e'
        simp only [Option.bind_eq_some_iff] at e'
        obtain ⟨x, hx, y, hy, e'⟩ := e'
        rw [at_val] at hx
        rw [rec_at x hx, off_nat (by decide), ofNat_add] at e'
        have k := store_keeps Kc.flat e'
        rw [lit_toNat (by simp only [aData]; omega)] at k
        exact k
      have wide : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] v m2 := by
        refine (Kc.widen fun w hw => ?_).trans (k5.widen fun w hw => ?_)
        · rcases outs w hw with rfl | rfl | rfl | rfl | rfl
          · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
          · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
          · exact ⟨(heap, 32768), by simp, by dsimp only; omega⟩
          · exact ⟨(A 0 + aLamports, 8), by simp, by dsimp only [aLamports]; omega⟩
          · exact ⟨(A 2 + 40, 10288), by simp, by dsimp only; omega⟩
        · cases List.mem_singleton.1 hw; exact ⟨(A 2 + 40, 10288), by simp, by dsimp only; omega⟩
      have away : ∀ {i o : Nat}, i < 5 → o + 8 ≤ 40 ∨ o = 80 → i ≠ 2 ∨ o + 8 ≤ 40 → wd m2 (A i + o) = wd g (A i + o) := fun {i o} hi ho h2 => by
        have ai := five W i hi
        rw [wide.wd Kv.flat (by omega) fun w hw => ?_, wv hi (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have al : aLamports = 72 := rfl
        have z0 := ap 0 (by decide) (by decide)
        have same0 : i ≠ 2 → A i = A 0 ∨ A i + 10328 ≤ A 0 ∨ A 0 + 10328 ≤ A i := fun _ => by
          have := W.walk.apart i 0 hi (by decide); simp only [span, aData, growth] at this; omega
        rcases hw with rfl | rfl | rfl <;> dsimp only
        · omega
        · by_cases e : i = 2
          · subst e; omega
          · have := ap i hi e; omega
        · by_cases e : i = 2
          · subst e; omega
          · have := same0 e; omega
      have v2m : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → p + 8 ≤ A 2 + 88 ∨ A 2 + 96 ≤ p → wd m2 p = wd v2 p := fun h1 h2 h3 => k5.wd Kc.flat (by omega) fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega
      have z0 := ap 0 (by decide) (by decide)
      have cl : aLamports = 72 := rfl
      have co : aOwner = 40 := rfl
      have ck : aKey = 8 := rfl
      have ce : aLen = 80 := rfl
      have cd : aData = 88 := rfl
      have ts : TagSame g m2 := (tv.trans (tag_off Kc Kv.flat fun w hw => by
        have t1 : tagAt = heap + 1176 := rfl
        rw [t1]
        rcases outs w hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)).trans (tag_off k5 Kc.flat (tag_input fun w hw => by cases List.mem_singleton.1 hw; dsimp only; omega))
      refine ⟨⟨(Kv.mono (by simp)).trans wide, R, G, ts, h1, h2, h3, fun i hi => ?_, ?_, .inr ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩⟩, fun x hx => ⟨(h4 x hx).1, (h4 x hx).2.1, ?_⟩⟩
      · by_cases e : i = 2
        · subst e
          rw [v2m (by omega) (by omega) (by omega), made.now.len, Option.getD_some, show (UInt64.ofNat 264).toNat = 264 from rfl]
          simp only [span, aData, growth]; omega
        · rw [show A i + aLen = A i + 80 from rfl, away hi (.inr rfl) (.inl e)]; have := lens Kv i hi; rwa [wv hi (by omega)] at this
      · obtain ⟨u, call, addr⟩ := made.address
        have a := place_seeds (S := S) (u := v) (v := u) W eb Kv (fun p a b => R p a (by omega)) hpl s1 call
        rwa [key2 fun j hj => ?_] at a
        obtain ⟨x, a1, a2⟩ := addr j hj
        rw [wv (by decide) (by omega)] at a1
        exact ⟨x, a1, wAt_load (T.tidy sysFindPda _ [(3, 32), (4, 1)] v 0 u Kv.flat rfl call).flat a2⟩
      · rw [← wv (by decide) (by omega)]; exact made.nobody j hj
      · have z : (memOf m2).byte (.ofNat (A 2 + (aData + 8) + j / 8)) = 0 := by
          have off_ : ¬ In [(A 2 + 88, 8)] (UInt64.ofNat (A 2 + (aData + 8) + j / 8)).toNat := fun ⟨w, hw', p1, p2⟩ => by
            cases List.mem_singleton.1 hw'; rw [lit_toNat (by omega)] at p1 p2; dsimp only at p1 p2; omega
          rw [k5.byte _ off_]
          have := made.now.zero (8 + j / 8) (by rw [show (UInt64.ofNat 264).toNat = 264 from rfl]; omega)
          rwa [show A 2 + aData + (8 + j / 8) = A 2 + (aData + 8) + j / 8 by omega] at this
        unfold bitOf; rw [z]; exact Nat.zero_testBit _
      · rcases made.paid with ⟨n, x, y, p1, p2, p3, p4, p5, p6⟩ | ⟨p1, y, p2, p3⟩
        · rw [wv (by decide) (by omega)] at p1 p2
          exact .inl ⟨n, x, y, p1, p2, p3, p4, by rw [v2m (by omega) (by omega) (by omega)]; exact p5, by rw [v2m (by omega) (by omega) (by omega)]; exact p6⟩
        · rw [wv (by decide) (by omega)] at p1 p2
          exact .inr ⟨by rw [v2m (by omega) (by omega) (by omega), p3, p2], by rw [v2m (by omega) (by omega) (by omega), p1]⟩
      · have s := (h4 x hx).2.2
        have five_ : ∀ {p : Nat} {x : UInt64}, p + 8 ≤ heap + 32768 → Says v2 .b8 p x → Says m2 .b8 p x := fun hp h => Says.keeps h k5 Kc.flat (by omega) fun w hw => by
          cases List.mem_singleton.1 hw; simp only [size]; omega
        by_cases e : x = (idAt, .ptr rProg 0)
        · subst e; exact five_ (by dsimp only; decide) again
        · refine five_ (h4 x hx).2.1 (far ?_ s)
          simp only [nextWs, leaveWs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .inl (by dsimp only; decide)
          · exact .inl (by dsimp only; decide)
          · exact .inl (by dsimp only; decide)
          · exact .inl (by dsimp only; decide)
          · exact .inl (by dsimp only; decide)
          · exact .inl (by dsimp only; decide)
          · exact .inr rfl
          · exact absurd rfl e
    · -- It is there.
      obtain ⟨Kv, h1, h2, h3, h4⟩ := common sb K1
      simp only [thereSays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4), List.mem_range, List.any_eq_true] at tb
      obtain ⟨⟨⟨rest, fo⟩, fk⟩, cl, hc, ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := tb
      rw [rest] at rr
      have rr : m2 = v := rr
      rw [rr]
      have wv : ∀ {i o : Nat}, i < 5 → o + 8 ≤ 10328 → wd v (A i + o) = wd g (A i + o) := fun hi ho => by have := five W _ hi; exact Kv.wd F (by omega) (off_heap (by omega))
      refine ⟨⟨Kv.mono (by simp), R, G, tv, h1, h2, h3, lens Kv, ?_, .inl ⟨fun j hj x hx y hy => ?_, fun j hj => ?_, wv (by decide) (by decide), wv (by decide) (by decide)⟩⟩, h4⟩
      · obtain ⟨gc, mc, Hc, call, gave⟩ := log cl hc
        rw [c1, c2] at call
        rw [c3] at Hc gave
        have kc := Hc.only_heap c4
        rw [e0] at kc
        have a := place_seeds (S := S) (u := gc) (v := mc) W eb (Km.trans kc) (fun p a b => R p a (by omega)) hpl (knows_says (o := ⟨⟨cl.cells, [], 0⟩, [], []⟩) Hc m0 c6)
          (by rw [← call]; simp only [List.map_cons, List.map_nil, V.val, Env.at_, bp]; rfl)
        rwa [key2 fun j hj => ?_] at a
        obtain ⟨x, hx⟩ := acct_ (i := 2) (o := aKey + 8 * j) (by decide) (by simp only [aKey]; omega)
        refine ⟨x, hx, ?_⟩
        have f := K1.fact (fk j hj)
        simp only [Fact.holds, evalJcc64, beq_iff_eq] at f
        rw [old b3 (by omega) (by omega) (by simp only [aKey]; omega) hx] at f
        have z := gave j 0 (pdaAt - heap + 8 * j) (by rw [c5, List.getElem?_map, List.getElem?_range hj]; rfl)
        rw [Nat.zero_add] at z
        have Kmc := T.tidy sysFindPda _ [(3, 32), (4, 1)] gc 0 mc Hc.flat rfl call
        have cp : pdaAt = 12884902904 := rfl
        obtain ⟨y, hy⟩ := ((R.keeps (Km.trans kc)).keeps Kmc).word Kmc.flat (p := pdaAt + 8 * j) (by omega) (by omega)
        rw [wAt_load Kmc.flat hy, f]
        show y = ε.gave j
        rw [z, show ε.at_ 0 (pdaAt - heap + 8 * j) = .ofNat (pdaAt + 8 * j) by show UInt64.ofNat (ε.base 0 + _) = _; rw [Hc.lay.heap]; exact congrArg _ (by omega), show mc.load .b8 _ = _ from hy]; rfl
      · have f := K1.fact fo
        simp only [Fact.holds, evalJcc64] at f
        have f : Bop.or.val (Bop.or.val ((ownXor 0).val ε) ((ownXor 1).val ε)) (Bop.or.val ((ownXor 2).val ε) ((ownXor 3).val ε)) = 0 := by simpa [V.val] using f
        have f := zero_or f
        have f : (V.old .b8 3 (aOwner + 8 * j)).val ε = (V.old .b8 rProg (8 * j)).val ε := by
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · exact f.1
          · exact f.2.1
          · exact f.2.2.1
          · exact f.2.2.2
        rwa [old b3 (by omega) (by omega) (by simp only [aOwner]; omega) hx, old bp (by omega) (by omega) (by omega) hy] at f
      · unfold bitOf
        have : ¬ In [(heap, 32768)] (UInt64.ofNat (A 2 + (aData + 8) + j / 8)).toNat := fun ⟨w, hw', p1, p2⟩ => by
          cases List.mem_singleton.1 hw'; rw [lit_toNat (by simp only [aData]; omega)] at p1 p2; dsimp only at p1 p2; omega
        rw [Kv.byte _ this]
  · cases says
end
end Life

namespace Life

/-! ## The escape -/

/-- The places that were paid. -/
def placed (v : Vault) : List Nat := v.escaped.map (·.1)

section
variable {H : Comp} {Q : Asked}

/-- One root is over one leaf at a place. -/
theorem path_one (nb : ¬ Broken H Q) : ∀ {l l' : List Dg}, l.length = l'.length → ∀ {i : Nat} {v w r : Dg}, Path H Q l i v r → Path H Q l' i w r → v = w
  | [], [], _, _, _, _, _, ⟨_, h⟩, ⟨_, h'⟩ => h.trans h'.symm
  | s :: l, s' :: l', e, i, v, w, r, h, h' => by
    simp only [Path] at h h'
    split at h
    · rename_i m
      rw [ite_eq_left m] at h'
      exact (block_inj nb h.1 h'.1 (path_one nb (Nat.succ.inj e) h.2 h'.2)).2
    · rename_i m
      rw [ite_eq_right m] at h'
      exact (block_inj nb h.1 h'.1 (path_one nb (Nat.succ.inj e) h.2 h'.2)).1

/-- **A state has one record at a place**, or two things that were hashed have one digest. -/
theorem opens_one (nb : ¬ Broken H Q) {root : Dg} {i : Nat} {R R' : List Dg} (h : Opens H Q root i R) (h' : Opens H Q root i R') : R = R' := by
  obtain ⟨_, acc, _, _, _, _, -, -, c, ⟨l, hl, p⟩, t, u, e⟩ := h
  obtain ⟨_, acc', _, _, _, _, -, -, c', ⟨l', hl', p'⟩, t', u', e'⟩ := h'
  have a := (List.cons.inj (chain_eq nb u u' (e.symm.trans e'))).1
  have b := (List.cons.inj (chain_eq nb t t' a)).1
  rw [← b] at p'
  exact chain_eq nb c c' (path_one nb (hl.trans hl'.symm) p p')
end

/-- An account of a key is at the place `i` of the state `root`. -/
def KeyAt (Q : Asked) (root : Dg) (i : Nat) : Prop := ∃ k x m a b c : Dg, Opens turbo Q root i [k, x, m, a, b, c] ∧ Keyed m

/-- An account of Solana's kind is there: so none of a key is. -/
theorem no_key {Q : Asked} (nb : ¬ Broken turbo Q) {root : Dg} {i : Nat} {k x m a b c : Dg} (h : Opens turbo Q root i [k, x, m, a, b, c]) (sol : m.a = 1#64 ∨ m.a = 2#64 ∨ m.a = 3#64) : ¬ KeyAt Q root i := by
  rintro ⟨k', x', m', a', b', c', h', key⟩
  have e := opens_one nb h h'
  simp only [List.cons.injEq] at e
  rw [← e.2.2.1] at key
  rcases key with key | key <;> rcases sol with s | s | s <;> rw [s] at key <;> exact absurd key (by decide)

/-- The places whose own account was paid. What an account took home out of an instance is counted at the instance's place too, which is an account's of a key: that place has no bit, but a count (`WentIs`). -/
def paidAt (Q : Asked) (v : Vault) (i : Nat) : Prop := i ∈ placed v ∧ ¬ KeyAt Q v.root i

/-- The record at `a` has a bit for each of the 2048 places of `block`, which says whether the port paid its account. -/
def Places (Q : Asked) (P : Port) (g : GuestMem) (a block : Nat) : Prop := ∀ j, j < 2048 → (bitOf g (a + (aData + 8)) j = true ↔ paidAt Q P.v (block * 2048 + j))

/-- The port after `n` lamports went out at the place `i`. -/
def leftPort (P : Port) (i n : Nat) : Port := ⟨{ P.v with escaped := (i, n) :: P.v.escaped, lamports := P.v.lamports - n }, P.sent, P.window, P.gap⟩

theorem out_none {i : Nat} : ∀ {l : List (Nat × Nat)}, i ∉ l.map (·.1) → out l i = 0
  | [], _ => rfl
  | e :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [out, ite_eq_right (Ne.symm h.1), out_none h.2]

/-- The vault has what the last state's accounts may still take. -/
theorem rich_left {v : Vault} (k : Kept' v) {n : Nat} (h : v.left + n ≤ v.taken - amt v.exits) (e : amt v.exits ≤ v.taken) : n ≤ v.lamports := by
  have h1 := k.sum
  have h2 := gone_still v.exits 0 v.claimed
  have h3 := gone_still v.untaken v.inbox v.reclaimed
  have h4 : v.taken + amt v.untaken = amt v.deposits := amt_take_drop v.deposits v.inbox
  omega

/-- Off the heap, the record of the places, and the lamports of who pays for it. -/
theorem off_three {a b p n : Nat} (h1 : input ≤ p) (h2 : p + n ≤ a + 40 ∨ a + 10328 ≤ p) (h3 : p + n ≤ b + 72 ∨ b + 80 ≤ p) : Off [(heap, 32768), (a + 40, 10288), (b + aLamports, 8)] p n := by
  have h0 : heap + 32768 ≤ input := by decide
  have cl : aLamports = 72 := rfl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact .inr (Nat.le_trans h0 h1)
  · exact h2.imp id fun h => by show a + 40 + 10288 ≤ p; rw [Nat.add_assoc]; exact h
  · show p + n ≤ b + aLamports ∨ b + aLamports + 8 ≤ p; omega

/-- **An escape is the model's**, for a Solana account of the last settled state. The opening is right under the port's root, the place was not paid and is now, and all that the record says the account has goes
from the vault to its own address. `hrec` says what is at the address of a block of places: the port's record of them, and nobody's account only while the port paid none of them. Who has the lamports may be
who pays for that record, and then has less by what the record got (the last line). -/
theorem escape_acts {M : Type} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l)
    (h : escape.eval S statements (n + 1) d g = .ok g') {who : Nat → Nat} (hw : who = id ∨ who = selfToo) (q : Same 5 A who) {P : Port} {rent now : Nat} (hV : Held P rent g (A 1)) (k : Kept' P.v)
    {i : Nat} (hi : i = slotOf (dgAt4 g (.ofNat (D + 98)))) (hQ : ∀ b ∈ openBlocks g (D + 2) i P.v.inbox, Q b.1 b.2)
    (hrec : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (i / 2048))] (dgOf g (.ofNat (A 2 + aKey))) →
      ((∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → Places Q P g (A 2) (i / 2048)) ∧
      ((∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0) → ∀ j, j < 2048 → ¬ paidAt Q P.v (i / 2048 * 2048 + j))) (nb : ¬ Broken turbo Q) :
    c = 5 ∧ ∃ n, (P.v.frozen = true ∧ i ∉ placed P.v ∧ ¬ KeyAt Q P.v.root i ∧ Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (i / 2048))] (dgOf g (.ofNat (A 2 + aKey)))) ∧
      Acts turbo Q N vault now P [(dgOf g (.ofNat (A 3 + aKey)), n)] (leftPort P i n) ∧ Held (leftPort P i n) rent g' (A 1) ∧
      Places Q (leftPort P i n) g' (A 2) (i / 2048) ∧ TagSame g g' ∧
      ∃ y y' z z' : UInt64, wd g (A 3 + aLamports) = some y ∧ wd g' (A 3 + aLamports) = some y' ∧ wd g (A 2 + aLamports) = some z ∧ wd g' (A 2 + aLamports) = some z' ∧ z.toNat ≤ z'.toNat ∧
        y'.toNat + (if A 3 = A 0 then z'.toNat - z.toNat else 0) = y.toNat + n := by
  have c5 : c = 5 := count_first (N := 5) B (by decide) h
  subst c5
  refine ⟨rfl, ?_⟩
  have W := B.walked
  have F := B.flat
  have hh := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a0 := five W 0 (by decide); have a1 := five W 1 (by decide); have a2 := five W 2 (by decide); have a3 := five W 3 (by decide)
  have cl : aLamports = 72 := rfl
  have co : aOwner = 40 := rfl
  have ck : aKey = 8 := rfl
  have ce : aLen = 80 := rfl
  have cd : aData = 88 := rfl
  obtain ⟨m, pl, Z, r1⟩ := escape_opens T B hw q (Runs.list (Runs.one h))
  obtain ⟨m2, m3, K, note, rb, rc⟩ := escape_marks T Y F W hw q Z r1
  have G := K.given
  -- The place.
  obtain ⟨xk, hxk⟩ := G.load F (w := .b8) (p := D + 98) (by omega) (by simp only [size]; omega)
  have ip : pl.toNat = i := by
    rw [hi, slot_low F hxk Z.place]
    show _ = (dgAt4 g (.ofNat (D + 98))).a.toNat % 2 ^ depth
    unfold dgAt4; rw [hxk]; rfl
  have small : pl.toNat < 2 ^ 32 := by rw [slot_low F hxk Z.place]; exact Nat.mod_lt _ (by decide)
  have here := K.place
  rw [ip] at here
  have hrec := hrec here
  -- The bit.
  have F2 := K.keeps.flat
  obtain ⟨n1, d1, u1, e1, rb⟩ := Runs.cons (k := leavePlace.list.drop 4) (b := must 352 (Kit.eq (.bin .and (.bin .rsh (w1 (at_ xRecord + .bin .rsh (.bin .and (at_ zPlaceOut) 0x7ff) 3) (aData + 8))
    (.bin .and (.bin .and (at_ zPlaceOut) 0x7ff) 7)) 1) 0)) rb
  have e0 := (must_ok e1).2
  rw [e0] at e1 rb
  obtain ⟨n2, d2, e2⟩ := rb.single
  have R2 := K.room.keeps K.keeps
  have zv : (at_ zPlaceOut).val m2 = some pl := by
    rw [at_val, Says.at_ (note _ List.mem_cons_self).2.2 R2 F2 (by decide) (by decide)]
    show some ((m.load .b4 (.ofNat (D + 98))).getD 0) = _
    rw [Z.keeps.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega)), Z.place]; rfl
  have rv : (at_ xRecord).val m2 = some (.ofNat (A 2)) := by
    rw [at_val, Says.at_ (note (xRecord, .ptr 3 0) (by simp [nextWs, leaveWs])).2.2 R2 F2 (by decide) (by decide)]
    show some (UInt64.ofNat (baseOf A D l 3 + 0)) = _; rw [base_acct (i := 2) (by decide)]; rfl
  have pm : (pl &&& 0x7ff).toNat = pl.toNat % 2048 := by rw [UInt64.toNat_and, show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨kb, b0, b1⟩ := set_ok (a := A 2) (j := pl.toNat % 2048) (o := aData + 8) (v := pl &&& 0x7ff &&& 7) F2 (by omega) (by decide)
    (by
      show ((at_ xRecord).val m2).bind (fun x => ((((at_ zPlaceOut).val m2).bind fun a => some (a &&& 0x7ff)).bind fun a => some (a >>> ((3 : UInt64) &&& 63))).map (x + ·)) = _
      rw [rv, zv]
      have : (pl &&& 0x7ff) >>> ((3 : UInt64) &&& 63) = .ofNat (pl.toNat % 2048 / 8) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_shiftRight, show ((3 : UInt64) &&& 63).toNat % 64 = 3 from by decide, pm, lit_toNat (by omega), Nat.shiftRight_eq_div_pow]
      simp only [Option.bind_some, Option.map_some, this, ofNat_add])
    (by show (((at_ zPlaceOut).val m2).bind fun a => some (a &&& 0x7ff)).bind (fun a => some (a &&& 7)) = _; rw [zv]; rfl)
    (by rw [UInt64.toNat_and, pm, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]) e1 e2
  have split_ : i / 2048 * 2048 + pl.toNat % 2048 = i := by rw [← ip]; omega
  have before : ∀ j, j < 2048 → (bitOf m2 (A 2 + (aData + 8)) j = true ↔ paidAt Q P.v (i / 2048 * 2048 + j)) := fun j hj => by
    rcases K.was with ⟨o, b, -⟩ | ⟨o, b, -⟩
    · rw [b j hj]; exact hrec.1 o j hj
    · rw [b j hj]; exact ⟨fun x => (by cases x), fun x => absurd x (hrec.2 o j hj)⟩
  have fresh : ¬ paidAt Q P.v i := fun x => by
    have := (before (pl.toNat % 2048) (Nat.mod_lt _ (by decide))).2 (by rw [split_]; exact x)
    rw [b0] at this; cases this
  -- Nothing else was written yet but the record, and what its payer has.
  have K3 : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] g m3 := K.keeps.trans (kb.widen fun w hw' => ⟨(A 2 + 40, 10288), by simp, by cases List.mem_singleton.1 hw'; dsimp only; omega⟩)
  have F3 := kb.flat
  have whos : (who 0 = 0 ∧ who 1 = 1 ∧ who 2 = 2) ∧ (who 3 = 3 ∨ who 3 = 0) := by rcases hw with rfl | rfl <;> decide
  have pair : ∀ i j, i < 5 → j < 5 → who i ≠ who j → A i + 10328 ≤ A j ∨ A j + 10328 ≤ A i := fun i j hi hj ne => by
    have si := q.first i hi; have sj := q.first j hj
    have := q.apart (who i) (who j) (by omega) (by omega) si.2.1 sj.2.1 ne
    rw [← si.2.2, ← sj.2.2] at this
    have := W.walk.apart i j hi hj
    simp only [span, aData, growth] at this; omega
  have p12 := pair 1 2 (by decide) (by decide) (by omega)
  have p10 := pair 1 0 (by decide) (by decide) (by omega)
  have p32 := pair 3 2 (by decide) (by decide) (by omega)
  have p02 := pair 0 2 (by decide) (by decide) (by omega)
  have p13 := pair 1 3 (by decide) (by decide) (by omega)
  have g3 : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 42 → (p + size w ≤ A 2 + 40 ∨ A 2 + 10328 ≤ p) → (p + size w ≤ A 0 + 72 ∨ A 0 + 80 ≤ p) → m3.load w (.ofNat p) = g.load w (.ofNat p) := fun {w p} h1 h2 h3 h4 =>
    K3.load F (by rw [lit_toNat (Nat.lt_trans h2 (by decide))]; exact off_three h1 h3 h4)
  have b3 : ∀ {p : Nat}, p < 2 ^ 42 → p + 8 ≤ A 2 + 96 ∨ A 2 + 352 ≤ p → wd m3 p = wd m2 p := fun h1 h2 => kb.wd F2 (by omega) fun w hw' => by cases List.mem_singleton.1 hw'; dsimp only; omega
  have v3 : ∀ {w : MemWidth} {o : Nat}, o + size w ≤ 10328 → m3.load w (.ofNat (A 1 + o)) = g.load w (.ofNat (A 1 + o)) := fun ho => g3 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨-, -, -, ⟨run4, says⟩, -⟩ := escape_runs hw
  have d3 : ∀ {w : MemWidth} {o : Nat}, o < 1000 → m3.load w (.ofNat (D + o)) = g.load w (.ofNat (D + o)) := fun {w o} ho => by have := size_pos w; exact g3 (by omega) (by omega) (by omega) (by omega)
  have dm : ∀ {w : MemWidth} {o : Nat}, o < 1000 → m.load w (.ofNat (D + o)) = g.load w (.ofNat (D + o)) := fun ho => Z.keeps.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))
  obtain ⟨o, ho, ε, u, eb, -, e0', Kp, -, rr⟩ := ran_known T W q F3 (fun i hi => by
      have := five W i hi
      rw [b3 (by omega) (by
        by_cases e : who i = 2
        · have : A i = A 2 := by have := (q.first i hi).2.2; rwa [e] at this
          omega
        · have := pair i 2 hi (by decide) (by omega); omega)]
      exact K.long i hi) (ws := nextWs who) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := note x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, ?_⟩
      have : x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ = x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m3⟩ := by
        simp only [nextWs, leaveWs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (show (m.load .b8 (.ofNat (D + 170))).getD 0 = (m3.load .b8 (.ofNat (D + 170))).getD 0; rw [dm (by decide), d3 (by decide)])
      rw [← this]
      exact Says.keeps h3 kb F2 (by omega) fun w hw' => by cases List.mem_singleton.1 hw'; simp only [size]; omega) run4 rc
  have ho := List.mem_singleton.1 ho
  rw [ho] at Kp rr
  simp only [drawnSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨rest, kf⟩, lf⟩, le'⟩, ll⟩, lp⟩, f1, f2, f3, f4, f5⟩, cells⟩ := says
  rw [rest] at rr
  have rr : g' = u := rr
  subst rr
  have B2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have B4 : ε.base (who 3 + 1) = A 3 := by rw [eb, base_acct (by omega)]; exact (q.first 3 (by decide)).2.2.symm
  have BD : ε.base rData = D := by rw [eb]; rfl
  have mem : 2 ∈ regions 5 who ∧ who 3 + 1 ∈ regions 5 who := by rcases hw with rfl | rfl <;> decide
  have rm : room (who 3 + 1) = 10328 := by rcases whos.2 with e | e <;> rw [e] <;> rfl
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → m3.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0', e]; rfl
  have after : ∀ {w : MemWidth} {r o' a : Nat} {v : V} {y : UInt64}, r ∈ regions 5 who → ε.base r = a → o' + size w ≤ room r → Sym.look w r o' (drawnOut who).sym.cells = some v → m3.load w (.ofNat (a + o')) = some y →
      g'.load w (.ofNat (a + o')) = some (v.val ε) := fun hr hb ho hl e => by
    have := Kp.field hr ho hl (y := _) (by rw [e0']; show m3.load _ (.ofNat (ε.base _ + _)) = _; rw [hb]; exact e)
    rwa [show ε.at_ _ _ = .ofNat (_ + _) from congrArg (fun a => UInt64.ofNat (a + _)) hb] at this
  -- The words.
  obtain ⟨ya, ha⟩ := G.load F (w := .b8) (p := D + 170) (by omega) (by simp only [size]; omega)
  obtain ⟨yt, ht⟩ := G.load F (w := .b8) (p := D + 162) (by omega) (by simp only [size]; omega)
  have va : leaves_.val ε = ya := old BD ((d3 (by decide)).trans ha)
  obtain ⟨xs, s1, s2⟩ := hV.escaped
  obtain ⟨xt, t1, t2⟩ := hV.taken
  obtain ⟨xe, x1, x2⟩ := hV.exited
  obtain ⟨xl, l1, l2⟩ := hV.lamports
  obtain ⟨xi, i1, i2⟩ := hV.inbox
  have acct3 : ∀ {i : Nat}, i < 5 → ∃ x, wd m3 (A i + aLamports) = some x := fun {i} hi => by
    have := five W i hi
    exact (Given'.keeps G K3).load F3 (w := .b8) (by omega) (by simp only [size]; omega)
  obtain ⟨y3, hy3⟩ := acct3 (i := 3) (by decide)
  have vs : (was 2 vEscaped).val ε = xs := old B2 ((v3 (by decide)).trans s1)
  have vt : (was 2 vTaken).val ε = xt := old B2 ((v3 (by decide)).trans t1)
  have ve : (was 2 vExited).val ε = xe := old B2 ((v3 (by decide)).trans x1)
  have vl : (lam 2).val ε = xl := old B2 ((v3 (by decide)).trans l1)
  have vy : (lam (who 3 + 1)).val ε = y3 := old B4 hy3
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := xs.toNat_lt; have := y3.toNat_lt; have := ya.toNat_lt; have := xt.toNat_lt; have := xl.toNat_lt
  have n1 := Kp.fact f1; have n2 := Kp.fact f2; have n3 := Kp.fact f3; have n4 := Kp.fact f4; have n5 := Kp.fact f5
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at n1 n2 n3 n4 n5
  rw [ve, vt] at n1
  rw [va, show (V.bin .sub most (was 2 vEscaped)).val ε = 0xffffffffffffffff - xs by show _ - V.val ε _ = _; rw [vs]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at n2
  have es : (xs + ya).toNat = xs.toNat + ya.toNat := by rw [UInt64.toNat_add]; omega
  rw [show (V.bin .add (was 2 vEscaped) leaves_).val ε = xs + ya by show V.val ε _ + V.val ε _ = _; rw [vs, va], show (V.bin .sub (was 2 vTaken) (was 2 vExited)).val ε = xt - xe by show V.val ε _ - V.val ε _ = _; rw [vt, ve],
    es, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr n1)] at n3
  rw [va, vl] at n4
  rw [va, show (V.bin .sub most (lam (who 3 + 1))).val ε = 0xffffffffffffffff - y3 by show _ - V.val ε _ = _; rw [vy]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at n5
  have tk : xt.toNat = P.v.taken := t2
  have within : P.v.left + ya.toNat ≤ P.v.taken - amt P.v.exits := by omega
  have rich := rich_left k within (by omega)
  -- The model's step.
  have key : dgAt4 g (.ofNat (D + 98)) = dgOf g (.ofNat (A 3 + aKey)) := by
    obtain ⟨x0, k0, l0⟩ := K.key 0 (by decide)
    obtain ⟨x1, k1, l1⟩ := K.key 1 (by decide)
    obtain ⟨x2, k2, l2⟩ := K.key 2 (by decide)
    obtain ⟨x3, k3, l3⟩ := K.key 3 (by decide)
    rw [dgAt4_of (p := D + 98) l0 l1 l2 l3]
    exact (dgOf_load F (x := fun j => [x0, x1, x2, x3].getD j 0) fun j hj => by
      rw [ofNat_add, Nat.add_assoc]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact k0
      · exact k1
      · exact k2
      · exact k3).symm
  obtain ⟨xr, r1', r2'⟩ := hV.root
  have root := Z.opens xi i1 xr r1'
  rw [r2', i2, ip] at root
  have opens := opens_ok (Q := Q) hQ (by rw [hi]) root
  have froz : P.v.frozen = true := by
    have := Z.frozen _ hV.frozen
    cases y : P.v.frozen with
    | true => rfl
    | false => rw [y] at this; exact absurd (show (0 : UInt64) = 1 from this) (by decide)
  obtain ⟨t0, t3⟩ := K.kind yt ht
  have n0 := K.some_ ya ha
  have mb : (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = yt.toBitVec ∧ (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).b = ya.toBitVec := by
    rw [show D + 2 + 96 + 32 * 2 = D + 162 by omega]
    unfold dgAt4
    refine ⟨by rw [ht]; rfl, ?_⟩
    show ((g.load .b8 (UInt64.ofNat (D + 162) + 8)).getD 0).toBitVec = _
    rw [show UInt64.ofNat (D + 162) + 8 = .ofNat (D + 170) from ofNat_add (D + 162) 8, ha]; rfl
  have sol : (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = 1#64 ∨ (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = 2#64 ∨ (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = 3#64 := by
    rw [mb.1]
    have : yt.toNat ≠ 0 := fun h => t0 (UInt64.toNat_inj.mp h)
    rcases (by omega : yt.toNat = 1 ∨ yt.toNat = 2 ∨ yt.toNat = 3) with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  have plain : ¬ KeyAt Q P.v.root i := no_key nb opens sol
  have fresh : i ∉ placed P.v := fun x => fresh ⟨x, plain⟩
  have worth : lamportsOf (openRec g (D + 2)) = ya.toNat := by
    show (if (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = 1#64 ∨ (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = 2#64 ∨ (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).a = 3#64 then (dgAt4 g (.ofNat (D + 2 + 96 + 32 * 2))).b.toNat else _) = _
    rw [ite_eq_left sol, mb.2]; rfl
  have takes : Takes turbo Q N vault (openRec g (D + 2)) (out P.v.escaped i) none (dgOf g (.ofNat (A 3 + aKey))) ya.toNat := by
    rw [← worth, ← key]; exact .itself _ _ _ _ _ _ _ sol
  have acts : Acts turbo Q N vault now P [(dgOf g (.ofNat (A 3 + aKey)), ya.toNat)] (leftPort P i ya.toNat) :=
    .rest P _ _ (.escape P.v i _ _ none _ froz opens takes (Nat.pos_of_ne_zero fun h => n0 (UInt64.toNat_inj.mp h)) (by rw [out_none fresh, worth]; omega) within rich) rfl rfl rfl
  have tag : TagSame g g' := (K.tag.trans (tag_off kb F2 (tag_input fun w hw' => by cases List.mem_singleton.1 hw'; dsimp only; omega))).trans
    (tag_run Kp List.mem_cons_self e0' (by rcases hw with rfl | rfl <;> decide +kernel))
  refine ⟨ya.toNat, ⟨froz, fresh, plain, here⟩, acts, ?_, fun j hj => ?_, tag, ?_⟩
  · have kw : ∀ o' ∈ fields.erase vEscaped, ∀ x, dw g (A 1) o' = some x → dw g' (A 1) o' = some x := fun o' ho x e => by
      have small' : ∀ o' ∈ fields.erase vEscaped, aData + o' + 8 ≤ 10328 := by decide
      have := kept_word Kp mem.1 kf ho (x := x) (by rw [B2, e0']; exact (v3 (w := .b8) (small' o' ho)).trans e)
      rwa [B2] at this
    have go : ∀ {o' : Nat}, o' ∈ fields.erase vEscaped → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 1) o' = some x ∧ p x) → ∃ x, dw g' (A 1) o' = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
    refine ⟨?_, go (by decide) hV.made, go (by decide) hV.sum, go (by decide) hV.inbox, go (by decide) hV.taken, go (by decide) hV.exited, go (by decide) hV.reclaimed,
      ⟨_, after mem.1 B2 (by decide) le' ((v3 (by decide)).trans s1), ?_⟩, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind, go (by decide) hV.window, go (by decide) hV.gap, go (by decide) hV.next, ?_,
      ⟨_, after mem.1 B2 (by decide) ll ((v3 (by decide)).trans l1), ?_⟩⟩
    · have z := (v3 (w := .b1) (o := aData + vFrozen) (by decide)).trans hV.frozen
      exact (after mem.1 B2 (by decide) lf z).trans (congrArg some (old B2 z))
    · show ((was 2 vEscaped).val ε + leaves_.val ε).toNat = (((i, ya.toNat) :: P.v.escaped).map (·.2)).sum
      rw [vs, va, es, s2, List.map_cons, List.sum_cons]; exact Nat.add_comm _ _
    · have : ∀ i, i < 4 → vState + 8 * i ∈ fields.erase vEscaped := by decide
      exact ⟨xr, fun i hi => kw _ (this i hi) _ (r1' i hi), r2'⟩
    · show ((lam 2).val ε - leaves_.val ε).toNat = rent + (P.v.lamports - ya.toNat)
      rw [vl, va, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr n4)]; omega
  · have : bitOf g' (A 2 + (aData + 8)) j = bitOf m3 (A 2 + (aData + 8)) j := by
      have away : ¬ In ((drawnOut who).sym.cells.map (·.range ε.base ε.ext)) (UInt64.ofNat (A 2 + (aData + 8) + j / 8)).toNat := fun ⟨w, hw', q1, q2⟩ => by
        rw [lit_toNat (by omega)] at q1 q2
        obtain ⟨cell, hc, rfl⟩ := List.mem_map.1 hw'
        have ok := List.all_eq_true.mp cells cell hc
        have hb : ε.base 0 = heap := Kp.lay.heap
        cases cell with
        | word w r o' v =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
          simp only [Cell.range] at q1 q2
          rcases ok with (⟨rfl, z⟩ | ⟨rfl, z⟩) | ⟨⟨rfl, z⟩, rfl⟩
          · rw [hb] at q1 q2; omega
          · rw [B2] at q1 q2; omega
          · rw [B4] at q1 q2; omega
        | gone => cases ok
        | tail => cases ok
      unfold bitOf
      rw [Kp.frame.byte _ away, e0']
    rw [this, b1 j (by omega), Bool.or_eq_true, before j hj, decide_eq_true_eq]
    show _ ↔ i / 2048 * 2048 + j ∈ i :: placed P.v ∧ ¬ KeyAt Q P.v.root (i / 2048 * 2048 + j)
    rw [List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨.inr h.1, h.2⟩
      · have e : i / 2048 * 2048 + j = i := by omega
        exact ⟨.inl e, by rw [e]; exact plain⟩
    · rintro ⟨h | h, k⟩
      · exact .inr (by omega)
      · exact .inl ⟨h, k⟩
  · -- Whose lamports they are now.
    have ys : (y3 + ya).toNat = y3.toNat + ya.toNat := by rw [UInt64.toNat_add]; omega
    have h4 : wd g' (A 3 + aLamports) = some (y3 + ya) := by
      have := after mem.2 B4 (by rw [rm]; decide) lp hy3
      rwa [show (V.bin .add (lam (who 3 + 1)) leaves_).val ε = y3 + ya by show V.val ε _ + V.val ε _ = _; rw [vy, va]] at this
    obtain ⟨z, hz⟩ := G.load F (w := .b8) (p := A 2 + aLamports) (by omega) (by simp only [size]; omega)
    have hz : wd g (A 2 + aLamports) = some z := hz
    -- The record keeps what it has at the end.
    have still : wd g' (A 2 + aLamports) = wd m3 (A 2 + aLamports) := by
      have fr := Kp.frame
      rw [e0'] at fr
      refine fr.wd F3 (by omega) fun w hw' => ?_
      obtain ⟨cell, hc, rfl⟩ := List.mem_map.1 hw'
      have ok := List.all_eq_true.mp cells cell hc
      have hb : ε.base 0 = heap := Kp.lay.heap
      cases cell with
      | word w r o' v =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
        simp only [Cell.range]
        rcases ok with (⟨rfl, z⟩ | ⟨rfl, z⟩) | ⟨⟨rfl, z⟩, rfl⟩
        · rw [hb]; omega
        · rw [B2]; omega
        · rw [B4]; omega
      | gone => cases ok
      | tail => cases ok
    have b2_ : wd m3 (A 2 + aLamports) = wd m2 (A 2 + aLamports) := b3 (by omega) (by omega)
    have b0_ : wd m3 (A 0 + aLamports) = wd m2 (A 0 + aLamports) := b3 (by omega) (by omega)
    have which : (A 3 = A 0) ∨ (A 3 ≠ A 0 ∧ wd m3 (A 3 + aLamports) = wd g (A 3 + aLamports)) := by
      rcases whos.2 with e | e
      · have p30 := pair 3 0 (by decide) (by decide) (by omega)
        exact .inr ⟨by omega, g3 (w := .b8) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)⟩
      · exact .inl (by have := (q.first 3 (by decide)).2.2; rwa [e] at this)
    have was_ : (∃ n, Moved g m2 (A 0) (A 2) n) ∨ wd m2 (A 2 + aLamports) = wd g (A 2 + aLamports) ∧ wd m2 (A 0 + aLamports) = wd g (A 0 + aLamports) := by
      rcases K.was with ⟨-, -, a, b⟩ | ⟨-, -, a⟩
      · exact .inr ⟨a, b⟩
      · exact a
    rcases was_ with ⟨n, x, y, q1, q2, q3, q4, q5, q6⟩ | ⟨w1, w2⟩
    · rw [hz] at q2; cases q2
      have zs : (z + n).toNat = z.toNat + n.toNat := by rw [UInt64.toNat_add]; omega
      rcases which with e | ⟨ne, e⟩
      · rw [e, b0_, q5] at hy3
        have hy3 := Option.some.inj hy3
        refine ⟨x, y3 + ya, z, z + n, by rw [e]; exact q1, h4, hz, by rw [still, b2_]; exact q6, by omega, ?_⟩
        rw [ite_eq_left e, ys, zs, ← hy3, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr q3)]; omega
      · refine ⟨y3, y3 + ya, z, z + n, by rw [← e]; exact hy3, h4, hz, by rw [still, b2_]; exact q6, by omega, ?_⟩
        rw [ite_eq_right ne, ys]; rfl
    · have w3 : wd g (A 3 + aLamports) = some y3 := by
        rcases which with e | ⟨ne, e⟩
        · rw [e] at hy3 ⊢; rw [← w2, ← b0_]; exact hy3
        · rw [← e]; exact hy3
      refine ⟨y3, y3 + ya, z, z, w3, h4, hz, by rw [still, b2_, w1]; exact hz, Nat.le_refl _, ?_⟩
      rw [ys, Nat.sub_self]; split <;> rfl

/-- **An `ESCAPE` that the deployed program takes is the model's**, in the memory that the machine ends with. The premises on the accounts are those of `escape_acts`. -/
theorem vault_escapes {M : Type} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ InputOpcode S vm.mem g D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat opEscape) → ∀ {who : Nat → Nat}, who = id ∨ who = selfToo → Same 5 A who →
      ∀ {P : Port} {rent now : Nat}, Held P rent g (A 1) → Kept' P.v → ∀ {i : Nat}, i = slotOf (dgAt4 g (.ofNat (D + 98))) → (∀ b ∈ openBlocks g (D + 2) i P.v.inbox, Q b.1 b.2) →
      (Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), leB 4 (.ofNat (i / 2048))] (dgOf g (.ofNat (A 2 + aKey))) →
        ((∀ j, j < 4 → ∀ x, wd g (A 2 + (aOwner + 8 * j)) = some x → ∀ y, wd g (D + l + 8 * j) = some y → x = y) → Places Q P g (A 2) (i / 2048)) ∧
        ((∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0) → ∀ j, j < 2048 → ¬ paidAt Q P.v (i / 2048 * 2048 + j))) → ¬ Broken turbo Q →
      c = 5 ∧ ∃ n, i ∉ placed P.v ∧ Acts turbo Q N vault now P [(dgOf g (.ofNat (A 3 + aKey)), n)] (leftPort P i n) ∧ Held (leftPort P i n) rent v.mem (A 1) ∧
        Places Q (leftPort P i n) v.mem (A 2) (i / 2048) ∧
        ∃ y y' z z' : UInt64, wd g (A 3 + aLamports) = some y ∧ wd v.mem (A 3 + aLamports) = some y' ∧ wd g (A 2 + aLamports) = some z ∧ wd v.mem (A 2 + aLamports) = some z' ∧ z.toNat ≤ z'.toNat ∧
          y'.toNat + (if A 3 = A 0 then z'.toNat - z.toNat else 0) = y.toNat + n) := by
  obtain ⟨g, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
  refine ⟨g, c, A, L, D, l, B, opIn, fun t who hw q P rent now hV kp i hi hQ hrec nb => ?_⟩
  obtain ⟨n, g', r, fin⟩ := r _ escape (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨c5, m, ⟨-, fresh, -⟩, acts, held, places, tag, rest⟩ := escape_acts (Q := Q) (N := N) (vault := vault) (now := now) T Y B r hw q hV kp hi hQ hrec nb
  rw [← opIn.tag, at_val] at t
  rw [fin (by rw [at_val]; exact tag _ t)]
  exact ⟨c5, m, fresh, acts, held, places, rest⟩

#assert_std_axioms vault_escapes account_ok escape_opens escape_marks escape_acts
end Life

end SolanaLift.Vault
