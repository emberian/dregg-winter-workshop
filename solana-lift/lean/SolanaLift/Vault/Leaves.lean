-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Rise

/-!
# An account out of the last state of a dead vault, and what that writes

`escape_acts`: an escape that goes through is the model's (`Moves.escape`) for a Solana account of the settled state, which is paid at its own address (`Takes.itself`), and signed where the record is of lamports alone.

* `account_ok`: what `accountF` hashes. The compression is the ledger's own (`compress_ok`), so the root it comes to is the model's of the record at its place (`climbing_ok`), and `opens_ok` has the model's `Opens` for
  every `Q` that holds the blocks that were hashed (`openBlocks`, a list of them). The record's address was hashed among them, for its place (`key_asked`).
* `escape_opens`, `escape_marks`: the handler up to the opening, and up to the record that the account was paid, which is made now (`create_ok` of `System`).
* `PaidMark`: an account is such a record. It has the name and nothing else, and its address is of the whole address of the account that was paid.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (Book.placeOf Book.dgOf Book.climbs)

set_option autoImplicit false

/-! ## The account that an opening shows -/

section
variable {S : Runtime} {n d : Nat} {g m m' : GuestMem}

/-- How many trees the opening at `o` goes up through, the siblings in each, that of the lowest digit first, and where it ends. -/
def openCount (g : GuestMem) (o : Nat) : Nat := countAt_ g (o + 288)
def openTrees (g : GuestMem) (o : Nat) : List (List Dg) := treesAt g (o + 288) (openCount g o)
def openPast (g : GuestMem) (o : Nat) : Nat := o + 296 + 1024 * openCount g o
theorem openCount_le (g : GuestMem) (o : Nat) : openCount g o ≤ 8 := Nat.min_le_left ..
/-- The address that its record is of. -/
def openKey (g : GuestMem) (o : Nat) : Dg := dgAt4 g (.ofNat (o + 96))
/-- The six blocks of its record. -/
def openRec (g : GuestMem) (o : Nat) : List Dg := (List.range 6).map fun i => dgAt4 g (.ofNat (o + 96 + 32 * i))

theorem lanes_leaf {a b : GuestMem} (K : Keeps [(lanes, 448)] a b) : Keeps leafW a b := K.mono (by decide)

/-- The accounts' root that an opening at `o` gives. -/
def openAcc (g : GuestMem) (o : Nat) : Dg := climbs turbo (slotOf (openKey g o)) (chain turbo (openRec g o)) 0 (openTrees g o)

theorem record_ok (F : Flat g) {o : Nat} (ho : input ≤ o ∧ o < 2 ^ 41) : ∀ (k i : Nat) {a b : GuestMem}, i + (k + 1) ≤ 6 → Keeps leafW g a → wd a zOpening = some (.ofNat o) →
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

/-- Those blocks are hashed in the lanes and at `xNode`. -/
theorem record_foot {o : Nat} : ∀ {k i : Nat} {a b : GuestMem}, (Stm.all ((List.range' i (k + 1)).map fun i => compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i))).eval S statements (n + 1) d a = .ok b →
    Flat a → wd a zOpening = some (.ofNat o) → input ≤ o ∧ o < 2 ^ 41 → i + (k + 1) ≤ 6 → Keeps [(lanes, 448), (xNode, 32)] a b := by
  have i0 : input = 17179869184 := rfl
  intro k
  have one : ∀ {i : Nat} {a b : GuestMem}, (compress fPermute (lit xNode) (lit xNode) rec_ 0 0 (32 * i)).eval S statements (n + 1) d a = .ok b → Flat a → wd a zOpening = some (.ofNat o) → input ≤ o ∧ o < 2 ^ 41 → i < 6 →
      Keeps [(lanes, 448), (xNode, 32)] a b := fun {i a b} h Fa oa ho hi => (node_up (A := xNode) (B := o + 96) Fa (fun _ _ => rfl) (fun q k => by
      show ((at_ zOpening).val q).bind (fun x => some (x + 96)) = _
      rw [at_val, k.wd Fa (by decide) (by decide), oa]; show some (UInt64.ofNat o + .ofNat 96) = _; rw [ofNat_add]) (by decide) (by omega) (by decide) (fun w hw => by
      cases List.mem_singleton.1 hw; have : lanes + 448 ≤ input := by decide
      dsimp only; omega) h).2
  induction k with
  | zero => intro i a b h Fa oa ho hi; exact one h Fa oa ho (by omega)
  | succ k ih =>
    intro i a b h Fa oa ho hi
    obtain ⟨u, h1, h2⟩ := all_ok h
    have k1 := one h1 Fa oa ho (by omega)
    exact k1.trans (ih (i := i + 1) h2 k1.flat (by rw [k1.wd Fa (by decide) (by decide)]; exact oa) ho (by omega))

/-- A word of the opening, and the two blocks of words that are hashed over the accounts' root. -/
def openW (g : GuestMem) (o j : Nat) : BitVec 64 := ((wd g (o + j)).getD 0).toBitVec
def openIn (g : GuestMem) (o ib : Nat) : Dg := ⟨openW g o 72, BitVec.ofNat 64 ib, 0, 0⟩
def openEnd (g : GuestMem) (o : Nat) : Dg := ⟨openW g o 64, openW g o 80, openW g o 88, 0⟩

/-- The root of the state that an opening at `o` is of, with `ib` entries taken in. -/
def openRoot (g : GuestMem) (o ib : Nat) : Dg := chain turbo [chain turbo [openAcc g o, dgAt4 g (.ofNat o), openIn g o ib], dgAt4 g (.ofNat (o + 32)), openEnd g o]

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

theorem all_split {fs : List Stm} : ∀ {a b : List Stm} {g m' : GuestMem}, a.isEmpty = false → b.isEmpty = false → (Stm.all (a ++ b)).eval S fs (n + 1) d g = .ok m' →
    ∃ m, (Stm.all a).eval S fs (n + 1) d g = .ok m ∧ (Stm.all b).eval S fs (n + 1) d m = .ok m'
  | [], _, _, _, h, _, _ => by cases h
  | _, [], _, _, _, h, _ => by cases h
  | [x], y :: l, _, _, _, _, h => all_ok h
  | x :: x' :: l, y :: k, _, _, _, hb, h => by
    obtain ⟨u, h1, h2⟩ := all_ok h
    obtain ⟨m, h3, h4⟩ := all_split (a := x' :: l) (b := y :: k) rfl hb h2
    exact ⟨m, by show (Stm.eval S fs (n + 1) d x _).bind _ = _; rw [h1]; exact h3, h4⟩

/-- What is read of an opening is in the input. -/
theorem open_same {W : List (Nat × Nat)} (F : Flat g) (K : Keeps W g m) (hW : ∀ {p n : Nat}, input ≤ p → Off W p n) {o ib : Nat} (ho : input ≤ o ∧ o < 2 ^ 41) :
    openRoot m o ib = openRoot g o ib ∧ openRec m o = openRec g o ∧ openCount m o = openCount g o ∧ openKey m o = openKey g o := by
  have i0 : input = 17179869184 := rfl
  have d : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → dgAt4 m (.ofNat p) = dgAt4 g (.ofNat p) := fun h1 h2 => K.dg4At F (by omega) (hW h1)
  have w : ∀ j, j < 1000 → openW m o j = openW g o j := fun j hj => by unfold openW; rw [K.wd F (by omega) (hW (by omega))]
  have r : openRec m o = openRec g o := List.map_congr_left fun i hi => d (by omega) (by have := List.mem_range.1 hi; omega)
  have c : openCount m o = openCount g o := by unfold openCount countAt_; rw [K.wd F (by omega) (hW (by omega))]
  have k : openKey m o = openKey g o := d (by omega) (by omega)
  have t : openTrees m o = openTrees g o := by
    unfold openTrees treesAt
    rw [c]
    refine List.map_congr_left fun t ht => List.map_congr_left fun l hl => ?_
    have := List.mem_range.1 (List.mem_reverse.1 ht); have := List.mem_range.1 hl; have := openCount_le g o
    exact d (by omega) (by omega)
  refine ⟨?_, r, c, k⟩
  unfold openRoot openAcc openIn openEnd
  rw [r, k, t, d (p := o) (by omega) (by omega), d (p := o + 32) (by omega) (by omega), w _ (by decide), w _ (by decide), w _ (by decide), w _ (by decide)]

theorem far_opened {p k : Nat} (h : input ≤ p) : Off openedW p k := fun w hw => by
  have : ∀ w ∈ openedW, w.1 + w.2 ≤ input := by decide
  exact .inr (Nat.le_trans (this w hw) h)

/-- **What the opening shows, before it is compared**: from the six blocks of the record at the place of its address up to a state's root. The first of the record's hashes is that place. -/
theorem account_up {o ib : Nat} (F : Flat g) (ho : input ≤ o ∧ o < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib)
    (h : (Stm.all (accountF.list.take 6)).eval S statements (n + 1) d g = .ok m') : Keeps openedW g m' ∧ wd m' zOpening = some (.ofNat o) ∧ 1 ≤ openCount g o ∧ wd g (o + 288) = some (.ofNat (openCount g o)) ∧
      wd m' xAt = some (.ofNat (openPast g o)) ∧ (∀ e, wd g xLeft = some e → wd m' xLeft = some (e - .ofNat (296 + 1024 * openCount g o))) ∧ dgAt4 m' (.ofNat xNode) = openAcc g o := by
  have i0 : input = 17179869184 := rfl
  obtain ⟨m1, h1, h⟩ := all_ok h
  -- The bytes of the opening.
  obtain ⟨o1, a1, ⟨e, e1, -, e2⟩, k1⟩ := bytes_next (out := zOpening) F (by decide) (by decide) (by decide) ha h1
  have K1 : Keeps openedW g m1 := k1.mono (by decide)
  have F1 := K1.flat
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨z2, k2⟩ := zeros_ok (p := xNode) (by decide) F1 h2
  have o2 : wd m2 zOpening = some (.ofNat o) := by rw [k2.wd F1 (by decide) (by decide)]; exact o1
  have n2 : dgAt4 m2 (.ofNat xNode) = Dg.zero := dgAt4_of (z2 0 (by decide)) (z2 1 (by decide)) (z2 2 (by decide)) (z2 3 (by decide))
  -- The place, and the rest of the record.
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨K3, o3, n3⟩ := record_ok (g := m1) F1 ho 0 0 (by decide) (k2.mono (by decide)) o2 h3
  rw [n2] at n3
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨k4, w4⟩ : Keeps [(zHome, 32)] m3 m4 ∧ ∀ i, i < 4 → ∃ x, wd m4 (zHome + 8 * i) = some x ∧ wd m3 (xNode + 8 * i) = some x := by
    have cn : xNode = 12884904416 := rfl
    have ch : zHome = 12884904992 := rfl
    rw [copy32] at h4
    have one : ∀ {i : Nat} {q r : GuestMem} {n d : Nat}, i < 4 → Keeps [(zHome, 32)] m3 q → (Stm.st .b8 (lit zHome) (0 + 8 * i) (.ld .b8 (lit xNode) (0 + 8 * i))).eval S statements (n + 1) d q = .ok r →
        Keeps [(zHome + 8 * i, 8)] q r ∧ Keeps [(zHome, 32)] m3 r ∧ ∃ x, wd r (zHome + 8 * i) = some x ∧ wd m3 (xNode + 8 * i) = some x := fun {i q r n d} hi k h => by
      have h := Res.of_ok h
      simp only [E.val, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp', x, ⟨y, hy, hx⟩, h⟩ := h
      cases hp'; cases hy
      rw [ofNat_off _ (by omega), Nat.zero_add] at h hx
      rw [k.load K3.flat (by rw [lit_toNat (by omega)]; intro w hw; cases List.mem_singleton.1 hw; simp only [size]; omega)] at hx
      have ks := store_keeps k.flat h
      rw [lit_toNat (by omega)] at ks
      exact ⟨ks, k.trans (ks.widen fun w hw => ⟨_, List.mem_singleton_self _, by cases List.mem_singleton.1 hw; simp only [size]; omega⟩), x, store_load k.flat h, hx⟩
    obtain ⟨u0, g0, h4⟩ := all_ok h4
    obtain ⟨u1, g1, h4⟩ := all_ok h4
    obtain ⟨u2, g2, g3⟩ := all_ok h4
    obtain ⟨-, K0, x0, a0, b0⟩ := one (i := 0) (by decide) (.refl K3.flat) g0
    obtain ⟨j1, K1, x1, a1, b1⟩ := one (i := 1) (by decide) K0 g1
    obtain ⟨j2, K2, x2, a2, b2⟩ := one (i := 2) (by decide) K1 g2
    obtain ⟨j3, K3', x3, a3, b3⟩ := one (i := 3) (by decide) K2 g3
    have st : ∀ {i j : Nat} {q r : GuestMem}, i < 4 → j < 4 → i ≠ j → Flat q → Keeps [(zHome + 8 * j, 8)] q r → wd r (zHome + 8 * i) = wd q (zHome + 8 * i) := fun hi hj ne Fq k =>
      k.wd Fq (by omega) fun w hw => by cases List.mem_singleton.1 hw; simp only; omega
    refine ⟨K3', fun i hi => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact ⟨x0, by rw [st (by decide) (by decide) (by decide) K2.flat j3, st (by decide) (by decide) (by decide) K1.flat j2, st (by decide) (by decide) (by decide) K0.flat j1]; exact a0, b0⟩
    · exact ⟨x1, by rw [st (by decide) (by decide) (by decide) K2.flat j3, st (by decide) (by decide) (by decide) K1.flat j2]; exact a1, b1⟩
    · exact ⟨x2, by rw [st (by decide) (by decide) (by decide) K2.flat j3]; exact a2, b2⟩
    · exact ⟨x3, a3, b3⟩
  have K4 : Keeps leafW m1 m4 := K3.trans (k4.mono (by decide))
  have o4 : wd m4 zOpening = some (.ofNat o) := by rw [k4.wd K3.flat (by decide) (by decide)]; exact o3
  obtain ⟨m5, h5, h6⟩ := all_ok h
  obtain ⟨K5, o5, n5⟩ := record_ok (g := m1) F1 ho 4 1 (by decide) K4 o4 h5
  have node5 : dgAt4 m5 (.ofNat xNode) = chain turbo (openRec m1 o) := by
    rw [n5, k4.dg4At K3.flat (by decide) (by decide), n3]
    unfold chain chainFrom openRec
    rw [show List.range 6 = List.range' 0 (0 + 1) ++ List.range' 1 (4 + 1) from by decide, List.map_append, List.foldl_append]
  -- What was put in the place's four words is there when the climbing begins.
  have k45 : Keeps [(lanes, 448), (xNode, 32)] m4 m5 := record_foot (k := 4) (i := 1) h5 K4.flat o4 ho (by decide)
  obtain ⟨y, hy⟩ : ∃ y : Nat → UInt64, y = fun i => (wd m3 (xNode + 8 * i)).getD 0 := ⟨_, rfl⟩
  have y2 : ∀ i, i < 4 → wd m3 (xNode + 8 * i) = some (y i) := fun i hi => by obtain ⟨x, -, e⟩ := w4 i hi; have : y i = x := (by rw [hy]; show (wd m3 (xNode + 8 * i)).getD 0 = x; rw [e]; rfl); rw [e, this]
  have y1 : ∀ i, i < 4 → wd m4 (zHome + 8 * i) = some (y i) := fun i hi => by obtain ⟨x, e, e'⟩ := w4 i hi; rw [y2 i hi] at e'; cases e'; exact e
  have home4 : dgAt4 m4 (.ofNat zHome) = turbo Dg.zero (openKey m1 o) := by
    rw [dgAt4_of (p := zHome) (y1 0 (by decide)) (y1 1 (by decide)) (y1 2 (by decide)) (y1 3 (by decide)), ← dgAt4_of (p := xNode) (y2 0 (by decide)) (y2 1 (by decide)) (y2 2 (by decide)) (y2 3 (by decide)), n3]
    show turbo Dg.zero (dgAt4 m1 (.ofNat (o + 96 + 32 * 0))) = _
    rw [Nat.mul_zero, Nat.add_zero]; rfl
  have k15 : Keeps [(lanes, 448), (xNode, 32), (zHome, 32)] m1 m5 := ((k2.mono (by simp)).trans ((record_foot (k := 0) (i := 0) h3 k2.flat o2 ho (by decide)).mono (by simp))).trans ((k4.mono (by simp)).trans (k45.mono (by simp)))
  have h6 : rise.eval S statements (n + 1) d m5 = .ok m' := h6
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := climbing_ok (a := o + 288) (i := slotOf (openKey m1 o)) K5.flat (by omega) ((k15.wd F1 (by decide) (by decide)).trans a1) (x := y)
    (fun i hi => (k45.wd K4.flat (by have ch : zHome = 12884904992 := rfl; omega) (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide)).trans (y1 i hi))
    (by rw [k45.dg4At K4.flat (by decide) (by decide), home4]; unfold Book.placeOf; rw [dgOf_slotOf]) h6
  -- As the memory was when the handler began to read.
  have K15 : Keeps openedW g m5 := K1.trans (K5.mono (by decide))
  obtain ⟨-, s2, s3, s4⟩ := open_same (ib := 0) F K1 far_opened ho
  obtain ⟨-, -, t3, -⟩ := open_same (ib := 0) F K15 far_opened ho
  have cnt : countAt_ m5 (o + 288) = openCount g o := t3
  rw [cnt] at r2 r3 r4 r5 r6
  have tr : treesAt m5 (o + 288) (openCount g o) = openTrees g o := by
    unfold openTrees treesAt
    refine List.map_congr_left fun t ht => List.map_congr_left fun l hl => ?_
    have := List.mem_range.1 (List.mem_reverse.1 ht); have := List.mem_range.1 hl; have := openCount_le g o
    exact K15.dg4At F (by omega) (far_opened (by omega))
  refine ⟨K15.trans (r1.mono (by decide)), ?_, r2, by rw [← K15.wd F (by omega) (far_opened (by omega))]; exact r3, by rw [r4]; unfold openPast; exact congrArg (some ∘ UInt64.ofNat) (by omega), fun e' he => ?_, ?_⟩
  · rw [r1.wd K5.flat (by decide) (by decide)]; exact o5
  · have ee : e = e' := Option.some.inj (e1.symm.trans he)
    rw [ee] at e2
    rw [r5 _ ((k15.wd F1 (by decide) (by decide)).trans e2), less_twice, ofNat_add]
    exact congrArg (fun k => some (e' - UInt64.ofNat k)) (by omega)
  · rw [r6, node5, tr, s2, s4]; rfl

/-- **What the opening shows**: from the six blocks of the record at its place up to the state that is open. -/
theorem account_ok {o ib : Nat} (F : Flat g) (ho : input ≤ o ∧ o < 2 ^ 41) (ha : wd g xAt = some (.ofNat o)) (hb : ∃ x, wd g zInbox = some x ∧ x.toNat = ib)
    (h : accountF.eval S statements (n + 1) d g = .ok m') : Keeps openedW g m' ∧ wd m' zOpening = some (.ofNat o) ∧ 1 ≤ openCount g o ∧ wd m' xAt = some (.ofNat (openPast g o)) ∧
      (∀ e, wd g xLeft = some e → wd m' xLeft = some (e - .ofNat (296 + 1024 * openCount g o))) ∧ dgAt4 g (.ofNat zState) = openRoot g o ib := by
  obtain ⟨xi, hb, bi⟩ := hb
  obtain ⟨m6, h1, h2⟩ := all_split (a := accountF.list.take 6) (b := accountF.list.drop 6) (by decide) (by decide) h
  obtain ⟨K, o6, c1, -, a6, l6, n6⟩ := account_up F ho ha ⟨xi, hb, bi⟩ h1
  obtain ⟨r1, r2, r3⟩ := chains_ok (g := m6) K.flat ho ((K.wd F (by decide) (by decide)).trans hb) (Keeps.mono (Keeps.refl (W := []) K.flat) (by simp)) o6 n6 h2
  refine ⟨K.trans (r1.mono (by decide)), r2, c1, by rw [r1.wd K.flat (by decide) (by decide)]; exact a6, fun e he => by rw [r1.wd K.flat (by decide) (by decide)]; exact l6 e he, ?_⟩
  rw [← K.dg4At (p := zState) F (by decide) (by decide), r3]
  have d : ∀ {p : Nat}, input ≤ p → p < 2 ^ 42 → dgAt4 m6 (.ofNat p) = dgAt4 g (.ofNat p) := fun h1 h2 => K.dg4At F (by omega) (far_opened h1)
  have i0 : input = 17179869184 := rfl
  have w : ∀ j, j < 1000 → openW m6 o j = openW g o j := fun j hj => by unfold openW; rw [K.wd F (by omega) (far_opened (by omega))]
  unfold openRoot openIn openEnd
  rw [d (p := o) (by omega) (by omega), d (p := o + 32) (by omega) (by omega), w _ (by decide), w _ (by decide), w _ (by decide), w _ (by decide), bi]
end

/-- Which blocks a chain hashes. -/
def chained (H : Comp) : Dg → List Dg → List (Dg × Dg)
  | _, [] => []
  | x, y :: l => (x, y) :: chained H (H x y) l

theorem chained_in {H : Comp} {Q : Asked} : ∀ {l : List Dg} {x : Dg}, (∀ b ∈ chained H x l, Q b.1 b.2) → ChainIn H Q x l
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h _ List.mem_cons_self, chained_in fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- All the blocks that the opening at `o` is hashed in, with `ib` entries taken in. -/
def openBlocks (g : GuestMem) (o ib : Nat) : List (Dg × Dg) :=
  let first := [openAcc g o, dgAt4 g (.ofNat o), openIn g o ib]
  chained turbo Dg.zero (openRec g o) ++ risen turbo (slotOf (openKey g o)) (chain turbo (openRec g o)) 0 (openTrees g o) ++ chained turbo Dg.zero first ++
    chained turbo Dg.zero [chain turbo first, dgAt4 g (.ofNat (o + 32)), openEnd g o]

/-- **The address of the record was hashed**, for its place. -/
theorem key_asked {Q : Asked} {g : GuestMem} {o ib : Nat} (hQ : ∀ b ∈ openBlocks g o ib, Q b.1 b.2) : Q Dg.zero (openKey g o) :=
  hQ (Dg.zero, openKey g o) (by simp only [openBlocks, List.mem_append]; exact .inl (.inl (.inl List.mem_cons_self)))

/-- **An opening that goes through is the model's `Opens`**, under the root that it comes to. -/
theorem opens_ok {Q : Asked} {g : GuestMem} {o ib : Nat} {root : Dg} (hQ : ∀ b ∈ openBlocks g o ib, Q b.1 b.2) (some_ : 1 ≤ openCount g o)
    (h : root = openRoot g o ib) : Opens turbo Q root (slotOf (openKey g o)) (openRec g o) := by
  simp only [openBlocks, List.mem_append] at hQ
  refine ⟨_, _, _, _, _, _, rfl, rfl, chained_in fun b hb => hQ b (.inl (.inl (.inl hb))), ⟨by simp [openRec], climbs_found (risen_in (fun e => ?_) treesAt_all fun b hb => hQ b (.inl (.inl (.inr hb))))⟩,
    chained_in fun b hb => hQ b (.inl (.inr hb)), chained_in fun b hb => hQ b (.inr hb), h⟩
  have := congrArg List.length e
  simp [openTrees, treesAt] at this; omega

section
variable {S : Runtime} {g m m' g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- The heap is there as far as where the opening is noted. -/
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

/-- Bit `j` from the byte at `p` on. -/
def bitOf (g : GuestMem) (p j : Nat) : Bool := ((memOf g).byte (.ofNat (p + j / 8))).toNat.testBit (j % 8)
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

/-- What `signsBare` leaves known: a word of the record's digest is not that of no data, or the account signed. -/
def signFacts (who : Nat → Nat) : List Fact :=
  (Out.emptyData.zipIdx.map fun (w, i) => ⟨.ne, .old .b8 rData (130 + 8 * i), .lit w, true⟩) ++ [⟨.ne, .old .b1 (who 3 + 1) aSigner, .lit 0, true⟩]

/-- After it, up to where the record is made: eight checks, and what is paid is noted. -/
def openWs (who : Nat → Nat) : List (Nat × V) := (zOpening, .ptr rData 2) :: leaveWs who
def openText : List Stm := (escape.list.drop 17).take 9 ++ (leavePlace (key + lit aKey)).list
def openOut (who : Nat → Nat) : After := only (through (regions 5 who) statements [4] 400 20 ⟨words (openWs who), [], openText⟩)

def leaves_ : V := .old .b8 rData 170
def seedWs (who : Nat → Nat) : List (Nat × V) := [(slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, .ptr (who 3 + 1) aKey), (slices + 40, .lit 32),
  (nameAt 0, .lit (word "SSQESCAP")), (idAt, .ptr rProg 0)]
def nextWs (who : Nat → Nat) : List (Nat × V) := (xAmount, leaves_) :: leaveWs who

def openSays (who : Nat → Nat) (o : After) : Bool :=
  o.sym.cells.all Cell.inHeap && knows o (nextWs who) && decide (signFacts who ∈ o.sym.facts) &&
  [⟨.ne, .old .b8 rData 162, .lit 0, true⟩, ⟨.le, .old .b8 rData 162, .lit 3, true⟩, ⟨.ne, leaves_, .lit 0, true⟩].all (fun f : Fact => [f] ∈ o.sym.facts) &&
  (List.range 4).all (fun j => [⟨.eq, .old .b8 (who 3 + 1) (aKey + 8 * j), .old .b8 rData (98 + 8 * j), true⟩] ∈ o.sym.facts)

def nameStm : Stm := .st .b8 (at_ xRecord) aData (.lit (word "SSQESCAP"))
def newSays (who : Nat → Nat) (o : After) : Bool :=
  o.rest = [.call 4, nameStm] && knows o (seedWs who) && knows o [(cPayer, .ptr 1 0), (cTarget, .ptr 3 0), (cSeeds, .lit 3), (cLen, .lit 8)]

/-- The lamports. -/
def drawnOut (who : Nat → Nat) : After := only (through (regions 5 who) statements [] 400 20 ⟨words (nextWs who), [], escape.list.drop 27⟩)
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
    (through (regions 5 who) statements [4] 400 20 ⟨words (openWs who), [], openText⟩ = some [openOut who] ∧ openSays who (openOut who) = true ∧ newSays who (openOut who) = true) ∧
    (through (regions 5 who) statements [] 400 20 ⟨words (nextWs who), [], escape.list.drop 27⟩ = some [drawnOut who] ∧ drawnSays who (drawnOut who) = true) ∧ createRuns 1 3 3 (.lit (.ofNat 8)) = true := by
  rcases hw with rfl | rfl
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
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
structure Opened (who : Nat → Nat) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) : Prop where
  keeps : Keeps [(heap, 32768)] g m
  notes : ∀ x ∈ openWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)
  room : Roomy 2752 g
  frozen : ∀ x, g.load .b1 (.ofNat (A 1 + (aData + vFrozen))) = some x → x = 1
  trees : 1 ≤ openCount g (D + 2)
  tag : TagSame g m
  opens : ∀ ib, wd g (A 1 + (aData + vInbox)) = some ib → ∀ x : Nat → UInt64, (∀ j, j < 4 → dw g (A 1) (vState + 8 * j) = some (x j)) → dg4 x = openRoot g (D + 2) ib.toNat

theorem escape_opens (T : Tidy' S) (B : Began g0 g 5 A L D l) (hw : who = id ∨ who = selfToo) (q : Same 5 A who) (r : Runs S statements escape.list g g') :
    ∃ m, Opened who g m A L D l ∧ Runs S statements (escape.list.drop 17) m g' := by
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
  obtain ⟨ka, oa, cnt, -, -, root⟩ := account_ok (o := D + 2) (ib := xi.toNat) Kv.flat (by omega) xa ⟨xi, hxi, rfl⟩ e
  have Km : Keeps [(heap, 32768)] g m := Kv.trans (ka.widen fun w hw => ⟨_, List.mem_singleton_self _, by
    have : ∀ w ∈ openedW, heap ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768 := by decide
    exact this w hw⟩)
  have tg : TagSame g m := (tag_run K1 m0 e0 (by rcases hw with rfl | rfl <;> decide +kernel)).trans (tag_off ka Kv.flat (by decide +kernel))
  obtain ⟨q1, -, q3, -⟩ := SolanaLift.Vault.open_same (m := v) (ib := xi.toNat) F Kv (fun h => off_heap h) (o := D + 2) (by omega)
  refine ⟨m, ⟨Km, fun x hx => ?_, Rv.back Kv, fun x hx => ?_, by rw [← q3]; exact cnt, tg, fun ib hib x hx => ?_⟩, r2⟩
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
  · have inb : xi = ib := by
      have := (s2 (zInbox, was 2 vInbox) (by simp)).2.2 xi hxi
      rw [this]; show (ε.g0.load .b8 (.ofNat (ε.base 2 + _))).getD 0 = _; rw [b2, e0, show g.load .b8 _ = _ from hib]; rfl
    subst inb
    have st : ∀ j, j < 4 → wd v (zState + 8 * j) = some (x j) := fun j hj => by
      have cz : zState = 12884904592 := rfl
      have := Says.at_ (s2 (zState + 8 * j, was 2 (vState + 8 * j)) (by simp only [List.mem_cons, List.mem_map, List.mem_range]; exact .inr (.inr ⟨j, hj, rfl⟩))).2.2 Rv Kv.flat (by omega) (by omega)
      rw [this]; show some ((ε.g0.load .b8 (.ofNat (ε.base 2 + _))).getD 0) = _; rw [b2, e0, show g.load .b8 _ = _ from hx j hj]; rfl
    rw [← q1, ← root, dgAt4_of (p := zState) (st 0 (by decide)) (st 1 (by decide)) (st 2 (by decide)) (st 3 (by decide))]; rfl
end
end Life

namespace Life

section
variable {S : Runtime} {g0 g m g' : GuestMem} {D l : Nat} {A L : Nat → Nat} {who : Nat → Nat}

/-- **The account at `a` is the record that another was paid**: the program's, whose address is at `pr`, eight bytes long, with the name. -/
structure PaidMark (g : GuestMem) (a pr : Nat) : Prop where
  own : ∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some ((wd g (pr + 8 * j)).getD 0)
  len : wd g (a + aLen) = some 8
  name : wd g (a + aData) = some (word "SSQESCAP")

/-- The address asked for is that of the record that the account in place 3 was paid. -/
theorem place_seeds (W : Walked g 5 A L D l) (hw : who = id ∨ who = selfToo) (q : Same 5 A who) {ε : Env} {u v : GuestMem} (eb : ε.base = baseOf A D l) (K : Keeps [(heap, 32768)] g u) (R : Roomy 2752 g)
    (s : ∀ x ∈ seedWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says u .b8 x.1 (x.2.val ε)) (h : S sysFindPda [.ofNat slices, .ofNat 3, .ofNat (D + l), .ofNat pdaAt, .ofNat bumpAt] u = some (0, v)) :
    Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), dgB (dgOf g (.ofNat (A 3 + aKey)))] (dgOf v (.ofNat pdaAt)) := by
  have a1 := five W 1 (by decide); have a3 := five W 3 (by decide)
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have ck : aKey = 8 := rfl
  have w : ∀ x ∈ seedWs who, wd u x.1 = some (x.2.val ε) := fun x hx => by
    refine Says.at_ (s x hx).2.2 (R.keeps K) K.flat (s x hx).1 ?_
    have : ∀ p ∈ (seedWs id).map (·.1), p + 8 ≤ heap + 2752 := by decide
    exact this x.1 (List.mem_map_of_mem (f := (·.1)) (show x ∈ seedWs who from hx))
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b4 : ε.base (who 3 + 1) = A 3 := by rw [eb, base_acct (by rcases hw with rfl | rfl <;> decide)]; exact (q.first 3 (by decide)).2.2.symm
  have far : ∀ {p : Nat}, input ≤ p → p < 2 ^ 41 → dgOf u (.ofNat p) = dgOf g (.ofNat p) := fun h1 h2 => K.dg (by rw [lit_toNat (by omega)]; exact off_heap h1) (by rw [lit_toNat (by omega)]; omega)
  have a := derived_at (S := S) (g := u) (m := v) K.flat (k1 := A 1 + aKey) (k2 := A 3 + aKey) (pr := D + l) (n2 := 32) (name := "SSQESCAP") (w _ (List.mem_of_getElem? (l := seedWs who) (i := 0) rfl)) (w _ (List.mem_of_getElem? (l := seedWs who) (i := 1) rfl))
    (by rw [w (slices + 16, .ptr 2 aKey) (List.mem_of_getElem? (l := seedWs who) (i := 2) rfl)]; show some (UInt64.ofNat (ε.base 2 + _)) = _; rw [b2]) (w _ (List.mem_of_getElem? (l := seedWs who) (i := 3) rfl))
    (by rw [w (slices + 32, .ptr (who 3 + 1) aKey) (List.mem_of_getElem? (l := seedWs who) (i := 4) rfl)]; show some (UInt64.ofNat (ε.base (who 3 + 1) + _)) = _; rw [b4])
    (w _ (List.mem_of_getElem? (l := seedWs who) (i := 5) rfl)) (w _ (List.mem_of_getElem? (l := seedWs who) (i := 6) rfl)) h
  rwa [show (32 : UInt64).toNat = 32 from rfl, bytes_dg, far (by omega) (by omega), far (by omega) (by omega), far (by omega) (by omega)] at a

/-- The record when it was made: nobody had it, and the payer has less by what the record has more. -/
structure Marks (S : Runtime) (g m : GuestMem) (A L : Nat → Nat) (D l : Nat) : Prop where
  keeps : Keeps [(heap, 32768), (A 2 + 40, 10288), (A 0 + aLamports, 8)] g m
  room : Roomy 2752 g
  given : Given' (D + 178) g
  tag : TagSame g m
  kind : ∀ x, wd g (D + 162) = some x → x ≠ 0 ∧ x.toNat ≤ 3
  some_ : ∀ x, wd g (D + 170) = some x → x ≠ 0
  key : ∀ j, j < 4 → ∃ x, wd g (A 3 + (aKey + 8 * j)) = some x ∧ wd g (D + 98 + 8 * j) = some x
  signs : dgAt4 g (.ofNat (D + 130)) = PanZk.Zkvm.SolanaSquared.Book.emptyData → ∀ x, g.load .b1 (.ofNat (A 3 + aSigner)) = some x → x ≠ 0
  long : ∀ i, i < 5 → aData + ((wd m (A i + aLen)).getD 0).toNat ≤ span (L i)
  place : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), dgB (dgOf g (.ofNat (A 3 + aKey)))] (dgOf g (.ofNat (A 2 + aKey)))
  nobody : ∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0
  mark : PaidMark m (A 2) (D + l)
  paid : (∃ n, Moved g m (A 0) (A 2) n) ∨ wd m (A 2 + aLamports) = wd g (A 2 + aLamports) ∧ wd m (A 0 + aLamports) = wd g (A 0 + aLamports)

theorem escape_marks (T : Tidy' S) (Y : SystemDoes S) (F : Flat g) (W : Walked g 5 A L D l) (hw : who = id ∨ who = selfToo) (q : Same 5 A who) (Z : Opened who g m A L D l)
    (r : Runs S statements (escape.list.drop 17) m g') : ∃ m3, Marks S g m3 A L D l ∧
      (∀ x ∈ nextWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m3 .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩)) ∧
      Runs S statements (escape.list.drop 27) m3 g' := by
  have hi := W.high; have lo := W.low
  have i0 : input = 17179869184 := rfl
  have c0 : heap = 12884901888 := rfl
  have a0 := five W 0 (by decide); have a1 := five W 1 (by decide); have a2 := five W 2 (by decide); have a3 := five W 3 (by decide)
  have m0 : 0 ∈ regions 5 who := List.mem_cons_self
  obtain ⟨-, ⟨run3, sa, na⟩, -, cr⟩ := escape_runs hw
  have Km := Z.keeps
  have lens : ∀ {u : GuestMem}, Keeps [(heap, 32768)] g u → ∀ i, i < 5 → aData + ((wd u (A i + aLen)).getD 0).toNat ≤ span (L i) := fun k i hi => by
    have := five W i hi; have := W.walk.most i hi; simp only [maxLen] at this
    have al : aLen = 80 := rfl
    rw [k.wd F (by omega) (off_heap (by omega)), W.walk.len i hi, Option.getD_some, lit_toNat (by omega)]; unfold span; omega
  have notes := fun x hx => (⟨(Z.notes x hx).1, (Z.notes x hx).2.2⟩ : heap ≤ x.1 ∧ _)
  -- How far the input and the heap can be read.
  have G : Given' (D + 178) g := by
    obtain ⟨n0, d0, u0, e0, r0⟩ := Runs.cons (b := must 601 (Kit.eq (at_ xLeft) 0)) (k := escape.list.drop 18) r
    obtain ⟨-, rfl⟩ := must_ok e0
    obtain ⟨n1, d1, u1, e1, r1⟩ := Runs.cons (b := must 607 (Kit.ne (w8 rec_ 64) 0)) (k := escape.list.drop 19) r0
    obtain ⟨-, rfl⟩ := must_ok e1
    obtain ⟨n2, d2, u2, e2, r2⟩ := Runs.cons (b := must 607 (Kit.le (w8 rec_ 64) 3)) (k := escape.list.drop 20) r1
    obtain ⟨-, rfl⟩ := must_ok e2
    obtain ⟨n3, d3, u3, e3, -⟩ := Runs.cons (b := must 608 (Kit.ne (w8 rec_ 72) 0)) (k := escape.list.drop 21) r2
    obtain ⟨x, y, h1, -, -⟩ := ne_held (must_ok e3).1
    have zo : wd _ zOpening = some (.ofNat (D + 2)) := Says.at_ (Z.notes (zOpening, .ptr rData 2) (by simp [openWs])).2.2 (Z.room.keeps Km) Km.flat (by decide) (by decide)
    have rd : ∀ {u : GuestMem} {x : UInt64}, wd u zOpening = some (.ofNat (D + 2)) → (w8 rec_ 72).val u = some x → u.load .b8 (.ofNat (D + 170)) = some x := fun {u x} zo h1 => by
      rw [← h1]
      show _ = (((at_ zOpening).val u).bind fun x => some (x + 96)).bind fun a => u.load .b8 (a + off (.ofNat 72))
      rw [at_val, zo]; show _ = u.load .b8 (.ofNat (D + 2) + .ofNat 96 + off (.ofNat 72)); rw [off_nat (by decide), ofNat_add, ofNat_add]
    have h1 := rd zo h1
    exact given_of (p := D + 170) (w := .b8) Km (by omega) h1
  have R := Z.room
  -- Up to where the record is made.
  obtain ⟨u1, r1, r2⟩ := Runs.cut (a := (escape.list.drop 17).take 9) (b := leavePlace (key + lit aKey) :: escape.list.drop 27) r
  obtain ⟨m2, r3, rlast⟩ := Runs.cut (a := [leavePlace (key + lit aKey)]) (b := escape.list.drop 27) r2
  suffices h : Marks S g m2 A L D l ∧ ∀ x ∈ nextWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says m2 .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) from
    ⟨m2, h.1, h.2, rlast⟩
  obtain ⟨o, ho, ε, v, eb, ex, e0, K1, log, rr⟩ := ran_known T W q Km.flat (lens Km) notes run3 (r1.join r3.list)
  have ho := List.mem_singleton.1 ho
  rw [ho] at K1 rr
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
  have to_m : ∀ x ∈ nextWs who, x.2.val ε = x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ := fun x hx => by
    refine grow.val ?_
    simp only [nextWs, leaveWs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have gw : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p < 2 ^ 42 → m.load w (.ofNat p) = g.load w (.ofNat p) := fun a b => Km.load F (by rw [lit_toNat (by omega)]; exact off_heap a)
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → input ≤ a → a < 2 ^ 41 → o < 32768 → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb h1 h2 h3 e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, gw (by omega) (by omega), e]; rfl
  have acct_ : ∀ {i o : Nat}, i < 5 → o + 8 ≤ 10328 → ∃ x, wd g (A i + o) = some x := fun hi ho => by have := five W _ hi; exact G.load F (w := .b8) (by omega) (by simp only [size]; omega)
  have common : ∀ {o : After}, openSays who o = true → Holds ε (regions 5 who) o.sym v → Keeps [(heap, 32768)] g v ∧ (∀ x, wd g (D + 162) = some x → x ≠ 0 ∧ x.toNat ≤ 3) ∧ (∀ x, wd g (D + 170) = some x → x ≠ 0) ∧
      (∀ j, j < 4 → ∃ x, wd g (A 3 + (aKey + 8 * j)) = some x ∧ wd g (D + 98 + 8 * j) = some x) ∧
      (dgAt4 g (.ofNat (D + 130)) = PanZk.Zkvm.SolanaSquared.Book.emptyData → ∀ x, g.load .b1 (.ofNat (A 3 + aSigner)) = some x → x ≠ 0) ∧
      ∀ x ∈ nextWs who, heap ≤ x.1 ∧ x.1 + 8 ≤ heap + 32768 ∧ Says v .b8 x.1 (x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩) := by
    intro o says K
    simp only [openSays, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.mem_range, List.all_eq_true (l := List.range 4)] at says
    obtain ⟨⟨⟨⟨cells, kn⟩, fs⟩, f1, f2, f3⟩, fk⟩ := says
    have k := K.only_heap cells
    rw [e0] at k
    refine ⟨Km.trans k, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_, fun j hj => ?_, fun bare x hx => ?_, fun x hx => ?_⟩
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
    · -- The record's digest is that of no data, so of the five it is the signature that holds.
      have words : ∀ o, o ≤ 160 → ∃ y, wd g (D + o) = some y := fun o ho => G.load F (w := .b8) (p := D + o) (by omega) (by simp only [size]; omega)
      obtain ⟨y0, h0⟩ := words 130 (by decide); obtain ⟨y1, h1⟩ := words 138 (by decide); obtain ⟨y2, h2⟩ := words 146 (by decide); obtain ⟨y3, h3⟩ := words 154 (by decide)
      rw [dgAt4_of (p := D + 130) h0 h1 h2 h3] at bare
      simp only [PanZk.Zkvm.SolanaSquared.Book.emptyData, Dg.mk.injEq] at bare
      obtain ⟨b0, b1', b2', b3'⟩ := bare
      have e0 : y0 = 0x8d0d4daa0a22a69f := UInt64.toBitVec_inj.1 b0
      have e1 : y1 = 0xd2225da9f93fa9ce := UInt64.toBitVec_inj.1 b1'
      have e2 : y2 = 0x2963a44310df515a := UInt64.toBitVec_inj.1 b2'
      have e3 : y3 = 0x6125b3c4f7c0e17f := UInt64.toBitVec_inj.1 b3'
      subst e0 e1 e2 e3
      have was_ : ∀ {o : Nat} {y : UInt64}, o < 300 → wd g (D + o) = some y → (V.old .b8 rData o).val ε = y := fun ho e => old bd (by omega) (by omega) (by omega) e
      obtain ⟨f, hf, holds⟩ := K.facts _ fs
      simp only [signFacts, Out.emptyData, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · have holds : ((V.old .b8 rData 130).val ε != 0x8d0d4daa0a22a69f) = true := holds
        rw [was_ (by decide) h0] at holds; exact absurd holds (by decide)
      · have holds : ((V.old .b8 rData 138).val ε != 0xd2225da9f93fa9ce) = true := holds
        rw [was_ (by decide) h1] at holds; exact absurd holds (by decide)
      · have holds : ((V.old .b8 rData 146).val ε != 0x2963a44310df515a) = true := holds
        rw [was_ (by decide) h2] at holds; exact absurd holds (by decide)
      · have holds : ((V.old .b8 rData 154).val ε != 0x6125b3c4f7c0e17f) = true := holds
        rw [was_ (by decide) h3] at holds; exact absurd holds (by decide)
      · have holds : ((V.old .b1 (who 3 + 1) aSigner).val ε != 0) = true := holds
        rw [old b4 (by omega) (by omega) (by decide) hx] at holds
        exact bne_iff_ne.1 holds
    · rw [← to_m x hx]; exact knows_says K m0 kn x hx
  have key2 : ∀ {u : GuestMem}, (∀ j, j < 4 → ∃ x, wd g (A 2 + (aKey + 8 * j)) = some x ∧ wAt u (.ofNat (pdaAt + 8 * j)) = x) → dgOf u (.ofNat pdaAt) = dgOf g (.ofNat (A 2 + aKey)) := fun h =>
    dg4_congr fun j hj => by
      obtain ⟨x, h1, h2⟩ := h j hj
      rw [ofNat_add, ofNat_add, Nat.add_assoc, wAt_load F h1]; exact h2
  have tv : TagSame g v := Z.tag.trans (tag_run K1 m0 e0 (by rcases hw with rfl | rfl <;> decide +kernel))
  -- It is made.
  obtain ⟨Kv, h1, h2, h3, hs, h4⟩ := common sa K1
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
  obtain ⟨made, Kc, again⟩ := create_ok (p := 1) (t := 3) (k := 3) (len := 8) T Y Kv.flat (lay_of W q) m13.1 m13.2.1 m0 m13.2.2 (by decide) (by decide) (by decide) (by rw [B1]; omega) (by rw [B3]; omega)
    (by decide) (ptr (s1 (idAt, .ptr rProg 0) (by simp [seedWs])).2.2) (ptr (s2 (cPayer, .ptr 1 0) (by simp)).2.2) (ptr (s2 (cTarget, .ptr 3 0) (by simp)).2.2) (s2 (cSeeds, .lit 3) (by simp)).2.2
    (s2 (cLen, .lit 8) (by simp)).2.2 (by rw [B1]; exact lens Kv 0 (by decide)) (.inl rfl) cr e
  rw [B1, B3] at made
  have cx : xRecord = 12884904232 := rfl
  have outs : ∀ w ∈ (createOuts 1 3 8).map (·.range (baseOf A D l) (extOf L)), w = (heap + 24, 8) ∨ w = (heap + 304, 848) ∨ w = (heap + 1784, 48) ∨ w = (A 0 + 72, 8) ∨ w = (A 2 + 40, 56) := fun w hw => by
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
  have named : wd m2 (A 2 + 88) = some (word "SSQESCAP") := by
    have e' := Res.of_ok e'
    simp only [Option.bind_eq_some_iff] at e'
    obtain ⟨x, hx, y, hy, e'⟩ := e'
    rw [at_val] at hx
    rw [rec_at x hx, off_nat (by decide), ofNat_add] at e'
    cases hy
    exact store_load Kc.flat e'
  refine ⟨⟨(Kv.mono (by simp)).trans wide, R, G, ts, h1, h2, h3, hs, fun i hi => ?_, ?_, fun j hj => ?_, ⟨fun j hj => ?_, ?_, named⟩, ?_⟩, fun x hx => ⟨(h4 x hx).1, (h4 x hx).2.1, ?_⟩⟩
  · by_cases e : i = 2
    · subst e
      rw [v2m (by omega) (by omega) (by omega), made.now.len, Option.getD_some, show (UInt64.ofNat 8).toNat = 8 from rfl]
      simp only [span, aData, growth]; omega
    · rw [show A i + aLen = A i + 80 from rfl, away hi (.inr rfl) (.inl e)]; have := lens Kv i hi; rwa [wv hi (by omega)] at this
  · obtain ⟨u, call, addr⟩ := made.address
    have a := place_seeds (S := S) (u := v) (v := u) W hw q eb Kv R s1 call
    rwa [key2 fun j hj => ?_] at a
    obtain ⟨x, a1, a2⟩ := addr j hj
    rw [wv (by decide) (by omega)] at a1
    exact ⟨x, a1, wAt_load (T.tidy sysFindPda _ [(3, 32), (4, 1)] v 0 u Kv.flat rfl call).flat a2⟩
  · rw [← wv (by decide) (by omega)]; exact made.nobody j hj
  · rw [v2m (by omega) (by omega) (by omega), made.now.owner j hj]
    have pr : baseOf A D l rProg = D + l := rfl
    have pw : wd m2 (D + l + 8 * j) = wd v (D + l + 8 * j) := wide.wd Kv.flat (by omega) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega
    rw [pr, pw]
  · rw [v2m (by omega) (by omega) (by omega)]; exact made.now.len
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
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl (by dsimp only; decide)
      · exact .inl (by dsimp only; decide)
      · exact .inl (by dsimp only; decide)
      · exact .inl (by dsimp only; decide)
      · exact .inl (by dsimp only; decide)
      · exact .inr rfl
      · exact absurd rfl e
end
end Life

namespace Life

/-! ## The escape -/

/-- The places that were paid. -/
def placed (v : Vault) : List Nat := v.escaped.map (·.1)

section
variable {H : Comp} {Q : Asked}

/-- **A state has one record at a place**, or two things that were hashed have one digest. -/
theorem opens_one (nb : ¬ Broken H Q) {root : Dg} {i : Nat} {R R' : List Dg} (h : Opens H Q root i R) (h' : Opens H Q root i R') : R = R' := opened_unique nb h h'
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

/-- The accounts that were paid, by their numbers. What an account took home out of an instance is counted at the instance's number too, which is an account's of a key: that one has no such record, but a count (`WentIs`). -/
def paidAt (Q : Asked) (v : Vault) (i : Nat) : Prop := i ∈ placed v ∧ ¬ KeyAt Q v.root i

/-- **The record of the account numbered `i` is there exactly when it was paid**: what is at `a`, the address of that record, is this program's (its address is at `pr`) only if the port paid the account, and nobody's only if it did not. -/
structure Says1 (Q : Asked) (P : Port) (g : GuestMem) (a pr i : Nat) : Prop where
  there : (∀ j, j < 4 → ∀ x, wd g (a + (aOwner + 8 * j)) = some x → ∀ y, wd g (pr + 8 * j) = some y → x = y) → paidAt Q P.v i
  not_ : (∀ j, j < 4 → wd g (a + (aOwner + 8 * j)) = some 0) → ¬ paidAt Q P.v i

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

/-- **An escape is the model's**, for a Solana account of the last settled state. The opening is right under the port's root, the account was not paid and is now, and all that the record says it has goes
from the vault to its own address. That account signed, if the record is of lamports alone: the port's step does not show it (`Moves.escape` hides what L1 saw), so it is said here. `hrec` says what is at the address of the record that it was paid. That record is made here (`PaidMark`), where nobody had the address. Who has the lamports may be
who pays for that record, and then has less by what the record got (the last line). -/
theorem escape_acts {M : Type} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l)
    (h : escape.eval S statements (n + 1) d g = .ok g') {who : Nat → Nat} (hw : who = id ∨ who = selfToo) (q : Same 5 A who) {P : Port} {rent now : Nat} (hV : Held P rent g (A 1)) (k : Kept' P.v)
    {i : Nat} (hi : i = slotOf (dgAt4 g (.ofNat (D + 98)))) (hQ : ∀ b ∈ openBlocks g (D + 2) P.v.inbox, Q b.1 b.2)
    (hrec : Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), dgB (Book.dgOf i)] (dgOf g (.ofNat (A 2 + aKey))) → Says1 Q P g (A 2) (D + l) i) (nb : ¬ Broken turbo Q) :
    c = 5 ∧ ∃ n, (P.v.frozen = true ∧ i ∉ placed P.v ∧ ¬ KeyAt Q P.v.root i ∧ Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), dgB (Book.dgOf i)] (dgOf g (.ofNat (A 2 + aKey))) ∧
        Q Dg.zero (Book.dgOf i) ∧ ∀ j, j < 4 → wd g (A 2 + (aOwner + 8 * j)) = some 0) ∧
      Acts turbo Q N vault now P [(dgOf g (.ofNat (A 3 + aKey)), n)] (leftPort P i n) ∧ Held (leftPort P i n) rent g' (A 1) ∧
      (paidAt Q (leftPort P i n).v i ∧ PaidMark g' (A 2) (D + l)) ∧ TagSame g g' ∧
      (dgAt4 g (.ofNat (D + 130)) = PanZk.Zkvm.SolanaSquared.Book.emptyData → ∀ x, g.load .b1 (.ofNat (A 3 + aSigner)) = some x → x ≠ 0) ∧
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
  obtain ⟨m, Z, r1⟩ := escape_opens T B hw q (Runs.list (Runs.one h))
  obtain ⟨m3, K, note, rc⟩ := escape_marks T Y F W hw q Z r1
  have G := K.given
  -- Whose the opened record is.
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
  have ik : Book.dgOf i = dgOf g (.ofNat (A 3 + aKey)) := by rw [hi, dgOf_slotOf, key]
  have here := K.place
  rw [← ik] at here
  have fresh := (hrec here).not_ K.nobody
  -- Nothing else was written yet but the record, and what its payer has.
  have K3 := K.keeps
  have F3 := K3.flat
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
  have v3 : ∀ {w : MemWidth} {o : Nat}, o + size w ≤ 10328 → m3.load w (.ofNat (A 1 + o)) = g.load w (.ofNat (A 1 + o)) := fun ho => g3 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨-, -, ⟨run4, says⟩, -⟩ := escape_runs hw
  have d3 : ∀ {w : MemWidth} {o : Nat}, o < 1000 → m3.load w (.ofNat (D + o)) = g.load w (.ofNat (D + o)) := fun {w o} ho => by have := size_pos w; exact g3 (by omega) (by omega) (by omega) (by omega)
  have dm : ∀ {w : MemWidth} {o : Nat}, o < 1000 → m.load w (.ofNat (D + o)) = g.load w (.ofNat (D + o)) := fun ho => Z.keeps.load F (by rw [lit_toNat (by omega)]; exact off_heap (by omega))
  obtain ⟨o, ho, ε, u, eb, -, e0', Kp, -, rr⟩ := ran_known T W q F3 K.long (ws := nextWs who) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := note x hx
      refine ⟨h1, ?_⟩
      have : x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m⟩ = x.2.val ⟨baseOf A D l, extOf L, fun _ => 0, m3⟩ := by
        simp only [nextWs, leaveWs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (show (m.load .b8 (.ofNat (D + 170))).getD 0 = (m3.load .b8 (.ofNat (D + 170))).getD 0; rw [dm (by decide), d3 (by decide)])
      rw [← this]; exact h3) run4 rc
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
  obtain ⟨xr, r1', r2'⟩ := hV.root
  have root := Z.opens xi i1 xr r1'
  rw [r2', i2] at root
  have opens := opens_ok (Q := Q) hQ Z.trees root
  have ek : slotOf (openKey g (D + 2)) = i := hi.symm
  rw [ek] at opens
  have askd : Q Dg.zero (Book.dgOf i) := by rw [hi, dgOf_slotOf]; exact key_asked hQ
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
  obtain ⟨p, takes⟩ : ∃ p, Takes turbo Q N vault (openRec g (D + 2)) (out P.v.escaped i) p (dgOf g (.ofNat (A 3 + aKey))) ya.toNat := by
    rw [← worth, ← key]; exact ⟨_, .itself _ _ _ _ _ _ _ _ sol (.inl rfl)⟩
  have acts : Acts turbo Q N vault now P [(dgOf g (.ofNat (A 3 + aKey)), ya.toNat)] (leftPort P i ya.toNat) :=
    .rest P _ _ (.escape P.v i _ _ p _ froz opens takes (Nat.pos_of_ne_zero fun h => n0 (UInt64.toNat_inj.mp h)) (by rw [out_none fresh, worth]; omega) within rich) rfl rfl rfl
  have tag : TagSame g g' := K.tag.trans (tag_run Kp List.mem_cons_self e0' (by rcases hw with rfl | rfl <;> decide +kernel))
  refine ⟨ya.toNat, ⟨froz, fresh, plain, here, askd, K.nobody⟩, acts, ?_, ⟨⟨List.mem_cons_self, plain⟩, ?_⟩, tag, K.signs, ?_⟩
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
  · -- The record stays as it was made.
    have still : ∀ o, o + 8 ≤ 10328 → wd g' (A 2 + o) = wd m3 (A 2 + o) := fun o ho => by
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
    have prog : ∀ j, j < 4 → wd m3 (D + l + 8 * j) = wd g (D + l + 8 * j) := fun j hj => g3 (w := .b8) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)
    have prog' : ∀ j, j < 4 → wd g' (D + l + 8 * j) = wd m3 (D + l + 8 * j) := fun j hj => by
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
    exact ⟨fun j hj => by rw [still _ (by omega), prog' j hj]; exact K.mark.own j hj, (still _ (by omega)).trans K.mark.len, (still _ (by omega)).trans K.mark.name⟩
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
    have b2_ : wd m3 (A 2 + aLamports) = wd m3 (A 2 + aLamports) := rfl
    have b0_ : wd m3 (A 0 + aLamports) = wd m3 (A 0 + aLamports) := rfl
    have which : (A 3 = A 0) ∨ (A 3 ≠ A 0 ∧ wd m3 (A 3 + aLamports) = wd g (A 3 + aLamports)) := by
      rcases whos.2 with e | e
      · have p30 := pair 3 0 (by decide) (by decide) (by omega)
        exact .inr ⟨by omega, g3 (w := .b8) (by omega) (by omega) (by simp only [size]; omega) (by simp only [size]; omega)⟩
      · exact .inl (by have := (q.first 3 (by decide)).2.2; rwa [e] at this)
    have was_ := K.paid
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

/-- **An `ESCAPE` that the deployed program takes is the model's**, in the memory that the machine ends with, and of lamports alone the account that is paid signed it. The premises on the accounts are those of `escape_acts`. -/
theorem vault_escapes {M : Type} {Q : Asked} {N : Native M} {vault : Dg} {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState}
    (E : Entry vm) (F : Flat vm.mem) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ g c A L D l, Began vm.mem g c A L D l ∧ InputOpcode S vm.mem g D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat opEscape) → ∀ {who : Nat → Nat}, who = id ∨ who = selfToo → Same 5 A who →
      ∀ {P : Port} {rent now : Nat}, Held P rent g (A 1) → Kept' P.v → ∀ {i : Nat}, i = slotOf (dgAt4 g (.ofNat (D + 98))) → (∀ b ∈ openBlocks g (D + 2) P.v.inbox, Q b.1 b.2) →
      (Derived S (dgOf g (.ofNat (D + l))) [tagB "SSQESCAP", dgB (dgOf g (.ofNat (A 1 + aKey))), dgB (Book.dgOf i)] (dgOf g (.ofNat (A 2 + aKey))) → Says1 Q P g (A 2) (D + l) i) → ¬ Broken turbo Q →
      c = 5 ∧ ∃ n, i ∉ placed P.v ∧ Acts turbo Q N vault now P [(dgOf g (.ofNat (A 3 + aKey)), n)] (leftPort P i n) ∧ Held (leftPort P i n) rent v.mem (A 1) ∧
        (paidAt Q (leftPort P i n).v i ∧ PaidMark v.mem (A 2) (D + l)) ∧
        (dgAt4 g (.ofNat (D + 130)) = PanZk.Zkvm.SolanaSquared.Book.emptyData → ∀ x, g.load .b1 (.ofNat (A 3 + aSigner)) = some x → x ≠ 0) ∧
        ∃ y y' z z' : UInt64, wd g (A 3 + aLamports) = some y ∧ wd v.mem (A 3 + aLamports) = some y' ∧ wd g (A 2 + aLamports) = some z ∧ wd v.mem (A 2 + aLamports) = some z' ∧ z.toNat ≤ z'.toNat ∧
          y'.toNat + (if A 3 = A 0 then z'.toNat - z.toNat else 0) = y.toNat + n) := by
  obtain ⟨g, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
  refine ⟨g, c, A, L, D, l, B, opIn, fun t who hw q P rent now hV kp i hi hQ hrec nb => ?_⟩
  obtain ⟨n, g', r, fin⟩ := r _ escape (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨c5, m, ⟨-, fresh, -⟩, acts, held, places, tag, rest⟩ := escape_acts (Q := Q) (N := N) (vault := vault) (now := now) T Y B r hw q hV kp hi hQ hrec nb
  rw [← opIn.tag, at_val] at t
  rw [fin (by rw [at_val]; exact tag _ t)]
  exact ⟨c5, m, fresh, acts, held, places, rest⟩

#assert_std_axioms vault_escapes account_ok account_up opens_ok escape_opens escape_marks escape_acts
end Life

end SolanaLift.Vault
