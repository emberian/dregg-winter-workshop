-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyHash
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-!
# Regions 1 and 2 of the kernel bounty books

`perm12_region` and `sponge12_region`: the contracts of the permutation and of the sponge;
`hashFrame_bwp`: what an entry gets of a call of the sponge.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire packOutsGo)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs wd IsPerm carried cellsW fromW xorL permW loopW vs_length vs_carried
  bwp_permW bwp_cellsW bwp_fromW bwp_xorL bwp_loopW Below.mono' below_carried)
open PanZk.WitnessedCall.Text (lanesOf absorbFin)
open PanZk.Zkvm.SemVmTranscript (xorBytesFrom)
open Dsig.Emit (KeccakState)

set_option autoImplicit false

/-! ## Loops of a program -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool}

/-- A wire of each element of a list, by a rule for each. -/
theorem mapM_bwp {α : Type} {f : α → SemM Wire} {P : α → Word → Prop} {N : Nat} : ∀ (l : List α) {n : Nat} {es : ESt}, N ≤ n →
    (∀ a ∈ l, ∀ n es, N ≤ n → SemBWP mem sponge CallOk V g gVal n es (f a) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ P a (V o.id))) →
    SemBWP mem sponge CallOk V g gVal n es (l.mapM f) (fun os n' _ => n ≤ n' ∧ Below os n' ∧ os.length = l.length ∧
      ∀ i a, l[i]? = some a → P a ((vs V os).getD i 0#64))
  | [], n, es, _, _ => by
    rw [List.mapM_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl, fun i a h => by simp at h⟩
  | a :: l, n, es, hn, h => by
    rw [List.mapM_cons]
    refine (h a List.mem_cons_self n es hn).step ?_
    intro o n₁ _ _ ⟨l₁, bo, ho⟩
    refine (mapM_bwp l (Nat.le_trans hn l₁) fun b hb => h b (List.mem_cons_of_mem _ hb)).step ?_
    intro os n₂ _ _ ⟨l₂, bos, los, hos⟩
    refine .pure fun _ _ _ => ⟨Nat.le_trans l₁ l₂, fun w hw => ?_, by simp [los], fun i b hb => ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact Nat.lt_of_lt_of_le bo l₂
      · exact bos w hw
    · cases i with
      | zero => obtain rfl : a = b := by simpa using hb
                exact ho
      | succ i => exact hos i b (by simpa using hb)

/-- A `for` loop that never breaks, by what is kept. -/
theorem forIn_bwp {α β : Type} {f : α → β → SemM (ForInStep β)} (I : List α → β → Nat → Prop)
    (step : ∀ a l b n es, I (a :: l) b n → SemBWP mem sponge CallOk V g gVal n es (f a b) (fun r n' _ => ∃ b', r = .yield b' ∧ I l b' n')) :
    ∀ (l : List α) (b : β) {n : Nat} {es : ESt}, I l b n → SemBWP mem sponge CallOk V g gVal n es (forIn l b f) (fun o n' _ => I [] o n')
  | [], b, n, es, h => by rw [List.forIn_nil]; exact .pure fun _ _ _ => h
  | a :: l, b, n, es, h => by
    rw [List.forIn_cons]
    refine (step a l b n es h).step ?_
    rintro r n₁ es₁ _ ⟨b', rfl, h'⟩
    exact forIn_bwp I step l b' h'

/-! ## Lists in the memory -/

theorem spinePtr_next (mem : Heap) {p v q : Word} (h : mem p = (v, q)) : ∀ j, spinePtr mem p (j + 1) = spinePtr mem q j
  | 0 => by simp [spinePtr, h]
  | j + 1 => by
    show (mem (spinePtr mem p (j + 1))).2 = (mem (spinePtr mem q j)).2
    rw [spinePtr_next mem h j]

theorem spineWord_zero (mem : Heap) (p : Word) : spineWord mem p 0 = (mem p).1 := rfl

theorem spineWord_next (mem : Heap) {p v q : Word} (h : mem p = (v, q)) (j : Nat) : spineWord mem p (j + 1) = spineWord mem q j := by
  simp [spineWord, spinePtr_next mem h j]

theorem packOutsGo_rule : ∀ (xs : List Wire) (acc : List Word) {tail : Wire} {n : Nat} {es : ESt}, Below xs n → tail.id < n →
    (gVal = true → ∀ j, j < acc.length → spineWord mem (V tail.id) j = acc.getD j 0#64) →
    SemBWP mem sponge CallOk V g gVal n es (packOutsGo tail xs) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → ∀ j, j < (vs V xs.reverse ++ acc).length → spineWord mem (V o.id) j = (vs V xs.reverse ++ acc).getD j 0#64))
  | [], acc, tail, n, es, _, ht, h => .pure fun _ _ _ => ⟨Nat.le_refl _, ht, by simpa [vs] using h⟩
  | x :: xs, acc, tail, n, es, hx, ht, h => by
    unfold packOutsGo
    refine (bwp_consAllocW (hx x List.mem_cons_self) ht).step ?_
    intro c n₁ _ l₁ ⟨_, hc, hm, _⟩
    have h' : gVal = true → ∀ j, j < (V x.id :: acc).length → spineWord mem (V c.fromConsPtr.id) j = (V x.id :: acc).getD j 0#64 := by
      intro t j hj
      cases j with
      | zero => show (mem (V c.id)).1 = _; rw [hm t]; rfl
      | succ j => show spineWord mem (V c.id) (j + 1) = _; rw [spineWord_next mem (hm t) j]; exact h t j (by simpa using hj)
    refine (packOutsGo_rule xs (V x.id :: acc) (fun y hy => Nat.lt_of_lt_of_le (hx y (List.mem_cons_of_mem _ hy)) l₁) hc h').weaken ?_
    intro o n₂ _ _ ⟨l₂, ho, hs⟩
    have e : vs V (x :: xs).reverse ++ acc = vs V xs.reverse ++ (V x.id :: acc) := by simp [vs, List.append_assoc]
    rw [e]
    exact ⟨Nat.le_trans l₁ l₂, ho, hs⟩

theorem pack_bwp {xs : List Wire} {n : Nat} {es : ESt} (hx : Below xs n) :
    SemBWP mem sponge CallOk V g gVal n es (pack xs) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → ∀ j, j < xs.length → spineWord mem (V o.id) j = (vs V xs).getD j 0#64)) := by
  unfold pack lit
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n₁ _ l₁ ⟨_, hz, _, _⟩
  refine (packOutsGo_rule xs.reverse [] (fun y hy => Nat.lt_of_lt_of_le (hx y (List.mem_reverse.1 hy)) l₁) hz fun _ j hj => absurd hj (by simp)).weaken ?_
  intro o n₂ _ _ ⟨l₂, ho, h⟩
  refine ⟨Nat.le_trans l₁ l₂, ho, fun t j hj => ?_⟩
  have := h t j (by simpa [vs] using hj)
  simpa using this

theorem unpack_bwp : ∀ (m : Nat) {p : Wire} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sponge CallOk V g gVal n es (unpack p m) (fun os n' _ => n ≤ n' ∧ Below os n' ∧ os.length = m ∧
      (gVal = true → ∀ i, i < m → (vs V os).getD i 0#64 = spineWord mem (V p.id) i))
  | 0, p, n, es, _ => by
    unfold unpack
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl, fun _ i h => absurd h (by omega)⟩
  | m + 1, p, n, es, hp => by
    unfold unpack
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro x n₁ _ l₁ ⟨_, b1, b2, hm, _⟩
    dsimp only
    refine (unpack_bwp m b2).step ?_
    intro os n₂ _ _ ⟨l₂, bo, lo, ho⟩
    refine .pure fun _ _ _ => ⟨Nat.le_trans l₁ l₂, fun w hw => ?_, by simp [lo], fun t i hi => ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact Nat.lt_of_lt_of_le b1 l₂
      · exact bo w hw
    · obtain ⟨m1, m2⟩ := hm t
      cases i with
      | zero => exact m1
      | succ i =>
        show _ = spineWord mem (V p.toConsPtr.id) (i + 1)
        rw [spineWord_next mem (v := V x.1.id) (q := V x.2.id) (Prod.ext m1.symm m2.symm) i, ← ho t i (by omega)]
        rfl

end

/-! ## A message in the memory -/

/-- Word `i` after the word address `p`: two words a cell, and `p` may be of the second. -/
def wordFrom (mem : Heap) (p : Word) (i : Nat) : Word := wd mem (p >>> 1) ((if p.getLsbD 0 then 1 else 0) + i)

/-- The words of a message that begins at the word address `p`, block by block. -/
def msgWords (mem : Heap) (p : Word) (i : Nat) : Word := wordFrom mem (p + w64 (17 * (i / 17))) (i % 17)

/-- The `n` bytes from the word address `p` on. -/
def msgBytes (mem : Heap) (p : Word) (n : Nat) : List UInt8 := bytesOf (msgWords mem p) n

theorem msgWords_first (mem : Heap) (p : Word) {i : Nat} (h : i < 17) : msgWords mem p i = wordFrom mem p i := by
  unfold msgWords
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.mul_zero, w64_zero]

theorem msgWords_next (mem : Heap) (p : Word) (i : Nat) : msgWords mem p (17 + i) = msgWords mem (p + 17#64) i := by
  unfold msgWords
  rw [Nat.add_mod_left, show 17 * ((17 + i) / 17) = 17 + 17 * (i / 17) by omega, MlDsaBook.w64_add, ← BitVec.add_assoc]
  rfl

/-! ## Contracts -/

/-- Region 1: the 25 words are permuted. -/
def perm12C : RegionContract := fun mem _ _ cs ret => ∀ i, i < 25 → spineWord mem ret i = Dsig.Compiler.SlabKeccak.keccakP12 (fun j => cs.getD j 0#64) i

/-- Region 2: from the state it is given, the sponge takes in the `n` bytes at `p`, padded with the domain byte `0x1f`, and returns the
first four lanes. -/
def sponge12C : RegionContract := fun mem p n cs ret => ∀ st : KeccakState, (∀ j, j < 25 → lanesOf st j = cs.getD j 0#64) →
  ∀ i, i < 4 → spineWord mem ret i = lanesOf (absorbFin 0x1f (n.toNat / 136) st (msgBytes mem p n.toNat)) i

theorem perm12_region {book : SemBook} {sponge : SpongeRel} (hp : IsPerm sponge) (K : BookContracts book) (h₁ : K 1 = perm12C) :
    RegionSatisfiesContract book sponge K (SemM.regionC 1 "perm12" 1 25 perm12) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁]
  unfold perm12
  refine (bwp_permW hp (below_carried (by omega)) (by simp [MlDsaBook.carried])).step ?_
  intro o n₁ _ _ ⟨_, bo, lo, ho⟩
  refine (pack_bwp bo).weaken ?_
  intro r _ _ _ ⟨_, _, hr⟩ i hi
  rw [hr rfl i (by omega), ho i hi]
  refine Dsig.Compiler.SlabKeccak.keccakRounds_congr (fun j hj => ?_) 12 i hi
  rw [vs_carried hj, Nat.add_zero, hvc j hj]

/-- `8 r` ones and a `1` above, for the low three bits `r` of a length: the loop of three doublings. -/
theorem unit_step (n : Word) (u : Word) : ∀ k, k < 3 → u = 1#64 <<< (8 * (n.toNat % 2 ^ k)) →
    (if (n >>> (k.toUInt8).toNat).getLsbD 0 then u <<< ((8 * 2 ^ k : Nat).toUInt8).toNat else u) = 1#64 <<< (8 * (n.toNat % 2 ^ (k + 1))) := by
  intro k hk hu
  have hb : (n >>> (k.toUInt8).toNat).getLsbD 0 = decide (n.toNat / 2 ^ k % 2 = 1) := by
    have : k.toUInt8.toNat = k := by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rw [this, BitVec.getLsbD_ushiftRight, Nat.add_zero, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb, hu]
  have hs : ((8 * 2 ^ k : Nat).toUInt8).toNat = 8 * 2 ^ k := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  rw [hs]
  have hm : n.toNat % 2 ^ (k + 1) = n.toNat % 2 ^ k + 2 ^ k * (n.toNat / 2 ^ k % 2) := by
    rw [Nat.pow_succ, Nat.mod_mul]
  rw [hm]
  have two := Nat.mod_two_eq_zero_or_one (n.toNat / 2 ^ k)
  rcases two with h | h
  · rw [h]; simp
  · rw [h, Nat.mul_one, Nat.mul_add, BitVec.shiftLeft_add]; simp

theorem sponge12_region {book : SemBook} {sponge : SpongeRel} (K : BookContracts book) (h₁ : K 1 = perm12C) (h₂ : K 2 = sponge12C) :
    RegionSatisfiesContract book sponge K (SemM.regionC 2 "sponge12" 1 25 sponge12) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₂]
  unfold sponge12
  dsimp only [lit, plus]
  mstep p hp0
  mstep n hn
  mstep z hz
  mstep one h1
  rw [e0] at hp0
  rw [e1] at hn
  refine (forIn_bwp (fun l (u : Wire) m => (∃ k, k ≤ 3 ∧ l = (List.range 3).drop k ∧ V u.id = 1#64 <<< (8 * (a1.toNat % 2 ^ k))) ∧
      p.id < m ∧ n.id < m ∧ z.id < m ∧ one.id < m ∧ u.id < m ∧ 28 ≤ m) ?_ (List.range 3) one
      ⟨⟨0, by decide, rfl, by rw [h1, Nat.pow_zero, Nat.mod_one]; rfl⟩, by widx, by widx, by widx, by widx, by widx, by omega⟩).step ?_
  · rintro k l u m es ⟨⟨i, _, hl, hu⟩, b1, b2, b3, b4, b5, b6⟩
    have hi : i < 3 := by
      rcases Nat.lt_or_ge i 3 with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le (by simpa using h)] at hl; cases hl
    rw [List.drop_eq_getElem_cons (by simpa using hi)] at hl
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    rw [List.getElem_range]
    mstep s hs
    mstep b hb
    mstep t ht
    mstep o ho
    refine .pure fun _ _ _ => ⟨_, rfl, ⟨i + 1, hi, rfl, ?_⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
    rw [ho, hb, maskOf_getLsbD_zero, hs, ht, hn]
    exact unit_step a1 (V u.id) i hi hu
  rintro u n₁ _ _ ⟨⟨k, k3, hk, hu⟩, b1, b2, b3, b4, b5, b6⟩
  obtain rfl : k = 3 := by
    rcases Nat.lt_or_ge k 3 with h | h
    · rw [List.drop_eq_getElem_cons (by simpa using h)] at hk; cases hk
    · omega
  rw [show (2 : Nat) ^ 3 = 8 from rfl] at hu
  mstep mask hmask
  mstep up hup
  mstep pad hpad
  mstep stop hstop
  mstep full hfull
  mstep more hmore
  mstep half hhalf
  mstep cell hcell
  refine (bwp_cellsW (by widx) 9 0 (Nat.le_refl _)).step ?_
  intro cells _ _ _ ⟨_, bc, lc, hc⟩
  refine (bwp_fromW (by widx) cells 17 (Nat.le_refl _) bc (by omega)).step ?_
  intro raw n₂ _ _ ⟨_, br, lr, hr⟩
  have emask : V mask.id = lowMask (a1.toNat % 8) := by rw [hmask, hu, h1]; rfl
  have epad : V pad.id = domAt (a1.toNat % 8) := by rw [hpad, hup, hu]; rfl
  have estop : (V stop.id).toNat = a1.toNat / 8 := by
    rw [hstop, hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have emore : (V more.id).getLsbD 0 = decide (136 ≤ a1.toNat) := by
    rw [hmore, maskOf_getLsbD_zero, hfull, hn]; rfl
  have eraw : ∀ j, j < 17 → (vs V raw).getD j 0#64 = msgWords mem a0 j := by
    intro j hj
    rw [hr j hj, hc _ (by split <;> omega), ite_eq_left rfl, hcell, hp0, msgWords_first mem a0 hj, wordFrom, hhalf, maskOf_getLsbD_zero, hp0,
      Nat.mul_zero, Nat.zero_add, Nat.add_comm j]
    rfl
  refine (mapM_bwp (P := fun (a : Wire × Nat) v => v = padded a1.toNat a.2 (V a.1.id)) raw.zipIdx (Nat.le_refl _) ?_).step ?_
  · rintro ⟨x, k⟩ hx n es le
    have hx' := List.mem_zipIdx_iff_getElem?.1 hx
    dsimp only at hx'
    have hk : k < 17 := by rw [← lr]; exact (List.getElem?_eq_some_iff.1 hx').1
    have bx : x.id < n := Nat.lt_of_lt_of_le (br x (List.mem_of_getElem? hx')) le
    dsimp only
    mstep i hi
    mstep last hlast
    mstep low hlow
    mstep tail htail
    mstep before hbefore
    mstep inner hinner
    mstep v hv
    have here : (V i.id = V stop.id) ↔ k = a1.toNat / 8 := by
      rw [← BitVec.toNat_inj, estop, hi, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have below : ((V i.id).toNat < (V stop.id).toNat) ↔ k < a1.toNat / 8 := by
      rw [estop, hi, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ev : V v.id = if k = a1.toNat / 8 then domAt (a1.toNat % 8) ||| (lowMask (a1.toNat % 8) &&& V x.id) else if k < a1.toNat / 8 then V x.id else 0#64 := by
      rw [hv, hlast, maskOf_getLsbD_zero, htail, epad, hlow, emask, hinner, hbefore, maskOf_getLsbD_zero, hz]
      simp only [decide_eq_true_eq, here, below]
      rfl
    by_cases h16 : k = 16
    · subst h16
      simp only [beq_self_eq_true, ↓reduceIte]
      mstep top htop
      mstep w hw
      refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
      intro o _ _ _ ⟨_, bo, _, ho⟩
      refine ⟨by omega, bo, ?_⟩
      rw [ho, emore, hw, htop, ev]
      unfold padded
      simp only [decide_eq_true_eq, ↓reduceIte]
    · simp only [beq_false_of_ne h16, Bool.false_eq_true, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_⟩
      rw [ev]
      unfold padded
      simp only [h16, ↓reduceIte]
  intro input n₃ _ _ ⟨_, bi, li, hin⟩
  refine (bwp_xorL input (MlDsaBook.carried 0 25) bi (below_carried (by omega)) (by rw [li, List.length_zipIdx, lr]; simp [MlDsaBook.carried])).step ?_
  intro args _ _ _ ⟨_, ba, la, ha⟩
  mstep one' h1'
  refine (bwp_callW (by widx) (by widx) (by widx) (Below.mono' ba (by omega))).step ?_
  intro ptr _ _ _ ⟨_, bptr, hcall, _⟩
  refine (unpack_bwp 25 bptr).step ?_
  intro state n₄ _ _ ⟨_, bs, ls, hs⟩
  refine (pack_bwp (xs := state.take 4) fun w hw => bs w (List.mem_of_mem_take hw)).step ?_
  intro ret _ _ _ ⟨_, bret, hret⟩
  mstep p' hp'
  refine (SemBWP.of_semWP (wp_subKW (by widx))).step ?_
  intro n' _ _ _ ⟨_, bn', _, hn'⟩
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (Below.mono' bs (by omega)) rfl).weaken ?_
  intro o _ _ _ ⟨hlast, hnext⟩ st hst i hi
  -- the block, the permutation of it, and what is returned
  have eargs : ∀ j, j < 25 → (vs V args).getD j 0#64 = lanesOf st j ^^^ if j < 17 then padded a1.toNat j (msgWords mem a0 j) else 0#64 := by
    intro j hj
    rw [ha j, vs_carried hj, Nat.add_zero, hvc j hj, hst j hj, BitVec.xor_comm]
    congr 1
    by_cases h : j < 17
    · have hx : j < raw.length := by omega
      have := hin j (raw[j], j) (by rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hx]; simp)
      rw [this, ite_eq_left h, ← eraw j h]
      simp [vs, List.getD_eq_getElem?_getD, hx]
    · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [vs_length, li, List.length_zipIdx]; omega)]
      rfl
  have eperm : ∀ j, j < 25 → (vs V state).getD j 0#64 = Dsig.Compiler.SlabKeccak.keccakP12 (fun j => (vs V args).getD j 0#64) j := by
    intro j hj
    have c := hcall rfl rfl
    rw [h1'] at c
    rw [hs rfl j hj]
    have c' : perm12C mem _ _ _ _ := h₁ ▸ c
    exact c' j hj
  by_cases big : 136 ≤ a1.toNat
  · obtain ⟨f, f', c⟩ := hnext (by rw [emore, decide_eq_true big])
    have c := c rfl
    dsimp only at c
    have c' : sponge12C mem _ _ _ _ := h₂ ▸ c
    have en : (V n'.id).toNat = a1.toNat - 136 := by
      rw [hn', hn, BitVec.toNat_sub]
      have := a1.isLt
      simp only [BitVec.toNat_ofNat]
      omega
    have next := c' (Dsig.Emit.keccakP12 (xorBytesFrom (bytesOf (msgWords mem a0) 136) st 0)) (fun j hj => by
      rw [eperm j hj]
      refine (perm_is _ _ (fun l hl => ?_) j hj).symm
      rw [eargs l hl, lanes_full _ _ l hl]
      congr 1
      split
      · next h => exact padded_full big h _
      · rfl) i hi
    rw [next, en, hp', hp0, show a1.toNat / 136 = (a1.toNat - 136) / 136 + 1 by omega]
    show _ = lanesOf (absorbFin 0x1f ((a1.toNat - 136) / 136) (Dsig.Emit.keccakP12 (xorBytesFrom ((msgBytes mem a0 a1.toNat).take 136) st 0)) ((msgBytes mem a0 a1.toNat).drop 136)) i
    unfold msgBytes
    rw [bytesOf_take _ big, bytesOf_drop _ big]
    rw [show msgWords mem (a0 + w64 17) = fun j => msgWords mem a0 (17 + j) from funext fun j => (msgWords_next mem a0 j).symm]
  · rw [hlast (by rw [emore, decide_eq_false big]), hret rfl i (by rw [List.length_take, ls]; omega), Nat.div_eq_of_lt (by omega)]
    have : (vs V (state.take 4)).getD i 0#64 = (vs V state).getD i 0#64 := by
      simp [vs, List.map_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    rw [this, eperm i (by omega)]
    refine perm_is _ _ (fun l hl => ?_) i (by omega)
    rw [eargs l hl]
    exact (lanes_last _ _ (by omega) l hl).symm

/-! ## What an entry gets -/

section
variable {book : SemBook} {K : BookContracts book} {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem lanesOf_new : ∀ j, j < 25 → lanesOf ({} : KeccakState) j = 0#64 := by
  intro j hj
  unfold lanesOf
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
    j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The digest of the bytes at a word address.** -/
theorem hashFrame_bwp (h₂ : K 2 = sponge12C) {p len : Wire} (hp : p.id < n) (hl : len.id < n) :
    SemBWP mem sponge (ContractCallOk K mem) V g gVal n es (hashFrame p len) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = frameDigest (msgBytes mem (V p.id) (V len.id).toNat))) := by
  unfold hashFrame lit
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n₁ _ l₁ ⟨_, bz, _, hz⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro two n₂ _ l₂ ⟨_, b2, _, h2⟩
  refine (bwp_callW b2 (by omega) (by omega) (fun w hw => by rw [List.eq_of_mem_replicate hw]; omega)).step ?_
  intro r n₃ _ l₃ ⟨_, br, hcall, _⟩
  refine (unpack_bwp 4 br).step ?_
  intro ws n₄ _ l₄ ⟨_, bw, lw, hw⟩
  match ws, lw with
  | [a, b, c₀, d], _ =>
    refine .pure fun _ _ _ => ⟨by omega, ⟨bw a (by simp), bw b (by simp), bw c₀ (by simp), bw d (by simp)⟩, fun t => ?_⟩
    have c := hcall t rfl
    rw [h2] at c
    have c' : sponge12C mem _ _ _ _ := h₂ ▸ c
    have at_ := c' {} (fun j hj => by
      rw [lanesOf_new j hj, List.map_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hj, Option.getD_some, hz]; rfl)
    have w := hw t
    show (⟨V a.id, V b.id, V c₀.id, V d.id⟩ : Dg) = _
    unfold frameDigest headOf
    rw [show (msgBytes mem (V p.id) (V len.id).toNat).length = (V len.id).toNat from bytesOf_length _ _]
    exact Dg.ext ((w 0 (by decide)).trans (at_ 0 (by decide))) ((w 1 (by decide)).trans (at_ 1 (by decide)))
      ((w 2 (by decide)).trans (at_ 2 (by decide))) ((w 3 (by decide)).trans (at_ 3 (by decide)))

end

#assert_std_axioms perm12_region sponge12_region hashFrame_bwp

end PanZk.Zkvm.KernelBountyLeg
