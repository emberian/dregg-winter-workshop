-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.Window
import PanZk.Zkvm.Samasika.Types

/-!
# A header's words, and the clock half of a step

`Head` is a block's header: its chain's `SamasikaSummary` in nine blocks of four words, and the ledger's root as the tenth. The
eleven sub-window counts have sixteen bits each. `clockM` takes the first two blocks to the ones after a block of slot `slot`, and
`clockM_bwp` says that what they stand for is `stepDensity`.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (mulW wp_mulW minM minM_bwp add_word sub_word low high)

set_option autoImplicit false

/-! ## The header -/

@[ext] structure Head where
  /-- Length, slot, epoch, slot in the epoch. -/
  clock : Dg
  /-- Three words of counts, newest first, and the minimum window density. -/
  window : Dg
  seed : Dg
  nextSeed : Dg
  stakes : Dg
  nextStakes : Dg
  lock : Dg
  nextLock : Dg
  vrf : Dg
  /-- The root of the ledger the block leaves. -/
  ledger : Dg
  /-- The chain of boundary records (`Samasika.Boundaries`). -/
  boundaries : Dg
  deriving DecidableEq

def Head.blocks (h : Head) : List Dg :=
  [h.clock, h.window, h.seed, h.nextSeed, h.stakes, h.nextStakes, h.lock, h.nextLock, h.vrf, h.ledger, h.boundaries]

theorem Head.blocks_inj {h h' : Head} (e : h.blocks = h'.blocks) : h = h' := by
  simp only [Head.blocks, List.cons.injEq, and_true] at e
  obtain ⟨a, b, c, d, f, g, i, j, k, l, m⟩ := e
  exact Head.ext a b c d f g i j k l m

/-- What a header says of its chain. -/
def Head.summary (h : Head) : SamasikaSummary where
  chainLength := h.clock.a.toNat
  globalSlot := h.clock.b.toNat
  epoch := h.clock.c.toNat
  slotInEpoch := h.clock.d.toNat
  seedEta := h.seed
  nextSeedEta := h.nextSeed
  stakingRoot := h.stakes
  nextStakingRoot := h.nextStakes
  stakingLock := h.lock
  nextLock := h.nextLock
  subWindows := countsOf h.window.a h.window.b h.window.c
  minWindowDensity := h.window.d.toNat
  lastVrfOut := h.vrf
  boundaries := h.boundaries

/-! ## The clock -/

theorem advance_shiftIn {r : List Nat} (h : r.length = 11) (d : Nat) : advance d r = shiftIn d r := by
  unfold advance shiftIn registerLen
  rw [h]
  by_cases t : d ≤ 11
  · rw [Nat.min_eq_left t]
  · rw [Nat.min_eq_right (by omega), List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp; omega),
      List.take_replicate, List.take_replicate, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

/-- The slot's epoch and place in it, given as advice: `e * 1032192 + r = slot` over the integers, and `r < 1032192`. -/
def epochM (slot e r : W .u64) : SemM Unit := do
  let len ← constW 1032192#64
  requireLtW r len
  let top ← constW 0x80000000000#64
  requireLtW e top
  let x ← mulW e len
  let s ← x.1 +w r
  requireEqW s slot

/-- The blocks `clock` and `window` after a block at `slot`, whose epoch and place in it are `e` and `r`. -/
def clockM (c w : DW) (slot e r zero one : W .u64) : SemM (DW × DW) := do
  requireLtW c.b slot
  epochM slot e r
  let len ← c.a +w one
  let ok ← neZeroW len
  requireW ok
  -- The counts, moved on by as many sub-windows as passed.
  let s₀ ← shrW c.b 14
  let s₁ ← shrW slot 14
  let d ← s₁ -w s₀
  let xs ← lanesM w.a 4
  let ys ← lanesM w.b 4
  let zs ← lanesM w.c 3
  let l ← shiftM d zero (xs ++ (ys ++ zs))
  -- The last window completed on the way.
  let sum ← sumM zero l.tail
  let least ← minM w.d sum
  let still ← d === zero
  let first ← constW 31#64
  let grace ← s₁ <w first
  let keep ← still ||w grace
  let m ← muxW keep w.d least
  -- One block more in the current one.
  let at_ := fun i => l.getD i zero
  let x ← at_ 0 +w one
  let most ← constW 65536#64
  requireLtW x most
  let a ← pack4M x (at_ 1) (at_ 2) (at_ 3)
  let b ← pack4M (at_ 4) (at_ 5) (at_ 6) (at_ 7)
  let c' ← pack4M (at_ 8) (at_ 9) (at_ 10) zero
  pure (⟨len, slot, e, r⟩, ⟨a, b, c', m⟩)

/-- What two header blocks say is `stepDensity`'s part of what two before them said. -/
structure Ticks (c w : Dg) (slot : Word) (c' w' : Dg) : Prop where
  later : c.b.toNat < slot.toNat
  length : c'.a.toNat = c.a.toNat + 1
  slot_ : c'.b = slot
  epoch : c'.c.toNat = ssqParams.epochOf slot.toNat
  place : c'.d.toNat = slot.toNat % ssqParams.slotsPerEpoch
  counts : countsOf w'.a w'.b w'.c =
    bump (advance (ssqParams.subWindow slot.toNat - ssqParams.subWindow c.b.toNat) (countsOf w.a w.b w.c))
  least : w'.d.toNat =
    (let k := ssqParams.subWindow slot.toNat
     let d := k - ssqParams.subWindow c.b.toNat
     if d = 0 ∨ k < ssqParams.graceSubWindows + windowLen then w.d.toNat
     else min w.d.toNat (advance d (countsOf w.a w.b w.c)).tail.sum)

theorem Ticks.stepDensity {h h' : Head} {slot : Word} (t : Ticks h.clock h.window slot h'.clock h'.window) :
    stepDensity ssqParams h.summary slot.toNat =
      { h.summary with
        chainLength := h'.summary.chainLength, globalSlot := h'.summary.globalSlot, epoch := h'.summary.epoch
        slotInEpoch := h'.summary.slotInEpoch, subWindows := h'.summary.subWindows
        minWindowDensity := h'.summary.minWindowDensity } := by
  obtain ⟨_, a, b, c, d, e, f⟩ := t
  simp only [Samasika.stepDensity, densityAt, projectedMin, Head.summary, a, c, d, e, f, b]
  rfl

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem epochM_bwp {slot e r : W .u64} (hs : slot.id < n) (he : e.id < n) (hr : r.id < n) :
    SemBWP mem sponge CallOk V g true n es (epochM slot e r) (fun _ n' _ => n ≤ n' ∧
      (V e.id).toNat = ssqParams.epochOf (V slot.id).toNat ∧ (V r.id).toNat = (V slot.id).toNat % ssqParams.slotsPerEpoch) := by
  unfold epochM
  bstep len h1
  bstep u h2
  bstep top h3
  bstep u h4
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, h5, _⟩
  bstep s h6
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, h7⟩
  have h7 := h7 rfl
  rw [h1] at h2 h5
  rw [h3] at h4
  have h2 : (V r.id).toNat < 1032192 := h2
  have h4 : (V e.id).toNat < 8796093022208 := h4
  have h5 : (V x.1.id).toNat = (V e.id).toNat * 1032192 % 18446744073709551616 := by rw [h5]; exact BitVec.toNat_ofNat _ 64
  have e₁ : (V slot.id).toNat = (V e.id).toNat * 1032192 + (V r.id).toNat := by
    have small : (V e.id).toNat * 1032192 < 18446744073709551616 := by omega
    rw [Nat.mod_eq_of_lt small] at h5
    rw [← h7, h6, add_word (by omega), h5]
  refine ⟨by omega, ?_, ?_⟩
  · show _ = (V slot.id).toNat / 1032192
    omega
  · show _ = (V slot.id).toNat % 1032192
    omega

theorem getD_lt {l : List (W .u64)} {zero : W .u64} {m : Nat} (hl : ∀ x ∈ l, x.id < m) (hz : zero.id < m) (i : Nat) :
    (l.getD i zero).id < m := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hz
  | some x => exact hl x (List.mem_of_getElem? e)

theorem num_getD {l : List (W .u64)} {zero : W .u64} (z : V zero.id = 0#64) (i : Nat) :
    (V (l.getD i zero).id).toNat = (nums V l).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, nums, List.getElem?_map]
  cases l[i]? with
  | none => simp [z]
  | some x => rfl

theorem eleven {v : List Nat} (h : v.length = 11) : v = [v.getD 0 0, v.getD 1 0, v.getD 2 0, v.getD 3 0, v.getD 4 0, v.getD 5 0,
    v.getD 6 0, v.getD 7 0, v.getD 8 0, v.getD 9 0, v.getD 10 0] := by
  match v, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem getD_small {v : List Nat} {B : Nat} (hB : 0 < B) (h : ∀ x ∈ v, x < B) (i : Nat) : v.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases e : v[i]? with
  | none => exact hB
  | some x => exact h x (List.mem_of_getElem? e)

/-- **The clock half of a step.** -/
theorem clockM_bwp {c w : DW} {slot e r zero one : W .u64} (hc : c.Lt n) (hw : w.Lt n) (hs : slot.id < n) (he : e.id < n) (hr : r.id < n)
    (hz : zero.id < n) (ho : one.id < n) (z : V zero.id = 0#64) (o : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (clockM c w slot e r zero one) (fun x n' _ => n ≤ n' ∧ (x.1.Lt n' ∧ x.2.Lt n') ∧
      ((x.1.v V).c = V e.id ∧ (x.1.v V).d = V r.id) ∧ Ticks (c.v V) (w.v V) (V slot.id) (x.1.v V) (x.2.v V)) := by
  obtain ⟨_, _, _, _⟩ := hc
  obtain ⟨_, _, _, _⟩ := hw
  unfold clockM
  dsimp only
  bstep u later
  refine SemBWP.step (epochM_bwp (by wlt) (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, ep, pl⟩
  bstep len h1
  bstep ok h2
  bstep u h3
  bstep s₀ h4
  bstep s₁ h5
  bstep d h6
  bfrag lanesM_bwp (by decide) (by wlt) with xs h7
  rename_i hxs
  bfrag lanesM_bwp (by decide) (by wlt) with ys h8
  rename_i hys
  bfrag lanesM_bwp (by decide) (by wlt) with zs h9
  rename_i hzs
  have count : nums V (xs ++ (ys ++ zs)) = countsOf (V w.a.id) (V w.b.id) (V w.c.id) := by
    simp only [nums] at h7 h8 h9
    simp only [nums, List.map_append, h7, h8, h9]
    rfl
  have len11 : (xs ++ (ys ++ zs)).length = 11 := by
    have := congrArg List.length count
    simpa only [nums, List.length_map] using this.trans (show _ = 11 from rfl)
  refine SemBWP.step (shiftM_bwp (by omega) (by wlt) (by wlt) z ?_) ?_
  · intro x m
    rcases List.mem_append.1 m with m | m
    · have := hxs x m; omega
    · rcases List.mem_append.1 m with m | m
      · have := hys x m; omega
      · have := hzs x m; omega
  intro l _ _ _ ⟨_, hl, h10⟩
  rw [count] at h10
  have lenl : l.length = 11 := by
    have := congrArg List.length h10
    rw [shiftIn_length] at this
    simpa only [nums, List.length_map] using this.trans (show _ = 11 from rfl)
  have small : ∀ x ∈ nums V l, x < 65536 := by rw [h10]; exact shiftIn_bound (by decide) (countsOf_lt _ _ _)
  refine SemBWP.step (sumM_bwp (by wlt) (fun x m => hl x (List.mem_of_mem_tail m)) ?_ ?_) ?_
  · intro x m
    refine small x ?_
    rw [nums, List.map_tail] at m
    exact List.mem_of_mem_tail m
  · rw [z, List.length_tail, lenl]; decide
  intro sum _ _ _ ⟨_, _, h11⟩
  bfrag minM_bwp (by wlt) (by wlt) with least h12
  bstep still h13
  bstep first h14
  refine (SemBWP.of_semWP (wp_ltW (by wlt) (by wlt))).step ?_
  intro grace _ _ _ ⟨_, _, _, h15⟩
  bstep keep h16
  bstep m h17
  have at_ : ∀ i m, _ ≤ m → (l.getD i zero).id < m := fun i m le =>
    Nat.lt_of_lt_of_le (getD_lt (m := _) (fun x mx => hl x mx) (by omega) i) le
  have val : ∀ i, (V (l.getD i zero).id).toNat = (nums V l).getD i 0 := num_getD z
  have lt : ∀ i, (V (l.getD i zero).id).toNat < 65536 := fun i => by rw [val]; exact getD_small (by decide) small i
  have a₀ := at_ 0; have a₁ := at_ 1; have a₂ := at_ 2; have a₃ := at_ 3; have a₄ := at_ 4; have a₅ := at_ 5
  have a₆ := at_ 6; have a₇ := at_ 7; have a₈ := at_ 8; have a₉ := at_ 9; have a₁₀ := at_ 10
  have v₀ := val 0; have v₁ := val 1; have v₂ := val 2; have v₃ := val 3; have v₄ := val 4; have v₅ := val 5
  have v₆ := val 6; have v₇ := val 7; have v₈ := val 8; have v₉ := val 9; have v₁₀ := val 10
  have t₀ := lt 0; have t₁ := lt 1; have t₂ := lt 2; have t₃ := lt 3; have t₄ := lt 4; have t₅ := lt 5
  have t₆ := lt 6; have t₇ := lt 7; have t₈ := lt 8; have t₉ := lt 9; have t₁₀ := lt 10
  clear at_ val lt
  generalize l.getD 0 zero = q₀ at *
  generalize l.getD 1 zero = q₁ at *
  generalize l.getD 2 zero = q₂ at *
  generalize l.getD 3 zero = q₃ at *
  generalize l.getD 4 zero = q₄ at *
  generalize l.getD 5 zero = q₅ at *
  generalize l.getD 6 zero = q₆ at *
  generalize l.getD 7 zero = q₇ at *
  generalize l.getD 8 zero = q₈ at *
  generalize l.getD 9 zero = q₉ at *
  generalize l.getD 10 zero = q₁₀ at *
  refine (SemBWP.of_semWP (wp_addW (a₀ _ (by omega)) (by wlt))).step ?_
  intro x _ _ _ ⟨_, _, _, h18⟩
  bstep most h19
  bstep u h20
  refine SemBWP.step (pack4M_bwp (by wlt) (a₁ _ (by omega)) (a₂ _ (by omega)) (a₃ _ (by omega))) ?_
  intro a _ _ _ ⟨_, _, h21⟩
  refine SemBWP.step (pack4M_bwp (a₄ _ (by omega)) (a₅ _ (by omega)) (a₆ _ (by omega)) (a₇ _ (by omega))) ?_
  intro b _ _ _ ⟨_, _, h22⟩
  refine SemBWP.step (pack4M_bwp (a₈ _ (by omega)) (a₉ _ (by omega)) (a₁₀ _ (by omega)) (by wlt)) ?_
  intro c' _ _ _ ⟨_, _, h23⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, ⟨rfl, rfl⟩, ?_⟩
  have x₁ : (V x.id).toNat = (V q₀.id).toNat + 1 := by rw [h18, o]; exact add_word (show _ + 1 < _ by omega)
  have x₂ : (V x.id).toNat < 65536 := by rw [h19] at h20; exact h20
  have sh : ∀ y : Word, (y >>> (14 : UInt8).toNat).toNat = ssqParams.subWindow y.toNat := fun y => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have sub : (V d.id).toNat = ssqParams.subWindow (V slot.id).toNat - ssqParams.subWindow (V c.b.id).toNat := by
    rw [h6, h5, h4, sub_word (by
      rw [sh, sh]; exact Nat.div_le_div_right (Nat.le_of_lt later)), sh, sh]
  have moved : nums V l = advance (V d.id).toNat (countsOf (V w.a.id) (V w.b.id) (V w.c.id)) := by
    rw [h10, advance_shiftIn rfl]
  refine ⟨later, ?_, rfl, ep, pl, ?_, ?_⟩
  · show (V len.id).toNat = (V c.a.id).toNat + 1
    rw [h1, o]
    rw [h2, maskOf_getLsbD_zero, h1, o] at h3
    have ne : V c.a.id + 1#64 ≠ 0#64 := of_decide_eq_true h3
    have := (V c.a.id).isLt
    have : (V c.a.id + 1#64).toNat ≠ 0 := fun e => ne (BitVec.eq_of_toNat_eq e)
    rw [BitVec.toNat_add] at this ⊢
    change ((V c.a.id).toNat + 1) % 18446744073709551616 ≠ 0 at this
    change ((V c.a.id).toNat + 1) % 18446744073709551616 = _
    omega
  · show countsOf (V a.id) (V b.id) (V c'.id) = bump (advance _ (countsOf (V w.a.id) (V w.b.id) (V w.c.id)))
    rw [show ssqParams.subWindow (V slot.id).toNat - ssqParams.subWindow (DW.v V c).b.toNat = (V d.id).toNat from sub.symm, ← moved,
      eleven (show (nums V l).length = 11 by simp [nums, lenl]), ← v₀, ← v₁, ← v₂, ← v₃, ← v₄, ← v₅, ← v₆, ← v₇, ← v₈, ← v₉, ← v₁₀]
    obtain ⟨b₀, b₁, b₂, b₃⟩ := lanes_pack4 x₂ t₁ t₂ t₃
    obtain ⟨b₄, b₅, b₆, b₇⟩ := lanes_pack4 t₄ t₅ t₆ t₇
    obtain ⟨b₈, b₉, b₁₀, _⟩ := lanes_pack4 t₈ t₉ t₁₀ (show (V zero.id).toNat < 65536 by rw [z]; decide)
    simp only [countsOf, bump, h21, h22, h23, b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, x₁]
  · show (V m.id).toNat = _
    have total : (V sum.id).toNat = (advance (V d.id).toNat (countsOf (V w.a.id) (V w.b.id) (V w.c.id))).tail.sum := by
      rw [h11, z, ← moved, nums, nums, List.map_tail]; exact Nat.zero_add _
    dsimp only
    rw [show ssqParams.subWindow (V slot.id).toNat - ssqParams.subWindow (DW.v V c).b.toNat = (V d.id).toNat from sub.symm]
    rw [h16, h15, h14, h13, z, maskOf_or_maskOf, maskOf_getLsbD_zero, h5, sh] at h17
    have nz : V d.id = 0#64 ↔ (V d.id).toNat = 0 := by rw [← BitVec.toNat_inj]; exact Iff.rfl
    rw [h17]
    by_cases k : (V d.id).toNat = 0 ∨ ssqParams.subWindow (V slot.id).toNat < ssqParams.graceSubWindows + windowLen
    · rw [ite_eq_left k, ite_eq_left (by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, nz]; exact k)]
      rfl
    · rw [ite_eq_right k, ite_eq_right (by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, nz]; exact k), h12, total]
      rfl

end

#assert_std_axioms Ticks.stepDensity clockM_bwp

end PanZk.Zkvm.Samasika.Book
