-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldBodySound

/-!
## Terminal comparisons and the Q16 scan

The input to the scan is the table memory after sampling. The maximum below
uses the 32 packed sums, four complex pairs per sum. It does not assume that
the table was formed correctly. That is an obligation on the preceding code.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.ViewCall (HaltOk upd)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

variable {ctx : CallContext} {rank hidden : Nat} {w : World} {fns : Array EvmFn}
  {R : Except Fault Frame.Exit → Prop}

def terminalMatch (v : Nat → Nat) : Prop := v 17 = v 19 ∧ v 18 = v 20

theorem terminal_guard (hR : Rejects R) (P : (Nat → Nat) → Prop) :
    EvmHoare fns ctx rank hidden (St w P) (St w fun v => P v ∧ terminalMatch v) R
      pkfTerminalGuard := by
  refine guard_st hR (fun v => wz (weq (v 17) (v 19)) ||| wz (weq (v 18) (v 20))) ?_ ?_
  · intro v F _ h
    rw [← h 17 (by decide), ← h 18 (by decide), ← h 19 (by decide), ← h 20 (by decide)]
    rfl
  · intro v hp hc
    rw [Nat.or_eq_zero_iff, wz_weq, wz_weq, ite01_eq_zero, ite01_eq_zero] at hc
    exact ⟨hp, by simpa only [terminalMatch, not_not] using hc⟩

/-! ### Centering the biased components and squaring -/

def comp32 (x j k : Nat) := (x >>> (64*j+32*k)) &&& pkfMask32
def center (a : Nat) := (2^256 + a - pkfCosBias80) % 2^256
def distance (a : Nat) := if a < pkfCosBias80 then pkfCosBias80 - a else a - pkfCosBias80
def normPair (x j : Nat) := distance (comp32 x j 0) ^ 2 + distance (comp32 x j 1) ^ 2

private theorem comp_lt (x j k : Nat) : comp32 x j k < 2^32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : pkfMask32 < 2^32)

private theorem distance_le {a : Nat} (h : a < 2^32) : distance a ≤ 2^32 := by
  have : pkfCosBias80 < 2^32 := by decide
  unfold distance; split <;> omega

private theorem dist_sq_bound {a : Nat} (h : a < 2^32) : distance a ^ 2 ≤ 2^64 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul (distance_le h) (distance_le h)) (by decide)

private theorem center_square {a : Nat} (h : a < 2^32) :
    wmul (center a) (center a) = distance a ^ 2 := by
  have hb : pkfCosBias80 < 2^32 := by decide
  have small : wmul (distance a) (distance a) = distance a ^ 2 := by
    rw [wmul, ← Nat.pow_two, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (dist_sq_bound h) (by decide))]
  rw [← small]
  by_cases e : a < pkfCosBias80
  · have s : center a + distance a = 2^256 := by unfold center distance; rw [ite_eq_left e]; omega
    have h1 : (center a * center a + center a * distance a) % 2^256 = 0 := by
      rw [← Nat.mul_add, s, Nat.mul_mod_left]
    have h2 : (center a * distance a + distance a * distance a) % 2^256 = 0 := by
      rw [← Nat.add_mul, s, Nat.mul_mod_right]
    rw [Nat.add_mod] at h1 h2
    unfold wmul
    omega
  · have eq : center a = distance a := by unfold center distance; rw [ite_eq_right e]; omega
    rw [eq]

theorem pair_exact (x j : Nat) :
    wadd (wmul (center (comp32 x j 0)) (center (comp32 x j 0)))
      (wmul (center (comp32 x j 1)) (center (comp32 x j 1))) = normPair x j := by
  rw [center_square (comp_lt _ _ _), center_square (comp_lt _ _ _)]
  exact wadd_small (Nat.lt_of_le_of_lt (Nat.add_le_add
    (dist_sq_bound (comp_lt _ _ _)) (dist_sq_bound (comp_lt _ _ _))) (by decide))

/-! ### Preserving the tables while writing registers -/

private abbrev Mem := Nat → UInt8
private def SameHigh (T F : Mem) : Prop := ∀ a, 0x600 ≤ a → F a = T a

private def Scan (w : World) (T : Mem) (P : (Nat → Nat) → Prop) (s : Frame.State) :=
  ∃ v F, P v ∧ Vars F v ∧ SameHigh T F ∧ Line w F [] s

variable {T : Mem} {P Q : (Nat → Nat) → Prop}

private theorem scan_stable (w : World) (T : Mem) (P : (Nat → Nat) → Prop) :
    Stable (Scan w T P) := fun _ _ ⟨v,F,p,h,u,l⟩ k e =>
  ⟨v,F,p,h,u,line_stable w F [] _ _ l k e⟩

private theorem scan_set (hR : HaltOk R) {i : Nat} (hi : i < 48) {e : EvmStmt}
    (x : (Nat → Nat) → Nat)
    (hx : ∀ v F, P v → Vars F v → x v < 2^256)
    (he : ∀ v F, P v → Vars F v → SameHigh T F → prun ctx.calldata e (F, []) = some (F,[x v]))
    (hq : ∀ v, P v → Q (setv v i (x v))) :
    EvmHoare fns ctx rank hidden (Scan w T P) (Scan w T Q) R (setVar i e) := by
  intro s ⟨v,F,hp,hv,ht,hs⟩
  have step : prun ctx.calldata (setVar i e) (F,[]) =
      some (upd F (32*i) (word (x v)),[]) := by
    simp only [setVar, mstore, seqList, prun, he v F hp hv ht, Option.bind_some, prun_pushNat, varAddr]
    rw [Nat.mod_eq_of_lt (show 32*i < 2^256 by omega)]
    rfl
  have keep : SameHigh T (upd F (32*i) (word (x v))) := by
    intro a ha
    rw [upd_apart _ _ _ (.inr (by rw [word_length]; omega)), ht _ ha]
  exact hoare_weaken (fun _ h => h)
    (fun _ h => ⟨_,_,hq v hp,hv.set hi (hx v F hp hv),keep,h⟩)
    (fun _ h => h) (prun_sound hR _ step) s hs

private theorem scan_cond (hR : HaltOk R) {e : EvmStmt} (c : (Nat → Nat) → Nat)
    (he : ∀ v F, P v → Vars F v → prun ctx.calldata e (F,[]) = some (F,[c v])) :
    EvmHoare fns ctx rank hidden (Scan w T P)
      (Branch (Scan w T fun v => P v ∧ c v ≠ 0) (Scan w T fun v => P v ∧ c v = 0)) R e := by
  intro s ⟨v,F,hp,hv,ht,hs⟩
  exact hoare_weaken (fun _ h => h) (fun _ h => branch_line
    (fun n _ l => ⟨v,F,⟨hp,n⟩,hv,ht,l⟩) (fun z _ l => ⟨v,F,⟨hp,z⟩,hv,ht,l⟩) h)
    (fun _ h => h) (prun_sound hR _ (he v F hp hv)) s hs

private theorem scan_imp (h : ∀ v, P v → Q v) (s : Frame.State) :
    Scan w T P s → Scan w T Q s :=
  fun ⟨v,F,hp,hv,ht,hs⟩ => ⟨v,F,h v hp,hv,ht,hs⟩

/-- The original flag and all preceding comparisons must have passed. -/
private def Tested (x freq : Nat) (ok : Prop) (v : Nat → Nat) :=
  v 30 = x ∧ v 29 = freq ∧ (v 45 = 0 ∨ v 45 = 1) ∧ (v 45 ≠ 0 → ok)

private theorem pair_guard_prun (cd : Bytes) (v : Nat → Nat) (F : Mem) (hv : Vars F v) :
    prun cd (eGt (eAdd (eMul (getVar 36) (getVar 36)) (eMul (getVar 37) (getVar 37)))
      (pushNat pkfOp18MaxSq)) (F,[]) =
    some (F,[wgt (wadd (wmul (v 36) (v 36)) (wmul (v 37) (v 37))) pkfOp18MaxSq]) := by
  rw [← hv 36 (by decide), ← hv 37 (by decide)]
  simp only [eGt, binOp, seqList, prun, prun_pushNat, Option.bind_some]
  rw [Nat.mod_eq_of_lt (show pkfOp18MaxSq < 2^256 by decide)]
  rfl

private theorem pair_check (hR : HaltOk R) {x freq : Nat} {ok : Prop} (j : Nat) (hj : j < 4) :
    EvmHoare fns ctx rank hidden (Scan w T (Tested x freq ok))
      (Scan w T (Tested x freq (ok ∧ normPair x j ≤ pkfOp18MaxSq))) R (checkSpectral j) := by
  have jj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  let r := center (comp32 x j 0)
  let i := center (comp32 x j 1)
  unfold checkSpectral
  refine hoare_cons (scan_set (Q := fun v => Tested x freq ok v ∧ v 36 = r)
    hR (by decide) (fun _ => r) (fun _ _ _ _ => Nat.mod_lt _ (by decide)) ?_
    (fun v h => ⟨by simpa only [Tested, setv, Nat.reduceEqDiff, ↓reduceIte] using h, setv_same _ _ _⟩)) ?_
  · intro v F h hv _
    change _ = some (F,[center (comp32 x j 0)])
    rw [← h.1, ← hv 30 (by decide)]
    rcases jj with rfl|rfl|rfl|rfl <;> rfl
  refine hoare_cons (scan_set (Q := fun v => Tested x freq ok v ∧ v 36 = r ∧ v 37 = i)
    hR (by decide) (fun _ => i) (fun _ _ _ _ => Nat.mod_lt _ (by decide)) ?_
    (fun v h => ⟨by simpa only [Tested, setv, Nat.reduceEqDiff, ↓reduceIte] using h.1,
      by rw [setv_ne _ _ (by decide)]; exact h.2, setv_same _ _ _⟩)) ?_
  · intro v F h hv _
    change _ = some (F,[center (comp32 x j 1)])
    rw [← h.1.1, ← hv 30 (by decide)]
    rcases jj with rfl|rfl|rfl|rfl <;> rfl
  refine hoare_seq (scan_cond hR
    (fun v => wgt (wadd (wmul (v 36) (v 36)) (wmul (v 37) (v 37))) pkfOp18MaxSq)
    (fun v F _ hv => pair_guard_prun _ v F hv)) ?_
  refine hoare_if hR (scan_stable _ _ _) ?_ (Tactics.hoare_skip (scan_imp ?_))
  · refine scan_set hR (by decide) (fun _ => 0) (fun _ _ _ _ => by decide)
      (fun _ _ _ _ _ => rfl) ?_
    intro v h
    exact ⟨h.1.1.1,h.1.1.2.1,Or.inl rfl,fun hn => False.elim (hn rfl)⟩
  · intro v ⟨⟨h,h36,h37⟩,hc⟩
    rw [h36,h37, show wadd (wmul r r) (wmul i i) = normPair x j from pair_exact x j,
        wgt_eq, ite01_eq_zero] at hc
    exact ⟨h.1,h.2.1,h.2.2.1,fun hn => ⟨h.2.2.2 hn,Nat.le_of_not_lt hc⟩⟩

/-! ### Five blocks of sixteen table lookups -/

def freqWord (i : Nat) := 32 + 128*i
def itemPtr (b : Nat) := memChalItems + 512*b

def rootTerm (T : Nat → UInt8) (ptr freq j : Nat) : Nat :=
  let pos := val T (wadd ptr (32*j))
  val T (wadd memCosSin (wmul pos freq &&& (511*32)))

def packedBlock (T : Nat → UInt8) (ptr freq acc : Nat) :=
  (List.range 16).foldl (fun a j => wadd a (rootTerm T ptr freq j)) acc

def packedSum (T : Nat → UInt8) (i : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => packedBlock T (itemPtr b) (freqWord i) (packedSum T i b)

private theorem high_val {F : Mem} (ht : SameHigh T F) {a : Nat} (ha : 0x600 ≤ a) :
    val F a = val T a := val_congr fun k hk _ => ht k (by omega)

private theorem term_high {F : Mem} (ht : SameHigh T F) {b : Nat} (hb : b < 5)
    (freq j : Nat) (hj : j < 16) :
    rootTerm F (itemPtr b) freq j = rootTerm T (itemPtr b) freq j := by
  have hp : 0x600 ≤ wadd (itemPtr b) (32*j) := by
    rw [itemPtr, show memChalItems = 0xbac0 by decide, wadd_small (by omega)]
    omega
  have hm (a : Nat) : 0x600 ≤ wadd memCosSin (a &&& (511*32)) := by
    have h : a &&& (511*32) ≤ 511*32 := Nat.and_le_right
    rw [show memCosSin = 0xd500 by decide, wadd_small (by omega)]
    omega
  unfold rootTerm
  rw [high_val ht hp]
  exact high_val ht (hm _)

private theorem block_high {F : Mem} (ht : SameHigh T F) {b : Nat} (hb : b < 5)
    (freq acc : Nat) :
    packedBlock F (itemPtr b) freq acc = packedBlock T (itemPtr b) freq acc := by
  suffices h : ∀ l : List Nat, (∀ j ∈ l, j < 16) → ∀ a,
      l.foldl (fun t j => wadd t (rootTerm F (itemPtr b) freq j)) a =
      l.foldl (fun t j => wadd t (rootTerm T (itemPtr b) freq j)) a from
    h _ (fun j hj => List.mem_range.mp hj) acc
  intro l
  induction l with
  | nil => intros; rfl
  | cons j l ih =>
    intro hl a
    rw [List.foldl_cons, List.foldl_cons, term_high ht hb _ j (hl _ List.mem_cons_self)]
    exact ih (fun k hk => hl _ (List.mem_cons_of_mem _ hk)) _

private theorem block_prun (cd : Bytes) (F : Mem) (v : Nat → Nat) (hv : Vars F v) :
    prun cd spectralBlock (F,[]) =
    some (upd F (32*30) (word (packedBlock F (v 31) (v 29) (v 30))),[]) := by
  rw [← hv 31 (by decide), ← hv 29 (by decide), ← hv 30 (by decide)]
  rfl

private theorem block_lt (F : Mem) (ptr freq acc : Nat) (ha : acc < 2^256) :
    packedBlock F ptr freq acc < 2^256 := by
  unfold packedBlock
  generalize List.range 16 = l
  induction l generalizing acc with
  | nil => exact ha
  | cons j l ih => exact ih _ (Nat.mod_lt _ (by decide))

private def BlockInv (T : Mem) (i : Nat) (ok : Prop) (v : Nat → Nat) : Prop :=
  ∃ b, b ≤ 5 ∧ v 31 = itemPtr b ∧ Tested (packedSum T i b) (freqWord i) ok v

private theorem next_block_inv {v : Nat → Nat} {old : Nat} {ok : Prop} {i b : Nat} {x : Nat}
    (hb : b < 5) (hp : v 31 = itemPtr b) (h : Tested old (freqWord i) ok v) :
    b < 5 ∧ setv v 30 x 31 = itemPtr b ∧ Tested x (freqWord i) ok (setv v 30 x) := by
  refine ⟨hb, (setv_ne _ _ (by decide)).trans hp, setv_same _ _ _, ?_⟩
  rw [setv_ne _ _ (by decide : 29 ≠ 30), setv_ne _ _ (by decide : 45 ≠ 30)]
  exact h.2

private theorem block_step (hR : HaltOk R) {i : Nat} {ok : Prop} :
    EvmHoare fns ctx rank hidden
      (Scan w T fun v => BlockInv T i ok v ∧ wlt (v 31) (memChalItems + 80*32) ≠ 0)
      (Scan w T (BlockInv T i ok)) R
      (seqList [spectralBlock, setVar 31 (eAdd (getVar 31) (pushNat 512))]) := by
  let After := fun v : Nat → Nat => ∃ b, b < 5 ∧ v 31 = itemPtr b ∧
    Tested (packedSum T i (b+1)) (freqWord i) ok v
  refine hoare_seq (M := Scan w T After) ?_ ?_
  · intro s ⟨v,F,⟨⟨b,_,hp,h⟩,hc⟩,hv,ht,hs⟩
    rw [wlt_eq,ite01_ne_zero,hp,itemPtr] at hc
    have hb : b < 5 := by omega
    have run := block_prun ctx.calldata F v hv
    have small := block_lt F (v 31) (v 29) (v 30) (hv.lt (by decide))
    rw [hp,h.1,h.2.1,block_high ht hb,← packedSum] at run small
    have keep (x : Nat) : SameHigh T (upd F (32*30) (word x)) := by
      intro a ha
      rw [upd_apart _ _ _ (.inr (by rw [word_length]; omega)), ht _ ha]
    have post (x : Nat) (hx : x < 2^256) (ex : x = packedSum T i (b+1)) :
        ∀ t, Line w (upd F (32*30) (word x)) [] t → Scan w T After t := by
      intro t ht'
      refine ⟨setv v 30 x,_,?_,hv.set (by decide) hx,keep _,ht'⟩
      subst x
      exact ⟨b,next_block_inv hb hp h⟩
    exact hoare_weaken (fun _ t => t) (post _ small rfl)
      (fun _ t => t) (prun_sound hR _ run) s hs
  · refine scan_set hR (by decide) (fun v => wadd (v 31) 512)
      (fun _ _ _ _ => Nat.mod_lt _ (by decide))
      (fun v F _ hv _ => by rw [← hv 31 (by decide)]; rfl) ?_
    intro v ⟨b,hb,hp,h⟩
    refine ⟨b+1,hb,?_,h⟩
    rw [setv_same,hp,itemPtr,itemPtr,show memChalItems = 0xbac0 by decide,wadd_small (by omega)]
    omega

private theorem block_loop (hR : Rejects R) {i : Nat} {ok : Prop} :
    EvmHoare fns ctx rank hidden (Scan w T (BlockInv T i ok))
      (Scan w T (Tested (packedSum T i 5) (freqWord i) ok)) R
      (whileDo (eLt (getVar 31) (pushNat (memChalItems+80*32)))
        (seqList [spectralBlock, setVar 31 (eAdd (getVar 31) (pushNat 512))])) := by
  refine hoare_weaken (fun _ h => h) (scan_imp ?_) (fun _ h => h)
    (hoare_while hR.halt hR.err (scan_stable w T _)
      (scan_cond hR.halt (fun v => wlt (v 31) (memChalItems + 80*32))
        (fun v F _ hv => by rw [← hv 31 (by decide)]; rfl))
      (block_step hR.halt))
  intro v ⟨⟨b,hb,hp,h⟩,hc⟩
  rw [wlt_eq,ite01_eq_zero,hp,itemPtr] at hc
  exact (show b = 5 by omega) ▸ h

/-- Maximum over the four simultaneous tests in one packed accumulator. -/
def quadMax (x : Nat) := max (max (normPair x 0) (normPair x 1))
    (max (normPair x 2) (normPair x 3))

def spectralMax (T : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | i+1 => max (spectralMax T i) (quadMax (packedSum T i 5))

private theorem quad_check (hR : HaltOk R) {i : Nat} :
    EvmHoare fns ctx rank hidden
      (Scan w T (Tested (packedSum T i 5) (freqWord i) (spectralMax T i ≤ pkfOp18MaxSq)))
      (Scan w T (Tested (packedSum T i 5) (freqWord i) (spectralMax T (i+1) ≤ pkfOp18MaxSq)))
      R pkfCheckQuad := by
  unfold pkfCheckQuad
  refine hoare_cons (pair_check hR 0 (by decide)) ?_
  refine hoare_cons (pair_check hR 1 (by decide)) ?_
  refine hoare_cons (pair_check hR 2 (by decide)) ?_
  refine hoare_weaken (fun _ h => h) (scan_imp ?_) (fun _ h => h) (pair_check hR 3 (by decide))
  intro v h
  refine ⟨h.1,h.2.1,h.2.2.1,fun hn => ?_⟩
  obtain ⟨⟨⟨⟨prev,h0⟩,h1⟩,h2⟩,h3⟩ := h.2.2.2 hn
  rw [spectralMax,quadMax]
  exact Nat.max_le.mpr ⟨prev, Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h0,h1⟩, Nat.max_le.mpr ⟨h2,h3⟩⟩⟩

private def Outer (T : Mem) (v : Nat → Nat) : Prop :=
  ∃ i, i ≤ 32 ∧ v 29 = freqWord i ∧ (v 45 = 0 ∨ v 45 = 1) ∧
    (v 45 ≠ 0 → spectralMax T i ≤ pkfOp18MaxSq)

private def scanCond (v : Nat → Nat) := v 45 &&& wlt (v 29) (128*32)

private theorem scan_step (hR : Rejects R) :
    EvmHoare fns ctx rank hidden (Scan w T fun v => Outer T v ∧ scanCond v ≠ 0)
      (Scan w T (Outer T)) R (seqList [
        setVar 30 (pushNat 0),
        setVar 31 (pushNat memChalItems),
        whileDo (eLt (getVar 31) (pushNat (memChalItems + 80*32))) (seqList [
          spectralBlock, setVar 31 (eAdd (getVar 31) (pushNat (16*32)))]),
        pkfCheckQuad, setVar 29 (eAdd (getVar 29) (pushNat (4*32)))] ) := by
  intro s ⟨v,F,⟨⟨i,_,hf,hflag,hok⟩,hc⟩,hv,ht,hs⟩
  have hi : i < 32 := by
    unfold scanCond wlt at hc
    split at hc
    · unfold freqWord at hf; omega
    · simp at hc
  let good := spectralMax T i ≤ pkfOp18MaxSq
  refine hoare_seq (prun_sound (w := w) hR.halt (setVar 30 (pushNat 0))
    (F := F) (st := []) (σ := (upd F (32*30) (word 0),[])) rfl) ?_ s hs
  let G := upd F (32*30) (word 0)
  have start : ∀ t, Line w G [] t → Scan w T (Tested 0 (freqWord i) good) t := by
    intro t h
    refine ⟨setv v 30 0,G,⟨rfl,hf,hflag,hok⟩,hv.set (by decide) (by decide),?_,h⟩
    intro a ha
    unfold G
    rw [upd_apart _ _ _ (.inr (by rw [word_length]; omega)), ht _ ha]
  refine hoare_weaken start (fun _ h => h) (fun _ h => h) ?_
  refine hoare_cons (scan_set (Q := BlockInv T i good) hR.halt (by decide)
    (fun _ => memChalItems) (fun _ _ _ _ => by decide) (fun _ _ _ _ _ => rfl)
    (fun z h => ⟨0,by decide,rfl,h⟩)) ?_
  refine hoare_cons (block_loop hR) ?_
  refine hoare_cons (quad_check hR.halt) ?_
  refine scan_set hR.halt (by decide) (fun z => wadd (z 29) 128)
    (fun _ _ _ _ => Nat.mod_lt _ (by decide))
    (fun z _ _ hz _ => by rw [← hz 29 (by decide)]; rfl) ?_
  intro z h
  refine ⟨i+1,hi,?_,h.2.2⟩
  rw [setv_same,h.2.1,freqWord,freqWord,wadd_small (by omega)]
  omega

/-- All 128 pairs of table sums are below the limit if the flag survives.
    The conclusion uses natural squares and a maximum over all 32 quads,
    even though the bytecode can stop scanning as soon as the flag is zero. -/
theorem spectral_scan (hR : Rejects R) (T : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w T [])
      (St w fun v => v 45 ≠ 0 → spectralMax T 32 ≤ pkfOp18MaxSq) R pkfSpectralScan := by
  let start := fun i => val T (32*i)
  refine hoare_weaken (P := Scan w T fun _ => True)
    (fun s h => ⟨start,T,trivial,fun _ _ => rfl,fun _ _ => rfl,h⟩) (fun _ h => h) (fun _ h => h) ?_
  unfold pkfSpectralScan
  refine hoare_cons (scan_set (Q := fun v => v 45 = 1) hR.halt (by decide)
    (fun _ => 1) (fun _ _ _ _ => by decide) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)) ?_
  refine hoare_cons (scan_set (Q := Outer T) hR.halt (by decide)
    (fun _ => 32) (fun _ _ _ _ => by decide) (fun _ _ _ _ _ => rfl)
    (fun _ h => ⟨0,by decide,rfl,Or.inr h,fun _ => Nat.zero_le _⟩)) ?_
  refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h)
    (hoare_while hR.halt hR.err (scan_stable w T _)
      (scan_cond hR.halt scanCond (fun v F _ hv => by
        unfold scanCond; rw [← hv 45 (by decide), ← hv 29 (by decide)]; rfl))
      (scan_step hR))
  intro s ⟨v,F,⟨⟨i,hi,hf,hflag,hok⟩,hc⟩,hv,_,hs⟩
  refine ⟨v,?_,F,hv,hs⟩
  intro hn
  have one := hflag.resolve_left hn
  have he : i = 32 := by
    unfold scanCond wlt at hc
    rw [one,hf,freqWord] at hc
    split at hc
    · contradiction
    · omega
  exact he ▸ hok hn

/-- Even an arbitrary 256-bit table item selects a single aligned row.
    The product's truncation does not affect the nine index bits. -/
theorem phaseOffset (p i : Nat) :
    (wmul p (freqWord i) &&& (511*32)) = 32 * ((p * (4*i+1)) % 512) := by
  have mask (x : Nat) : (x % 2^256) &&& (511*32) = x &&& (511*32) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_mod_two_pow]
    by_cases h : j < 256
    · simp [h]
    · have hb : 511*32 < 2^j := Nat.lt_of_lt_of_le (by decide : 511*32 < 2^256)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hb]
  have e : freqWord i = (4*i+1)*32 := by unfold freqWord; omega
  rw [wmul,mask,e,← Nat.mul_assoc]
  have sh (x : Nat) : x * 32 = x <<< 5 := by rw [Nat.shiftLeft_eq]
  rw [sh, sh 511, ← Nat.shiftLeft_and_distrib, show (511 : Nat) = 2^9-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,Nat.mul_comm]

theorem rootTerm_eq (T : Nat → UInt8) (i b j : Nat) (hb : b < 5) (hj : j < 16) :
    rootTerm T (itemPtr b) (freqWord i) j =
      val T (memCosSin + 32*((val T (memChalItems + 32*(16*b+j)) * (4*i+1)) % 512)) := by
  have e : wadd (itemPtr b) (32*j) = memChalItems + 32*(16*b+j) := by
    rw [itemPtr,show memChalItems = 0xbac0 by decide,wadd_small (by omega)]
    omega
  dsimp only [rootTerm]
  rw [phaseOffset,e,wadd_small (by rw [show memCosSin = 0xd500 by decide]; omega)]

/-- A zero packed sum has two negative centered coordinates. -/
#tooth pkf_zero_quad_rejected : pkfOp18MaxSq < normPair 0 0 := by decide

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.terminal_guard
  Dreggference.Evm.PikkuFoldSeam.pair_exact
  Dreggference.Evm.PikkuFoldSeam.pair_check
  Dreggference.Evm.PikkuFoldSeam.block_prun
  Dreggference.Evm.PikkuFoldSeam.block_loop
  Dreggference.Evm.PikkuFoldSeam.spectral_scan
  Dreggference.Evm.PikkuFoldSeam.phaseOffset
  Dreggference.Evm.PikkuFoldSeam.rootTerm_eq
  Dreggference.Evm.PikkuFoldSeam.pkf_zero_quad_rejected
