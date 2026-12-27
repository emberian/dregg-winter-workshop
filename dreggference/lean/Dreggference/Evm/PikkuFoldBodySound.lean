-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldWords
import Dsig.Tooth

/-!
## PikkuFold receipt checks on compiled code

The commitment loop advances by 49 bytes and checks eight limbs per pass.
The JL loop advances by eight entries, with the inner sum in natural numbers.
All exits are interpreted by the same partial-correctness predicate as the header.
-/

namespace Dreggference.Evm.PikkuFoldSeam
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.ViewCall (HaltOk upd)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16384

variable {ctx : CallContext} {rank hidden : Nat} {w : World}
  {R : Except Fault Frame.Exit → Prop}

private abbrev Hoare (ctx : CallContext) (rank hidden : Nat) :=
  EvmHoare pikkuFoldVerifierProg.fns ctx rank hidden

private theorem call_exact (hR : HaltOk R) {i : Nat} {fn : EvmFn} (hi : i < rank)
    (hf : pikkuFoldVerifierProg.fns[i]? = some fn) {v v' : Nat → Nat}
    (h : ∀ d, Hoare ctx i d (Rel w v) (Rel w v') R fn.body) :
    Hoare ctx rank hidden (Rel w v) (Rel w v') R (.callFn i) := by
  intro s ⟨F, hv, hs⟩
  exact hoare_callFn_ex (Pg := fun G => Vars G v') hR hi hf
    (fun d => hoare_weaken (fun _ ht => ⟨F, hv, ht⟩) (fun _ ht => ht) (fun _ ht => ht)
      (h d)) s hs

/-- The actual DUP1/SWAP1 cascade, under an arbitrary hidden return stack. -/
theorem bswap256_call (hR : HaltOk R) (hr : 10 < rank) (v : Nat → Nat) :
    Hoare ctx rank hidden (Rel w v) (Rel w (setv v 43 (bswap256 (v 42)))) R (.callFn 10) := by
  refine call_exact (fn := pkfFnBswap256) hR hr rfl fun d => ?_
  unfold pkfFnBswap256
  dsimp only
  refine set_spec hR (by decide) (bswap256_lt _) ?_
  intro F hv
  rw [← hv 42 (by decide)]
  rfl

def window (cd : Bytes) (p j : Nat) := bswap256 (cdw cd (p + 24*j))
def canonical8 (cd : Bytes) (p : Nat) : Prop :=
  canonical4 (window cd p 0) 0 ∧ canonical4 (window cd p 1) 1

def cmStart (cd : Bytes) := pkfBase cd + 32

def cmCanonical (cd : Bytes) (k : Nat) : Prop :=
  ∀ i, i < 32*k → canonical8 cd (cmStart cd + 49*i)

private def halfVars (cd : Bytes) (v : Nat → Nat) (j : Nat) :=
  let x := cdw cd (v 32 + 24*j)
  setv (setv (setv v 42 x) 43 (bswap256 x)) (46+j) (lanes (bswap256 x) j)

private def halfCode (j : Nat) : EvmStmt :=
  let lane (i : Nat) := eAnd (eShr (getVar 43) (pushNat (4*j+49*i))) (pushNat pkfQ49Mask)
  seqList [
    setVar 42 (eCalldataLoad (eAdd (getVar 32) (pushNat (24*j)))),
    .callFn 10,
    setVar (46+j) (ePack4 (lane 0) (lane 1) (lane 2) (lane 3))]

private theorem half_spec (hR : HaltOk R) (v : Nat → Nat) (j : Nat)
    (hj : j < 2) (hp : v 32 + 24 < 2^256) :
    Hoare ctx 11 hidden (Rel w v) (Rel w (halfVars ctx.calldata v j)) R (halfCode j) := by
  have h : j = 0 ∨ j = 1 := by omega
  unfold halfCode halfVars
  dsimp only
  refine hoare_cons (set_spec hR (by decide) (cdw_lt ctx.calldata (v 32 + 24*j)) ?_) ?_
  · intro F hv
    rw [← wadd_small (show v 32 + 24*j < 2^256 by omega), ← hv 32 (by decide)]
    rcases h with rfl | rfl <;> rfl
  refine hoare_cons (bswap256_call hR (by decide) _) ?_
  refine set_spec hR (by omega) (lanes_lt _ _) ?_
  intro F hv
  have e := hv 43 (by decide)
  rw [setv_same, setv_same] at e
  rw [← e, lanes_eq]
  rcases h with rfl | rfl <;> rfl

private def carryTest (a b : Nat) :=
  wz ((wadd a swarC49_4 ||| wadd b swarC49_4) &&& swarBit49_4)

private def unpackVars (cd : Bytes) (v : Nat → Nat) :=
  let u := halfVars cd (halfVars cd v 0) 1
  setv u 45 (carryTest (u 46) (u 47))

theorem unpack_call (hR : HaltOk R) (hr : 11 < rank) (v : Nat → Nat)
    (hp : v 32 + 24 < 2^256) :
    Hoare ctx rank hidden (Rel w v) (Rel w (unpackVars ctx.calldata v)) R (.callFn 11) := by
  refine call_exact (fn := pkfFnUnpackK8) hR hr rfl fun d => ?_
  let u := halfVars ctx.calldata v 0
  let z := halfVars ctx.calldata u 1
  refine hoare_seq (half_spec hR v 0 (by decide) hp) ?_
  refine hoare_seq (half_spec hR u 1 (by decide) hp) ?_
  have ht : carryTest (z 46) (z 47) < 2^256 := by unfold carryTest wz; split <;> decide
  refine set_spec hR (by decide) ht ?_
  intro F hv
  rw [← hv 46 (by decide), ← hv 47 (by decide)]
  rfl

private theorem half_out (cd : Bytes) (v : Nat → Nat) (j : Nat) :
    halfVars cd v j (46+j) = lanes (window cd (v 32) j) j := by
  unfold halfVars window
  exact setv_same _ _ _

private theorem half_keep (cd : Bytes) (v : Nat → Nat) (j i : Nat)
    (ha : i ≠ 42) (hb : i ≠ 43) (hc : i ≠ 46+j) : halfVars cd v j i = v i := by
  unfold halfVars
  rw [setv_ne _ _ hc, setv_ne _ _ hb, setv_ne _ _ ha]

private theorem unpack_flag (cd : Bytes) (v : Nat → Nat) :
    unpackVars cd v 45 = carryTest (lanes (window cd (v 32) 0) 0)
      (lanes (window cd (v 32) 1) 1) := by
  unfold unpackVars
  rw [setv_same, half_keep _ _ 1 46 (by decide) (by decide) (by decide),
    show 47 = 46+1 by decide, half_out cd (halfVars cd v 0) 1,
    half_keep cd v 0 32 (by decide) (by decide) (by decide)]
  exact congrArg (fun x => carryTest x (lanes (window cd (v 32) 1) 1)) (half_out cd v 0)

theorem unpack_ok (cd : Bytes) (v : Nat → Nat) :
    unpackVars cd v 45 ≠ 0 ↔ canonical8 cd (v 32) := by
  rw [unpack_flag, carryTest, wz_eq, ite01_ne_zero, carries_exact]
  rfl

/-- Registers preserved by both range checks. -/
def Inputs (cd : Bytes) (k : Nat) (v : Nat → Nat) :=
  HK cd k v ∧ v 26 = cdw cd (pkfHdr cd k + 20)

variable {cd : Bytes} {k : Nat}

private def CmLoop (cd : Bytes) (k : Nat) (v : Nat → Nat) :=
  Inputs cd k v ∧ ∃ n, n ≤ 32*k ∧ v 22 = cmStart cd + 49*n ∧
    ∀ i, i < n → canonical8 cd (cmStart cd + 49*i)

private theorem hdr_small (h : HeaderOk cd k) : pkfHdr cd k < 2^32 := by
  have := h.1.2.2.2.2.2.1
  have := h.1.2.1
  unfold pkfHdr pkfBase; omega

private theorem keep_inputs {v u : Nat → Nat} (h : Inputs cd k v)
    (eq : ∀ i, i < 32 → u i = v i) : Inputs cd k u := by
  unfold Inputs HK
  rw [eq 1 (by decide), eq 2 (by decide), eq 3 (by decide), eq 5 (by decide),
      eq 6 (by decide), eq 7 (by decide), eq 8 (by decide), eq 9 (by decide),
      eq 10 (by decide), eq 24 (by decide), eq 26 (by decide)]
  exact h

private theorem unpack_keep (cd : Bytes) (v : Nat → Nat) (i : Nat) (hi : i < 32) :
    unpackVars cd v i = v i := by
  unfold unpackVars
  rw [setv_ne _ _ (show i ≠ 45 by omega),
    half_keep _ _ 1 i (by omega) (by omega) (by omega),
    half_keep _ _ 0 i (by omega) (by omega) (by omega)]

private def AtRecord (cd : Bytes) (k : Nat) (v : Nat → Nat) :=
  Inputs cd k v ∧ ∃ n, n < 32*k ∧ v 22 = cmStart cd + 49*n ∧
    ∀ i, i < n → canonical8 cd (cmStart cd + 49*i)

private theorem record_call (hR : HaltOk R) (hr : 11 < rank) (head : HeaderOk ctx.calldata k) :
    Hoare ctx rank hidden (St w fun v => AtRecord ctx.calldata k v ∧ v 32 = v 22)
      (St w fun v => AtRecord ctx.calldata k v ∧ (v 45 ≠ 0 ↔ canonical8 ctx.calldata (v 22)))
      R (.callFn 11) := by
  intro s ⟨v,⟨⟨hin,n,hn,h22,hprev⟩,h32⟩,hv⟩
  have bound := hdr_small head
  unfold pkfHdr at bound
  unfold cmStart at h22
  have hp : v 32 + 24 < 2^256 := by omega
  have eq := unpack_keep ctx.calldata v
  have e := eq 22 (by decide)
  refine hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ?_, ht⟩) (fun _ h => h)
    (unpack_call hR hr v hp) s hv
  exact ⟨⟨keep_inputs hin eq, n, hn, e.trans h22, hprev⟩, by rw [e, ← h32]; exact unpack_ok _ _⟩

private theorem cm_step (hR : Rejects R) (hr : 11 < rank) (head : HeaderOk ctx.calldata k) :
    Hoare ctx rank hidden (St w fun v => CmLoop ctx.calldata k v ∧ wlt (v 22) (v 10) ≠ 0)
      (St w (CmLoop ctx.calldata k)) R
      (seqList [setVar 32 (getVar 22), .callFn 11,
        whenDo (eIsZero (getVar 45)) pkfReturnFalse,
        setVar 22 (eAdd (getVar 22) (pushNat 49))]) := by
  refine hoare_cons (set_stv (Q := fun v => AtRecord ctx.calldata k v ∧ v 32 = v 22)
    hR.halt (by decide) (fun v => v 22) (fun v F _ hv => hv.lt (by decide))
    (fun v F _ hv => by rw [← hv 22 (by decide)]; rfl) ?_) ?_
  · intro v ⟨⟨hin,n,_,hn,hprior⟩,hc⟩
    rw [wlt_eq, ite01_ne_zero, hin.1.2.2.2.2.2.2.1, pkfHdr] at hc
    unfold cmStart at hn
    exact ⟨⟨hin,n,by omega,hn,hprior⟩,rfl⟩
  refine hoare_cons (record_call hR.halt hr head) ?_
  refine hoare_cons (guard_st (Q := fun v => AtRecord ctx.calldata k v ∧ canonical8 ctx.calldata (v 22))
    hR (fun v => wz (v 45)) (fun v F _ hv => by rw [← hv 45 (by decide)]; rfl)
    (fun v h ok => ⟨h.1,h.2.mp (by rwa [wz_eq, ite01_eq_zero] at ok)⟩)) ?_
  refine set_st hR.halt (by decide) (fun v => wadd (v 22) 49)
    (fun _ _ => Nat.mod_lt _ (by decide)) (fun v F _ hv => by rw [← hv 22 (by decide)]; rfl) ?_
  intro v ⟨⟨hin,n,hn,h22,prior⟩,good⟩
  refine ⟨hin,n+1,hn,?_,?_⟩
  · have := hdr_small head
    unfold pkfHdr at this
    rw [setv_same,h22,cmStart,wadd_small (by omega)]
    omega
  · intro i hi
    by_cases e : i = n
    · rwa [e, ← h22]
    · exact prior i (by omega)

private theorem cm_loop (hR : Rejects R) (hr : 11 < rank) (head : HeaderOk ctx.calldata k) :
    Hoare ctx rank hidden (St w (CmLoop ctx.calldata k))
      (St w fun v => Inputs ctx.calldata k v ∧ cmCanonical ctx.calldata k) R
      (whileDo (eLt (getVar 22) (getVar 10)) (seqList [setVar 32 (getVar 22), .callFn 11,
        whenDo (eIsZero (getVar 45)) pkfReturnFalse,
        setVar 22 (eAdd (getVar 22) (pushNat 49))])) := by
  refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h)
    (hoare_while hR.halt hR.err (st_stable w _)
      (cond_st hR.halt (fun v => wlt (v 22) (v 10))
        (fun v F _ hv => by rw [← hv 22 (by decide), ← hv 10 (by decide)]; rfl))
      (cm_step hR hr head))
  apply st_weaken
  intro v ⟨⟨hin,n,hmax,hn,hbefore⟩,hstop⟩
  rw [wlt_eq, ite01_eq_zero, hin.1.2.2.2.2.2.2.1, hn, pkfHdr, cmStart] at hstop
  exact ⟨hin, fun i hi => hbefore i (by omega)⟩

/-! ### The 544 signed JL entries -/

def traceOffset (cd : Bytes) (k : Nat) := pkfHdr cd k + 64
def scOffset (cd : Bytes) (k : Nat) := traceOffset cd k + 294
def jlOffset (cd : Bytes) (k : Nat) := scOffset cd k + pkfVr cd k * 98

def jlWord (cd : Bytes) (k n : Nat) := bswap256 (cdw cd (jlOffset cd k + 32*n))
def raw32 (x j : Nat) := (x >>> (32*j)) &&& pkfMask32

def jlLanes (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => jlLanes x j + magnitude32 (raw32 x j) ^ 2

def jlBlocks (cd : Bytes) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => jlBlocks cd k n + jlLanes (jlWord cd k n) 8

def jlNormSq (cd : Bytes) (k : Nat) := jlBlocks cd k 68

theorem jlLanes_bound (x j : Nat) : jlLanes x j ≤ j * (2^31)^2 := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [jlLanes, Nat.succ_mul]
    apply Nat.add_le_add ih
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul (magnitude32_le _) (magnitude32_le _)

theorem jlBlocks_bound (cd : Bytes) (k n : Nat) : jlBlocks cd k n ≤ n * (8 * (2^31)^2) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [jlBlocks, Nat.succ_mul]
    exact Nat.add_le_add ih (jlLanes_bound _ _)

theorem jl_exact (cd : Bytes) (k n j : Nat) (hn : n < 68) (hj : j ≤ 8) :
    jlBlocks cd k n + jlLanes (jlWord cd k n) j < 2^256 := by
  have h := jlBlocks_bound cd k n
  have h' := jlLanes_bound (jlWord cd k n) j
  have := pkf_jl_cache_bounds.2.1
  omega

def Sections (cd : Bytes) (k : Nat) (v : Nat → Nat) : Prop :=
  Inputs cd k v ∧ cmCanonical cd k ∧
  v 11 = traceOffset cd k ∧ v 12 = scOffset cd k ∧ v 13 = jlOffset cd k ∧
  v 14 = jlOffset cd k + 2176 ∧ v 15 = jlOffset cd k + 2176 + 1568

private def JlState (cd : Bytes) (k n : Nat) (v : Nat → Nat) : Prop :=
  Sections cd k v ∧ v 23 = 8*n ∧ v 22 = jlBlocks cd k n

private def JlLoop (cd : Bytes) (k : Nat) (v : Nat → Nat) :=
  ∃ n, n ≤ 68 ∧ JlState cd k n v

private def JlInner (cd : Bytes) (k n j : Nat) (v : Nat → Nat) :=
  Sections cd k v ∧ v 23 = 8*n ∧ v 43 = jlWord cd k n ∧ v 27 = memJl + 256*n ∧
    v 22 = jlBlocks cd k n + jlLanes (jlWord cd k n) j

private theorem jl_entry (hR : HaltOk R) {n j : Nat} (hn : n < 68) (hj : j < 8) :
    Hoare ctx rank hidden (St w (JlInner ctx.calldata k n j))
      (St w (JlInner ctx.calldata k n (j+1))) R (pkfJlEntry j) := by
  let x := jlWord ctx.calldata k n
  let a := signedWord (raw32 x j)
  have hsq : wmul a a = magnitude32 (raw32 x j) ^ 2 :=
    signed_square (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : pkfMask32 < 2^32))
  have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  unfold pkfJlEntry
  dsimp only
  refine hoare_cons (set_st (Q := fun v => JlInner ctx.calldata k n j v ∧ v 25 = a)
    hR (by decide) (fun _ => a) (fun _ _ => Nat.mod_lt _ (by decide)) ?_
    (fun v h => ⟨by
      simpa only [JlInner, Sections, Inputs, HK, setv, Nat.reduceEqDiff, ↓reduceIte] using h,
      setv_same _ _ _⟩)) ?_
  · intro v F h hv
    change _ = some (F, [signedWord (raw32 (jlWord ctx.calldata k n) j)])
    rw [← h.2.2.1, ← hv 43 (by decide)]
    rcases hj8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine hoare_cons (set_st (Q := JlInner ctx.calldata k n (j+1)) hR (by decide)
    (fun v => wadd (v 22) (wmul (v 25) (v 25))) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 22 (by decide), ← hv 25 (by decide)]; rfl) ?_) ?_
  · intro v ⟨⟨s,h23,h43,h27,h22⟩,h25⟩
    refine ⟨s,h23,h43,h27,?_⟩
    rw [setv_same, h22, h25, hsq, jlLanes, ← Nat.add_assoc]
    apply wadd_small
    have h := jl_exact ctx.calldata k n (j+1) hn hj
    rw [jlLanes, ← Nat.add_assoc] at h
    exact h
  refine high_st hR ?_
  intro v F h hv
  have haddr : 0x600 ≤ wadd (v 27) (32*j) := by
    rw [h.2.2.2.1, show memJl = 0xc4c0 by decide, wadd_small (by omega)]
    omega
  refine ⟨upd F (wadd (v 27) (32*j)) (word (wadd (v 25) pkfQ49)), ?_,
    fun i hi => upd_apart _ _ _ (.inl (by omega))⟩
  rw [← hv 27 (by decide), ← hv 25 (by decide)]
  rcases hj8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem jl_small (head : HeaderOk cd k) : jlOffset cd k < 2^33 := by
  have := hdr_small head
  have := head.1.2.2.1.2.2.2.2.2.1
  unfold jlOffset scOffset traceOffset
  omega

private theorem jl_cache (hR : HaltOk R) (hr : 10 < rank) (head : HeaderOk ctx.calldata k)
    (n : Nat) (hn : n < 68) :
    Hoare ctx rank hidden (St w (JlState ctx.calldata k n))
      (St w (JlInner ctx.calldata k n 8)) R jlCache8 := by
  unfold jlCache8
  simp only [List.cons_append, List.nil_append]
  refine hoare_cons (set_st (Q := fun v => JlState ctx.calldata k n v ∧
      v 42 = cdw ctx.calldata (jlOffset ctx.calldata k + 32*n)) hR (by decide)
    (fun _ => cdw ctx.calldata (jlOffset ctx.calldata k + 32*n))
    (fun _ _ => cdw_lt _ _) ?_ (fun v h => ⟨by
      simpa only [JlState, Sections, Inputs, HK, setv, Nat.reduceEqDiff, ↓reduceIte] using h,
      setv_same _ _ _⟩)) ?_
  · intro v F h hv
    have := jl_small head
    have e : wadd (v 13) ((v 23 <<< 2) % 2^256) = jlOffset ctx.calldata k + 32*n := by
      rw [h.1.2.2.2.2.1, h.2.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), wadd_small (by omega)]
      omega
    rw [← e, ← hv 13 (by decide), ← hv 23 (by decide)]
    rfl
  refine hoare_cons (M := St w fun v => JlState ctx.calldata k n v ∧
      v 43 = jlWord ctx.calldata k n) ?_ ?_
  · intro s ⟨v,⟨h,h42⟩,hv⟩
    refine hoare_weaken (fun _ h => h) (fun t ht => ⟨_, ⟨?_, ?_⟩, ht⟩)
      (fun _ h => h) (bswap256_call hR hr v) s hv
    · exact h
    · rw [setv_same, h42]; rfl
  refine hoare_cons (set_st (Q := JlInner ctx.calldata k n 0) hR (by decide)
    (fun _ => memJl + 256*n) (fun _ _ => by rw [show memJl = 0xc4c0 by decide]; omega) ?_
    (fun v ⟨⟨s,h23,h22⟩,h43⟩ => ⟨s,h23,h43,rfl,h22⟩)) ?_
  · intro v F h hv
    have e : wadd memJl ((v 23 <<< 5) % 2^256) = memJl + 256*n := by
      rw [h.1.2.1, Nat.shiftLeft_eq, show memJl = 0xc4c0 by decide,
        Nat.mod_eq_of_lt (by omega), wadd_small (by omega)]
      omega
    rw [← e, ← hv 23 (by decide)]
    rfl
  refine hoare_cons (jl_entry (j := 0) hR hn (by decide)) ?_
  refine hoare_cons (jl_entry (j := 1) hR hn (by decide)) ?_
  refine hoare_cons (jl_entry (j := 2) hR hn (by decide)) ?_
  refine hoare_cons (jl_entry (j := 3) hR hn (by decide)) ?_
  refine hoare_cons (jl_entry (j := 4) hR hn (by decide)) ?_
  refine hoare_cons (jl_entry (j := 5) hR hn (by decide)) ?_
  refine hoare_cons (jl_entry (j := 6) hR hn (by decide)) ?_
  exact jl_entry (j := 7) hR hn (by decide)

private theorem jl_step (hR : Rejects R) (hr : 10 < rank) (head : HeaderOk ctx.calldata k) :
    Hoare ctx rank hidden (St w fun v => JlLoop ctx.calldata k v ∧ wlt (v 23) 544 ≠ 0)
      (St w (JlLoop ctx.calldata k)) R
      (seqList [jlCache8, setVar 23 (eAdd (getVar 23) (pushNat 8))]) := by
  intro s ⟨v, ⟨⟨n,_,h⟩,hc⟩, hs⟩
  rw [wlt_eq, ite01_ne_zero, h.2.1] at hc
  have hn : n < 68 := by omega
  refine hoare_seq (jl_cache hR.halt hr head n hn) ?_ s ⟨v,h,hs⟩
  refine set_st hR.halt (by decide) (fun v => wadd (v 23) 8)
    (fun _ _ => Nat.mod_lt _ (by decide)) (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl) ?_
  intro u ⟨sec,h23,_,_,h22⟩
  exact ⟨n+1, hn, sec, by rw [setv_same,h23,wadd_small (by omega)]; omega,
    by rw [setv_ne _ _ (by decide), h22, jlBlocks]⟩

private theorem jl_loop (hR : Rejects R) (hr : 10 < rank) (head : HeaderOk ctx.calldata k) :
    Hoare ctx rank hidden (St w (JlLoop ctx.calldata k))
      (St w (JlState ctx.calldata k 68)) R
      (whileDo (eLt (getVar 23) (pushNat 544))
        (seqList [jlCache8, setVar 23 (eAdd (getVar 23) (pushNat 8))])) := by
  refine hoare_weaken (fun _ h => h) ?_ (fun _ h => h)
    (hoare_while hR.halt hR.err (st_stable w _)
      (cond_st hR.halt (fun v => wlt (v 23) 544)
        (fun v F _ hv => by rw [← hv 23 (by decide)]; rfl))
      (jl_step hR hr head))
  apply st_weaken
  intro v ⟨⟨n,hn,h⟩,hstop⟩
  rw [wlt_eq, ite01_eq_zero, h.2.1] at hstop
  exact (show n = 68 by omega) ▸ h

def RangeOk (cd : Bytes) (k : Nat) :=
  cmCanonical cd k ∧ jlNormSq cd k ≤ 544 * bFreshOf cd k * bFreshOf cd k

private theorem limit_eq (cd : Bytes) (k : Nat) :
    wmul 544 (wmul (bFreshOf cd k) (bFreshOf cd k)) =
    544 * bFreshOf cd k * bFreshOf cd k := by
  have h : bFreshOf cd k ≤ 2^64 := Nat.le_of_lt (bsw_lt _)
  have hs := Nat.mul_le_mul h h
  rw [wmul_small (Nat.lt_of_le_of_lt hs (by decide)),
    wmul_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 544 hs) (by decide)), Nat.mul_assoc]

theorem RangeOk.of_jl_guard {v : Nat → Nat} (sec : Sections cd k v)
    (sum : v 22 = jlBlocks cd k 68)
    (ok : wgt (v 22) (wmul 544 (wmul (v 8) (v 8))) = 0) : RangeOk cd k := by
  rw [wgt_eq,ite01_eq_zero,sum,sec.1.1.2.2.2.2.2.2.2.2.1,limit_eq] at ok
  exact ⟨sec.2.1,Nat.le_of_not_lt ok⟩

/-- The postcondition includes every section offset consumed by the transcript. -/
theorem range_spec (hR : Rejects R) (hr : 11 < rank) (head : HeaderOk ctx.calldata k) :
    Hoare ctx rank hidden (St w (Inputs ctx.calldata k))
      (St w fun v => Sections ctx.calldata k v ∧ RangeOk ctx.calldata k) R pkfRangeChecks := by
  have hh := hdr_small head
  have hj := jl_small head
  have hv20 := head.1.2.2.1.2.2.2.2.2.1
  have hbase : pkfBase ctx.calldata + 32 < 2^256 := by unfold pkfHdr at hh; omega
  have ht : traceOffset ctx.calldata k < 2^33 := by unfold traceOffset; omega
  have hs : scOffset ctx.calldata k < 2^33 := by unfold jlOffset at hj; omega
  unfold pkfRangeChecks
  refine hoare_cons (set_st (Q := CmLoop ctx.calldata k) hR.halt (by decide)
    (fun v => wadd (v 3) 32) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 3 (by decide)]; rfl) ?_) ?_
  · intro v h
    refine ⟨h, 0, Nat.zero_le _, ?_, fun i hi => by omega⟩
    rw [setv_same, h.1.2.2.1, wadd_small hbase, cmStart]
  refine hoare_cons (cm_loop hR hr head) ?_
  let B := fun v => Inputs ctx.calldata k v ∧ cmCanonical ctx.calldata k
  let T := fun v => B v ∧ v 11 = traceOffset ctx.calldata k
  let S := fun v => T v ∧ v 12 = scOffset ctx.calldata k
  let J := fun v => S v ∧ v 13 = jlOffset ctx.calldata k
  let A := fun v => J v ∧ v 14 = jlOffset ctx.calldata k + 2176
  refine hoare_cons (set_st (Q := T) hR.halt (by decide) (fun v => wadd (v 10) 64)
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 10 (by decide)]; rfl)
    (fun v h => ⟨h, by rw [setv_same,h.1.1.2.2.2.2.2.2.1,wadd_small (by omega)]; rfl⟩)) ?_
  refine hoare_cons (set_st (Q := S) hR.halt (by decide) (fun v => wadd (v 11) 294)
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 11 (by decide)]; rfl)
    (fun v h => ⟨h, by rw [setv_same,h.2,wadd_small (by omega)]; rfl⟩)) ?_
  refine hoare_cons (set_st (Q := J) hR.halt (by decide) (fun v => wadd (v 12) (wmul (v 6) 98))
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 12 (by decide), ← hv 6 (by decide)]; rfl)
    (fun v h => ⟨h, by
      rw [setv_same,h.2,h.1.1.1.1.2.2.2.2.1,wmul_small (by omega),wadd_small (by omega)]
      rfl⟩)) ?_
  refine hoare_cons (set_st (Q := A) hR.halt (by decide) (fun v => wadd (v 13) 2176)
    (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 13 (by decide)]; rfl)
    (fun v h => ⟨h, by rw [setv_same,h.2,wadd_small (by omega)]⟩)) ?_
  refine hoare_cons (set_st (Q := Sections ctx.calldata k) hR.halt (by decide)
    (fun v => wadd (v 14) 1568) (fun _ _ => Nat.mod_lt _ (by decide))
    (fun v F _ hv => by rw [← hv 14 (by decide)]; rfl) ?_) ?_
  · intro v ⟨⟨⟨⟨⟨h,cm⟩,h11⟩,h12⟩,h13⟩,h14⟩
    exact ⟨h,cm,h11,h12,h13,h14,by rw [setv_same,h14,wadd_small (by omega)]⟩
  refine hoare_cons (set_st (Q := fun v => Sections ctx.calldata k v ∧ v 22 = 0)
    hR.halt (by decide) (fun _ => 0) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
    (fun v h => ⟨h,rfl⟩)) ?_
  refine hoare_cons (set_st (Q := JlLoop ctx.calldata k)
    hR.halt (by decide) (fun _ => 0) (fun _ _ => by decide) (fun _ _ _ _ => rfl)
    (fun v h => ⟨0,Nat.zero_le _,h.1,rfl,h.2⟩)) ?_
  refine hoare_cons (jl_loop hR (by omega) head) ?_
  refine guard_st hR (fun v => wgt (v 22) (wmul 544 (wmul (v 8) (v 8))))
    (fun v F _ hv => by rw [← hv 22 (by decide), ← hv 8 (by decide)]; rfl) ?_
  intro v ⟨sec,_,h22⟩ hc
  exact ⟨sec,RangeOk.of_jl_guard sec h22 hc⟩

/-! ### Connecting the two loops to both public entry points -/

/-- Retain the actual range execution, including the high-memory JL cache
    that the input registers alone do not characterize. -/
def AfterRanges (ctx : CallContext) (w : World) (j : Nat) (s : Frame.State) : Prop :=
  St w (Sections ctx.calldata j) s ∧ ∃ t, St w (Inputs ctx.calldata j) t ∧
    evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size pkfRangeChecks 0 t = .cont s

private theorem remember {P Q : Frame.State → Prop} {stmt : EvmStmt}
    (h : Hoare ctx rank hidden P Q R stmt) :
    Hoare ctx rank hidden P
      (fun u => Q u ∧ ∃ t, P t ∧ evalStmt pikkuFoldVerifierProg.fns ctx rank stmt hidden t = .cont u)
      R stmt := by
  intro t ht
  have spec := h t ht
  cases e : evalStmt pikkuFoldVerifierProg.fns ctx rank stmt hidden t with
  | cont u => rw [e] at spec; exact ⟨spec,t,ht,e⟩
  | halt o => rw [e] at spec; exact spec

/-- Successful fall-through of the receipt head fixes both the rank and the
    register file for the first commitment. The witness describes this very frame. -/
theorem head_continued {s t : Frame.State} (entry : St w (fun _ => True) s)
    (run : evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size
      (seqList pkfReceiptHead) 0 s = .cont t) :
    ∃ j v, HeaderOk ctx.calldata j ∧ Inputs ctx.calldata j v ∧ Rel w v t := by
  have p := head_live (ctx := ctx) (hidden := 0) (rank := pikkuFoldVerifierProg.fns.size)
    (rejects_accepts False) (by decide) s entry
  rw [run] at p
  obtain ⟨v,⟨j,hk,h26,hf,hbind⟩,rel⟩ := p
  exact ⟨j,v,⟨hf,hbind⟩,⟨hk,h26⟩,rel⟩

/-- A continuation rule at the first transcript instruction. In particular
    the rank witnessed by the head and the rank used by the body agree. -/
theorem receipt_run_reachable {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (hEmpty : s.machine.stack = []) {C : Prop}
    (suffix : ∀ j, HeaderOk ctx.calldata j → RangeOk ctx.calldata j →
      Hoare ctx pikkuFoldVerifierProg.fns.size 0 (AfterRanges ctx s.world j)
        (fun _ => True) (Accepts C) pkfTranscriptAndFinal) :
    Accepts C (Frame.run ⟨0,ctx,s⟩) := by
  have hR := rejects_accepts C
  refine Tactics.hoare_to_jaune_run hComp hCode (P := St s.world fun _ => True) ?_
    (fun _ _ => fun ⟨b, hb, _⟩ => absurd hb List.not_mem_nil)
    (dispatch_spec hsel ?_) s hEmpty
    (st_entry s hEmpty)
  · intro e₁ e₂ ho h
    match e₁, e₂, ho with
    | .ok (.finished _ _), .ok (.finished _ _), ⟨ho, _⟩ => exact fun ht => h (ho ▸ ht)
    | .ok (.reverted _ _), _, _ => trivial
    | .ok (.halted _ _), _, _ => trivial
    | .error _, _ , _ => trivial
  · intro a entry
    rw [pkfVerifyReceipt,evalStmt]
    cases run : evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size
        (seqList pkfReceiptHead) 0 a with
    | halt o =>
      have rejected := head_live (ctx := ctx) (hidden := 0) (rank := pikkuFoldVerifierProg.fns.size)
        hR (by decide) a entry
      rw [run] at rejected
      exact rejected
    | cont t =>
      obtain ⟨j,v,hj,inputs,hv⟩ := head_continued entry run
      refine hoare_seq (remember (range_spec (w := s.world) hR (by decide) hj)) ?_ t ⟨v,inputs,hv⟩
      intro u ⟨⟨z,⟨sec,r⟩,hu⟩,trace⟩
      exact suffix j hj r u ⟨⟨z,sec,hu⟩,trace⟩

theorem receipt_run_of_suffix {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (hEmpty : s.machine.stack = []) {C : Prop}
    (suffix : ∀ j, HeaderOk ctx.calldata j → RangeOk ctx.calldata j →
      Hoare ctx pikkuFoldVerifierProg.fns.size 0 (St s.world (Sections ctx.calldata j))
        (fun _ => True) (Accepts C) pkfTranscriptAndFinal) :
    Accepts C (Frame.run ⟨0,ctx,s⟩) := by
  refine receipt_run_reachable hComp hCode hsel s hEmpty ?_
  intro j hj r
  exact hoare_weaken (fun _ h => h.1) (fun _ h => h) (fun _ h => h) (suffix j hj r)

theorem pkf_true_ranges {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Accepts (∃ j, HeaderOk ctx.calldata j ∧ RangeOk ctx.calldata j) (Frame.run ⟨0,ctx,s⟩) := by
  refine receipt_run_of_suffix hComp hCode hsel s hEmpty ?_
  intro j head ranges t _
  cases evalStmt pikkuFoldVerifierProg.fns ctx pikkuFoldVerifierProg.fns.size pkfTranscriptAndFinal 0 t with
  | cont _ => trivial
  | halt o => exact accepts_of _ ⟨j,head,ranges⟩ o

theorem probe_unique {i j : Nat} (a : Probe cd i) (b : Probe cd j) : i = j := by
  obtain ⟨_,_,_,_,_,_,ai,al⟩ := a
  obtain ⟨_,_,_,_,_,_,bj,bl⟩ := b
  unfold pkfExpectedKappa at ai bj
  split at ai <;> try split at ai
  all_goals split at bj <;> try split at bj
  all_goals omega

private theorem range_refuter {code : ByteArray} (hComp : pikkuFoldVerifierProg.compile = .ok code)
    (hCode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (probe : Probe ctx.calldata k) (bad : ¬ RangeOk ctx.calldata k)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    Accepts False (Frame.run ⟨0,ctx,s⟩) := by
  apply accepts_mono _ _ (pkf_true_ranges hComp hCode hsel s hEmpty)
  intro ⟨j,h,r⟩
  have eq := probe_unique h.1.2.2.1 probe
  exact bad (eq ▸ r)

/-- A noncanonical limb in either overlapping window rules out any
    nonzero finished output from the compiled verifier. -/
#tooth pkf_bad_limb_never_true : ∀ {code : ByteArray},
    pikkuFoldVerifierProg.compile = .ok code → ctx.code = code →
    (selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold) →
    Probe ctx.calldata k → ∀ i, i < 32*k → ∀ j, j < 2 → ∀ l, l < 4 →
    pkfQ49 ≤ limb49 (window ctx.calldata (cmStart ctx.calldata + 49*i) j) j l →
    ∀ s : Frame.State, s.machine.stack = [] → Accepts False (Frame.run ⟨0,ctx,s⟩) := by
  intro code comp hc sel p i hi j hj l hl bad
  apply range_refuter comp hc sel p
  intro r
  obtain ⟨a,b⟩ := r.1 i hi
  unfold canonical4 at a b
  have hj' : j = 0 ∨ j = 1 := by omega
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hj' with rfl | rfl <;> rcases hl' with rfl | rfl | rfl | rfl <;> omega

/-- The JL threshold is inclusive. A strict excess cannot return true. -/
#tooth pkf_excess_jl_never_true : ∀ {code : ByteArray},
    pikkuFoldVerifierProg.compile = .ok code → ctx.code = code →
    (selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold) →
    Probe ctx.calldata k →
    544 * bFreshOf ctx.calldata k * bFreshOf ctx.calldata k < jlNormSq ctx.calldata k →
    ∀ s : Frame.State, s.machine.stack = [] → Accepts False (Frame.run ⟨0,ctx,s⟩) := by
  intro code comp hc sel p bad
  exact range_refuter comp hc sel p (fun r => Nat.not_lt_of_ge r.2 bad)

end Dreggference.Evm.PikkuFoldSeam

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.bswap256_call
  Dreggference.Evm.PikkuFoldSeam.unpack_call
  Dreggference.Evm.PikkuFoldSeam.unpack_ok
  Dreggference.Evm.PikkuFoldSeam.cm_step
  Dreggference.Evm.PikkuFoldSeam.cm_loop
  Dreggference.Evm.PikkuFoldSeam.jl_exact
  Dreggference.Evm.PikkuFoldSeam.jl_cache
  Dreggference.Evm.PikkuFoldSeam.range_spec
  Dreggference.Evm.PikkuFoldSeam.receipt_run_reachable
  Dreggference.Evm.PikkuFoldSeam.receipt_run_of_suffix
  Dreggference.Evm.PikkuFoldSeam.pkf_true_ranges
  Dreggference.Evm.PikkuFoldSeam.probe_unique
  Dreggference.Evm.PikkuFoldSeam.pkf_bad_limb_never_true
  Dreggference.Evm.PikkuFoldSeam.pkf_excess_jl_never_true
