-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.SolanaSquaredStudio
import PanZk.Pool.GlobalNullifiersLocated
import PanZk.Pool.OobCapabilityAndZodaRecovery
import PanZk.Pool.PoolSpendSlabEmit

/-!
# Public append and private opening state books

The public book consumes a canonical quad frontier, a complete fixed-width
payment row and its variable-width FMD sidecar. Its state carries the count,
pool root and SSQNOTE2 accumulator. The initial accumulator is the certified
archive's SSQNOTE1 header plus the unchanged prefix for that header. The
input frame binds a filter digest. The filtered variant also checks the
secret-key computation of one mirror on the complete tagged payment.

The wallet book checks a blinded request against the current pair of roots.
Only the wallet sees the opening heap. A caller pins the state, input and
book variant (including sidecar byte count or global tree depth). These are
standalone SemVm relations. Neither establishes L1 finality.
-/

namespace PanZk.Pool.ObliviousFrontierSync
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Pool5Leg (pool5Cap pool5Depth quadNodeM hash32FramedM)
open PanZk.Zkvm.SortedGapNft PanZk.Pool.GlobalNullifiers
open PanZk.Pool.RoutedNullifiers (Opening)
set_option autoImplicit false

private abbrev U := W .u64
private def k (i : Nat) := constW (BitVec.ofNat 64 i)
private def finish (root : DW) : SemM U := do
  return (← consAllocW (← allocD root).fromHashPtr (← k 0)).fromConsPtr

def checkRanges (i count slot next cap limit : U) : SemM Unit := do
  requireLtW i count
  requireLtW count cap
  requireLtW slot next
  requireLtW next limit

def bindAndFinish (pre arg before request after : DW) : SemM U := do
  sameD pre before
  sameD arg request
  finish after

/-- Variable-length data can leave us at an odd cons-cell address.
A hash port would read p and (p XOR 1), which is the *previous* cell
for odd p. The wire format is a consecutive byte stream. -/
def tailD (i : Nat) : SemM DW := do
  let (a,b) ← consReadW (← k i).toConsPtr
  let (c,d) ← consReadW (← k (i+1)).toConsPtr
  return ⟨a,b,c,d⟩

theorem tailD_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (i : Nat) :
    SemBWP mem sponge CallOk V g gVal n es (tailD i)
      (fun out n' _ => n ≤ n' ∧ out.Lt n' ∧ (gVal = true → out.v V =
        ⟨(mem (BitVec.ofNat 64 i)).1,(mem (BitVec.ofNat 64 i)).2,
         (mem (BitVec.ofNat 64 (i+1))).1,(mem (BitVec.ofNat 64 (i+1))).2⟩)) := by
  unfold tailD k
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro x _ _ _ ⟨a,hx,_,vx⟩
  refine (bwp_consReadW (p := x.toConsPtr) hx).step ?_
  intro ab _ _ _ ⟨b,ha,hb,vab,_⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro y _ _ _ ⟨c,hy,_,vy⟩
  refine (bwp_consReadW (p := y.toConsPtr) hy).step ?_
  intro cd _ _ _ ⟨d,hc,hd,vcd,_⟩
  have last := Nat.lt_trans c d
  refine .pure fun _ _ _ => ⟨Nat.le_of_lt (Nat.lt_trans (Nat.lt_trans a b) last),
    ⟨Nat.lt_trans ha last,Nat.lt_trans hb last,hc,hd⟩, fun t => ?_⟩
  obtain ⟨fa,fb⟩ := vab t
  obtain ⟨fc,fd⟩ := vcd t
  rw [← vx,← vy]
  exact Dg.ext fa fb fc fd

private def bytesAt (i n : Nat) : SemM (List U) := do
  let xs ← Studio.readWords i ((n+7)/8)
  if n % 8 != 0 then
    let z ← k 0
    requireEqW (← shrW (xs.getLast?.getD z) (UInt8.ofNat (8*(n%8)))) z
  return xs

def rowBytes : Nat := 1689
private def rootM (count : U) (pool pin : DW) (global : List U) : SemM DW :=
  hash32FramedM "SSQROOT2" [(8,[count]),(32,pool.wires),(32,pin.wires),(50,global)]

def appendTag : BitVec 64 := 0x53535146524f4e32#64

structure Detector where
  count : Nat
  index : Nat
  gamma : Nat

def Detector.bytes (d : Detector) := 48 + 9 + 8192 + 4*d.count

private def xof (label : String) (parts : List (Nat × List U)) : SemM (List U) := do
  return (← Studio.spongeState 31 ((← Studio.literal ("DRG/FMD/v2/" ++ label)) :: (1,[← k 0]) :: parts)).1

/-- Same high-bit decision as ServerDetectionKey::test_for after wrapping
the residual in a u32. The upper half of the VM register is discarded. -/
def filterBitM (residual low z one : U) (shift : UInt8) : SemM U := do
  let high ← shrW (← andW residual low) shift
  muxW (← eqW high z) one z

theorem filterBit_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {residual low z one : U} {shift : UInt8}
    (hr : residual.id < n) (hl : low.id < n) (hz : z.id < n) (ho : one.id < n)
    (l : V low.id = 0xffffffff#64) (zero : V z.id = 0#64) (unit : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g gVal n es (filterBitM residual low z one shift)
      (fun out n' _ => n ≤ n' ∧ out.id < n' ∧
        V out.id = if (V residual.id &&& 0xffffffff#64) >>> shift.toNat = 0#64
          then 1#64 else 0#64) := by
  unfold filterBitM
  refine (SemBWP.of_semWP (wp_andW hr hl)).step ?_
  intro _ _ _ _ ⟨a,hx,_,val⟩
  refine (SemBWP.of_semWP (wp_shrW hx)).step ?_
  intro _ _ _ _ ⟨b,hy,_,high⟩
  have ab := Nat.lt_trans a b
  refine (SemBWP.of_semWP (wp_eqW hy (Nat.lt_trans hz ab))).step ?_
  intro _ _ _ _ ⟨c,hm,_,eq⟩
  have abc := Nat.lt_trans ab c
  refine (SemBWP.of_semWP (wp_muxW hm (Nat.lt_trans ho abc) (Nat.lt_trans hz abc))).weaken ?_
  intro _ _ _ _ ⟨d,hout,_,bit⟩
  refine ⟨Nat.le_of_lt (Nat.lt_trans abc d),hout,?_⟩
  simp only [bit,eq,maskOf_getLsbD_zero,decide_eq_true_eq,high,val,l,zero,unit]

/-- Exact single-mirror test for a well-formed tag on a diversified
payment. The wallet recomputes the bound output from its own capability
and the received bit. Neither the capability nor that bit is public. -/
private def filterM (d : Detector) (row side : List U) (cm filter : DW) : SemM Unit := do
  let z ← k 0
  let one ← k 1
  let a := side.toArray
  let n := 186 + (d.bytes + 15)/16
  let mask ← tailD n
  let seed ← tailD (n+2)
  requireEqW (a[0]?.getD z) ((← Studio.literal "SSQFMD01").2.getD 0 z)
  requireEqW (a[6]?.getD z) ((← Studio.literal "DRGFMDF2").2.getD 0 z)
  requireEqW (← andW (a[7]?.getD z) (← k 255)) (← k d.count)
  let mut packed := #[]
  for j in [0:1024+(d.count+1)/2] do
    packed := packed.push (← orW (← shrW (a[j+7]?.getD z) 8) (← shlW (a[j+8]?.getD z) 56))
  let header ← xof "header" [(8192,packed.toList.take 1024)]
  let payment ← xof "DRGPOOL5/DRGDISC2" [(40,(side.drop 1).take 5), (1624,(row.drop 5).take 203)]
  let pad ← xof "pad" [(32,mask.wires), (32,header.take 4), (32,payment.take 4)]
  let mut st ← xof "s" [(32,seed.wires)]
  let mut noise := #[]
  for j in [0:8] do
    if j > 0 then st ← PanZk.Zkvm.MlDsaBook.permW st
    noise := noise ++ (st.take 17).toArray
  let mut residual ← subW (← shrW (packed[1024+d.index/2]?.getD z) (UInt8.ofNat (32*(d.index%2)))) (pad.getD 0 z)
  let low ← k 4294967295
  for j in [0:2048] do
    let u ← andW low (← shrW (packed[j/2]?.getD z) (UInt8.ofNat (32*(j%2))))
    let nib ← shrW (noise[j/16]?.getD z) (UInt8.ofNat (4*(j%16)))
    let p ← addW (← andW nib one) (← andW one (← shrW nib 1))
    let q ← addW (← andW one (← shrW nib 2)) (← andW one (← shrW nib 3))
    let coeff ← subW p q
    let product ← emitW .u64 (.mul u.id coeff.id)
    residual ← subW residual product
  let bit ← filterBitM residual low z one (UInt8.ofNat (32-d.gamma))
  let parameters ← k (d.count + d.index*256 + d.gamma*65536)
  let envelope ← hash32FramedM "SSQENV02" [(rowBytes,row)]
  sameD filter (← hash32FramedM "SSQFMDB3"
    [(8,[parameters]),(32,mask.wires),(32,seed.wires),(40,(side.drop 1).take 5),(32,cm.wires),(32,envelope.wires),(8,[bit])])

def checkFrame (z pub : DW) (xs : List DW) : SemM Unit := do
  sameD pub (← chainM z xs)

def publishAppend (z pre arg before : DW) (xs : List DW) (after : DW) : SemM U := do
  sameD pre before
  checkFrame z arg xs
  finish after

/-- Heap in cons cells. Previous archive digest at 0, filter commitment at
2, then 36 digests of frontier at 4. Row and sidecar start at words 152,364.
The final full-tree append is handled by the same path fold as any other. -/
def appendM (sideBytes : Nat) (detector : Option Detector := none) : SemM U := do
  let zero ← k 0
  let z : DW := ⟨zero,zero,zero,zero⟩
  let pin ← readD zero
  let filter ← readD (← k 2)
  let row ← bytesAt 152 rowBytes
  let side ← bytesAt 364 sideBytes
  let cm ← readD (← k 76)
  if let some d := detector then filterM d row side cm filter
  let i := row.getD 4 zero
  requireLtW i (← k pool5Cap)
  Studio.less z.wires cm.wires
  let mut left : Array (Array DW) := #[]
  for l in [0:pool5Depth] do
    let mut line := #[]
    let digit ← andW (← shrW i (UInt8.ofNat (2*l))) (← k 3)
    for j in [0:3] do
      let cell ← readD (← k (4+6*l+2*j))
      sameD (← muxD (← ltW (← k j) digit) z cell) z
      line := line.push cell
    left := left.push line
  let old ← Pool5Leg.frontierRootM i left z
  let mut acc := cm
  let mut pos := i
  for l in [0:pool5Depth] do
    let line := left[l]?.getD #[]
    let empty ← Pool5Leg.constDg (Pool5Leg.pool5Zeros[l]?.getD Dg.zero)
    let mut children := #[]
    let digit ← andW pos (← k 3)
    for j in [0:4] do
      let d ← k j
      children := children.push (← muxD (← eqW d digit) acc
        (← muxD (← ltW d digit) (line[j]?.getD z) empty))
    acc ← quadNodeM (children[0]?.getD z) (children[1]?.getD z)
      (children[2]?.getD z) (children[3]?.getD z)
    pos ← shrW pos 2
  let pin' ← hash32FramedM "SSQNOTE2" [(32,pin.wires), (rowBytes,row), (sideBytes,side)]
  let tag ← constW appendTag
  let head : DW := ⟨tag,i,zero,zero⟩
  let global ← Studio.digest (364 + 2*((sideBytes+15)/16))
  publishAppend z (dwAt 2) (dwAt 6) (← rootM i old pin global) [head,cm,pin',filter]
    (← rootM (← addKW i 1#64) acc pin' global)

/-- Exact DRG-GNF/v1 image. The high byte is clamped into [1,254]. -/
private def nfM (key : DW) : SemM (List U) := do
  let xs ← Studio.sponge 31 [← Studio.literal "DRG-GNF/v1",(32,key.wires)]
  let last := xs.getD 6 (← k 0)
  let top ← shrW last 8
  let wrapped ← muxW (← ltW top (← k 254)) top (← subKW top 254#64)
  let hi ← shlW (← addKW wrapped 1#64) 8
  return xs.take 6 ++ [← orW hi (← andW last (← k 255))]

private def climb (node : List U) (slot : U) (depth start : Nat) : SemM (List U) := do
  let mut idx := slot
  let mut gap := node
  for l in [0:depth] do
    let sibling ← Studio.digest (start+7*l)
    let right ← bit0W idx
    let a ← (sibling.zip gap).mapM fun (s,t) => muxW right s t
    let b ← (sibling.zip gap).mapM fun (s,t) => muxW right t s
    gap ← Studio.pair 27 a b
    idx ← shrW idx 1
  return gap

private def globalM (depth : Nat) (gap : List U) (next : U) : SemM (List U) := do
  Studio.framed "solana-squared.global-nullifiers/v1" [(8,[← k depth]), (50,gap), (8,[next])]

/-- Split a live interval and append the right half to the first empty
slot. On growth the old tree is the left subtree, with a completely
empty right subtree. Both paths refer to the post-growth depth. -/
def spendM (depth : Nat) (grow : Bool) : SemM U := do
  let (count,next) ← consReadW (← k 0).toConsPtr
  let (slot,_) ← consReadW (← k 1).toConsPtr
  let pool ← readD (← k 2)
  let pin ← readD (← k 4)
  let key ← readD (← k 6)
  let raw ← Studio.digest 16
  let lo ← Studio.digest 23
  let hi ← Studio.digest 30
  let x ← nfM key
  Studio.less lo x
  Studio.less x hi
  requireLtW count (← k (pool5Cap+1))
  requireLtW slot next
  if grow then requireEqW next (← k (2^depth)) else requireLtW next (← k (2^depth))
  let before ← rootM count pool pin (← globalM depth raw next)
  let request ← hash32FramedM "SSQSPND2" [(32,key.wires)]
  let z := List.replicate 7 (← k 0)
  let empty ← Studio.pair 26 z z
  let mut pre := raw
  if grow then
    let mut right := empty
    for _ in [0:depth] do right ← Studio.pair 27 right right
    pre ← Studio.pair 27 raw right
  let d := if grow then depth+1 else depth
  let tail := 37 + 7*d
  let same := PanZk.Zkvm.MlDsaBook.sameL
  same pre (← climb (← Studio.pair 26 lo hi) slot d 37)
  let cut ← climb (← Studio.pair 26 lo x) slot d 37
  same cut (← climb empty next d tail)
  let post ← climb (← Studio.pair 26 x hi) next d tail
  bindAndFinish (dwAt 2) (dwAt 6) before request (← rootM count pool pin (← globalM d post (← addKW next 1#64)))

/-- Wallet-only heap. Cell 0 carries note count and index, 1 gap count
and slot, 2 commitment, 4 nullifier, 6 fresh blinding salt. Note siblings
start at 8. Lower and upper endpoints start at words 160,167 and the
global path starts at word 174. -/
def openM (depth : Nat) : SemM U := do
  let zero ← k 0
  let z : DW := ⟨zero,zero,zero,zero⟩
  let (count,i) ← consReadW zero.toConsPtr
  let (next,slot) ← consReadW (← k 1).toConsPtr
  let cm ← readD (← k 2)
  let key ← readD (← k 4)
  let salt ← readD (← k 6)
  checkRanges i count slot next (← k (pool5Cap+1)) (← k (2^depth+1))
  Studio.less z.wires cm.wires
  Studio.less z.wires salt.wires
  let mut pos := i
  let mut root := cm
  for l in [0:pool5Depth] do
    let d ← andW pos (← k 3)
    let a ← readD (← k (8+6*l))
    let b ← readD (← k (10+6*l))
    let c ← readD (← k (12+6*l))
    root ← quadNodeM (← muxD (← eqW d zero) root a)
      (← muxD (← eqW d (← k 1)) root (← muxD (← eqW d zero) a b))
      (← muxD (← eqW d (← k 2)) root (← muxD (← ltW d (← k 2)) b c))
      (← muxD (← eqW d (← k 3)) root c)
    pos ← shrW pos 2
  let lo ← Studio.digest 160
  let hi ← Studio.digest 167
  let x ← nfM key
  Studio.less lo x
  Studio.less x hi
  let gap ← climb (← Studio.pair 26 lo hi) slot depth 174
  let pin ← tailD ((174+7*depth+1)/2)
  let bound ← rootM count root pin (← globalM depth gap next)
  let request ← hash32FramedM "SSQOPEN2" [(32,salt.wires), (32,cm.wires), (8,[i]), (32,key.wires)]
  bindAndFinish (dwAt 2) (dwAt 6) bound request bound

def book (sideBytes : Nat) : SemBook :=
  { name := "oblivious_frontier"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [SemM.regionC 0 "append" 1 8 (appendM sideBytes)] }

def filteredBook (d : Detector) : Option SemBook :=
  if d.count < 2 || d.count > 32 || d.index ≥ d.count || d.gamma < 1 || d.gamma > 8 then none else some
    { name := s!"oblivious_fmd_append_v3_{d.count}_{d.index}_{d.gamma}"
      hashKind := .turboShake12
      rootMode := .arenaHashPtr
      srcs := [SemM.regionC 0 "filtered" 1 8 (appendM d.bytes (some d))] }

def spendBook (depth : Nat) (grow : Bool) : Option SemBook :=
  if depth > 40 || (grow && depth == 40) then none else some
    { name := "oblivious_global_spend"
      hashKind := .turboShake12
      rootMode := .arenaHashPtr
      srcs := [SemM.regionC 0 "global_spend" 1 8 (spendM depth grow)] }

def walletBook (depth : Nat) : Option SemBook :=
  if depth > 40 then none else some
    { name := "oblivious_opening"
      hashKind := .turboShake12
      rootMode := .arenaHashPtr
      srcs := [SemM.regionC 0 "opening" 1 8 (openM depth)] }

def abi : StateAbi := ⟨4,0⟩

def valid (b : SemBook) : Bool :=
  checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
    b.regions.all (fun r => decide (PanZk.Zkvm.SemVmLinks.RegionWF b r))

/-- Distinct append frames cannot be substituted at the same public input
unless two queried blocks collide or a queried block yields the zero IV. -/
theorem frame_binding {H : Comp} {Q : Asked} (ok : ¬ Broken H Q)
    {h c p f h' c' p' f' : Dg}
    (a : ChainIn H Q Dg.zero [h,c,p,f]) (b : ChainIn H Q Dg.zero [h',c',p',f'])
    (e : chain H [h,c,p,f] = chain H [h',c',p',f']) :
    h = h' ∧ c = c' ∧ p = p' ∧ f = f' := by
  simpa using chain_eq ok a b e

/-- SemVm contract of the actual public frame check in appendM. For an
active run the unpacked blocks equal the pinned transcript block for block. -/
theorem checkFrame_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {z pub : DW} {xs : List DW} {expected : List Dg}
    (hs : IsComp H Q sponge) (safe : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero expected)
    (hz : z.Lt n) (zero : z.v V = Dg.zero) (hp : pub.Lt n)
    (pin : pub.v V = chain H expected) (hx : ∀ x ∈ xs, x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (checkFrame z pub xs)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → xs.map (DW.v V) = expected)) := by
  unfold checkFrame
  refine (chainM_bwp hs xs hz hx).step ?_
  intro acc m _ _ ⟨le, bound, sound⟩
  refine (sameD_bwp (hp.mono le) bound).weaken ?_
  intro _ _ _ _ ⟨le', eq⟩
  refine ⟨Nat.le_trans le le', fun t => ?_⟩
  obtain ⟨out, queries⟩ := sound t
  rw [zero] at out queries
  exact chain_eq safe queries asked (out.symm.trans ((eq t).symm.trans pin))

/-- Contract of the four range checks in openM. Both path selectors
are below the corresponding authenticated count. -/
theorem checkRanges_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {i count slot next cap limit : U} (hi : i.id < n) (hc : count.id < n)
    (hs : slot.id < n) (hn : next.id < n) (hp : cap.id < n) (hl : limit.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (checkRanges i count slot next cap limit)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true →
        (V i.id).toNat < (V count.id).toNat ∧ (V count.id).toNat < (V cap.id).toNat ∧
        (V slot.id).toNat < (V next.id).toNat ∧ (V next.id).toNat < (V limit.id).toNat)) := by
  unfold checkRanges
  refine (SemBWP.of_semWP (wp_requireLtW hi hc)).step ?_
  intro _ _ _ _ ⟨ha, _, a⟩
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_trans hc ha) (Nat.lt_trans hp ha))).step ?_
  intro _ _ _ _ ⟨hb, _, b⟩
  have ab := Nat.lt_trans ha hb
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_trans hs ab) (Nat.lt_trans hn ab))).step ?_
  intro _ _ _ _ ⟨hd, _, d⟩
  have abd := Nat.lt_trans ab hd
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_trans hn abd) (Nat.lt_trans hl abd))).weaken ?_
  intro _ _ _ _ ⟨he, _, e⟩
  exact ⟨Nat.le_of_lt (Nat.lt_trans abd he), fun t => ⟨a t,b t,d t,e t⟩⟩

/-- For every book, an active successful return places the computed
state in the heap cell that the arenaHashPtr ABI actually dereferences. -/
theorem finish_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {root : DW} (hr : root.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (finish root)
      (fun out n' _ => n ≤ n' ∧ out.id < n' ∧ (gVal = true →
        recAt mem (mem (V out.id)).1 = root.v V ∧ (mem (V out.id)).2 = 0#64)) := by
  unfold finish k
  refine (allocD_bwp hr).step ?_
  intro ptr _ _ _ ⟨le,hp,val⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z _ _ _ ⟨lt,hz,_,zero⟩
  refine (bwp_consAllocW (f := ptr.fromHashPtr) (Nat.lt_trans hp lt) hz).step ?_
  intro out _ _ _ ⟨step,hout,r,_⟩
  refine .pure fun _ _ _ => ⟨Nat.le_trans le (Nat.le_of_lt (Nat.lt_trans lt step)),hout,fun t => ?_⟩
  change recAt mem (mem (V out.id)).1 = root.v V ∧ (mem (V out.id)).2 = 0#64
  rw [r t]
  exact ⟨val t,zero⟩

/-- The spend and opening programs share these public comparisons and
the state return. In particular the opening instantiates before = after. -/
theorem bindAndFinish_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {pre arg before request after : DW}
    (hp : pre.Lt n) (ha : arg.Lt n) (hb : before.Lt n) (hq : request.Lt n) (hr : after.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (bindAndFinish pre arg before request after)
      (fun out n' _ => n ≤ n' ∧ out.id < n' ∧ (gVal = true →
        pre.v V = before.v V ∧ arg.v V = request.v V ∧
        recAt mem (mem (V out.id)).1 = after.v V ∧ (mem (V out.id)).2 = 0#64)) := by
  unfold bindAndFinish
  refine (sameD_bwp hp hb).step ?_
  intro _ _ _ _ ⟨le,preEq⟩
  refine (sameD_bwp (ha.mono le) (hq.mono le)).step ?_
  intro _ _ _ _ ⟨le',inputEq⟩
  have both := Nat.le_trans le le'
  refine (finish_bwp (hr.mono both)).weaken ?_
  intro _ _ _ _ ⟨le'',bound,out⟩
  exact ⟨Nat.le_trans both le'',bound,fun t => ⟨preEq t,inputEq t,out t⟩⟩

/-- Simultaneously checks the carried root, the append transcript and the
arena pointer that is returned. These are the last operations of both the
plain and the filtered program. Each digest in the transcript is bound to
the corresponding pinned value under the same compression trace. -/
theorem publishAppend_bwp {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {z pre arg before after : DW} {xs : List DW} {expected : List Dg}
    (hs : IsComp H Q sponge) (safe : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero expected)
    (hz : z.Lt n) (zero : z.v V = Dg.zero) (hp : pre.Lt n) (ha : arg.Lt n)
    (hb : before.Lt n) (hr : after.Lt n) (pin : arg.v V = chain H expected)
    (hx : ∀ x ∈ xs, x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (publishAppend z pre arg before xs after)
      (fun out n' _ => n ≤ n' ∧ out.id < n' ∧ (gVal = true →
        pre.v V = before.v V ∧ xs.map (DW.v V) = expected ∧
        recAt mem (mem (V out.id)).1 = after.v V ∧ (mem (V out.id)).2 = 0#64)) := by
  unfold publishAppend
  refine (sameD_bwp hp hb).step ?_
  intro _ _ _ _ ⟨le,preEq⟩
  refine (checkFrame_bwp (xs := xs) hs safe asked (hz.mono le) zero (ha.mono le) pin
    (fun x h => (hx x h).mono le)).step ?_
  intro _ _ _ _ ⟨le',frameEq⟩
  have both := Nat.le_trans le le'
  refine (finish_bwp (hr.mono both)).weaken ?_
  intro _ _ _ _ ⟨le'',bound,out⟩
  exact ⟨Nat.le_trans both le'',bound,fun t => ⟨preEq t,frameEq t,out t⟩⟩

/-- The index is fixed by the wallet, independently of the reply. Even
a genuine path to a different commitment cannot satisfy this check. -/
theorem index_bound (leaves : Nat → List (BitVec 64)) (width : ∀ j, (leaves j).length = 4)
    (i : Nat) (cm : List (BitVec 64)) (path : List PoolSpend.QuadStep)
    (size : cm.length = 4) (height : path.length = pool5Depth)
    (wf : ∀ s ∈ path, PoolSpend.StepWF s)
    (root : PoolSpend.pathRoot path cm = PoolSpend.treeNode leaves pool5Depth 0)
    (index : PoolSpend.pathIdx path 0 = i)
    (safe : ¬ PoolSpend.TraceCollision (PoolSpend.pathQueries leaves path cm 0)) :
    cm = leaves i :=
  (PoolSpend.member_extract leaves width size path height wf root index).resolve_left safe

/-- A whole batch of local openings at the target root excludes spends
both in the prefix and anywhere in the extension, including tree growth. -/
theorem batch_fresh {D : Type} [DecidableEq D] (leaf : GapLeaf → D) (node : D → D → D)
    (maxKey : Nat) {start cap : Nat} {hist : List Nat} {g : GState}
    (inv : Inv maxKey start cap hist g) (ws : List (InsertWitness D))
    {post : VState D}
    (accepted : stepBatch leaf node maxKey cap (g.toV leaf node) ws = some post)
    (no : MerkleCollision leaf node → False)
    (batch : List (Nat × Opening D))
    (checked : ∀ x ∈ batch, frozenAccepts leaf node post x.1 x.2 = true) :
    ∀ x ∈ batch, x.1 ∉ hist ++ ws.map InsertWitness.nf := by
  intro x hx spent
  cases stepBatch_sound_or_collision leaf node maxKey ws inv accepted with
  | inr col => exact no col
  | inl h =>
    obtain ⟨g', inv', eq⟩ := h
    have acc := checked x hx
    rw [← eq] at acc
    exact no (frozen_accepts_fresh_or_collision leaf node maxKey inv' acc spent)

/-- A private slot is immutable across refresh. Only the two paths are
replaced. This is the data checked at the boundary of Anchor::accepts. -/
structure Held where
  index : Nat
  cm : List (BitVec 64)
  nf : Nat

structure Refreshed (D : Type) where
  path : List PoolSpend.QuadStep
  gap : Opening D

/-- Conditions for a live output of the native updater. The path index is
assembled from child positions. It is compared to the *old* wallet index. -/
def acceptsAt {D : Type} [DecidableEq D] (leaf : GapLeaf → D) (node : D → D → D)
    (post : VState D) (pool : List (BitVec 64)) (count : Nat)
    (w : Held) (r : Refreshed D) : Prop :=
  w.index < count ∧ count ≤ pool5Cap ∧ w.cm.length = 4 ∧
  r.path.length = pool5Depth ∧ (∀ s ∈ r.path, PoolSpend.StepWF s) ∧
  PoolSpend.pathRoot r.path w.cm = pool ∧ PoolSpend.pathIdx r.path 0 = w.index ∧
  frozenAccepts leaf node post w.nf r.gap = true

/-- Native update acceptance is atomic, positional and permits removal
only upon a matching insertion. The index set I is fixed before the
mirror produces any updates. -/
def refreshCheck {D I : Type} [DecidableEq D] (leaf : GapLeaf → D) (node : D → D → D)
    (post : VState D) (pool : List (BitVec 64)) (count : Nat) (inserted : List Nat)
    (wallet : I → Held) (out : I → Option (Refreshed D)) : Prop :=
  ∀ i, match out i with
  | none => (wallet i).nf ∈ inserted
  | some r => acceptsAt leaf node post pool count (wallet i) r

open OobCapabilityAndZodaRecovery (verifyQuadPath verifyQuadPath_components)

/-- Final wallet checks for a fixed set of slots. Check the old nullifier
against the insertions on removal, and the two openings at the new anchor
on retention. The old commitment and index are never taken from the reply. -/
def verifyRefresh {D : Type} [DecidableEq D] {n : Nat}
    (leaf : GapLeaf → D) (node : D → D → D) (post : VState D)
    (pool : List (BitVec 64)) (count : Nat) (inserted : List Nat)
    (wallet : Fin n → Held) (out : Fin n → Option (Refreshed D)) : Bool :=
  (List.finRange n).all fun i =>
    let w := wallet i
    match out i with
    | none => decide (w.nf ∈ inserted)
    | some r =>
      decide (w.index < count) && decide (count ≤ pool5Cap) &&
      decide (w.cm.length = 4) && decide (w.cm ≠ List.replicate 4 0) &&
      verifyQuadPath pool5Depth pool w.cm w.index r.path &&
      frozenAccepts leaf node post w.nf r.gap

theorem verifyRefresh_sound {D : Type} [DecidableEq D] {n : Nat}
    {leaf : GapLeaf → D} {node : D → D → D} {post : VState D}
    {pool : List (BitVec 64)} {count : Nat} {inserted : List Nat}
    {wallet : Fin n → Held} {out : Fin n → Option (Refreshed D)}
    (ok : verifyRefresh leaf node post pool count inserted wallet out = true) :
    refreshCheck leaf node post pool count inserted wallet out := by
  intro i
  unfold verifyRefresh at ok
  have h := List.all_eq_true.mp ok i (List.mem_finRange i)
  cases e : out i with
  | none => simpa [e] using h
  | some r =>
    simp only [e, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨lt, cap⟩, size⟩, _⟩, path⟩, gap⟩ := h
    obtain ⟨height, wf, root, idx⟩ := verifyQuadPath_components path
    exact ⟨lt, cap, size, height, wf, root, idx, gap⟩

/-- A live slot with a verified pool path can pass the wallet check:
construct the other opening from the actual post-tree invariant. -/
theorem live_refresh {D : Type} [DecidableEq D] (leaf : GapLeaf → D) (node : D → D → D)
    {maxKey start cap : Nat} {hist inserted : List Nat} {g : GState}
    (inv : Inv maxKey start cap (hist ++ inserted) g)
    (pool : List (BitVec 64)) (count : Nat) (w : Held) (path : List PoolSpend.QuadStep)
    (lt : w.index < count) (bound : count ≤ pool5Cap)
    (size : w.cm.length = 4) (nonzero : w.cm ≠ List.replicate 4 0)
    (member : verifyQuadPath pool5Depth pool w.cm w.index path = true)
    (lo : 0 < w.nf) (hi : w.nf < maxKey) (fresh : w.nf ∉ hist ++ inserted) :
    ∃ gap, verifyRefresh (n := 1) leaf node (g.toV leaf node) pool count inserted
      (fun _ => w) (fun _ => some ⟨path, gap⟩) = true := by
  obtain ⟨gap, _, ok⟩ := frozen_complete leaf node maxKey inv lo hi fresh
  refine ⟨gap, ?_⟩
  simp [verifyRefresh, lt, bound, size, member, ok]
  exact nonzero

/-- An absent item must match a spend in the interval, even in a wallet
of just one item. -/
#tooth tooth_unmatched_removal : ∀ {D : Type} [DecidableEq D]
    (leaf : GapLeaf → D) (node : D → D → D) (post : VState D)
    (pool : List (BitVec 64)) (count : Nat) (inserted : List Nat)
    (w : Held), w.nf ∉ inserted →
    verifyRefresh (n := 1) leaf node post pool count inserted (fun _ => w) (fun _ => none) = false := by
  intro D inst leaf node post pool count inserted w h
  cases e : verifyRefresh (n := 1) leaf node post pool count inserted (fun _ => w) (fun _ => none) with
  | false => rfl
  | true => exact (h (verifyRefresh_sound e 0)).elim

private theorem refresh_of_fresh {D I : Type} [DecidableEq D]
    {leaf : GapLeaf → D} {node : D → D → D} {post : VState D}
    {hist inserted : List Nat} {count : Nat}
    {leaves : Nat → List (BitVec 64)} (width : ∀ j, (leaves j).length = 4)
    {wallet : I → Held} {out : I → Option (Refreshed D)}
    (ok : refreshCheck leaf node post (PoolSpend.treeNode leaves pool5Depth 0) count inserted wallet out)
    (safe : ∀ i r, out i = some r →
      ¬ PoolSpend.TraceCollision (PoolSpend.pathQueries leaves r.path (wallet i).cm 0))
    (live : ∀ i r, out i = some r → frozenAccepts leaf node post (wallet i).nf r.gap = true →
      (wallet i).nf ∉ hist ++ inserted) :
    ∀ i, (out i = none ↔ (wallet i).nf ∈ hist ++ inserted) ∧
      (out i = none ∨ ((wallet i).index < count ∧ (wallet i).cm = leaves (wallet i).index)) := by
  intro i
  have chk := ok i
  cases he : out i with
  | none =>
    rw [he] at chk
    exact ⟨⟨fun _ => List.mem_append_right hist chk, fun _ => rfl⟩, Or.inl rfl⟩
  | some r =>
    rw [he] at chk
    change acceptsAt leaf node post _ count (wallet i) r at chk
    obtain ⟨lt,_,size,height,wf,root,idx,gap⟩ := chk
    have fresh := live i r he gap
    refine ⟨⟨(by intro h; cases h), fun spent => (fresh spent).elim⟩, Or.inr ⟨lt,?_⟩⟩
    exact index_bound leaves width (wallet i).index (wallet i).cm r.path size height wf
      root idx (safe i r he)

/-- Soundness of the wallet's final checks, independent of how the mirror
computed the sibling updates. Covers both removal and retention. In
particular an unspent item cannot silently disappear, and a retained item
cannot have moved to a different leaf, even through a tree growth. -/
theorem refresh_exact {D I : Type} [DecidableEq D]
    (leaf : GapLeaf → D) (node : D → D → D) (maxKey : Nat)
    {start cap : Nat} {hist : List Nat} {g : GState}
    (inv : Inv maxKey start cap hist g) (ws : List (InsertWitness D))
    {post : VState D}
    (accepted : stepBatch leaf node maxKey cap (g.toV leaf node) ws = some post)
    (no : MerkleCollision leaf node → False)
    (leaves : Nat → List (BitVec 64)) (width : ∀ j, (leaves j).length = 4)
    (count : Nat) (wallet : I → Held) (out : I → Option (Refreshed D))
    (ok : refreshCheck leaf node post (PoolSpend.treeNode leaves pool5Depth 0) count
      (ws.map InsertWitness.nf) wallet out)
    (safe : ∀ i r, out i = some r →
      ¬ PoolSpend.TraceCollision (PoolSpend.pathQueries leaves r.path (wallet i).cm 0)) :
    ∀ i, (out i = none ↔ (wallet i).nf ∈ hist ++ ws.map InsertWitness.nf) ∧
      (out i = none ∨ ((wallet i).index < count ∧ (wallet i).cm = leaves (wallet i).index)) := by
  refine refresh_of_fresh width ok safe ?_
  intro i r _ gap
  exact batch_fresh leaf node maxKey inv ws accepted no [((wallet i).nf,r.gap)]
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; exact gap)
    ((wallet i).nf,r.gap) (by simp)

open GlobalNullifiers.Located

/-- An opening in the honest post-tree only needs consistency on its
own path and that tree. Both the live part and the empty tail matter. -/
private theorem fresh_at_post {D : Type} [DecidableEq D]
    {leaf : GapLeaf → D} {node : D → D → D}
    {maxKey start cap nf : Nat} {hist : List Nat} {g : GState} {o : Opening D}
    (inv : Inv maxKey start cap hist g)
    (ok : frozenAccepts leaf node (g.toV leaf node) nf o = true)
    (safe : ¬ CollisionAmong leaf node (o.leaf :: treeGaps g.tree)
      (pathPairs node g.depth o.idx (leaf o.leaf) o.sibs ++ treePairs leaf node g.tree)) :
    nf ∉ hist := by
  simp only [frozenAccepts, Opening.check, GState.toV, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨idx, len⟩, lo⟩, hi⟩, root⟩ := ok
  have eq := ((path_located g.tree o.idx o.leaf o.sibs len root).resolve_right safe).1
  by_cases live : o.idx < g.next
  · have mem : o.leaf ∈ g.tree.activeLeaves g.next :=
      eq ▸ RoutedNullifiers.mtree_get_mem_active g.tree live
    exact spent_not_in_any_gap inv.part mem lo hi
  · have empty := inv.tail o.idx (by omega) (of_decide_eq_true idx)
    rw [eq] at empty
    rw [empty] at lo hi
    simp only [GapLeaf.empty] at lo hi
    omega

/-- The finite-trace version for the two-path insertion model in
`GlobalNullifiers.Located`. In addition to the actual update paths, only surviving openings
and their trees occur in the consistency conditions. -/
theorem checked_refresh_exact {D : Type} [DecidableEq D] {n : Nat}
    {leaf : GapLeaf → D} {node : D → D → D} {maxKey start cap : Nat}
    {hist : List Nat} {g : GState} {post : VState D} {es : List (Edit D)}
    (inv : Inv maxKey start cap hist g)
    (accepted : Accepted leaf node maxKey cap (g.toV leaf node) es post)
    (updates : ¬ CollisionAmong leaf node (gapsOf g es) (pairsOf leaf node g es))
    {leaves : Nat → List (BitVec 64)} (width : ∀ j, (leaves j).length = 4)
    {count : Nat} {wallet : Fin n → Held} {out : Fin n → Option (Refreshed D)}
    (ok : verifyRefresh leaf node post (PoolSpend.treeNode leaves pool5Depth 0)
      count (es.map Edit.nf) wallet out = true)
    (safe : ∀ i r, out i = some r →
      ¬ PoolSpend.TraceCollision (PoolSpend.pathQueries leaves r.path (wallet i).cm 0))
    (gaps : ∀ i r, out i = some r →
      let t := after g es
      ¬ CollisionAmong leaf node (r.gap.leaf :: treeGaps t.tree)
        (pathPairs node t.depth r.gap.idx (leaf r.gap.leaf) r.gap.sibs ++ treePairs leaf node t.tree)) :
    ∀ i, (out i = none ↔ (wallet i).nf ∈ hist ++ es.map Edit.nf) ∧
      (out i = none ∨ ((wallet i).index < count ∧ (wallet i).cm = leaves (wallet i).index)) := by
  obtain ⟨inv', eq⟩ := (edits_located es inv accepted).resolve_right updates
  refine refresh_of_fresh width (verifyRefresh_sound ok) safe ?_
  intro i r he gap
  rw [← eq] at gap
  exact fresh_at_post inv' gap (gaps i r he)

/-- SSQNOTE2 chaining, newest record first. The accumulator before
a suffix is opaque. It need not be computed from any leaves on the phone. -/
def archiveSuffix {R : Type} (H : Dg → R → Dg) (init : Dg) : List R → Dg
  | [] => init
  | r :: rs => H (archiveSuffix H init rs) r

/-- Only the concrete compression inputs of these two executions matter. -/
def suffixInputs {R : Type} (H : Dg → R → Dg) (init : Dg) : List R → List (Dg × R)
  | [] => []
  | r :: rs => (archiveSuffix H init rs,r) :: suffixInputs H init rs

/-- A certificate on the final archive and the exact number of proved
steps authenticate an untrusted prefix under the new header. The only
hash hypothesis is absence of collisions on the two concrete traces.
A record R includes the complete row and its sidecar. -/
theorem suffix_exact {R : Type} (H : Dg → R → Dg) (old supplied : Dg)
    (actual offered : List R)
    (count : actual.length = offered.length)
    (closed : archiveSuffix H old actual = archiveSuffix H supplied offered)
    (safe : ∀ a b x y, (a,x) ∈ suffixInputs H old actual →
      (b,y) ∈ suffixInputs H supplied offered → H a x = H b y → a = b ∧ x = y) :
    old = supplied ∧ actual = offered := by
  induction actual generalizing offered with
  | nil =>
    cases offered with
    | nil => exact ⟨closed,rfl⟩
    | cons => simp at count
  | cons x xs ih =>
    cases offered with
    | nil => simp at count
    | cons y ys =>
      have first := safe (archiveSuffix H old xs) (archiveSuffix H supplied ys) x y
        (by simp [suffixInputs]) (by simp [suffixInputs]) closed
      have tail := ih ys (by simpa using count) first.1 (by
        intro a b r s ar bs
        exact safe a b r s (List.mem_cons_of_mem _ ar) (List.mem_cons_of_mem _ bs))
      exact ⟨tail.1,by rw [first.2,tail.2]⟩

/-- A receiver checks an ordered vector of expressions for every detector.
The Boolean is recovered by comparing the public binding with *both*
candidate hashes. The real trace binds the same input chain and computes
one of the candidates. A collision between the two Boolean encodings is
an unconditional rejection, not a successful false negative. -/
def readBit (binding : Bool → Dg) (seen : Dg) : Option Bool :=
  if seen = binding true then
    if seen = binding false then none else some true
  else if seen = binding false then some false else none

theorem readBit_exact (binding : Bool → Dg) (b got : Bool)
    (test : readBit binding (binding b) = some got) : got = b := by
  cases b with
  | false =>
    by_cases h : binding false = binding true
    · simp [readBit,h] at test
    · simpa [readBit,h] using test.symm
  | true =>
    by_cases h : binding true = binding false
    · simp [readBit,h] at test
    · simpa [readBit,h] using test.symm

/-- At a single step, authenticated transcript equality suffices to
decide the bit. The premises separate the program's computed binding
from the independently reconstructed value checked by the receiver. -/
theorem detector_exact {H : Comp} {Q : Asked} (ok : ¬ Broken H Q)
    (binding : Bool → Dg) (bit got : Bool) (head cm pin header opened next seen : Dg)
    (run : ChainIn H Q Dg.zero [head,cm,pin,binding bit])
    (asked : ChainIn H Q Dg.zero [header,opened,next,seen])
    (eq : chain H [head,cm,pin,binding bit] = chain H [header,opened,next,seen])
    (decision : readBit binding seen = some got) :
    head = header ∧ cm = opened ∧ pin = next ∧ got = bit := by
  obtain ⟨hh,hc,hp,hb⟩ := frame_binding ok run asked eq
  rw [← hb] at decision
  exact ⟨hh,hc,hp,readBit_exact binding bit got decision⟩

/-- An omitted, extra or invalid response aborts the entire row. Do not
short-circuit on a miss. Every detector must have verified successfully. -/
def intersection : List Bool → List (Option Bool) → Option Bool
  | [], [] => some true
  | _ :: ks, some b :: rest => (intersection ks rest).map (fun z => b && z)
  | _, _ => none

def accurateReplies : List Bool → List (Option Bool) → Prop
  | [], [] => True
  | b :: bs, o :: os => (∀ t, o = some t → t = b) ∧ accurateReplies bs os
  | _, _ => False

/-- The two executions compared by `detector_exact`. The binding function
is reconstructed for this detector by the wallet. Only `seen` supplies
its reply, and decoding takes no ground-truth bit. -/
structure DetectorFrame where
  head : Dg
  cm : Dg
  pin : Dg
  header : Dg
  opened : Dg
  next : Dg
  binding : Bool → Dg
  seen : Dg

def DetectorFrame.run (f : DetectorFrame) (b : Bool) : List Dg := [f.head, f.cm, f.pin, f.binding b]
def DetectorFrame.claim (f : DetectorFrame) : List Dg := [f.header, f.opened, f.next, f.seen]
def DetectorFrame.read (f : DetectorFrame) : Option Bool := readBit f.binding f.seen

/-- Pair the detector runs and the wallet frames in schedule order.
Equal lengths prevent zip from hiding a missing or extra detector. -/
theorem accurate_of_frames {H : Comp} {Q : Asked} (safe : ¬ Broken H Q)
    (bits : List Bool) (fs : List DetectorFrame) (len : bits.length = fs.length)
    (verified : ∀ p ∈ bits.zip fs,
      ChainIn H Q Dg.zero (p.2.run p.1) ∧ ChainIn H Q Dg.zero p.2.claim ∧
      chain H (p.2.run p.1) = chain H p.2.claim) :
    accurateReplies bits (fs.map DetectorFrame.read) := by
  induction bits generalizing fs with
  | nil => cases fs <;> simp_all [accurateReplies]
  | cons b bs ih =>
    cases fs with
    | nil => simp at len
    | cons f fs =>
      obtain ⟨run, asked, eq⟩ := verified (b, f) List.mem_cons_self
      refine ⟨fun got h => ?_, ih fs (by simpa using len)
        (fun p hp => verified p (List.mem_cons_of_mem _ hp))⟩
      exact (detector_exact safe f.binding b got f.head f.cm f.pin f.header f.opened
        f.next f.seen run asked eq h).2.2.2

theorem intersection_exact (bits : List Bool) (wire : List (Option Bool)) (got : Bool)
    (accurate : accurateReplies bits wire)
    (ok : intersection bits wire = some got) : got = bits.all id := by
  induction bits generalizing wire got with
  | nil =>
    cases wire with
    | nil => simpa [intersection] using ok.symm
    | cons => simp [intersection] at ok
  | cons a xs ih =>
    cases wire with
    | nil => simp [intersection] at ok
    | cons b ys =>
      cases b with
      | none => simp [intersection] at ok
      | some bit =>
        simp only [accurateReplies] at accurate
        have beq := accurate.1 bit rfl
        subst bit
        cases hr : intersection xs ys with
        | none => simp [intersection,hr] at ok
        | some tail =>
          have eh := ih ys tail accurate.2 hr
          simpa [intersection,hr,eh] using ok.symm

/-- The fixed number of private selections depends only on a public budget.
When the local call returns success every intersection hit occurs in the
untruncated prefix. The cover item is never released as an extra hit. -/
def coverBatch {α : Type} (rounds : Nat) (cover : α) (hits : List α) :=
  hits ++ List.replicate (16 * rounds - hits.length) cover

theorem cover_exact {α : Type} (rounds : Nat) (cover : α) (hits : List α)
    (room : hits.length ≤ 16 * rounds) :
    (coverBatch rounds cover hits).length = 16 * rounds ∧
    (coverBatch rounds cover hits).take hits.length = hits := by
  constructor
  · simp only [coverBatch, List.length_append, List.length_replicate]
    omega
  · simp [coverBatch]

/-- The two offsets are distinct. Historical leaves need not have had
a corresponding payment record. The target pairs a leaf commitment
with the envelope digest checked after the read. Each append in this segment has both. -/
def positions {R : Type} (target : R → Dg × Dg) (detect : R → List Bool) :
    Nat → Nat → List R → List (Nat × Nat × Dg × Dg)
  | _, _, [] => []
  | row, leaf, r :: rs =>
    let tail := positions target detect (row+1) (leaf+1) rs
    if (detect r).all id then (row,leaf,target r) :: tail else tail

/-- Receipt order is oldest first. A missing or extra record fails the
entire check, even when the affected row would have been a miss. -/
def scan {R : Type} (target : R → Dg × Dg) (detect : R → List Bool) :
    Nat → Nat → List R → List (List (Option Bool)) → Option (List (Nat × Nat × Dg × Dg))
  | _, _, [], [] => some []
  | row, leaf, r :: rs, w :: ws => do
    let hit ← intersection (detect r) w
    let tail ← scan target detect (row+1) (leaf+1) rs ws
    return if hit then (row,leaf,target r) :: tail else tail
  | _, _, _, _ => none

/-- The per-detector premise is needed only where a receipt exists.
Length and omission checks are obligations of the verifier itself. -/
def checkedBits {R : Type} (detect : R → List Bool) :
    List R → List (List (Option Bool)) → Prop
  | r :: rs, w :: ws => accurateReplies (detect r) w ∧ checkedBits detect rs ws
  | _, _ => True

/-- Decode all replies in each received row. Leave any mismatch in
the number of rows for `scan` to reject, without truncating its inputs. -/
def readRows (frames : List (List DetectorFrame)) : List (List (Option Bool)) :=
  frames.map (List.map DetectorFrame.read)

theorem checkedBits_of_frames {R : Type} {H : Comp} {Q : Asked} (safe : ¬ Broken H Q)
    (detect : R → List Bool) (rs : List R) (frames : List (List DetectorFrame))
    (verified : ∀ rowPair ∈ rs.zip frames,
      (detect rowPair.1).length = rowPair.2.length ∧
      ∀ p ∈ (detect rowPair.1).zip rowPair.2,
        ChainIn H Q Dg.zero (p.2.run p.1) ∧ ChainIn H Q Dg.zero p.2.claim ∧
        chain H (p.2.run p.1) = chain H p.2.claim) :
    checkedBits detect rs (readRows frames) := by
  induction rs generalizing frames with
  | nil => trivial
  | cons r rs ih =>
    cases frames with
    | nil => trivial
    | cons fs frames =>
      obtain ⟨len, row⟩ := verified (r, fs) List.mem_cons_self
      exact ⟨accurate_of_frames safe (detect r) fs len row,
        ih frames (fun p hp => verified p (List.mem_cons_of_mem _ hp))⟩

theorem scan_exact {R : Type} (target : R → Dg × Dg) (detect : R → List Bool)
    (row leaf : Nat) (rs : List R) (ws : List (List (Option Bool))) (got : List (Nat × Nat × Dg × Dg))
    (bits : checkedBits detect rs ws) (ok : scan target detect row leaf rs ws = some got) :
    got = positions target detect row leaf rs := by
  induction rs generalizing row leaf ws got with
  | nil =>
    cases ws with
    | nil => simpa [scan,positions] using ok.symm
    | cons => simp [scan] at ok
  | cons r rs ih =>
    cases ws with
    | nil => simp [scan] at ok
    | cons w ws =>
      simp only [checkedBits] at bits
      cases hw : intersection (detect r) w with
      | none => simp [scan,hw] at ok
      | some hit =>
        have h := intersection_exact _ _ _ bits.1 hw
        cases hs : scan target detect (row+1) (leaf+1) rs ws with
        | none => simp [scan,hw,hs] at ok
        | some tail =>
          have t := ih (row+1) (leaf+1) ws tail bits.2 hs
          simpa [scan,hw,hs,h,t,positions] using ok.symm

/-- The receiver checks a signed final digest and the count difference.
Together with the individual receipt contracts this suffices to read
exactly the same positions as a scan of the corresponding archive range.
The conclusion describes the padded public schedule and the unpadded
result. It concerns detector matches, which can include false positives. -/
theorem discovery_exact {R : Type} (H : Dg → R → Dg) (target : R → Dg × Dg) (detect : R → List Bool)
    (old supplied : Dg) (actual offered : List R)
    (count : actual.length = offered.length)
    (closed : archiveSuffix H old actual = archiveSuffix H supplied offered)
    (safe : ∀ a b x y, (a,x) ∈ suffixInputs H old actual →
      (b,y) ∈ suffixInputs H supplied offered → H a x = H b y → a = b ∧ x = y)
    (row leaf : Nat) (ws : List (List (Option Bool))) (got : List (Nat × Nat × Dg × Dg))
    (bits : checkedBits detect offered.reverse ws)
    (ok : scan target detect row leaf offered.reverse ws = some got)
    (rounds : Nat) (cover : Nat × Nat × Dg × Dg) (room : got.length ≤ 16 * rounds) :
    old = supplied ∧ (coverBatch rounds cover got).length = 16 * rounds ∧
    (coverBatch rounds cover got).take got.length = positions target detect row leaf actual.reverse := by
  obtain ⟨eq,rows⟩ := suffix_exact H old supplied actual offered count closed safe
  obtain ⟨size,take⟩ := cover_exact rounds cover got room
  refine ⟨eq,size,?_⟩
  rw [take,rows]
  exact scan_exact target detect row leaf offered.reverse ws got bits ok

/-- End-to-end discovery from paired append and wallet frames. The
caller supplies the two queried chains and their public input equality
for each detector, with no correctness premise on any decoded bit. -/
theorem discovery_from_frames {R : Type} {H : Comp} {Q : Asked} (safe : ¬ Broken H Q)
    (archive : Dg → R → Dg) (target : R → Dg × Dg) (detect : R → List Bool)
    (old supplied : Dg) (actual offered : List R)
    (count : actual.length = offered.length)
    (closed : archiveSuffix archive old actual = archiveSuffix archive supplied offered)
    (bound : ∀ a b x y, (a,x) ∈ suffixInputs archive old actual →
      (b,y) ∈ suffixInputs archive supplied offered → archive a x = archive b y → a = b ∧ x = y)
    (row leaf : Nat) (frames : List (List DetectorFrame)) (got : List (Nat × Nat × Dg × Dg))
    (verified : ∀ rowPair ∈ offered.reverse.zip frames,
      (detect rowPair.1).length = rowPair.2.length ∧
      ∀ p ∈ (detect rowPair.1).zip rowPair.2,
        ChainIn H Q Dg.zero (p.2.run p.1) ∧ ChainIn H Q Dg.zero p.2.claim ∧
        chain H (p.2.run p.1) = chain H p.2.claim)
    (ok : scan target detect row leaf offered.reverse (readRows frames) = some got)
    (rounds : Nat) (cover : Nat × Nat × Dg × Dg) (room : got.length ≤ 16 * rounds) :
    old = supplied ∧ (coverBatch rounds cover got).length = 16 * rounds ∧
    (coverBatch rounds cover got).take got.length = positions target detect row leaf actual.reverse :=
  discovery_exact archive target detect old supplied actual offered count closed bound row leaf
    (readRows frames) got (checkedBits_of_frames safe detect offered.reverse frames verified)
    ok rounds cover room

/-- A miss cannot hide a later ambiguous detector. -/
#tooth tooth_ambiguous_after_miss : ∀ (f : DetectorFrame), f.binding true = f.binding false →
    intersection [false, true] [some false, f.read] = none := by
  intro f eq
  by_cases h : f.seen = f.binding false <;>
    simp [DetectorFrame.read, readBit, eq, h, intersection]

#assert_std_axioms accurate_of_frames checkedBits_of_frames discovery_from_frames tooth_ambiguous_after_miss
#assert_std_axioms verifyRefresh_sound live_refresh tooth_unmatched_removal checked_refresh_exact
#assert_std_axioms scan_exact discovery_exact
#assert_std_axioms suffix_exact readBit_exact detector_exact intersection_exact
#assert_std_axioms tailD_bwp filterBit_bwp refresh_exact cover_exact publishAppend_bwp
#assert_std_axioms checkRanges_bwp finish_bwp bindAndFinish_bwp frame_binding checkFrame_bwp index_bound batch_fresh appendM openM spendM book filteredBook spendBook walletBook
#eval show IO Unit from do
  unless valid (book 0) && valid (book 8377) && (filteredBook ⟨3,1,3⟩).any valid &&
      (spendBook 39 true).any valid && (walletBook 40).any valid do
    throw (IO.userError "frontier or opening region failed a structural check")
end PanZk.Pool.ObliviousFrontierSync
