-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredCredentialLeg
import PanZk.Zkvm.SolanaSquaredDirectoryBookSound
import PanZk.Zkvm.SolanaSquaredPool5LegSound
import Dsig.Tooth

/-! Soundness from the two entry regions. The state book binds a rotation
to an issuer leg. Signature verification belongs to the enclosing step.
For actions the proof below extracts the checks from the same stream on
which the installed verifier returned success, including the selected
choice, recipient, counted post-state and empty-to-spent Merkle update. -/
namespace PanZk.Zkvm.SolanaSquared.CredentialLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (heapStream Streams)
open PanZk.Zkvm.TransparentMachine (Child describes nameOf readBy IsProof has_of)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound (HidingChildOf OpeningShapeOk HidingVerified)
open Dsig.Spine (BinPcsShape)

set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Words := Nat → Word
def values (V : Words) (x : Header) : Words := fun i => V (x i).id

structure Terms where
  schema : Word
  mask : Word
  lo : Word
  hi : Word
  options : Word
  poll : Word
  shown : Dg
  fifth : Word
  sixth : Word
  desc : Dg
  issuer : Dg
  signer : Dg
  pollScope : Dg
  pollCap : Dg
  faucetCap : Dg
  registry : Dg

def terms (x : Words) (schema mask lo hi count poll : Word) : Terms :=
  ⟨schema, mask, lo, hi, count, poll, dgS x 24, x 28, x 29, dgS x 32, dgS x 36,
    dgS x 40, dgS x 44, dgS x 48, dgS x 52, dgS x 56⟩

def actTerms (x : Words) := terms x (x 20) (x 21) (x 22) (x 23) (x 18) (x 19)
def wordTerms (x : Words) := terms x (x 18) (x 19) (x 20) (x 21) (x 17) (x 22)

def Terms.blocks (t : Terms) : List Dg :=
  [⟨tagCredDoor,t.schema,t.mask,t.lo⟩,⟨t.hi,t.options,t.poll,0⟩,t.shown,⟨t.fifth,t.sixth,0,0⟩,
    t.desc,t.issuer,t.signer,t.pollScope,t.pollCap,t.faucetCap,t.registry]

structure State where
  era : Word
  count : Word
  root : Dg
  scope : Dg
  tally : Dg
  claims : Dg
  tags : Dg

def State.blocks (s : State) : List Dg :=
  [⟨tagCredState,s.era,s.count,0⟩,s.root,s.scope,s.tally,s.claims,s.tags]

def Opens (H : Comp) (Q : Asked) (digest : Dg) (blocks : List Dg) :=
  digest = chain H blocks ∧ ChainIn H Q Dg.zero blocks

structure Pinned (H : Comp) (Q : Asked) (digest : Dg) (t : Terms) : Prop where
  opened : Opens H Q digest t.blocks
  desc : t.desc ≠ Dg.zero
  issuer : t.issuer ≠ Dg.zero
  signer : t.signer ≠ Dg.zero
  poll : t.pollScope ≠ Dg.zero
  lower : 2 ≤ t.options.toNat
  upper : t.options.toNat ≤ 16
  range : t.lo.toNat ≤ t.hi.toNat

variable {H : Comp} {Q : Asked}

theorem terms_unique (nb : ¬ Book.Broken H Q) {d : Dg} {a b : Terms}
    (ha : Opens H Q d a.blocks) (hb : Opens H Q d b.blocks) : a = b := by
  have eq := chain_eq nb ha.2 hb.2 (ha.1.symm.trans hb.1)
  cases a; cases b
  simpa [Terms.blocks, and_assoc] using eq

theorem state_unique (nb : ¬ Book.Broken H Q) {d : Dg} {a b : State}
    (ha : Opens H Q d a.blocks) (hb : Opens H Q d b.blocks) : a = b := by
  have eq := chain_eq nb ha.2 hb.2 (ha.1.symm.trans hb.1)
  cases a; cases b
  simpa [State.blocks, and_assoc] using eq

section Rules
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Words}
    {g : W .mask} {n : Nat} {es : ESt} {x : Header}

def Below (x : Header) (n : Nat) := ∀ i, (x i).id < n

theorem Below.mono {m : Nat} (h : Below x n) (l : n ≤ m) : Below x m :=
  fun i => Nat.lt_of_lt_of_le (h i) l

theorem Below.dg (h : Below x n) (i : Nat) : (block x i).Lt n :=
  ⟨h i,h (i+1),h (i+2),h (i+3)⟩

theorem block_v (i : Nat) : (block x i).v V = dgS (values V x) i := rfl

private theorem header_bwp (k : Nat) :
    SemBWP mem sponge C V g true n es (headerM k) (fun x m _ => Below x m) := by
  unfold headerM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro zero _ _ _ ⟨_, hz, _, _⟩
  refine (cellsM_bwp k hz).step ?_
  intro l _ _ hle ⟨_, _, hl⟩
  refine .pure fun _ _ _ i => ?_
  rw [show l.toArray[i]? = l[i]? by simp]
  cases h : l[i]? with
  | none => exact Nat.lt_of_lt_of_le hz hle
  | some u => exact hl u (List.mem_of_getElem? h)

private theorem different_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (differentM a b) (fun _ _ _ => a.v V ≠ b.v V) := by
  unfold differentM
  bfrag eqD_bwp ha hb with e he
  bstep neg hneg
  bstep ok hok
  refine .pure fun _ _ _ h => ?_
  rw [hneg, BitVec.getLsbD_not, he, h] at hok
  simp at hok

private theorem zero_v {z : Wire} (hz : V z.id = 0#64) :
    DW.v V ⟨z,z,z,z⟩ = Dg.zero := Dg.ext hz hz hz hz

private theorem dwAt_lt {i : Nat} (h : i + 3 < n) : (dwAt i).Lt n :=
  ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩

local macro "xd" hx:ident : tactic => `(tactic|
  exact (($hx).dg _).mono (by omega))
local macro "xw" hx:ident : tactic => `(tactic|
  exact Nat.lt_of_lt_of_le ($hx _) (by omega))
local macro "xall" hx:ident : tactic => `(tactic| repeat first
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.2 ⟨by first | xd $hx | dlt | exact
      ⟨by first | xw $hx | wlt, by first | xw $hx | wlt, by first | xw $hx | wlt, by first | xw $hx | wlt⟩, ?_⟩)

private theorem terms_bwp (hs : IsComp H Q sponge) (hx : Below x n) (hn : 11 ≤ n)
    {s a l u k p : Wire} (ls : s.id < n) (la : a.id < n) (ll : l.id < n) (lu : u.id < n)
    (lk : k.id < n) (lp : p.id < n) :
    SemBWP mem sponge C V g true n es (termsM x s a l u k p) (fun _ _ _ =>
      Pinned H Q ((dwAt 6).v V) (terms (values V x) (V s.id) (V a.id) (V l.id) (V u.id) (V k.id) (V p.id))) := by
  unfold termsM
  bstep z hz
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ desc
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ issuer
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ signer
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ poll
  bstep two ht
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,lower⟩
  bstep cap hc
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,upper⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,range⟩
  bstep tag htag
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with t h
  refine (sameD_bwp (by dlt) (dwAt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_,same⟩
  rw [zero_v hz] at desc issuer signer poll
  rw [ht] at lower
  rw [hc] at upper
  rw [same rfl,zero_v hz] at h
  simp only [List.map_cons,List.map_nil,DW.v,htag,hz] at h
  exact .pure fun _ _ _ => ⟨h,desc,issuer,signer,poll,lower rfl,upper rfl,range rfl⟩

private theorem state_bwp (hs : IsComp H Q sponge) {e k : Wire} {r s t c a : DW}
    (he : e.id < n) (hk : k.id < n) (hr : r.Lt n) (hs' : s.Lt n) (ht : t.Lt n) (hc : c.Lt n) (ha : a.Lt n) :
    SemBWP mem sponge C V g true n es (stateM e k r s t c a) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      Opens H Q (o.v V) (State.blocks ⟨V e.id,V k.id,r.v V,s.v V,t.v V,c.v V,a.v V⟩)) := by
  unfold stateM
  bstep z hz
  bstep tag htag
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o _ _ _ ⟨_,ho,h⟩
  have h := h rfl
  rw [zero_v hz] at h
  simp only [List.map_cons,List.map_nil,DW.v,htag,hz] at h
  exact ⟨by omega,ho,h⟩

def bump (w : Word) (i : Nat) (v : Word) : Word :=
  if w = BitVec.ofNat 64 i then v + 1 else v

def bumpFour (w : Word) (i : Nat) (d : Dg) : Dg :=
  ⟨bump w i d.a, bump w (i+1) d.b, bump w (i+2) d.c, bump w (i+3) d.d⟩

def Grows (w : Word) (i : Nat) (d : Dg) : Prop :=
  d.a.toNat ≤ (bump w i d.a).toNat ∧ d.b.toNat ≤ (bump w (i+1) d.b).toNat ∧
  d.c.toNat ≤ (bump w (i+2) d.c).toNat ∧ d.d.toNat ≤ (bump w (i+3) d.d).toNat

private theorem bump_bwp {w a : Wire} (i : Nat) (hw : w.id < n) (ha : a.id < n) :
    SemBWP mem sponge C V g true n es (bumpM w i a) (fun o m _ => n ≤ m ∧ o.id < m ∧
      V o.id = bump (V w.id) i (V a.id) ∧ (V a.id).toNat ≤ (V o.id).toNat) := by
  unfold bumpM
  bstep j hj
  bstep hit hh
  bstep inc hi
  bstep next hn
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,hle⟩
  rw [hh, maskOf_getLsbD_zero, hj, hi] at hn
  exact .pure fun _ _ _ => ⟨by omega,by wlt,by simpa [bump] using hn,hle rfl⟩

private theorem four_bwp {w : Wire} {d : DW} (i : Nat) (hw : w.id < n) (hd : d.Lt n) :
    SemBWP mem sponge C V g true n es (bumpFourM w i d) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.v V = bumpFour (V w.id) i (d.v V) ∧ Grows (V w.id) i (d.v V)) := by
  obtain ⟨_,_,_,_⟩ := hd
  unfold bumpFourM
  bfrag bump_bwp _ (by wlt) (by wlt) with a ha
  bfrag bump_bwp _ (by wlt) (by wlt) with b hb
  bfrag bump_bwp _ (by wlt) (by wlt) with c hc
  bfrag bump_bwp _ (by wlt) (by wlt) with e he
  obtain ⟨ea,la⟩ := ha
  obtain ⟨eb,lb⟩ := hb
  obtain ⟨ec,lc⟩ := hc
  obtain ⟨ee,le⟩ := he
  rw [ea] at la
  rw [eb] at lb
  rw [ec] at lc
  rw [ee] at le
  exact .pure fun _ _ _ => ⟨by omega,by dlt,Dg.ext ea eb ec ee,la,lb,lc,le⟩

def tallyBlocks (a b c d : Dg) : List Dg := [⟨tagCredTally,0,0,0⟩,a,b,c,d]

def tallies (x : Words) := tallyBlocks (dgS x 76) (dgS x 80) (dgS x 84) (dgS x 88)

def counted (x : Words) (w : Word) := tallyBlocks
  (bumpFour w 0 (dgS x 76)) (bumpFour w 4 (dgS x 80))
  (bumpFour w 8 (dgS x 84)) (bumpFour w 12 (dgS x 88))

def NoWrap (x : Words) (w : Word) : Prop :=
  Grows w 0 (dgS x 76) ∧ Grows w 4 (dgS x 80) ∧ Grows w 8 (dgS x 84) ∧ Grows w 12 (dgS x 88)

private theorem tally_bwp (hs : IsComp H Q sponge) {a b c d : DW}
    (ha : a.Lt n) (hb : b.Lt n) (hc : c.Lt n) (hd : d.Lt n) :
    SemBWP mem sponge C V g true n es (tallyM a b c d) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      Opens H Q (o.v V) (tallyBlocks (a.v V) (b.v V) (c.v V) (d.v V))) := by
  unfold tallyM
  bstep z hz
  bstep tag ht
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o _ _ _ ⟨_,ho,h⟩
  have h := h rfl
  rw [zero_v hz] at h
  simp only [List.map_cons,List.map_nil,DW.v,ht,hz] at h
  exact ⟨by omega,ho,h⟩

private theorem count_bwp (hs : IsComp H Q sponge) (hx : Below x n) {w : Wire} (hw : w.id < n) :
    SemBWP mem sponge C V g true n es (countM x w) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      Opens H Q (o.v V) (counted (values V x) (V w.id)) ∧ NoWrap (values V x) (V w.id)) := by
  unfold countM
  bfrag four_bwp _ (by wlt) (by xd hx) with a ha
  bfrag four_bwp _ (by wlt) (by xd hx) with b hb
  bfrag four_bwp _ (by wlt) (by xd hx) with c hc
  bfrag four_bwp _ (by wlt) (by xd hx) with d hd
  refine (tally_bwp hs (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_,ho,h⟩
  rw [ha.1,hb.1,hc.1,hd.1] at h
  exact ⟨by omega,ho,h,ha.2,hb.2,hc.2,hd.2⟩

def packed (b : Dg) : List Word :=
  [ctxTagWords.getD 0 0,ctxTagWords.getD 1 0,ctxTagWords.getD 2 0,
    ctxTagWords.getD 3 0 ^^^ (b.a <<< 48), (b.a >>> 16) ^^^ (b.b <<< 48),
    (b.b >>> 16) ^^^ (b.c <<< 48), (b.c >>> 16) ^^^ (b.d <<< 48), b.d >>> 16]

private theorem pack_bwp {b : DW} (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (packContextM b) (fun l m _ =>
      n ≤ m ∧ (∀ a ∈ l, a.id < m) ∧ l.map (fun w => V w.id) = packed (b.v V)) := by
  obtain ⟨_,_,_,_⟩ := hb
  unfold packContextM
  bstep a ha
  bstep t ht
  bstep c hc
  bstep d hd
  bstep m hm
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro e _ _ _ ⟨_,_,_,he⟩
  bstep p hp
  bstep q hq
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro f _ _ _ ⟨_,_,_,hf⟩
  bstep r hr
  bstep s hs
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro u _ _ _ ⟨_,_,_,hu⟩
  bstep v hv
  bstep w hw
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro y _ _ _ ⟨_,_,_,hy⟩
  bstep z hz
  refine .pure fun _ _ _ => ⟨by omega,?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · simp only [List.map_cons,List.map_nil,ha,ht,hc,he,hd,hm,hf,hp,hq,hu,hr,hs,hy,hv,hw,hz]
    rfl

def Matches (s : Words) (i : Nat) : List Word → Prop
  | [] => True
  | v :: l => s (nameWords + i) = v ∧ Matches s (i+1) l

private theorem expect_bwp (i : Nat) (l : List Wire) {p : Wire}
    (hp : p.id < n) (hl : ∀ a ∈ l, a.id < n) :
    SemBWP mem sponge C V g true n es (expectM p i l) (fun _ _ _ =>
      Matches (heapStream mem (V p.id)) i (l.map (fun w => V w.id))) := by
  induction l generalizing i n es with
  | nil => exact .pure fun _ _ _ => trivial
  | cons a l ih =>
    unfold expectM
    have ha := hl a List.mem_cons_self
    bfrag wordM_bwp hp _ with u hu
    bstep ok eq
    refine (ih (i+1) (by wlt) (fun b h => Nat.lt_of_lt_of_le (hl b (List.mem_cons_of_mem _ h)) (by omega))).weaken ?_
    exact fun _ _ _ _ h => ⟨hu.symm.trans eq,h⟩

def voteBlocks (x : Words) (choice : Word) : List Dg :=
  [⟨tagCredVote,x 19,choice,0⟩,dgS x 44]

def claimBlocks (x : Words) (last : Dg) : List Dg :=
  [⟨tagCredClaim,x 16,0,0⟩,dgS x 96,last]

def actionBlocks (x : Words) (vote : Bool) : List Dg :=
  if vote then voteBlocks x (x 92) else claimBlocks x (dgS x 64)

def contextBlocks (H : Comp) (x : Words) (vote : Bool) : List Dg :=
  [dgS x 8,dgS x 4,chain H (actionBlocks x vote)]

private theorem binding_bwp (hs : IsComp H Q sponge) (hx : Below x n)
    {v : W .mask} (hv : v.id < n) :
    let w := values V x
    let vote := (V v.id).getLsbD 0
    SemBWP mem sponge C V g true n es (bindingM x v) (fun b m _ => n ≤ m ∧ b.Lt m ∧
      Opens H Q (b.v V) (contextBlocks H w vote) ∧ ChainIn H Q Dg.zero (actionBlocks w vote)) := by
  dsimp only
  unfold bindingM
  bstep z hz
  bstep tv htv
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with a ha
  bstep tc htc
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with b hb
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with act hact
  refine (chainM_bwp hs _ (by dlt) (by xall hx)).weaken ?_
  intro o _ _ _ ⟨_,ho,h⟩
  have h := h rfl
  rw [zero_v hz] at ha hb h
  simp only [List.map_cons,List.map_nil,hact,ha.1,hb.1] at h
  simp only [List.map_cons,List.map_nil,DW.v,htv,htc,hz] at ha hb h
  cases eq : (V v.id).getLsbD 0
  · rw [eq] at h
    exact ⟨by omega,ho,h,hb.2⟩
  · rw [eq] at h
    exact ⟨by omega,ho,h,ha.2⟩

def nextClaims (H : Comp) (x : Words) (vote : Bool) (tag : Dg) :=
  if vote then dgS x 68 else H (dgS x 68) (chain H (claimBlocks x tag))

private theorem claim_bwp (hs : IsComp H Q sponge) (hx : Below x n)
    {v : W .mask} {tag : DW} (hv : v.id < n) (ht : tag.Lt n) :
    SemBWP mem sponge C V g true n es (claimM x v tag) (fun o m _ => n ≤ m ∧ o.Lt m ∧
      o.v V = nextClaims H (values V x) ((V v.id).getLsbD 0) (tag.v V)) := by
  unfold claimM
  bstep z hz
  bstep t htag
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with entry he
  bfrag hashD_bwp hs (by xd hx) (by dlt) with updated hu
  refine (muxD_bwp (by wlt) (by xd hx) (by dlt)).weaken ?_
  intro o _ _ _ ⟨_,ho,h⟩
  rw [zero_v hz] at he
  rw [hu.1,he.1] at h
  simp only [List.map_cons,List.map_nil,DW.v,htag,hz] at h
  exact ⟨by omega,ho,h⟩

/-- The 55 public words and packed context are observations of the same
verified child, with no member-supplied copy of the public statement. -/
structure Presented (s : Words) (t : Terms) (root : Dg) (era slot : Word)
    (scope tag cap binding : Dg) : Prop where
  current : dgS s (nameWords + 0) = root
  issuer : dgS s (nameWords + 4) = t.issuer
  schema : s (nameWords + 8) = t.schema
  epoch : s (nameWords + 9) = era
  mask : s (nameWords + 10) = t.mask
  shown : dgS s (nameWords + 11) = t.shown
  fifth : s (nameWords + 15) = t.fifth
  sixth : s (nameWords + 16) = t.sixth
  lo : s (nameWords + 17) = t.lo
  hi : s (nameWords + 18) = t.hi
  scope_eq : dgS s (nameWords + 19) = scope
  nullifier : dgS s (nameWords + 23) = tag
  capability : dgS s (nameWords + 27) = cap
  registry : dgS s (nameWords + 31) = t.registry
  live : slot.toNat ≤ (s (nameWords + 41)).toNat
  context : Matches s 47 (packed binding)

private theorem verify_bwp (hx : Below x n) {scope cap binding : DW}
    (hs : scope.Lt n) (hc : cap.Lt n) (hb : binding.Lt n) :
    let w := values V x
    SemBWP mem sponge C V g true n es (verifyM x scope cap binding) (fun tag m _ =>
      n ≤ m ∧ tag.Lt m ∧ Closing.Checked C mem (w 14) (actTerms w).desc ∧
      Presented (Closing.outOf mem (w 14)) (actTerms w) (dgS w 60) (w 16) (w 13)
        (scope.v V) (tag.v V) (cap.v V) (binding.v V)) := by
  dsimp only
  unfold verifyM
  bstep zero hz
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by xw hx))).step ?_
  intro _ _ _ _ _
  refine (childM_bwp (by xw hx)).step ?_
  intro o _ _ _ ⟨_,_,even,low,called,ho⟩
  have stream : heapStream mem (V o.id) = Closing.outOf mem (V (x 14).id) := by rw [ho]; rfl
  bfrag fourM_bwp (by wlt) 0 0 with desc hd
  refine (sameD_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,ed⟩
  bfrag fourM_bwp (by wlt) nameWords 0 with root hr
  refine (sameD_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,er⟩
  bfrag fourM_bwp (by wlt) nameWords 4 with issuer hi
  refine (sameD_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,ei⟩
  refine (expect_bwp 8 _ (by wlt) (by
    repeat first | exact fun _ h => absurd h List.not_mem_nil
                 | refine List.forall_mem_cons.2 ⟨by xw hx, ?_⟩)).step ?_
  intro _ _ _ _ matched
  bfrag fourM_bwp (by wlt) nameWords 19 with sc hsc
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,esc⟩
  bfrag fourM_bwp (by wlt) nameWords 27 with cp hcp
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,ecp⟩
  bfrag fourM_bwp (by wlt) nameWords 31 with reg hreg
  refine (sameD_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,ereg⟩
  bfrag wordM_bwp (by wlt) _ with expiry he
  refine (SemBWP.of_semWP (wp_requireLeW (by xw hx) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,live⟩
  refine (pack_bwp (by dlt)).step ?_
  intro ctx _ _ _ ⟨_,hl,packedEq⟩
  refine (expect_bwp 47 _ (by wlt) hl).step ?_
  intro _ _ _ _ context
  refine (fourM_bwp (by wlt) nameWords 23).weaken ?_
  intro tag m _ _ ⟨_,ht,tagEq⟩
  rw [packedEq] at context
  rw [he] at live
  rw [stream] at hd hr hi hsc hcp hreg live context tagEq matched
  simp only [List.map_cons,List.map_nil,Matches] at matched
  obtain ⟨s,e,mask,a,b,c,d,fifth,sixth,lo,hi',_⟩ := matched
  exact ⟨by omega,ht,⟨even,low,called,((ed rfl).trans hd).symm⟩,
    ⟨((er rfl).trans hr).symm,((ei rfl).trans hi).symm,s,e,mask,Dg.ext a b c d,
      fifth,sixth,lo,hi',((esc rfl).trans hsc).symm,tagEq.symm,
      ((ecp rfl).trans hcp).symm,((ereg rfl).trans hreg).symm,live rfl,context⟩⟩

def Returned (mem : Heap) (ret : Word) (x : Words) : Prop :=
  (List.range 17).map (spineWord mem (mem ret).2) =
    [0#64,0#64,0#64] ++ (dgS x 0).words ++ [x 12,x 13] ++ (dgS x 4).words ++ (dgS x 8).words

def result (mem : Heap) (ret : Word) := recAt mem (mem ret).1

def standing (x : Words) : State :=
  ⟨x 14,x 16,dgS x 60,dgS x 64,dgS x 68,dgS x 72,dgS x 76⟩

def rotated (x : Words) : State :=
  { standing x with era := x 15, root := dgS x 80, scope := dgS x 84 }

def saltBlocks (key : Dg) (old new : State) : List Dg :=
  [⟨tagCredWord,old.era,new.era,0⟩,key,old.root,old.scope,new.root,new.scope]

structure Rotation (H : Comp) (Q : Asked) (pre config post : Dg) (x : Words) : Prop where
  pinned : Pinned H Q config (wordTerms x)
  before : Opens H Q pre (standing x).blocks
  after : Opens H Q post (rotated x).blocks
  advancing : (x 14).toNat ≤ (x 15).toNat
  root : (rotated x).root ≠ Dg.zero
  scope : (rotated x).scope ≠ Dg.zero
  distinct : (rotated x).scope ≠ (wordTerms x).pollScope
  stable : x 14 = x 15 → (rotated x).scope = (standing x).scope
  salt : Opens H Q (dgS x 88) (saltBlocks (dgS x 4) (standing x) (rotated x))
  asked : Q (dgS x 88) Dg.zero
  tx : Opens H Q (dgS x 0) [H (dgS x 88) Dg.zero,dgS x 4,(wordTerms x).signer]

def WordRun (H : Comp) (Q : Asked) (mem : Heap) (pre config : Dg) (ret : Word) :=
  ∃ x, Returned mem ret x ∧ Rotation H Q pre config (result mem ret) x

private theorem word_bwp (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es wordProg (fun r _ _ =>
      WordRun H Q mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold wordProg
  refine (header_bwp _).step ?_
  intro x _ _ _ hx
  bstep z hz
  refine (terms_bwp hs (hx.mono (by omega)) (by omega)
    (by xw hx) (by xw hx) (by xw hx) (by xw hx) (by xw hx) (by xw hx)).step ?_
  intro _ _ _ _ pinned
  bfrag state_bwp hs (by xw hx) (by xw hx) (by xd hx) (by xd hx) (by xd hx) (by xd hx) (by xd hx) with pre before
  refine (sameD_bwp (by dlt) (dwAt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_,ep⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by xw hx) (by xw hx))).step ?_
  intro _ _ _ _ ⟨_,_,era⟩
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ root
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ scope
  refine (different_bwp (by xd hx) (by xd hx)).step ?_
  intro _ _ _ _ distinct
  refine (SemBWP.of_semWP (wp_eqW (by xw hx) (by xw hx))).step ?_
  intro same _ _ _ ⟨_,_,_,eq⟩
  bfrag muxD_bwp (by wlt) (by xd hx) (by xd hx) with chosen hc
  refine (sameD_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,ec⟩
  bfrag state_bwp hs (by xw hx) (by xw hx) (by xd hx) (by xd hx) (by xd hx) (by xd hx) (by xd hx) with post after
  bstep tag ht
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with salt saltEq
  refine (sameD_bwp (by dlt) (by xd hx)).step ?_
  intro _ _ _ _ ⟨_,esalt⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with salted eh
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with tx txEq
  refine (sameD_bwp (by dlt) (by xd hx)).step ?_
  intro _ _ _ _ ⟨_,etx⟩
  refine (DirectoryFrame.resultM_bwp (by dlt) (by dlt) (by xd hx) (by xd hx)
    (by xw hx) (by xw hx) (by wlt) hz).weaken ?_
  intro r _ _ _ ⟨_,_,out,spine⟩
  simp only [List.map_cons,List.map_nil] at saltEq
  rw [ep rfl] at before
  rw [zero_v hz] at root scope saltEq eh txEq
  rw [esalt rfl] at saltEq eh
  rw [etx rfl] at txEq spine
  simp only [List.map_cons,List.map_nil,eh.1] at txEq
  rw [← out] at after
  simp only [DW.v,ht,hz] at saltEq
  refine ⟨values V x,spine,pinned,before,after,era rfl,root,scope,distinct,?_,saltEq,eh.2,txEq⟩
  intro he
  change V (x 14).id = V (x 15).id at he
  simp only [eq,maskOf_getLsbD_zero,he,decide_true,↓reduceIte] at hc
  exact (ec rfl).trans hc

def isVote (x : Words) : Bool := decide (x 15 = 1#64)
def selected (x : Words) : Word := if isVote x then x 92 else 16
def actScope (x : Words) := if isVote x then dgS x 44 else dgS x 64
def actCap (x : Words) := if isVote x then dgS x 48 else dgS x 52

def priorState (H : Comp) (x : Words) : State :=
  ⟨x 16,x 17,dgS x 60,dgS x 64,chain H (tallies x),dgS x 68,dgS x 72⟩

def nextState (H : Comp) (x : Words) (tag tags : Dg) : State :=
  { priorState H x with
    count := bump (selected x) 16 (x 17)
    tally := chain H (counted x (selected x))
    claims := nextClaims H x (isVote x) tag
    tags := tags }

/-- `tx` is the digest of a transaction of `key` alone, under the salt at `salt`. -/
structure Alone (H : Comp) (Q : Asked) (tx key salt : Dg) : Prop where
  asked : Q salt Dg.zero
  opened : Opens H Q tx [H salt Dg.zero,key]

private theorem alone_bwp (hs : IsComp H Q sponge) (hx : Below x n) (i : Nat) :
    SemBWP mem sponge C V g true n es (aloneM x i) (fun _ _ _ =>
      Alone H Q (dgS (values V x) 0) (dgS (values V x) 4) (dgS (values V x) i)) := by
  unfold aloneM
  bstep z hz
  bfrag hashD_bwp hs (by xd hx) (by dlt) with salted eh
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with tx txEq
  refine (sameD_bwp (by dlt) (by xd hx)).weaken ?_
  intro _ _ _ _ ⟨_,etx⟩
  rw [zero_v hz] at eh txEq
  rw [etx rfl] at txEq
  simp only [List.map_cons,List.map_nil,eh.1] at txEq
  exact ⟨eh.2,txEq⟩

structure Action (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (pre config post : Dg) (x : Words) (tag tags binding : Dg) : Prop where
  pinned : Pinned H Q config (actTerms x)
  before : Opens H Q pre (priorState H x).blocks
  after : Opens H Q post (nextState H x tag tags).blocks
  live : (priorState H x).root ≠ Dg.zero
  kind : x 15 = if isVote x then 1#64 else 2#64
  choice : (x 92).toNat < (actTerms x).options.toNat
  recipient : (if isVote x then actScope x else dgS x 96) ≠ Dg.zero
  action : ChainIn H Q Dg.zero (actionBlocks x (isVote x))
  bound : Opens H Q binding (contextBlocks H x (isVote x))
  checked : Closing.Checked C mem (x 14) (actTerms x).desc
  presented : Presented (Closing.outOf mem (x 14)) (actTerms x) (priorState H x).root
    (priorState H x).era (x 13) (actScope x) tag (actCap x) binding
  fresh : DirectoryFrame.EntersTag H Q (actScope x) tag (priorState H x).tags tags
  openedTally : ChainIn H Q Dg.zero (tallies x)
  closedTally : ChainIn H Q Dg.zero (counted x (selected x))
  safe : NoWrap x (selected x)
  claims : (x 17).toNat ≤ (nextState H x tag tags).count.toNat
  alone : Alone H Q (dgS x 0) (dgS x 4) (dgS x 1124)

def ActRun (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (pre config : Dg) (ret : Word) : Prop :=
  ∃ x tag tags binding, Returned mem ret x ∧ Action H Q C mem pre config (result mem ret) x tag tags binding

set_option maxHeartbeats 5000000 in
private theorem act_bwp (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es entryProg (fun r _ _ =>
      ActRun H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold entryProg
  refine (header_bwp _).step ?_
  intro x _ _ _ hx
  bstep z hz
  refine (terms_bwp hs (hx.mono (by omega)) (by omega)
    (by xw hx) (by xw hx) (by xw hx) (by xw hx) (by xw hx) (by xw hx)).step ?_
  intro _ _ _ _ pinned
  bfrag tally_bwp hs (by xd hx) (by xd hx) (by xd hx) (by xd hx) with tally ht
  bfrag state_bwp hs (by xw hx) (by xw hx) (by xd hx) (by xd hx) (by dlt) (by xd hx) (by xd hx) with pre before
  refine (sameD_bwp (by dlt) (dwAt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_,ep⟩
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ root
  bstep one h1
  refine (SemBWP.of_semWP (wp_eqW (by xw hx) (by wlt))).step ?_
  intro vote _ _ _ ⟨_,_,_,hv⟩
  bstep two h2
  bstep mode hm
  refine (SemBWP.of_semWP (wp_requireEqW (by xw hx) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,modeEq⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by xw hx) (by xw hx))).step ?_
  intro _ _ _ _ ⟨_,_,choice⟩
  bstep last hl
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by xw hx) (by wlt))).step ?_
  intro which _ _ _ ⟨_,_,_,hw⟩
  bfrag muxD_bwp (by wlt) (by xd hx) (by xd hx) with scope hsc
  bfrag muxD_bwp (by wlt) (by xd hx) (by xd hx) with cap hcap
  bfrag muxD_bwp (by wlt) (by dlt) (by xd hx) with recipient hrec
  refine (different_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ rnz
  bfrag binding_bwp hs (hx.mono (by omega)) (by wlt) with binding bindEq
  bfrag verify_bwp (hx.mono (by omega)) (by dlt) (by dlt) (by dlt) with tag proof
  bfrag DirectoryFrame.insertM_bwp hs (by dlt) (by dlt) (by xd hx) (by dlt) (zero_v hz)
    (fun i _ => by xd hx) with tags spent
  bfrag count_bwp hs (hx.mono (by omega)) (by wlt) with next countedEq
  bfrag claim_bwp hs (hx.mono (by omega)) (by wlt) (by dlt) with claims claimEq
  bfrag bump_bwp _ (by wlt) (by xw hx) with count inc
  bfrag state_bwp hs (by xw hx) (by wlt) (by xd hx) (by xd hx) (by dlt) (by dlt) (by dlt) with post after
  refine (alone_bwp hs (hx.mono (by omega)) 1124).step ?_
  intro _ _ _ _ solo
  refine (DirectoryFrame.resultM_bwp (by dlt) (by xd hx) (by xd hx) (by xd hx)
    (by xw hx) (by xw hx) (by wlt) hz).weaken ?_
  intro r _ _ _ ⟨_,_,out,spine⟩
  have bit : (V vote.id).getLsbD 0 = isVote (values V x) := by
    rw [hv,maskOf_getLsbD_zero,h1]; rfl
  rw [ep rfl,ht.1] at before
  rw [zero_v hz] at root rnz
  rw [bit,h1,h2] at hm
  rw [bit,hl] at hw
  rw [hrec,hsc,bit] at rnz
  rw [hsc,hcap,bit] at proof
  rw [hsc,bit] at spent
  rw [bit] at bindEq claimEq
  rw [hw] at countedEq inc
  rw [← out,inc.1,countedEq.1.1,claimEq] at after
  have safe := inc.2
  rw [inc.1] at safe
  exact ⟨values V x,tag.v V,tags.v V,binding.v V,spine,pinned,before,after,root,
    (modeEq rfl).trans hm,choice rfl,rnz,bindEq.2,bindEq.1,proof.1,proof.2,spent,ht.2,
    countedEq.1.2,countedEq.2,safe,solo⟩

/-! ## The pass -/

def held (x : Words) : State := ⟨x 16,x 17,dgS x 60,dgS x 64,dgS x 76,dgS x 68,dgS x 72⟩
def approvalBlocks (x : Words) : List Dg := [⟨tagCredPass,x 92,0,0⟩,dgS x 0]
def passBlocks (H : Comp) (x : Words) : List Dg := [dgS x 8,dgS x 4,chain H (approvalBlocks x)]

/-- A holder that the account's terms let in, by the list that stands, approves the transaction `dgS x 0` until the slot `x 92`. -/
structure Pass (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap)
    (pre config : Dg) (x : Words) (tag binding : Dg) : Prop where
  pinned : Pinned H Q config (actTerms x)
  opened : Opens H Q pre (held x).blocks
  live : (held x).root ≠ Dg.zero
  before : (x 13).toNat ≤ (x 92).toNat
  approval : ChainIn H Q Dg.zero (approvalBlocks x)
  bound : Opens H Q binding (passBlocks H x)
  checked : Closing.Checked C mem (x 14) (actTerms x).desc
  presented : Presented (Closing.outOf mem (x 14)) (actTerms x) (held x).root
    (held x).era (x 13) Dg.zero tag (actTerms x).pollCap binding

/-- The account is left as it was. -/
def PassRun (H : Comp) (Q : Asked) (C : SRec → Prop) (mem : Heap) (pre config : Dg) (ret : Word) : Prop :=
  ∃ x tag binding, Returned mem ret x ∧ result mem ret = pre ∧ Pass H Q C mem pre config x tag binding

private theorem approval_bwp (hs : IsComp H Q sponge) (hx : Below x n) :
    let w := values V x
    SemBWP mem sponge C V g true n es (approvalM x) (fun b m _ => n ≤ m ∧ b.Lt m ∧
      Opens H Q (b.v V) (passBlocks H w) ∧ ChainIn H Q Dg.zero (approvalBlocks w)) := by
  dsimp only
  unfold approvalM
  bstep z hz
  bstep t ht
  bfrag chainM_bwp hs _ (by dlt) (by xall hx) with a ha
  refine (chainM_bwp hs _ (by dlt) (by xall hx)).weaken ?_
  intro o _ _ _ ⟨_,ho,h⟩
  have h := h rfl
  rw [zero_v hz] at ha h
  simp only [List.map_cons,List.map_nil,ha.1] at h
  simp only [List.map_cons,List.map_nil,DW.v,ht,hz] at ha h
  exact ⟨by omega,ho,h,ha.2⟩

private theorem pass_bwp (hs : IsComp H Q sponge) (hn : 11 ≤ n) :
    SemBWP mem sponge C V g true n es passProg (fun r _ _ =>
      PassRun H Q C mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold passProg
  refine (header_bwp _).step ?_
  intro x _ _ _ hx
  bstep z hz
  refine (terms_bwp hs (hx.mono (by omega)) (by omega)
    (by xw hx) (by xw hx) (by xw hx) (by xw hx) (by xw hx) (by xw hx)).step ?_
  intro _ _ _ _ pinned
  bfrag state_bwp hs (by xw hx) (by xw hx) (by xd hx) (by xd hx) (by xd hx) (by xd hx) (by xd hx) with pre opened
  refine (sameD_bwp (by dlt) (dwAt_lt (by omega))).step ?_
  intro _ _ _ _ ⟨_,ep⟩
  refine (different_bwp (by xd hx) (by dlt)).step ?_
  intro _ _ _ _ root
  refine (SemBWP.of_semWP (wp_requireLeW (by xw hx) (by xw hx))).step ?_
  intro _ _ _ _ ⟨_,_,before⟩
  bfrag approval_bwp hs (hx.mono (by omega)) with binding bindEq
  bfrag verify_bwp (hx.mono (by omega)) (by dlt) (by xd hx) (by dlt) with tag proof
  refine (DirectoryFrame.resultM_bwp (by dlt) (by xd hx) (by xd hx) (by xd hx)
    (by xw hx) (by xw hx) (by wlt) hz).weaken ?_
  intro r _ _ _ ⟨_,_,out,spine⟩
  rw [zero_v hz] at root proof
  rw [ep rfl] at opened out
  exact ⟨values V x,tag.v V,binding.v V,spine,out,pinned,opened,root,before rfl,
    bindEq.2,bindEq.1,proof.1,proof.2⟩

private theorem entry_run (b : SemBook) (id : Nat) (name : String) (prog : SemM Wire)
    (P : Dg → Dg → Word → Prop)
    (srcEq : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 id →
      src = SemM.regionC id name 1 8 prog)
    (proof : ∀ (V : Words) (es : ESt), SemBWP mem sponge (BookSem b mem sponge) V ⟨10⟩ true 11 es prog
      (fun r _ _ => P ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)))
    {r : SRec} (run : BookSem b mem sponge r) (region : r.region = BitVec.ofNat 64 id)
    (status : r.status = 0#64) : P (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases run with
  | mk _ calls runs sub =>
    obtain ⟨src,hm,hid,len,rs,ret,_,st,filt,logOk⟩ := runs
    obtain rfl := srcEq src hm (hid.trans region)
    have logs : ∀ qr ∈ (evalSrc (SemM.regionC id name 1 8 prog) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (BookSem b mem sponge) qr := by
      intro qr hqr
      exact ⟨logOk qr hqr,fun c hc => sub c (by rw [← filt]; exact List.mem_filterMap.mpr ⟨qr,hqr,hc⟩)⟩
    have res := Closing.meets_of_bwp (sponge := sponge) (K := BookSem b mem sponge) (mem := mem)
      (P := fun _ _ cs => P (dgAt cs 0) (dgAt cs 4)) id name 1 8 prog
      (fun _ _ cs _ v e _ _ copy => by
        have pre : (dwAt 2).v v = dgAt cs 0 :=
          Dg.ext (copy 0 (by decide)) (copy 1 (by decide)) (copy 2 (by decide)) (copy 3 (by decide))
        have config : (dwAt 6).v v = dgAt cs 4 :=
          Dg.ext (copy 4 (by decide)) (copy 5 (by decide)) (copy 6 (by decide)) (copy 7 (by decide))
        exact (proof v e).weaken fun _ _ _ _ h => by rwa [pre,config] at h)
      r.arg0 r.arg1 r.fuelIn r.carry rs len (st.trans status) logs
    rwa [ret] at res

/-- An accepted issuer entry preserves the counters and spent tags and
returns the two-leg transaction of precisely this change of standing. -/
theorem word_sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem wordBook mem sponge r)
    (region : r.region = BitVec.ofNat 64 wordEntryId) (status : r.status = 0#64) :
    WordRun H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret :=
  entry_run wordBook wordEntryId "credential_word_entry" wordProg (WordRun H Q mem)
    (fun _ hm _ => List.mem_singleton.mp hm) (fun _ _ => word_bwp hs (Nat.le_refl _)) run region status

/-- Every accepted action opens the committed terms and state, calls the
pinned child, consumes its tag and returns the counted state and place. -/
theorem act_sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (region : r.region = BitVec.ofNat 64 entryId) (status : r.status = 0#64) :
    ActRun H Q (BookSem book mem sponge) mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  refine entry_run book entryId "uniform_vc_entry" entryProg (ActRun H Q (BookSem book mem sponge) mem)
    ?_ (fun _ _ => act_bwp hs (Nat.le_refl _)) run region status
  intro src hm he
  have lt := List.mem_map_of_mem (f := (·.regionId)) hm
  rw [book_ids,List.mem_range] at lt
  have e := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : src.regionId < 2^64),
      Nat.mod_eq_of_lt (by decide : entryId < 2^64)] at e
  exact has_of book 10 (by decide) book_ids 9 _ rfl src hm (by rw [e]; rfl)

/-- An accepted pass leaves the account as it was, and a holder whom its terms let in approved the transaction it returns. -/
theorem pass_sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem passBook mem sponge r)
    (region : r.region = BitVec.ofNat 64 entryId) (status : r.status = 0#64) :
    PassRun H Q (BookSem passBook mem sponge) mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  refine entry_run passBook entryId "credential_pass_entry" passProg (PassRun H Q (BookSem passBook mem sponge) mem)
    ?_ (fun _ _ => pass_bwp hs (Nat.le_refl _)) run region status
  intro src hm he
  have lt := List.mem_map_of_mem (f := (·.regionId)) hm
  rw [pass_ids,List.mem_range] at lt
  have e := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : src.regionId < 2^64),
      Nat.mod_eq_of_lt (by decide : entryId < 2^64)] at e
  exact has_of passBook 10 (by decide) pass_ids 9 _ rfl src hm (by rw [e]; rfl)

/-- What a program learns that opens its own transaction and finds the door among the accounts. The three programs of the
door's key are all there is to take a leg of it. A vote or a claim is of a transaction of the door alone, and the
issuer's word of the door and the issuer. So beside any other account the door's leg is a pass. -/
theorem accompanied_only_by_pass (nb : ¬ Book.Broken H Q) {x : Words} {salted : Dg} {keys : List Dg} {other : Dg}
    (tx : Opens H Q (dgS x 0) (salted :: keys)) (there : other ∈ keys) (notDoor : other ≠ dgS x 4) :
    (∀ {C mem pre config post tag tags binding}, ¬ Action H Q C mem pre config post x tag tags binding) ∧
    (∀ {pre config post}, Rotation H Q pre config post x → other = (wordTerms x).signer) := by
  constructor
  · intro C mem pre config post tag tags binding act
    have e := chain_eq nb tx.2 act.alone.opened.2 (tx.1.symm.trans act.alone.opened.1)
    rw [(List.cons.inj e).2,List.mem_singleton] at there
    exact notDoor there
  · intro pre config post rot
    have e := chain_eq nb tx.2 rot.tx.2 (tx.1.symm.trans rot.tx.1)
    rw [(List.cons.inj e).2] at there
    simp only [List.mem_cons,List.not_mem_nil,or_false] at there
    exact there.resolve_left notDoor

/-- The public stream used for policy, expiry, tag and context is the
very one attested by the hiding machine. The descriptor and circuit
well-formedness hypotheses concern the independently registered child. -/
theorem verified_action {dom : UInt8} (hs : IsComp H Q (realSponge 12 dom)) {r : SRec}
    (run : BookSem book mem (realSponge 12 dom) r)
    (region : r.region = BitVec.ofNat 64 entryId) (status : r.status = 0#64)
    {t : Terms} (nb : ¬ Book.Broken H Q) (termsPin : Opens H Q (dgAt r.carry 4) t.blocks)
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (pin : t.desc = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (desc : describes D child = true) (len : child.stated.length = 55)
    (hc : HidingChildOf c child) (wf : CircuitWf c) (shape : OpeningShapeOk c.sh p) :
    ∃ x tag tags binding, Returned mem r.ret x ∧
      Action H Q (BookSem book mem (realSponge 12 dom)) mem (dgAt r.carry 0) (dgAt r.carry 4)
        (result mem r.ret) x tag tags binding ∧ actTerms x = t ∧
      ((readBy mem (x 14).toNat ≠ D ∧ nameOf 12 (readBy mem (x 14).toNat) = nameOf 12 D) ∨
        ∃ S : Streams, IsProof child S ∧
          HidingVerified c p ((List.range 55).map fun j => (Closing.outOf mem (x 14) (nameWords + j)).toNat) S) := by
  obtain ⟨x,tag,tags,binding,ret,a⟩ := act_sound hs run region status
  have eq := terms_unique nb a.pinned.opened termsPin
  refine ⟨x,tag,tags,binding,ret,a,eq,?_⟩
  have name := a.checked.name.trans ((congrArg Terms.desc eq).trans pin)
  have h := Pool5Leg.credential_child_hiding_sound a.checked.even a.checked.low a.checked.call name desc hc wf shape
  rw [len] at h
  exact h

#assert_std_axioms terms_unique state_unique word_sound act_sound pass_sound accompanied_only_by_pass verified_action

/-! Refusals for the exact opening extracted by act_sound. Neither the
committee nor a native presentation checker is a hypothesis. -/

variable {pre config post tag tags binding : Dg} {w : Words}

#tooth foreign_root_refused :
    ∀ {s : State}, ¬ Book.Broken H Q → Opens H Q pre s.blocks →
      dgS (Closing.outOf mem (w 14)) nameWords ≠ s.root →
      ¬ Action H Q C mem pre config post w tag tags binding := by
  intro s nb opened wrong act
  have eq := state_unique nb act.before opened
  exact wrong (act.presented.current.trans (congrArg State.root eq))

#tooth revoked_root_refused :
    ∀ {old new : Words} {before : Dg}, ¬ Book.Broken H Q →
      Rotation H Q before config pre old →
      (standing old).root ≠ (rotated old).root →
      dgS (Closing.outOf mem (new 14)) nameWords = (standing old).root →
      ¬ Action H Q C mem pre config post new tag tags binding := by
  intro old new before nb update changed stale
  exact foreign_root_refused nb update.after (fun e => changed (stale.symm.trans e))

#tooth stale_epoch_refused :
    ∀ {s : State}, ¬ Book.Broken H Q → Opens H Q pre s.blocks →
      Closing.outOf mem (w 14) (nameWords + 9) ≠ s.era →
      ¬ Action H Q C mem pre config post w tag tags binding := by
  intro s nb opened stale act
  exact stale (act.presented.epoch.trans (congrArg State.era (state_unique nb act.before opened)))

#tooth other_scope_refused :
    ∀ {t : Terms} {s : State}, ¬ Book.Broken H Q → Opens H Q config t.blocks → Opens H Q pre s.blocks →
      dgS (Closing.outOf mem (w 14)) (nameWords + 19) ≠ (if isVote w then t.pollScope else s.scope) →
      ¬ Action H Q C mem pre config post w tag tags binding := by
  intro t s nb ht hs wrong act
  rw [← terms_unique nb act.pinned.opened ht,← state_unique nb act.before hs] at wrong
  exact wrong act.presented.scope_eq

#tooth trivial_predicate_refused :
    ∀ {t : Terms}, ¬ Book.Broken H Q → Opens H Q config t.blocks →
      t.mask = 4#64 → t.lo = 18#64 → t.hi = 150#64 →
      (Closing.outOf mem (w 14) (nameWords + 10) ≠ 4#64 ∨
       Closing.outOf mem (w 14) (nameWords + 17) ≠ 18#64 ∨
       Closing.outOf mem (w 14) (nameWords + 18) ≠ 150#64) →
      ¬ Action H Q C mem pre config post w tag tags binding := by
  intro t nb ht mask lo hi bad act
  obtain rfl := terms_unique nb act.pinned.opened ht
  rcases bad with b | b | b
  · exact b (act.presented.mask.trans mask)
  · exact b (act.presented.lo.trans lo)
  · exact b (act.presented.hi.trans hi)

#tooth duplicate_refused :
    ∀ {past : List (Dg × Dg)} {s : State}, ¬ Book.Broken H Q → Opens H Q pre s.blocks →
      DirectoryFrame.TagHistory H Q past s.tags → (actScope w,tag) ∈ past →
      ¬ Action H Q C mem pre config post w tag tags binding := by
  intro past s nb hs history used act
  obtain rfl := state_unique nb act.before hs
  exact DirectoryFrame.never_again nb history used tags act.fresh

/-- Each binding limb straddles two context words. -/
private theorem recover_limb {a b c d p : Word}
    (l : p ^^^ (a <<< 48) = p ^^^ (b <<< 48))
    (h : (a >>> 16) ^^^ (c <<< 48) = (b >>> 16) ^^^ (d <<< 48)) : a = b := by
  have lo := congrArg (fun y => p ^^^ y) l
  simp only [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at lo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 16
  · have e := congrArg (fun v : Word => v.getLsbD (i+48)) lo
    simpa [BitVec.getLsbD_shiftLeft,show i + 48 < 64 by omega,show ¬ i + 48 < 48 by omega, BitVec.getLsbD_eq_getElem hi] using e
  · have e := congrArg (fun v : Word => v.getLsbD (i-16)) h
    simpa [BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
      show i-16 < 48 by omega,show i-16 < 64 by omega,show 16+(i-16) = i by omega] using e

theorem packed_unique {a b : Dg} {s : Words} (ha : Matches s 47 (packed a))
    (hb : Matches s 47 (packed b)) : a = b := by
  simp only [packed,Matches] at ha hb
  obtain ⟨_,_,_,a3,a4,a5,a6,a7,_⟩ := ha
  obtain ⟨_,_,_,b3,b4,b5,b6,b7,_⟩ := hb
  have e4 := a4.symm.trans b4
  have e5 := a5.symm.trans b5
  have e6 := a6.symm.trans b6
  have ea := recover_limb (a3.symm.trans b3) e4
  rw [ea] at e4
  have eb := recover_limb e4 e5
  rw [eb] at e5
  have ec := recover_limb e5 e6
  rw [ec] at e6
  exact Dg.ext ea eb ec (recover_limb (c := 0) (d := 0) e6 (by simpa using a7.symm.trans b7))

/-- One proof context cannot count towards two choices, even at distinct
slots and nonces and with different paths. -/
#tooth changed_choice_refused :
    ∀ {w' : Words} {mem' : Heap} {post' tag' tags' binding' : Dg}, ¬ Book.Broken H Q →
      Action H Q C mem pre config post w tag tags binding →
      Action H Q C mem' pre config post' w' tag' tags' binding' →
      isVote w = true → isVote w' = true →
      Matches (Closing.outOf mem (w 14)) 47 (packed binding') → w 92 = w' 92 := by
  intro w' mem' post' tag' tags' binding' nb a b va vb same
  have bind := packed_unique a.presented.context same
  have e := chain_eq nb a.bound.2 b.bound.2 (a.bound.1.symm.trans (bind.trans b.bound.1))
  simp only [contextBlocks,List.cons.injEq,and_true] at e
  have choices := chain_eq nb a.action b.action e.2.2
  simp only [actionBlocks,va,vb,↓reduceIte,voteBlocks,List.cons.injEq,Dg.mk.injEq,and_true,true_and] at choices
  exact choices.1.2

/-- One presentation approves one transaction. Whoever sees a pass cannot put it beside a payment of their own. -/
#tooth other_transaction_refused :
    ∀ {w' : Words} {mem' : Heap} {tag' binding' : Dg}, ¬ Book.Broken H Q →
      Pass H Q C mem pre config w tag binding →
      Pass H Q C mem' pre config w' tag' binding' →
      Matches (Closing.outOf mem (w 14)) 47 (packed binding') → dgS w 0 = dgS w' 0 ∧ w 92 = w' 92 := by
  intro w' mem' tag' binding' nb a b same
  have bind := packed_unique a.presented.context same
  have e := chain_eq nb a.bound.2 b.bound.2 (a.bound.1.symm.trans (bind.trans b.bound.1))
  simp only [passBlocks,List.cons.injEq,and_true] at e
  have one := chain_eq nb a.approval b.approval e.2.2
  simp only [approvalBlocks,List.cons.injEq,Dg.mk.injEq,and_true,true_and] at one
  exact ⟨one.2,one.1⟩

/-- A vote's presentation is no pass, and a pass is no vote: their contexts are under two marks. -/
#tooth vote_is_no_pass :
    ∀ {w' : Words} {mem' : Heap} {tag' binding' : Dg}, ¬ Book.Broken H Q →
      Action H Q C mem pre config post w tag tags binding → isVote w = true →
      Pass H Q C mem' pre config w' tag' binding' →
      ¬ Matches (Closing.outOf mem (w 14)) 47 (packed binding') := by
  intro w' mem' tag' binding' nb a vote b same
  have bind := packed_unique a.presented.context same
  have e := chain_eq nb a.bound.2 b.bound.2 (a.bound.1.symm.trans (bind.trans b.bound.1))
  simp only [contextBlocks,passBlocks,List.cons.injEq,and_true] at e
  have marks := chain_eq nb a.action b.approval e.2.2
  simp only [actionBlocks,vote,↓reduceIte,voteBlocks,approvalBlocks,List.cons.injEq,Dg.mk.injEq] at marks
  exact absurd marks.1.1 (by decide)

/-- A list from before a revocation lets nobody pass. -/
#tooth revoked_pass_refused :
    ∀ {s : State}, ¬ Book.Broken H Q → Opens H Q pre s.blocks →
      dgS (Closing.outOf mem (w 14)) nameWords ≠ s.root →
      ¬ Pass H Q C mem pre config w tag binding := by
  intro s nb opened wrong pass
  exact wrong (pass.presented.current.trans (congrArg State.root (state_unique nb pass.opened opened)))

#assert_std_axioms other_transaction_refused vote_is_no_pass revoked_pass_refused
#assert_std_axioms foreign_root_refused revoked_root_refused stale_epoch_refused other_scope_refused
  trivial_predicate_refused duplicate_refused packed_unique changed_choice_refused

/-- At the entry boundary the state and policy openings and the packed
binding come from the run. A receiver need only compare these openings
with those left by the preceding transaction. -/
theorem act_openings (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (region : r.region = BitVec.ofNat 64 entryId) (status : r.status = 0#64) :
    ∃ x tag spent b, Returned mem r.ret x ∧
      Opens H Q (dgAt r.carry 4) (actTerms x).blocks ∧
      Opens H Q (dgAt r.carry 0) (priorState H x).blocks ∧
      Opens H Q (result mem r.ret) (nextState H x tag spent).blocks ∧
      Opens H Q b (contextBlocks H x (isVote x)) ∧
      Matches (Closing.outOf mem (x 14)) 47 (packed b) ∧
      DirectoryFrame.EntersTag H Q (actScope x) tag (priorState H x).tags spent := by
  obtain ⟨x,t,u,b,ret,a⟩ := act_sound hs run region status
  exact ⟨x,t,u,b,ret,a.pinned.opened,a.before,a.after,a.bound,a.presented.context,a.fresh⟩

#assert_std_axioms act_openings

end Rules
end PanZk.Zkvm.SolanaSquared.CredentialLeg
