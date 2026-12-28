-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairAccounting
import SolanaLift.SolanaSquaredSbpfEvidencePair

/-! A reader for the private pair's live, non-SPL accounts. The header checks and region-48 calls
of region 47 determine the handoff and the net images. Inputs still
include the region-31 projection, local agreement of the framed hashes,
and bank readings at the physical invocation boundaries. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Pair

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked IsComp wide w64 w64_toNat recAt)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
open SolanaLift.SolanaSquared.SbpfEvidence (dgOfPubkey)
open Instructions (table)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {a b c program p ca cb cn : Word} {f : Frame} {vault inst ptx claim : Dg}
  {n : Net H Q mem sponge f vault inst ptx claim p cn} {rs : List AccountRow}

/-- A logical bank image excludes the loader word and the mark. Those
are checked separately. Word nine is the balance *after* the one fee. -/
structure Image where
  owner : Dg
  lam : Word
  len : Word
  data : List Word

def side (after : Bool) (v : Word × Word) := if after then v.2 else v.1

def ownerColumn (mem : Heap) (p : Word) (after : Bool) :=
  headDgOf ([5,6,7,8].map fun k => side after (mem (p + w64 k)))

def image (mem : Heap) (p : Word) (after : Bool) : Image :=
  let len := side after (cellLengths mem p)
  ⟨ownerColumn mem p after,side after (mem (p+9#64)),len,
   (List.range ((len.toNat + 7)/8)).map fun k => side after (mem (p + w64 (11+k)))⟩

theorem images (j : Joined mem a b c program) :
    image mem a false = image mem c false ∧
    image mem a true = image mem b false ∧
    image mem b true = image mem c true := by
  have cols (after : Bool) :
      ownerColumn mem a after = ownerOf mem a ∧ ownerColumn mem b after = ownerOf mem a ∧
      ownerColumn mem c after = ownerOf mem a := by
    have eq (i : Nat) (hi : i ∈ [5,6,7,8]) :=
      stable_fields j.header i (by simp [fixed] at hi ⊢; grind)
    refine ⟨congrArg headDgOf (List.map_congr_left ?_),
      congrArg headDgOf (List.map_congr_left ?_),congrArg headDgOf (List.map_congr_left ?_)⟩
    · intro i hi; rw [(eq i hi).1]; cases after <;> rfl
    · intro i hi; rw [(eq i hi).2.1]; cases after <;> rfl
    · intro i hi; rw [(eq i hi).2.2]; cases after <;> rfl
  obtain ⟨x,y,z⟩ := j.lam
  obtain ⟨aa,bb,cc⟩ := j.sizes
  simp only [image,aa,bb,cc,side,Bool.false_eq_true,↓reduceIte,(cols false).1,(cols true).1,
    (cols false).2.1,(cols true).2.1,(cols false).2.2,(cols true).2.2,x,y,z,
    Image.mk.injEq,true_and]
  exact ⟨List.map_congr_left (fun k hk => (j.data k (List.mem_range.mp hk)).1.1),
    List.map_congr_left (fun k hk => (j.data k (List.mem_range.mp hk)).1.2.1),
    List.map_congr_left (fun k hk => (j.data k (List.mem_range.mp hk)).1.2.2)⟩

theorem returnedFlags (j : Joined mem a b c program) :
    let flags := (mem a).1
    let len := (image mem a false).len
    (mem b).1 = flags ∧ mem c = (flags,flags) ∧
    ((mem a).2 = flags ∨ (mem a).2 = stamp flags len) ∧
    ((mem b).2 = flags ∨ (mem b).2 = stamp flags len) := by
  obtain ⟨x,y,z,_,l,r⟩ := j.flags
  exact ⟨x.symm,Prod.ext y.symm z.symm,l,r⟩

def Image.hash (x : Image) (mark : Option Word) :=
  match mark with
  | none => dataHashSpec x.owner (x.len.toNat,x.data)
  | some m => headDgOf (framedSpec "solana-squared.guest/v1"
      [(8,[m]),(32,x.owner.words),(x.len.toNat,x.data)])

structure Matches (a : Account) (x : Image) (fee : Nat) : Prop where
  lamports : a.lamports = x.lam.toNat + fee
  owner : dgOfPubkey a.owner = x.owner
  size : a.data.size = x.len.toNat
  data : dataWords a = x.data
  plain : a.executable = false
  ordinary : x.owner ≠ tokenIdSpec

private theorem Matches.column {a : Account} {x : Image} {key digest : Dg} {m : Option Word}
    {fee : Nat} {len bal : Word} {ours : Bool} {w : Nat → Word}
    (ok : Matches a x fee) (amount : bal.toNat = x.lam.toNat + fee)
    (size : len = x.len) (hash : digest = x.hash m) (tag : ours = false) :
    Column H key m a ours len bal digest w := by
  refine ⟨ok.lamports.trans amount.symm,ok.size.trans (congrArg BitVec.toNat size.symm),?_,?_,?_,?_,?_,?_⟩
  · cases m <;> simp [readingOf,hash,Image.hash,ok.owner,ok.size,ok.data,ok.plain,ok.ordinary,dataHashSpec]
  · simp [tag,ok.owner,ok.ordinary]
  · simp [tag]
  · simp [holdingToken,holdingAccount,tag]
  · simp [holdingMint,tag]
  · simp [holdingToken,holdingAccount,tag]

def markOf (entry : Word × Word) : Option Word := if entry.2.getLsbD 0 then some entry.1 else none

def firstCells (mem : Heap) (p i : Word) := cellsAtKey mem (leftPtr mem p) i
def secondCells (mem : Heap) (p i : Word) := cellsAtKey mem (rightPtr mem p) i

/-- Bank values are supplied at the first input and the two physical
outputs. Neither the second input nor either net column is a bank premise. -/
structure Bank (mem : Heap) (p : Word) (f : Frame) (i : Word) : Prop where
  mark : f.mark (f.key i.toNat) = markOf (markAt mem (inputKeys mem (leftPtr mem p)) i)
  initial : Matches (acct f.initial i.toNat) (image mem (firstCells mem p i) false)
    (if i = 0#64 then 5000 else 0)
  middle : Matches (acct (table f.tx f.mid) i.toNat) (image mem (firstCells mem p i) true) 0
  final : Matches (acct (table f.tx f.final) i.toNat) (image mem (secondCells mem p i) true) 0

/-- Region 31's two digest readings, on its own heap columns. -/
def Digests (mem : Heap) (v : AccountRow) : Prop :=
  let mark := if v.view.came then some v.view.mark else none
  v.images.digest = (image mem v.view.cells false).hash mark ∧
  v.images.digest' = (image mem v.view.cells true).hash mark

private theorem programFlag (payer writable exe : Bool) :
    ((headerFlags payer writable exe >>> 24).getLsbD 0) = exe := by
  cases payer <;> cases writable <;> cases exe <;> decide

private theorem rowKey {v : AccountRow} (rows : Rows n rs) (hv : v ∈ rs)
    (j : AtKey mem p n.effects.invoked v.view.i) :
    v.view.key = keyOf mem (firstCells mem p v.view.i) ∧
    v.view.program = decide (v.view.key = f.key f.x.programIdx) := by
  obtain ⟨_,_,_,rd,_⟩ := rows.accounts.valid v hv
  have hdr := rd.flags
  have addr := rd.address
  rw [rd.b,rd.record.1] at hdr addr
  let a := firstCells mem p v.view.i
  let c := cellsAtKey mem p v.view.i
  have fields : ∀ k ∈ fixed, field mem a k = field mem c k :=
    fun k hk => (congrArg Prod.fst (stable_fields j.joined.header k hk).2.2).symm
  have address : keyOf mem c = keyOf mem a := by
    apply congrArg headDgOf
    exact List.map_congr_left fun k hk => (fields k (by simp [fixed] at hk ⊢; grind)).symm
  have key : v.view.key = keyOf mem a := addr.symm.trans address
  have fl : (mem a).1 = headerFlags v.view.payer v.view.writable v.view.program := by
    apply j.joined.flags.2.1.trans
    change (mem (c + w64 0)).1 = _ at hdr
    rw [show w64 0 = 0#64 from rfl,BitVec.add_zero] at hdr
    exact hdr
  have ex : ((mem a).1 >>> 24).getLsbD 0 = decide (keyOf mem a = recAt mem n.effects.invoked) :=
    j.joined.executable
  rw [fl,programFlag,← key,n.effects.keyEq] at ex
  exact ⟨key,ex⟩

structure Physical (mem : Heap) (p : Word) (f : Frame) : Prop where
  left : inputMsg mem (leftPtr mem p) = inputMsg mem p
  right : inputMsg mem (rightPtr mem p) = inputMsg mem p
  size : f.tx.staticKeys.size < 128
  address : ∀ i : Word, i.toNat < (keysOf mem p).toNat →
    f.key i.toNat = keyOf mem (firstCells mem p i)
  unique : ∀ i, i < f.tx.staticKeys.size → f.key i = f.key f.x.programIdx → i = f.x.programIdx
  bank : ∀ i : Word, i.toNat < (keysOf mem p).toNat → i.toNat ≠ f.x.programIdx → Bank mem p f i

private theorem Physical.positions (phys : Physical mem p f) (rows : Rows n rs)
    (acctg : Accounting mem p n.effects.invoked ca cb cn) :
    written rs = f.positions := by
  have count : (keysOf mem p).toNat = f.tx.staticKeys.size :=
    (congrArg BitVec.toNat n.count).trans (w64_toNat (by have := phys.size; omega))
  have all (v : AccountRow) (hv : v ∈ rs) : v.view.program = decide (v.view.i.toNat = f.x.programIdx) := by
    have lt := rows.accounts.bound hv
    obtain ⟨key,prog⟩ := rowKey rows hv (acctg.rows _ lt)
    rw [prog,key,← phys.address _ lt]
    exact decide_eq_decide.mpr ⟨phys.unique _ (Nat.lt_of_lt_of_eq lt count),fun e => by rw [e]⟩
  unfold Frame.positions
  rw [← count,show List.range (keysOf mem p).toNat = _ from rows.accounts.indices.symm]
  unfold written
  clear rows
  induction rs with
  | nil => rfl
  | cons v vs ih =>
    have tail := ih fun t ht => all t (List.mem_cons_of_mem _ ht)
    rw [List.filter_cons,all v List.mem_cons_self,List.map_cons,List.filter_cons]
    by_cases eq : v.view.i.toNat = f.x.programIdx <;> simp [eq,tail]

private theorem columns {v : AccountRow} (rows : Rows n rs) (hv : v ∈ rs)
    (j : AtKey mem p n.effects.invoked v.view.i) (key : f.key v.view.i.toNat = v.view.key)
    (bank : Bank mem p f v.view.i) (dg : Digests mem v) :
    Columns H mem f v := by
  obtain ⟨_,_,_,rd,access,_⟩ := rows.accounts.valid v hv
  have cc : v.view.cells = cellsAtKey mem p v.view.i := rd.record.1
  have eq := images j.joined
  have start := bank.initial
  have last := bank.final
  have pre : image mem (firstCells mem p v.view.i) false = image mem v.view.cells false := by
    rw [cc]; exact eq.1
  have post : image mem (secondCells mem p v.view.i) true = image mem v.view.cells true := by
    rw [cc]; exact eq.2.2
  rw [pre] at start
  rw [post] at last
  have mk : f.mark v.view.key = (if v.view.came then some v.view.mark else none) := by
    have mark := bank.mark
    rw [key,j.firstMark] at mark
    rw [mark,rd.record.2.1,rd.record.2.2.1]
    rfl
  have bal : v.view.lam = (image mem v.view.cells false).lam := by
    rw [AccountView.lam,rd.b]; rfl
  have bal' : v.view.lam' = (image mem v.view.cells true).lam := by
    rw [AccountView.lam',rd.a]; rfl
  have owner : v.view.owner = (image mem v.view.cells false).owner := by
    rw [AccountView.owner,rd.b]; rfl
  have tag : v.view.ours = false := by
    simp [AccountView.ours,AccountView.isToken,owner,start.ordinary]
  refine ⟨key,mk,start.column ?_ rd.lengths.1 ?_ tag,
    last.column ?_ rd.lengths.2 ?_ (by simp [AccountView.ours',tag])⟩
  · rw [access.lamports.1,bal]
  · rw [mk]; exact dg.1
  · rw [bal',Nat.add_zero]
  · rw [mk]; exact dg.2

/-- A physical reading supplies the existing receiver's complete Reads
argument, including the program filter and the pre-fee balance. -/
theorem Physical.reads (phys : Physical mem p f) (rows : Rows n rs)
    (acctg : Accounting mem p n.effects.invoked ca cb cn)
    (hash : ∀ v ∈ rs, v.view.program = false → Digests mem v) :
    Reads H mem f rs := by
  refine ⟨phys.positions rows acctg,?_⟩
  intro v hv nonprog
  have lt := rows.accounts.bound hv
  have j := acctg.rows _ lt
  obtain ⟨key,prog⟩ := rowKey rows hv j
  have addr := (phys.address _ lt).trans key.symm
  have ne : v.view.i.toNat ≠ f.x.programIdx := by
    intro eq
    rw [prog,← addr,eq,decide_eq_true rfl] at nonprog
    contradiction
  exact columns rows hv j addr (phys.bank _ lt ne) (hash v hv nonprog)

structure Projected (n : Net H Q mem sponge f vault inst ptx claim p cn) (ca cb : Word) : Prop where
  count : ca.toNat = (differences mem (leftPtr mem p)).length ∧
    cb.toNat = (differences mem (rightPtr mem p)).length ∧ cn.toNat = (differences mem p).length
  handoff : ∀ i : Word, i.toNat < (keysOf mem p).toNat → i.toNat ≠ f.x.programIdx →
    Matches (acct (table f.tx f.mid) i.toNat) (image mem (secondCells mem p i) false) 0
  projection : Projection H Q f ptx claim
  once : ((f.writes H).map (·.1)).Nodup

theorem project (phys : Physical mem p f) (call : JoinChecks mem sponge p n.effects.invoked ca cb cn)
    (rows : Rows n rs) (hash : ∀ v ∈ rs, v.view.program = false → Digests mem v) :
    Projected n ca cb := by
  have acctg := call.accounting (Nat.lt_trans (by decide : 0 < 1) n.lower) phys.left phys.right
  have proj := rows.projection (phys.reads rows acctg hash)
  refine ⟨acctg.exact phys.left phys.right,?_,proj,proj.once⟩
  intro i lt ne
  have mid := (phys.bank i lt ne).middle
  have eq : image mem (firstCells mem p i) true = image mem (secondCells mem p i) false :=
    (images (acctg.rows _ lt).joined).2.1
  rw [eq] at mid
  exact mid

/-- Run the existing receiver's account projection and supply its Reads
argument from the physical checks. The digest comparison is local to the
rows projected from this particular call. -/
theorem Net.pairProjection (n : Net H Q mem sponge f vault inst ptx claim p cn)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (phys : Physical mem p f) (checks : JoinChecks mem sponge p n.effects.invoked ca cb cn)
    (hash : ∀ rs, Rows n rs → ∀ v ∈ rs, v.view.program = false → Digests mem v) :
    Projected n ca cb ∧ (∀ rs, Rows n rs → Reads H mem f rs) := by
  obtain ⟨rs,rows⟩ := n.project hs hp
  have acctg := checks.accounting (Nat.lt_trans (by decide : 0 < 1) n.lower) phys.left phys.right
  exact ⟨Pair.project phys checks rows (hash rs rows),
    fun xs r => phys.reads r acctg (hash xs r)⟩

#assert_std_axioms images returnedFlags Physical.reads project Net.pairProjection

end SolanaLift.SolanaSquared.SbpfGeneral.Pair
