-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountModes

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

variable {H : Comp} {Q : Asked} {Program Curve : RegionPost}

/-- Values carried from the header to the access checks. -/
structure AccountW where
  i : Wire
  p : Wire
  n : Wire
  key : DW
  invoked : DW
  cells : Wire
  mark : Wire
  came : W .mask
  root : Wire
  z : Wire
  one : Wire
  bridge : DW
  program : W .mask
  payer : W .mask
  writable : W .mask
  owner : DW
  owner' : DW
  lam : Wire
  lam' : Wire
  len : Wire
  len' : Wire
  differ : Wire
  here : W .mask
  delta : Wire

structure AccountW.Bound (w : AccountW) (n : Nat) : Prop where
  i : w.i.id < n
  p : w.p.id < n
  count : w.n.id < n
  key : w.key.Lt n
  invoked : w.invoked.Lt n
  cells : w.cells.id < n
  mark : w.mark.id < n
  came : w.came.id < n
  root : w.root.id < n
  z : w.z.id < n
  one : w.one.id < n
  bridge : w.bridge.Lt n
  program : w.program.id < n
  payer : w.payer.id < n
  writable : w.writable.id < n
  owner : w.owner.Lt n
  owner' : w.owner'.Lt n
  lam : w.lam.id < n
  lam' : w.lam'.id < n
  len : w.len.id < n
  len' : w.len'.id < n
  differ : w.differ.id < n
  here : w.here.id < n
  delta : w.delta.id < n

structure AccountW.Reads (w : AccountW) (mem : Heap) (V : Nat → Word)
    (p : Word) (cs : List Word) (v : AccountView) : Prop where
  i : V w.i.id = v.i
  ptr : V w.p.id = p
  n : V w.n.id = v.n
  key : w.key.v V = v.key
  invoked : w.invoked.v V = v.invoked
  cells : V w.cells.id = v.cells
  mark : V w.mark.id = v.mark
  came : V w.came.id = maskOf v.came
  root : V w.root.id = v.root
  z : V w.z.id = 0#64
  one : V w.one.id = 1#64
  bridge : w.bridge.v V = bridgeIdSpec
  program : V w.program.id = maskOf v.program
  payer : V w.payer.id = maskOf v.payer
  writable : V w.writable.id = maskOf v.writable
  owner : w.owner.v V = v.owner
  owner' : w.owner'.v V = v.owner'
  lam : V w.lam.id = v.lam
  lam' : V w.lam'.id = v.lam'
  len : V w.len.id = v.len
  len' : V w.len'.id = v.len'
  differ : V w.differ.id = cs.getD 9 0#64 + w64 (differentCells mem v.cells 11)
  here : V w.here.id = maskOf v.here
  delta : V w.delta.id = cs.getD 8 0#64


/-- A proof cut just after the header reads and their checks. The final
composition proves the cuts reassemble to the emitted definition. -/
def openAccountW : SemM AccountW := do
  let i ← arg0W
  let p ← arg1W
  let more_ ← carryInW 8
  let cnt ← carryInW 9
  let invoked ← readD (← carryInW 10)
  let here ← neZeroW (← carryInW 11)
  let z ← k 0
  let one ← k 1
  let zero := zeroD z
  let (msg, _) ← consReadW (← atCell p 2).toConsPtr
  let (keys, _) ← consReadW (← atCell p 3).toConsPtr
  let (_, head) ← consReadW msg.toConsPtr
  let ro ← andW (← shrW head 16) (← k 255)
  let n ← andW (← shrW head 24) (← k 255)
  let key ← keyAt msg i
  let rec_ ← keys +w (← shlW i 2)
  let (cells, _) ← consReadW rec_.toConsPtr
  let (mark, cameW) ← consReadW (← atCell rec_ 1).toConsPtr
  let (node, root) ← consReadW (← atCell rec_ 2).toConsPtr
  let (later, _) ← consReadW (← atCell rec_ 3).toConsPtr
  let came ← bit0W cameW
  let mut b : Words := []
  let mut a : Words := []
  let mut differ := cnt
  for j in List.range 11 do
    let (x, y) ← consReadW (← atCell cells j).toConsPtr
    b := b ++ [x]
    a := a ++ [y]
    differ := ← differ -w ⟨(← neZeroW (← xorW x y)).id⟩
  sameD (headD (b.drop 1)) key
  -- What it is, and what the message lets happen to it.
  let bridge ← bridgeId
  let name ← callW (← k 34) node later key.wires
  let isProgram ← (← neZeroW name) ||w (← (← sameDW key zero) ||w (← sameDW key bridge))
  let payer ← isZeroW i
  let writable ← payer ||w (← (← i +w ro) <w n)
  let bit : W .mask → UInt8 → SemM Wire := fun m s => do shlW (← andW ⟨m.id⟩ one) s
  let flags ← (← (← k 0xff) ^w (← bit payer 8)) ^w (← (← bit writable 16) ^w (← bit isProgram 24))
  requireEqW (idx b 0) flags
  let owner := headD (b.drop 5)
  let owner' := headD (a.drop 5)
  let lam := idx b 9
  let lam' := idx a 9
  let len := idx b 10
  let len' := idx a 10
  return ⟨i,p,n,key,invoked,cells,mark,came,root,z,one,bridge,isProgram,payer,writable,
    owner,owner',lam,lam',len,len',differ,here,more_⟩


macro "accRead " x:ident y:ident h:ident : tactic => `(tactic| (
  refine (bwp_consReadW (by wlt)).step ?_
  intro ⟨$x,$y⟩ _ _ _ ⟨_, bx, by', $h, _⟩
  replace $h := guard_true $h
  dsimp only [W.toConsPtr] at bx by' $h ⊢))

theorem keyBelow {key : DW} (b : key.Lt n) : Below key.wires n :=
  .cons b.a (.cons b.b (.cons b.c (.cons b.d .nil)))

theorem zeroDLt {z : Wire} (b : z.id < n) : (zeroD z).Lt n := ⟨b,b,b,b⟩

theorem zeroDV {z : Wire} (h : V z.id = 0#64) : (zeroD z).v V = Dg.zero := by
  simp [zeroD,DW.v,h,Dg.zero]

theorem vsWires (x : DW) : vs V x.wires = (x.v V).words := rfl

structure AccessW where
  sameOwner : W .mask
  own : W .mask
  gone : W .mask
  ours : W .mask

def checkAccessW (w : AccountW) : SemM AccessW := do
  let key := w.key
  let invoked := w.invoked
  let one := w.one
  let bridge := w.bridge
  let isProgram := w.program
  let payer := w.payer
  let writable := w.writable
  let owner := w.owner
  let owner' := w.owner'
  let lam := w.lam
  let lam' := w.lam'
  let len := w.len
  let len' := w.len'
  let came := w.came
  let root := w.root
  let z := w.z
  let zero := zeroD z
  requireLtW lam (← k (2^57))
  requireLtW lam' (← k (2^57))
  requireLtW len (← k (2^23))
  requireLeW len' (← atCell len 10240)
  let sameOwner ← sameDW owner owner'
  let own ← (← sameDW owner invoked) &&w writable
  let none_ ← (← sameDW owner zero) &&w (← isZeroW len)
  let none' ← (← sameDW owner' zero) &&w (← isZeroW len')
  let ordinary ← notW isProgram
  impliesM payer ordinary
  let two ← k 0x0202020202020202
  impliesM isProgram (← (← (← sameDW owner ⟨two,two,two,two⟩) &&w (← lam === one)) &&w (← isZeroW len))
  impliesM isProgram (← sameOwner &&w (← lam === lam'))
  impliesM payer none_
  -- An address with nothing that did not come down may be a program's account that lives above, unless it is a wallet's.
  let bare ← (← (← ordinary &&w none_) &&w (← notW came)) &&w (← notW w.here)
  let _ ← withGuard bare (do callW (← k 39) root z key.wires)
  impliesM (← notW writable) (← lam === lam')
  impliesM (← notW own) (← sameOwner &&w (← lam <=w lam'))
  requireW (← sameOwner ||w none')
  -- An account without lamports is gone, but one of the token program, of the bridge, or away below.
  let token ← tokenId
  let below := headD (← literal "SolanaSquared account gone below").2
  let isToken ← sameDW owner token
  let isToken' ← isToken ||w (← sameDW owner (← token2022Id))
  trapWhenW (← (← came &&w isToken') &&w (← notW sameOwner))
  let stays ← (← isToken' &&w sameOwner) ||w (← (← sameDW owner' bridge) ||w (← sameDW owner' below))
  let gone ← (← (← isZeroW lam') &&w (← notW stays)) &&w ordinary
  impliesM gone (← len' <=w len)
  -- Includes writable accounts owned by a program deployed at this root.
  let rent ← timesRent (← atCell len' 128)
  let keeps ← (← rent <=w lam') ||w (← (← len === len') &&w (← lam <=w lam'))
  impliesM (← came ||w (← own &&w w.here)) (← (← none' ||w gone) ||w keeps)
  -- The amounts of tokens, which the leaves have and the digests leave out.
  let ours ← (← isToken &&w (← notW came)) &&w ordinary
  trapWhenW (← (← sameDW owner (← token2022Id)) &&w (← notW came))
  return ⟨sameOwner, own, gone, ours⟩

def AccessW.Bound (a : AccessW) (m : Nat) :=
  a.sameOwner.id < m ∧ a.own.id < m ∧ a.gone.id < m ∧ a.ours.id < m

def AccessW.Reads (a : AccessW) (V : Nat → Word) (v : AccountView) :=
  V a.sameOwner.id = maskOf v.same ∧ V a.own.id = maskOf v.own ∧
  V a.gone.id = maskOf v.gone ∧ V a.ours.id = maskOf v.ours

macro "accImp " h:ident : tactic => `(tactic| (
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, $h⟩))

structure ImagesW where
  h : Holds
  h' : Holds
  digest : DW
  digest' : DW
  counted : Wire

def checkImagesW (w : AccountW) (a : AccessW) : SemM ImagesW := do
  let key := w.key
  let one := w.one
  let cells := w.cells
  let mark := w.mark
  let came := w.came
  let len := w.len
  let len' := w.len'
  let z := w.z
  let differ := w.differ
  let zero := zeroD z
  let ours := a.ours
  let gone := a.gone
  let sameOwner := a.sameOwner
  let own := a.own
  let bit := accBit one
  let data ← withGuard ours ([0,1,2,3,4,5,13,14,8].mapM fun j => do consReadW (← atCell cells (11+j)).toConsPtr)
  let there ← notW gone
  let ours' ← (← ours &&w sameOwner) &&w there
  let h ← holds zero key ours len fun j => (data.getD j (z,z)).1
  let h' ← holds zero key ours' len' fun j => (data.getD j (z,z)).2
  -- The digests. The second is the first's where nothing differs.
  let kind : Bool → Holds → W .mask → SemM Wire := fun after h gone => do
    let x ← (← k after.toNat) ^w (← bit came 1)
    let y ← (← bit h.token 2) ^w (← bit h.mint 3)
    (← x ^w y) ^w (← bit gone 4)
  let (d, c) ← consReadW (← callW (← k 27) cells (← kind false h ⟨z.id⟩) [mark]).toConsPtr
  let digest ← readD d
  let still ← (← (← len === len') &&w sameOwner) &&w (← isZeroW c)
  let changed ← (← notW still) ||w gone
  let (digest', c') ← withGuard changed (do
    let (d', c') ← consReadW (← callW (← k 27) cells (← kind true h' gone) [mark]).toConsPtr
    return (← readD d', c'))
  let digest' ← muxD changed digest' digest
  -- Bytes behind the end of the data may change in any account: nobody reads them back.
  impliesM (← notW own) (← (← (← len === len') &&w sameOwner) &&w (← sameDW digest digest'))
  impliesM (← notW own) (← h.amount === h'.amount)
  let counted ← differ +w (← muxW (← len <w len') c' c)
  return ⟨h,h',digest,digest',counted⟩

def ImagesW.val (V : Nat → Word) (x : ImagesW) : AccountImages :=
  ⟨x.h.val V,x.h'.val V,x.digest.v V,x.digest'.v V⟩

def ImagesW.Bound (x : ImagesW) (m : Nat) :=
  x.h.Bound m ∧ x.h'.Bound m ∧ x.digest.Lt m ∧ x.digest'.Lt m ∧ x.counted.id < m

def finishAccountW (w : AccountW) (x : ImagesW) : SemM Wire := do
  let key := w.key
  let z := w.z
  let lam := w.lam
  let lam' := w.lam'
  let payer := w.payer
  let isProgram := w.program
  let i := w.i
  let p := w.p
  let n := w.n
  let tx := dwAt 2
  let claim := dwAt 6
  let more_ := w.delta
  let zero := zeroD z
  let h := x.h
  let h' := x.h'
  let digest := x.digest
  let digest' := x.digest'
  let counted := x.counted
  let before ← lam +w (← muxW payer (← constW feeW) z)
  let pair ← chainM zero [← leafOf zero key digest h before, ← leafOf zero key digest' h' lam']
  let six ← k 6
  let tx' ← muxD isProgram tx (← hashD tx key)
  let claim' ← muxD isProgram claim (← chainM claim [⟨six,z,z,z⟩, pair])
  let more' ← (← more_ +w lam) -w lam'
  let i' ← atCell i 1
  sem_if (← i' <w n) then
    callNextW (← k 31) i' p (tx'.wires ++ claim'.wires ++ [more', counted, ← carryInW 10, ← carryInW 11])
  else do
    let c1 ← consAllocW (← allocD tx').fromHashPtr (← allocD claim').fromHashPtr
    return (← consAllocW c1.fromConsPtr (← consAllocW more' counted).fromConsPtr).fromConsPtr

theorem AccountW.Bound.mono {w : AccountW} {m : Nat} (b : w.Bound n) (le : n ≤ m) :
    w.Bound m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := b
  constructor <;> first | exact DW.Lt.mono (by assumption) le | omega

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
