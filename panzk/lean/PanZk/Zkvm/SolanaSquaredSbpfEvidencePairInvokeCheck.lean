-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairOrdered

/-! Region 46 and the five region-35 rows for each one-byte payload.
The fixture supplies machine, lookup, position and tape replies and uses
zero hash replies. It checks the parent, its call arguments, the actual
tail recursion and every heap read, without claiming a sparse execution. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.InvokeCheck

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

-- Tagged positions 141, 147 and 154 correspond to bare offsets 133, 139 and 146.
private def heap : Heap := fun p =>
  let i := p.toNat
  match i with
  | 4 => (0#64,0x2a00000000#64)
  | 8 => (0#64,0x0102020200000000#64)
  | 9 => (0x0100010302000100#64,0x0701#64)
  | 14 => (0#64,300#64)
  | 20 => (100#64,200000#64)
  | 21 => (0#64,143#64)
  | 22 => (0#64,40#64)
  | 23 => (600#64,500#64)
  | 30 => (200#64,500#64)
  | 31 => (0#64,149#64)
  | 32 => (0#64,50#64)
  | 33 => (700#64,510#64)
  | 40 | 50 => (1#64,0#64)
  | 41 => (0x2a00#64,0#64)
  | 51 => (0x2a07#64,0#64)
  | 80 => (147#64,0#64)
  | 81 => (154#64,0#64)
  | 100 | 200 => (0#64,3#64)
  | 101 | 201 => (0#64,1#64)
  | 102 | 202 => (32#64,0#64)
  | 104 | 204 => (0x400000000#64,0#64)
  | 108 | 208 => (0#64,0x200001000#64)
  | 112 | 212 => (200000#64,w64 (312-i))
  | 119 | 219 => (0#64,4096#64)
  | 120 => (32768#64,w64 (2590*8+41))
  | 220 => (32768#64,w64 (2591*8+41))
  | 121 | 221 => (1#64,0#64)
  | 122 | 222 => (40#64,1#64)
  | 126 | 226 => (2#64,3#64)
  | 400 => (42#64,0#64)
  | 402 => (3#64,1#64)
  | 408 => (4096#64,0#64)
  | 500 | 510 => (0#64,1#64)
  | 501 => (0#64,2#64)
  | 511 => (0#64,3#64)
  | 506 => (2590#64,0x20000000#64)
  | 507 => (0x100000006#64,40#64)
  | 518 => (2591#64,0x20000000#64)
  | 519 => (0x100000006#64,50#64)
  | _ => (0#64,0#64)

private def reads (m : Heap) (ps : List Nat) : List Reply :=
  ps.map fun i => [(m (w64 i)).1,(m (w64 i)).2]

private def tailArgs (second : Bool) :=
  [if second then 51#64 else 41#64,if second then 153#64 else 146#64,
    1#64,42#64,0#64,0#64,0#64]

private def tailCall (second : Bool) (j : Nat) : SRec :=
  ⟨35#64,w64 j,0#64,w64 (8-j),0#64,3#64,0#64,tailArgs second⟩

private def replayTail (m : Heap) (second : Bool) : Bool :=
  (List.range 5).all fun j =>
    let r := tailCall second j
    let i := (if second then 153 else 146) / 8 + j
    let out := (if second then 51 else 41) + j
    let rs := reads m [i/2,(i+1)/2,out] ++ (if j < 4 then [[0#64,3#64,0#64]] else [])
    let o := evalSrc tailSrc r.arg0 r.arg1 r.fuelIn r.carry rs
    decide (o.ret = r.ret ∧ o.status = r.status ∧ o.fuelOut = r.fuelOut ∧
      o.log.filterMap callRec = (if j < 4 then [tailCall second (j+1)] else []) ∧
      o.log.map Prod.snd = rs) && o.log.all (fun qr => match qr.1 with
        | .read p => decide (qr.2 = [(m p).1,(m p).2])
        | .call .. => true
        | _ => false)

private def children (second : Bool) : List SRec :=
  let base := if second then 200#64 else 100#64
  [⟨34#64,0#64,0#64,10#64,400#64,9#64,0#64,[42#64,0#64,0#64,0#64]⟩,
   ⟨32#64,0#64,if second then 30#64 else 20#64,9#64,if second then 2591#64 else 2590#64,
     8#64,0#64,[1#64,if second then 512#64 else 502#64]⟩,
   tailCall second 0,
   ⟨0#64,23#64,9#64,3#64,42#64,2#64,0#64,[base]⟩,
   ⟨38#64,base+40#64,base+40#64,2#64,0#64,1#64,0#64,[]⟩,
   ⟨7#64,0#64,1#64,1#64,44#64,0#64,0#64,[40#64,SbpfChiplets.domSbpfCalls,0#64,0#64,0#64,base]⟩]

private def replay (m : Heap) (second : Bool) (pos : Nat) : Bool :=
  let p := if second then 30 else 20
  let base := if second then 200 else 100
  let seg := if second then 510 else 500
  let last := if second then 518 else 506
  let ret := if second then 81#64 else 80#64
  let len := pos+2+(if second then 3 else 2)
  let zero := [0#64,0#64,0#64,0#64]
  let rs := reads m [p,p+1,p+2,p+3,pos/16,(pos+1)/16,len/16,(len+1)/16,4,5,6] ++
    [[400#64,9#64,0#64]] ++ reads m (List.range' 400 9 ++ [seg,seg+1]) ++
    [[if second then 2591#64 else 2590#64,8#64,0#64]] ++ reads m [last,last+1,p+20] ++
    [[0#64,3#64,0#64]] ++ reads m (List.range' base 31 ++ [14] ++ List.range' (base+32) 4) ++
    List.replicate 3 zero ++ [[42#64,2#64,0#64]] ++ reads m [base+42,base+43] ++
    [[0#64,1#64,0#64],[44#64,0#64,0#64]] ++ reads m [base+44,base+45] ++
    List.replicate 9 zero ++ [[ret]]
  match book.srcs.find? (fun s => s.regionId == 46) with
  | none => false
  | some src =>
    let o := evalSrc src (w64 p) (w64 pos) 11#64 [0#64,2#64] rs
    decide (o.ret = ret ∧ o.status = 0#64 ∧ o.fuelOut = 0#64 ∧
      o.log.filterMap callRec = children second ∧ o.log.map Prod.snd = rs) &&
      o.log.all (fun qr => match qr.1 with
        | .read a => decide (qr.2 = [(m a).1,(m a).2])
        | .hash _ n => decide (qr.2 = List.replicate n 0#64)
        | .alloc xs => decide (xs = [m ret] ∧ qr.2 = [ret])
        | .call .. => true
        | _ => false)

#guard replay heap false 141 && replayTail heap false
#guard replay heap true 147 && replayTail heap true
#guard !(replay heap true 141) && !(replay heap false 147)
#guard !(replay (fun i => if i = 30#64 then (200#64,200001#64) else heap i) true 147)
#guard !(replayTail (fun i => if i = 51#64 then (0x2a00#64,0#64) else heap i) true)

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook.InvokeCheck
