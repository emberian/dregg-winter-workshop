-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceTextSpec

/-! The sole System Assign instruction read by the evidence book.
The offsets here are in the very same heap stream that region 30 absorbs. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

namespace Assignment

open PanZk.Zkvm.MlDsaBook (wd)

/-- Eight little-endian bytes starting at byte 4 of word i. -/
def half (w : Nat → Word) (i : Nat) : Word := w i >>> 32 ^^^ w (i+1) <<< 32

/-- Eight little-endian bytes starting at byte 5 of word i. -/
def fifth (w : Nat → Word) (i : Nat) : Word := w i >>> 40 ^^^ w (i+1) <<< 24

/-- The 149 bytes, in order. After the eight-byte inbox domain, the legacy
header [1,0,1,2] makes the payer the sole signer and writable key, and
System the read-only key. The lifetime has 24 bytes of chain name and an
unrestricted eight-byte nonce. [1,1,1,0] calls key 1 once on key 0 alone.
[36,1,0,0,0] starts the instruction data, followed by the 32-byte owner.
The unused high three bytes of word 18 are outside the digest. -/
structure Payload (w : Nat → Word) (chainName : List Word) (payer owner : Dg) : Prop where
  domain : w 0 = 0x3130444c50515353#64
  header : w 1 &&& 0xffffffff#64 = 0x02010001#64
  signer : payer = ⟨half w 1, half w 2, half w 3, half w 4⟩
  system : [half w 5, half w 6, half w 7, half w 8] = Dg.zero.words
  here : [half w 9, half w 10, half w 11] = chainName
  instruction : w 13 >>> 32 = 0x00010101#64
  opcode : w 14 &&& 0xffffffffff#64 = 0x124#64
  target : owner = ⟨fifth w 14, fifth w 15, fifth w 16, fifth w 17⟩

private theorem readWord {p : Word} {ws : Words} (hw : vs V ws = heapWords mem p 10)
    (i : Nat) (hi : i < 20) : V (idx ws i).id = wd mem p i := by
  have hlen : ws.length = 20 := by
    have e := congrArg List.length hw
    simpa only [vs, List.length_map, heapWords_length] using e
  rw [idx_v (V := V) (i := i) ws (by omega), hw, wd]
  have h := heapWords_getD mem p 10 (i / 2) (by omega)
  split
  · exact (congrArg (fun j => (heapWords mem p 10).getD j 0#64)
      (show i = 2 * (i / 2) by omega)).trans h.1
  · exact (congrArg (fun j => (heapWords mem p 10).getD j 0#64)
      (show i = 2 * (i / 2) + 1 by omega)).trans h.2

private theorem splice_bwp {p : Word} {ws : Words} (bw : Below ws n) (pn : 0 < n)
    (vw : vs V ws = heapWords mem p 10) (i : Nat) (hi : i < 19) (a b : UInt8) :
    SemBWP mem sponge C V g true n es
      (do (← shrW (idx ws i) a) ^w (← shlW (idx ws (i+1)) b))
      (fun o j _ => o.id < j ∧ V o.id = wd mem p i >>> a.toNat ^^^ wd mem p (i+1) <<< b.toNat) := by
  refine (SemBWP.of_semWP (wp_shrW (idx_lt bw pn i))).step fun x _ _ _ ⟨_, hx, _, vx⟩ => ?_
  refine (SemBWP.of_semWP (wp_shlW (Nat.lt_of_lt_of_le (idx_lt bw pn (i+1)) (by omega)))).step
    fun y _ _ _ ⟨_, hy, _, vy⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) hy)).weaken fun o _ _ _ ⟨_, ho, _, vo⟩ => ⟨ho, ?_⟩
  rw [vo, vx, vy, readWord vw i (by omega), readWord vw (i+1) (by omega)]

set_option maxHeartbeats 2400000 in
theorem message_bwp {msg z : Wire} (hm : msg.id < n) (hz : z.id < n) (vz : V z.id = 0#64)
    {finish : DW → DW → SemM Wire} {post : Wire → Nat → ESt → Prop}
    (done : ∀ (payer owner : DW) m s, n ≤ m → payer.Lt m → owner.Lt m →
      Payload (wd mem (V msg.id)) ((heapWords mem 4#64 2).drop 1) (payer.v V) (owner.v V) →
      SemBWP mem sponge C V g true m s (finish payer owner) post) :
    SemBWP mem sponge C V g true n es (do
      let w ← cellsM msg 10
      let high : Nat → SemM Wire := fun i => do (← shrW (idx w i) 32) ^w (← shlW (idx w (i+1)) 32)
      requireEqW (idx w 0) (idx (← literal "SSQPLD01").2 0)
      requireEqW (← andW (idx w 1) (← k 0xffffffff)) (← k 0x02010001)
      let payer : DW := ⟨← high 1, ← high 2, ← high 3, ← high 4⟩
      sameL [← high 5, ← high 6, ← high 7, ← high 8] (zeroD z).wires
      let chainName ← cellsM (← k 4) 2
      sameL [← high 9, ← high 10, ← high 11] (chainName.drop 1)
      requireEqW (← shrW (idx w 13) 32) (← k 0x00010101)
      requireEqW (← andW (idx w 14) (← k 0xffffffffff)) (← k 0x124)
      let part : Nat → SemM Wire := fun i => do (← shrW (idx w i) 40) ^w (← shlW (idx w (i+1)) 24)
      let owner : DW := ⟨← part 14, ← part 15, ← part 16, ← part 17⟩
      finish payer owner) post := by
  refine (bwp_cellsM_val rfl 10 hm).step fun w j _ _ ⟨_, bw, _, vw⟩ => ?_
  have ip := idx_lt bw (by omega)
  have iw := readWord vw
  have spl := fun {m : Nat} {s : ESt} (le : j ≤ m) =>
    splice_bwp (sponge := sponge) (C := C) (g := g) (es := s) (below_mono bw le) (by omega) vw
  dsimp only
  unfold k
  refine (bwp_literal "SSQPLD01").step fun l _ _ _ ⟨_, bl, _, vl⟩ => ?_
  have len : 0 < l.2.length := by
    have e := congrArg List.length vl
    rw [vs, List.length_map] at e
    rw [e]; decide +kernel
  refine (SemBWP.of_semWP (wp_requireEqW (Nat.lt_of_lt_of_le (ip 0) (by omega))
    (idx_lt bl (by omega) 0))).step fun _ _ _ _ ⟨_, _, domain⟩ => ?_
  have domain := domain rfl
  rw [iw 0 (by decide), idx_v (V := V) _ len, vl] at domain
  have h1 := ip 1
  bstep mask vmask
  bstep hdr vh
  bstep flags vf
  bstep u header
  rw [vh, vmask, vf, iw 1 (by decide)] at header
  refine (spl (by omega) 1 (by decide) 32 32).step fun x1 _ _ _ ⟨l1, v1⟩ => ?_
  refine (spl (by omega) 2 (by decide) 32 32).step fun x2 _ _ _ ⟨l2, v2⟩ => ?_
  refine (spl (by omega) 3 (by decide) 32 32).step fun x3 _ _ _ ⟨l3, v3⟩ => ?_
  refine (spl (by omega) 4 (by decide) 32 32).step fun x4 _ _ _ ⟨l4, v4⟩ => ?_
  refine (spl (by omega) 5 (by decide) 32 32).step fun x5 _ _ _ ⟨l5, v5⟩ => ?_
  refine (spl (by omega) 6 (by decide) 32 32).step fun x6 _ _ _ ⟨l6, v6⟩ => ?_
  refine (spl (by omega) 7 (by decide) 32 32).step fun x7 _ _ _ ⟨l7, v7⟩ => ?_
  refine (spl (by omega) 8 (by decide) 32 32).step fun x8 m8 _ _ ⟨l8, v8⟩ => ?_
  refine (bwp_sameL_eq (n := m8) (xs := [x5,x6,x7,x8]) rfl ?_
    (wires_lt (x := zeroD z) (dwLt (by omega) (by omega) (by omega) (by omega))) rfl).step ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> omega
  intro _ _ _ _ ⟨_, system⟩
  simp only [vs, List.map_cons, List.map_nil, v5, v6, v7, v8, DW.wires, zeroD, vz] at system
  bstep ptr vp
  refine (bwp_cellsM_val rfl 2 (by omega)).step fun name _ _ _ ⟨_, bn, ln, vn⟩ => ?_
  rw [vp] at vn
  refine (spl (by omega) 9 (by decide) 32 32).step fun x9 _ _ _ ⟨l9, v9⟩ => ?_
  refine (spl (by omega) 10 (by decide) 32 32).step fun x10 _ _ _ ⟨l10, v10⟩ => ?_
  refine (spl (by omega) 11 (by decide) 32 32).step fun x11 m11 _ _ ⟨l11, v11⟩ => ?_
  refine (bwp_sameL_eq (n := m11) (xs := [x9,x10,x11]) rfl ?_
    (drop_lt (below_mono bn (by omega)) 1) (by simp [ln])).step ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  intro _ _ _ _ ⟨_, here⟩
  have drop : vs V (name.drop 1) = (vs V name).drop 1 := by simp only [vs, List.map_drop]
  rw [drop, vn] at here
  simp only [vs, List.map_cons, List.map_nil, v9, v10, v11] at here
  have h13 := ip 13
  have h14 := ip 14
  bstep ix vix
  bstep pattern vpat
  bstep u instruction
  rw [vix, vpat, iw 13 (by decide)] at instruction
  bstep more vm
  bstep code vc
  bstep tag vt
  bstep u opcode
  rw [vc, vm, vt, iw 14 (by decide)] at opcode
  refine (spl (by omega) 14 (by decide) 40 24).step fun x14 _ _ _ ⟨l14, v14⟩ => ?_
  refine (spl (by omega) 15 (by decide) 40 24).step fun x15 _ _ _ ⟨l15, v15⟩ => ?_
  refine (spl (by omega) 16 (by decide) 40 24).step fun x16 _ _ _ ⟨l16, v16⟩ => ?_
  refine (spl (by omega) 17 (by decide) 40 24).step fun x17 _ _ _ ⟨l17, v17⟩ => ?_
  refine done _ _ _ _ (by omega) (dwLt (by omega) (by omega) (by omega) (by omega))
    (dwLt (by omega) (by omega) (by omega) (by omega))
    ⟨domain, header, ?_, system, here, instruction, opcode, ?_⟩
  · simp only [DW.v, v1, v2, v3, v4]; rfl
  · simp only [DW.v, v14, v15, v16, v17]; rfl

end Assignment

#assert_std_axioms Assignment.message_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
