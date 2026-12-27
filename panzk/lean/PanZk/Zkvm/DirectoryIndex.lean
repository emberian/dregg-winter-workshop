-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryFrameSound

/-!
The compact directory uses 400-bit nodes. Its Merkle paths use a single
Keccak-p[1600,12] per pair of digests, with no alignment between them.
Slot zero initially spans the entire open domain. An insertion splits a
live interval in place and then writes the upper interval to the first
free slot, authenticating the intermediate tree too.

Every 400-bit node carries its final 16 bits in word `g` with upper 48
bits zero (`Canonical`). Without that check, `a.g ^^^ (b.a <<< 16)` lets
an untrusted left sibling forge a different right child with no hash
collision (`tooth_noncanonical_sibling_forges_pair`).
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryIndex

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)

set_option autoImplicit false

/-- A 400-bit digest represented as seven 64-bit limbs is canonical iff
the high 48 bits of the seventh word are zero (`x.g < 2^16`). -/
def Canonical (x : D50) : Prop := x.g.toNat < 2 ^ 16

theorem canonical_iff_shr16 (x : D50) : Canonical x ↔ x.g >>> 16 = 0#64 := by
  unfold Canonical
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega
  · intro h
    have h0 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] at h0
    omega

theorem canonical_and_ffff (w : Word) : (w &&& 0xffff#64).toNat < 2 ^ 16 := by
  have h : (w &&& 0xffff#64).toNat ≤ (0xffff#64 : Word).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hmax : (0xffff#64 : Word).toNat = 65535 := rfl
  omega

private theorem getLsbD_shl_lo (x : Word) {k i : Nat} (h : i < k) : (x <<< k).getLsbD i = false := by
  rw [BitVec.getLsbD_shiftLeft]; simp [h]

private theorem getLsbD_shl_hi (x : Word) {k i : Nat} (hle : k ≤ i) (hlt : i < 64) :
    (x <<< k).getLsbD i = x.getLsbD (i - k) := by
  rw [BitVec.getLsbD_shiftLeft]; simp [hlt, show ¬(i < k) by omega]

private theorem getLsbD_zero_of_shr {x : Word} {k : Nat} (hx : x >>> k = 0#64) {i : Nat}
    (hi : k ≤ i) : x.getLsbD i = false := by
  have h := congrArg (fun w => w.getLsbD (i - k)) hx
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at h
  rwa [show k + (i - k) = i by omega] at h

private theorem bv_low16_eq {x y x' y' : Word}
    (hx : x >>> 16 = 0#64) (hx' : x' >>> 16 = 0#64)
    (h : x ^^^ (y <<< 16) = x' ^^^ (y' <<< 16)) : x = x' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 16
  · have hb := congrArg (fun w => w.getLsbD i) h
    simpa [BitVec.getLsbD_xor, getLsbD_shl_lo y hlt, getLsbD_shl_lo y' hlt] using hb
  · rw [getLsbD_zero_of_shr hx (by omega), getLsbD_zero_of_shr hx' (by omega)]

private theorem bv_word_eq_from_pair {lo lo' a a' b b' : Word}
    (hlo : lo >>> 16 = 0#64) (hlo' : lo' >>> 16 = 0#64)
    (h1 : lo ^^^ (a <<< 16) = lo' ^^^ (a' <<< 16))
    (h2 : (a >>> 48) ^^^ (b <<< 16) = (a' >>> 48) ^^^ (b' <<< 16)) : a = a' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 48
  · have hb := congrArg (fun w => w.getLsbD (i + 16)) h1
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        getLsbD_zero_of_shr hlo (by omega), getLsbD_zero_of_shr hlo' (by omega),
        getLsbD_shl_hi a (by omega) (by omega), getLsbD_shl_hi a' (by omega) (by omega)] at hb
    simpa [show i + 16 - 16 = i by omega] using hb
  · have hb := congrArg (fun w => w.getLsbD (i - 48)) h2
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        getLsbD_shl_lo b (by omega), getLsbD_shl_lo b' (by omega),
        Bool.xor_false, Bool.xor_false,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight] at hb
    rwa [show 48 + (i - 48) = i by omega] at hb

private theorem bv_word_eq_mid {p p' a a' b b' : Word}
    (h1 : (p >>> 48) ^^^ (a <<< 16) = (p' >>> 48) ^^^ (a' <<< 16))
    (h2 : (a >>> 48) ^^^ (b <<< 16) = (a' >>> 48) ^^^ (b' <<< 16)) : a = a' := by
  have hp : (p >>> 48) >>> 16 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge p (48 + (16 + i)) (by omega)
  have hp' : (p' >>> 48) >>> 16 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge p' (48 + (16 + i)) (by omega)
  exact bv_word_eq_from_pair hp hp' h1 h2

private theorem bv_word_eq_tail {p p' a a' g g' tag : Word}
    (h1 : (p >>> 48) ^^^ (a <<< 16) = (p' >>> 48) ^^^ (a' <<< 16))
    (h2 : (a >>> 48) ^^^ (g <<< 16) ^^^ (tag <<< 32) = (a' >>> 48) ^^^ (g' <<< 16) ^^^ (tag <<< 32)) :
    a = a' := by
  have h2' : (a >>> 48) ^^^ ((g ^^^ (tag <<< 16)) <<< 16) = (a' >>> 48) ^^^ ((g' ^^^ (tag <<< 16)) <<< 16) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w => w.getLsbD i) h2
    simp only [BitVec.getLsbD_xor] at hb ⊢
    by_cases h16 : 16 ≤ i
    · rw [getLsbD_shl_hi g h16 hi, getLsbD_shl_hi g' h16 hi] at hb
      rw [getLsbD_shl_hi _ h16 hi, getLsbD_shl_hi _ h16 hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
      by_cases h32 : 32 ≤ i
      · rw [getLsbD_shl_hi tag h32 hi] at hb
        rw [getLsbD_shl_hi tag (by omega) (by omega), show i - 16 - 16 = i - 32 by omega]
        rw [Bool.xor_assoc, Bool.xor_assoc] at hb
        exact hb
      · rw [getLsbD_shl_lo tag (by omega)] at hb
        rw [getLsbD_shl_lo tag (by omega)]
        simpa using hb
    · rw [getLsbD_shl_lo g (by omega), getLsbD_shl_lo g' (by omega), getLsbD_shl_lo tag (by omega)] at hb
      rw [getLsbD_shl_lo _ (by omega), getLsbD_shl_lo _ (by omega)]
      simpa using hb
  exact bv_word_eq_mid h1 h2'

private theorem bv_tail16_eq {f g g' tag : Word}
    (hg : g >>> 16 = 0#64) (hg' : g' >>> 16 = 0#64)
    (h : (f >>> 48) ^^^ (g <<< 16) ^^^ (tag <<< 32) = (f >>> 48) ^^^ (g' <<< 16) ^^^ (tag <<< 32)) :
    g = g' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 16
  · have hb := congrArg (fun w => w.getLsbD (i + 16)) h
    have hf : (f >>> 48).getLsbD (i + 16) = false := by
      rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge f (48 + (i + 16)) (by omega)
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        hf, getLsbD_shl_hi g (by omega) (by omega), getLsbD_shl_hi g' (by omega) (by omega),
        getLsbD_shl_lo tag (by omega)] at hb
    simpa [show i + 16 - 16 = i by omega] using hb
  · rw [getLsbD_zero_of_shr hg (by omega), getLsbD_zero_of_shr hg' (by omega)]

structure Node where
  lo : DW
  e : Wire
  f : Wire
  g : Wire

def Node.val (V : Nat → Word) (x : Node) : D50 :=
  ⟨V x.lo.a.id,V x.lo.b.id,V x.lo.c.id,V x.lo.d.id,V x.e.id,V x.f.id,V x.g.id⟩

structure Node.Lt (x : Node) (n : Nat) : Prop where
  lo : x.lo.Lt n
  e : x.e.id < n
  f : x.f.id < n
  g : x.g.id < n

theorem Node.Lt.mono {x : Node} {m n : Nat} (h : x.Lt n) (l : n ≤ m) : x.Lt m :=
  ⟨h.lo.mono l, Nat.lt_of_lt_of_le h.e l, Nat.lt_of_lt_of_le h.f l, Nat.lt_of_lt_of_le h.g l⟩

/-- The 25-word Keccak-p[1600,12] input state for `pair tag a b`. -/
def pairInput (tag : Word) (a b : D50) : List Word :=
  [a.a,a.b,a.c,a.d,a.e,a.f,a.g ^^^ (b.a <<< 16)] ++
    spill 16 48 b.a [b.b,b.c,b.d,b.e,b.f] ++
    [(b.f >>> 48) ^^^ (b.g <<< 16) ^^^ (tag <<< 32),0,0,0,0x8000000000000000#64] ++
    List.replicate 8 0#64

/-- The two tags are 26 for a gap and 27 for a node. The domain
separator is at byte 100, the final bit at byte 135. -/
def pair (P : Permutation) (tag : Word) (a b : D50) : D50 :=
  let out := P (pairInput tag a b)
  ⟨out.getD 0 0#64, out.getD 1 0#64, out.getD 2 0#64, out.getD 3 0#64,
   out.getD 4 0#64, out.getD 5 0#64, out.getD 6 0#64 &&& 0xffff#64⟩

theorem pair_canonical (P : Permutation) (tag : Word) (a b : D50) :
    Canonical (pair P tag a b) :=
  canonical_and_ffff _

/-- `pairInput` is injective on canonical 400-bit digests `(a, b)` for a fixed
domain tag. Without `Canonical`, a non-canonical left sibling forges a
different right child (`tooth_noncanonical_sibling_forges_pair`). -/
theorem pairInput_inj {tag : Word} {a b a' b' : D50}
    (ha : Canonical a) (hb : Canonical b) (ha' : Canonical a') (hb' : Canonical b')
    (heq : pairInput tag a b = pairInput tag a' b') : a = a' ∧ b = b' := by
  have ha0 : a.g >>> 16 = 0#64 := (canonical_iff_shr16 a).mp ha
  have hb0 : b.g >>> 16 = 0#64 := (canonical_iff_shr16 b).mp hb
  have ha0' : a'.g >>> 16 = 0#64 := (canonical_iff_shr16 a').mp ha'
  have hb0' : b'.g >>> 16 = 0#64 := (canonical_iff_shr16 b').mp hb'
  have hget : ∀ (i : Nat), (pairInput tag a b)[i]? = (pairInput tag a' b')[i]? :=
    fun i => congrArg (fun l => l[i]?) heq
  have h0 : a.a = a'.a := by simpa [pairInput] using hget 0
  have h1 : a.b = a'.b := by simpa [pairInput] using hget 1
  have h2 : a.c = a'.c := by simpa [pairInput] using hget 2
  have h3 : a.d = a'.d := by simpa [pairInput] using hget 3
  have h4 : a.e = a'.e := by simpa [pairInput] using hget 4
  have h5 : a.f = a'.f := by simpa [pairInput] using hget 5
  have h6 : a.g ^^^ (b.a <<< 16) = a'.g ^^^ (b'.a <<< 16) := by simpa [pairInput] using hget 6
  have h7 : (b.a >>> 48) ^^^ (b.b <<< 16) = (b'.a >>> 48) ^^^ (b'.b <<< 16) := by simpa [pairInput, spill] using hget 7
  have h8 : (b.b >>> 48) ^^^ (b.c <<< 16) = (b'.b >>> 48) ^^^ (b'.c <<< 16) := by simpa [pairInput, spill] using hget 8
  have h9 : (b.c >>> 48) ^^^ (b.d <<< 16) = (b'.c >>> 48) ^^^ (b'.d <<< 16) := by simpa [pairInput, spill] using hget 9
  have h10 : (b.d >>> 48) ^^^ (b.e <<< 16) = (b'.d >>> 48) ^^^ (b'.e <<< 16) := by simpa [pairInput, spill] using hget 10
  have h11 : (b.e >>> 48) ^^^ (b.f <<< 16) = (b'.e >>> 48) ^^^ (b'.f <<< 16) := by simpa [pairInput, spill] using hget 11
  have h12 : (b.f >>> 48) ^^^ (b.g <<< 16) ^^^ (tag <<< 32) = (b'.f >>> 48) ^^^ (b'.g <<< 16) ^^^ (tag <<< 32) := by
    simpa [pairInput, spill] using hget 12
  have hag : a.g = a'.g := bv_low16_eq ha0 ha0' h6
  have hba : b.a = b'.a := bv_word_eq_from_pair ha0 ha0' h6 h7
  have hbb : b.b = b'.b := bv_word_eq_mid h7 h8
  have hbc : b.c = b'.c := bv_word_eq_mid h8 h9
  have hbd : b.d = b'.d := bv_word_eq_mid h9 h10
  have hbe : b.e = b'.e := bv_word_eq_mid h10 h11
  have hbf : b.f = b'.f := bv_word_eq_tail h11 h12
  have hbg : b.g = b'.g := by rw [hbf] at h12; exact bv_tail16_eq hb0 hb0' h12
  cases a; cases a'; cases b; cases b'
  simp only [D50.mk.injEq] at *
  exact ⟨⟨h0, h1, h2, h3, h4, h5, hag⟩, ⟨hba, hbb, hbc, hbd, hbe, hbf, hbg⟩⟩

private theorem bv_forge_mid (sg na x : Word) :
    (sg ^^^ (x <<< 16)) ^^^ ((na ^^^ x) <<< 16) = sg ^^^ (na <<< 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h16 : 16 ≤ i
  · simp only [BitVec.getLsbD_xor, getLsbD_shl_hi _ h16 hi]
    cases sg.getLsbD i <;> cases x.getLsbD (i - 16) <;> cases na.getLsbD (i - 16) <;> rfl
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        getLsbD_shl_lo x (by omega), getLsbD_shl_lo (na ^^^ x) (by omega), getLsbD_shl_lo na (by omega)]
    simp only [Bool.xor_false]

private theorem bv_forge_hi (na x : Word) (hx : x >>> 48 = 0#64) :
    (na ^^^ x) >>> 48 = na >>> 48 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  rw [getLsbD_zero_of_shr hx (by omega), Bool.xor_false]

private theorem bv_xor_ne_self (na x : Word) (hne : x ≠ 0#64) : na ^^^ x ≠ na := by
  intro h
  apply hne
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w => w.getLsbD i) h
  rw [BitVec.getLsbD_xor] at hb
  rw [BitVec.getLsbD_zero]
  revert hb
  cases na.getLsbD i <;> cases x.getLsbD i <;> decide

/-- **Planted control / tooth**: dropping `Canonical` on the left sibling lets
an attacker produce an identical `pair` output for a different right child with
zero hash collision, for every permutation `P` and any perturbation `x < 2^48`. -/
theorem tooth_noncanonical_sibling_forges_pair (P : Permutation) (tag : Word)
    (s node : D50) (x : Word) (hx : x.toNat < 2 ^ 48) (hne : x ≠ 0#64) :
    let s' : D50 := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g ^^^ (x <<< 16)⟩
    let node' : D50 := ⟨node.a ^^^ x, node.b, node.c, node.d, node.e, node.f, node.g⟩
    node' ≠ node ∧ pair P tag s' node' = pair P tag s node := by
  have hx0 : x >>> 48 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_⟩
  · intro heq
    exact bv_xor_ne_self node.a x hne (congrArg D50.a heq)
  · simp only [pair, pairInput, spill]
    rw [bv_forge_mid s.g node.a x, bv_forge_hi node.a x hx0]

/-- Enforce `Canonical` (`g < 2^16`) on a witness node before any hashing. -/
def checkCanonicalM (x : Node) : SemM Unit := do
  let z ← constW 0#64
  requireEqW (← shrW x.g 16) z

def pairM (tag : Word) (a b : Node) : SemM Node := do
  let z ← constW 0#64
  let pad ← constW (tag <<< 32)
  let last ← constW 0x8000000000000000#64
  let l ← shlW b.lo.a 16
  let mid ← xorW a.g l
  let body ← spillM 16 48 b.lo.a [b.lo.b,b.lo.c,b.lo.d,b.e,b.f]
  let u ← shrW b.f 48
  let v ← shlW b.g 16
  let w ← xorW u v
  let t ← xorW w pad
  let s ← permW (a.lo.wires ++ [a.e,a.f,mid] ++ body ++
    [t,z,z,z,last] ++ List.replicate 8 z)
  let get := fun i => s.getD i z
  let mask ← constW 0xffff#64
  let top ← andW (get 6) mask
  return ⟨⟨get 0,get 1,get 2,get 3⟩,get 4,get 5,top⟩

def selectM (c : W .mask) (a b : Node) : SemM Node := do
  return ⟨← muxD c a.lo b.lo, ← muxW c a.e b.e, ← muxW c a.f b.f, ← muxW c a.g b.g⟩

def path (P : Permutation) : List D50 → Word → D50 → D50
  | [], _, x => x
  | s :: rest, i, x =>
    let side := i.getLsbD 0
    path P rest (i >>> 1) (pair P 27 (if side then s else x) (if side then x else s))

/-- Check a canonical Merkle path of `l.length` levels and require that `i` has
no bits at or above `l.length` (so `i < 2^l.length` and every sibling is canonical). -/
def pathM : List Node → Wire → Node → SemM Node
  | [], i, x => do
    requireEqW i (← constW 0#64)
    pure x
  | s :: rest, i, x => do
    checkCanonicalM s
    let side ← bit0W i
    let l ← selectM side s x
    let r ← selectM side x s
    let p ← pairM 27 l r
    pathM rest (← shrW i 1) p

section
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}

macro "ixor" x:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro $x _ _ _ ⟨_, _, _, $h⟩))

theorem checkCanonicalM_bwp {x : Node} (hx : x.Lt n) :
    SemBWP mem sponge C V g true n es (checkCanonicalM x) (fun _ m _ =>
      n ≤ m ∧ Canonical (x.val V)) := by
  have hg := hx.g
  unfold checkCanonicalM
  bstep z hz
  bstep hi hhi
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ m _ _ ⟨_, _, heq⟩
  refine ⟨by omega, (canonical_iff_shr16 (x.val V)).mpr ?_⟩
  simpa [Node.val, hhi, hz] using heq rfl

set_option maxHeartbeats 2000000 in
theorem pairM_bwp (hp : IsPerm P sponge) (tag : Word) {a b : Node}
    (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (pairM tag a b) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = pair P tag (a.val V) (b.val V) ∧ Canonical (o.val V)) := by
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := ha
  obtain ⟨⟨_,_,_,_⟩,_,_,_⟩ := hb
  unfold pairM
  bstep z hz
  bstep pad hpad
  bstep last hlast
  bstep l hl
  ixor mid hm
  refine (spillM_bwp 16 48 (by omega) ?_).step ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl|rfl|rfl|rfl|rfl) <;> omega
  intro body _ _ _ ⟨_, ⟨len,hbody⟩, hv⟩
  bstep u hu
  bstep v hh
  ixor w hw
  ixor t ht
  refine (permW_bwp hp ?_ ?_).step ?_
  · simp [DW.wires, len]
  · intro x hx
    simp only [DW.wires,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_replicate] at hx
    have : x ∈ body → x.id < _ := hbody x
    grind
  intro s _ _ _ ⟨_, ⟨_,hs⟩, he⟩
  bstep mask hmask
  have hx := getD_lt hs (zero := z) (by omega)
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (hx 6) (by omega)) (by omega))).step ?_
  intro top _ _ _ ⟨_,_,_,htop⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨⟨?_,?_,?_,?_⟩,?_,?_,by omega⟩, ?_, ?_⟩
  all_goals first | exact Nat.lt_of_lt_of_le (hx _) (by omega) | skip
  · simp only [List.map_append,List.map_cons,List.map_nil,List.map_replicate,DW.wires,
      hv, ht, hw, hu, hh, hpad, hm, hl, hz, hlast] at he
    simp only [Node.val, htop, getD_v V hz, he, hmask, pair, pairInput]
    rfl
  · simp only [Node.val, htop, hmask]
    exact canonical_and_ffff _

theorem selectM_bwp {c : W .mask} {a b : Node} (hc : c.id < n)
    (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (selectM c a b) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = if (V c.id).getLsbD 0 then a.val V else b.val V) := by
  obtain ⟨al,_,_,_⟩ := ha
  obtain ⟨bl,_,_,_⟩ := hb
  unfold selectM
  refine (muxD_bwp hc al bl).step ?_
  intro lo _ _ _ ⟨_,blo,elo⟩
  bstep e he
  bstep f hf
  bstep t ht
  refine .pure fun _ _ _ => ⟨by omega, ⟨blo.mono (by omega), by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
  cases h : (V c.id).getLsbD 0
  · simp only [h, Bool.false_eq_true, ↓reduceIte, DW.v, Dg.mk.injEq] at elo he hf ht
    simp only [Node.val, Bool.false_eq_true, ↓reduceIte, elo.1, elo.2.1, elo.2.2.1, elo.2.2.2, he, hf, ht]
  · simp only [h, ↓reduceIte, DW.v, Dg.mk.injEq] at elo he hf ht
    simp only [Node.val, ↓reduceIte, elo.1, elo.2.1, elo.2.2.1, elo.2.2.2, he, hf, ht]

theorem pathM_bwp (hp : IsPerm P sponge) (l : List Node)
    {i : Wire} {x : Node} (hi : i.id < n) (hx : x.Lt n) (hl : ∀ u ∈ l, u.Lt n) :
    SemBWP mem sponge C V g true n es (pathM l i x) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      (V i.id).toNat < 2 ^ l.length ∧
      (∀ u ∈ l, Canonical (u.val V)) ∧
      o.val V = path P (l.map (Node.val V)) (V i.id) (x.val V)) := by
  induction l generalizing n es x i with
  | nil =>
    unfold pathM
    bstep z hz
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ _ _ _ ⟨_, _, heq⟩
    refine .pure fun _ _ _ => ?_
    have hi0 : (V i.id).toNat = 0 := by
      have := congrArg BitVec.toNat ((heq rfl).trans hz)
      simpa using this
    exact ⟨by omega, hx.mono (by omega), by simp [hi0], (fun _ h => by cases h), rfl⟩
  | cons s l ih =>
    obtain ⟨hs,hr⟩ := List.forall_mem_cons.mp hl
    rw [pathM]
    refine (checkCanonicalM_bwp hs).step ?_
    intro _ _ _ _ ⟨_, hcs⟩
    bstep side hside
    refine (selectM_bwp (by omega) (hs.mono (by omega)) (hx.mono (by omega))).step ?_
    intro a _ _ _ ⟨_,ba,ha⟩
    refine (selectM_bwp (by omega) (hx.mono (by omega)) (hs.mono (by omega))).step ?_
    intro b _ _ _ ⟨_,bb,hb⟩
    refine (pairM_bwp hp _ (ba.mono (by omega)) bb).step ?_
    intro p _ _ _ ⟨_,bp,ep,_⟩
    bstep j hj
    refine (ih (by omega) (bp.mono (by omega)) (fun u hu => (hr u hu).mono (by omega))).weaken ?_
    intro o _ _ _ ⟨_,bo,hlt,hcan,eo⟩
    rw [hside, maskOf_getLsbD_zero] at ha hb
    have hlt' : (V i.id).toNat < 2 ^ (s :: l).length := by
      rw [hj, BitVec.toNat_ushiftRight] at hlt
      have h1 : (1 : UInt8).toNat = 1 := rfl
      rw [h1, Nat.shiftRight_eq_div_pow, Nat.pow_one] at hlt
      simp only [List.length_cons, Nat.pow_succ]
      omega
    refine ⟨by omega, bo, hlt', ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hcs
      · exact hcan u hu'
    · rw [eo, ep, ha, hb, hj, List.map_cons, path]
      rfl

end

#assert_std_axioms canonical_iff_shr16 pair_canonical pairInput_inj tooth_noncanonical_sibling_forges_pair checkCanonicalM_bwp pairM_bwp selectM_bwp pathM_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryIndex
