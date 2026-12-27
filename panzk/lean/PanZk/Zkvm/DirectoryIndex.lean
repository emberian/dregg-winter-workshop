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
an untrusted left sibling (or gap lower bound `lo` at tag 26) forge a
different right child with no hash collision (`tooth_noncanonical_sibling_forges_pair`,
`tooth_noncanonical_gap_lo_forges_hi`).
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryIndex

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)

set_option autoImplicit false
set_option exponentiation.threshold 512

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

/-- Little-endian unsigned integer value of a list of 64-bit limbs (LSB first). -/
def limbsNat : List Word → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 64 * limbsNat ws

/-- Limbs of a 400-bit digest in little-endian order (`a` least significant, `g` most significant). -/
def d50Limbs (x : D50) : List Word := [x.a, x.b, x.c, x.d, x.e, x.f, x.g]

/-- Unsigned integer value of a 400-bit digest (matching `dsig_field::keccak::cmp_digest50`). -/
def d50ToNat (x : D50) : Nat := limbsNat (d50Limbs x)

/-- Minimum sentinel key `0` (`KEY_MIN`). -/
def d50Zero : D50 := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

/-- Maximum sentinel key `2^400 - 1` (`KEY_MAX`). -/
def d50Max400 : D50 :=
  ⟨0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64,
   0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffff#64⟩

theorem d50Zero_canonical : Canonical d50Zero := by
  unfold Canonical d50Zero; decide

theorem d50Max400_canonical : Canonical d50Max400 := by
  unfold Canonical d50Max400; decide

theorem d50Zero_toNat : d50ToNat d50Zero = 0 := by
  unfold d50ToNat d50Limbs limbsNat d50Zero; decide

theorem d50Max400_toNat : d50ToNat d50Max400 = 2 ^ 400 - 1 := by
  unfold d50ToNat d50Limbs limbsNat d50Max400
  decide

theorem d50ToNat_lt_of_canonical {x : D50} (hx : Canonical x) : d50ToNat x < 2 ^ 400 := by
  simp only [d50ToNat, d50Limbs, limbsNat]
  have ha := x.a.isLt; have hb := x.b.isLt; have hc := x.c.isLt
  have hd := x.d.isLt; have he := x.e.isLt; have hf := x.f.isLt
  have hg : x.g.toNat < 2 ^ 16 := hx
  omega

theorem limbsNat_inj : ∀ {xs ys : List Word}, xs.length = ys.length → limbsNat xs = limbsNat ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    simp only [limbsNat] at hval
    have hx := x.isLt; have hy := y.isLt
    have hxy : x.toNat = y.toNat := by omega
    have hrest : limbsNat xs = limbsNat ys := by omega
    have hweq : x = y := BitVec.eq_of_toNat_eq hxy
    have hreq : xs = ys := limbsNat_inj (by simpa using hlen) hrest
    rw [hweq, hreq]

theorem d50ToNat_inj {x y : D50} (h : d50ToNat x = d50ToNat y) : x = y := by
  have hl := limbsNat_inj (xs := d50Limbs x) (ys := d50Limbs y) rfl h
  cases x; cases y
  simp only [d50Limbs, List.cons.injEq, and_true] at hl
  rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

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

def Node.wires (x : Node) : List Wire :=
  [x.lo.a, x.lo.b, x.lo.c, x.lo.d, x.e, x.f, x.g]

structure Node.Lt (x : Node) (n : Nat) : Prop where
  lo : x.lo.Lt n
  e : x.e.id < n
  f : x.f.id < n
  g : x.g.id < n

theorem Node.Lt.mono {x : Node} {m n : Nat} (h : x.Lt n) (l : n ≤ m) : x.Lt m :=
  ⟨h.lo.mono l, Nat.lt_of_lt_of_le h.e l, Nat.lt_of_lt_of_le h.f l, Nat.lt_of_lt_of_le h.g l⟩

theorem Node.Lt.wires {x : Node} {n : Nat} (h : x.Lt n) : ∀ w ∈ x.wires, w.id < n := by
  intro w hw
  simp only [Node.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.lo.a
  · exact h.lo.b
  · exact h.lo.c
  · exact h.lo.d
  · exact h.e
  · exact h.f
  · exact h.g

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

/-- **Gap-leaf forgery tooth**: at `DOMAIN_LEAF = 26`, omitting `Canonical` on `lo`
forges a different upper bound `hi'` with identical gap leaf hash and zero hash collision. -/
theorem tooth_noncanonical_gap_lo_forges_hi (P : Permutation) (lo hi : D50) :
    let lo' : D50 := ⟨lo.a, lo.b, lo.c, lo.d, lo.e, lo.f, lo.g ^^^ (1#64 <<< 16)⟩
    let hi' : D50 := ⟨hi.a ^^^ 1#64, hi.b, hi.c, hi.d, hi.e, hi.f, hi.g⟩
    hi' ≠ hi ∧ pair P 26 lo' hi' = pair P 26 lo hi :=
  tooth_noncanonical_sibling_forges_pair P 26 lo hi 1#64 (by decide) (by decide)

/-- Enforce `Canonical` (`g < 2^16`) on a witness node before any hashing. -/
def checkCanonicalM (x : Node) : SemM Unit := do
  let z ← constW 0#64
  requireEqW (← shrW x.g 16) z

/-- Require two 400-bit nodes to agree on all seven limbs. -/
def sameNodeM (a b : Node) : SemM Unit := do
  sameD a.lo b.lo
  requireEqW a.e b.e
  requireEqW a.f b.f
  requireEqW a.g b.g

/-- Constant zero 400-bit node (`KEY_MIN = 0`). -/
def zeroNodeM : SemM Node := do
  let z ← constW 0#64
  return ⟨⟨z, z, z, z⟩, z, z, z⟩

/-- Constant max 400-bit node (`KEY_MAX = 2^400 - 1`). -/
def max400NodeM : SemM Node := do
  let ff ← constW 0xffffffffffffffff#64
  let top ← constW 0xffff#64
  return ⟨⟨ff, ff, ff, ff⟩, ff, ff, top⟩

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

/-- Hash a Sorted-Gap leaf `(lo, hi)` at `DOMAIN_LEAF = 26`, enforcing `Canonical`
on both `lo` and `hi` before packing into `pairInput`. -/
def gapM (lo hi : Node) : SemM Node := do
  checkCanonicalM lo
  checkCanonicalM hi
  pairM 26 lo hi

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

/-- Fold strict less-than from LSB to MSB across equal-length limb lists. -/
def ltLimbsFoldM (prev : W .mask) : List Wire → List Wire → SemM (W .mask)
  | [], [] => pure prev
  | x :: xs, y :: ys => do
    let lt ← ltW x y
    let eq ← eqW x y
    let carry ← andW eq prev
    let next ← orW lt carry
    ltLimbsFoldM next xs ys
  | _, _ => falseW

/-- Require strict unsigned 400-bit ordering `a.toNat < b.toNat`. -/
def lt50M (a b : Node) : SemM Unit := do
  let init ← falseW
  let ok ← ltLimbsFoldM init a.wires b.wires
  requireW ok

/-- Full two-step Sorted-Gap insertion matching `SortedGapTree::apply_batch(&[key])`:
checks canonical `lo`, `hi`, `key`, open-domain bounds `0 < key < 2^400 - 1`,
containment `lo < key < hi`, `gapIdx < nextFree`, in-place split `(lo, hi) -> (lo, key)`
at `gapIdx`, and append `(0, 0) -> (key, hi)` at `nextFree`, authenticating both the
pre-root and the intermediate root over canonical Merkle siblings. -/
def insertGapM (preRoot : Node) (gapIdx nextFree : Wire) (lo hi key : Node)
    (gapPath freePath : List Node) : SemM Node := do
  checkCanonicalM key
  let zNode ← zeroNodeM
  let mNode ← max400NodeM
  lt50M zNode key
  lt50M key mNode
  lt50M lo key
  lt50M key hi
  requireLtW gapIdx nextFree
  let oldLeaf ← gapM lo hi
  let leftLeaf ← gapM lo key
  let emptyLeaf ← gapM zNode zNode
  let rightLeaf ← gapM key hi
  let oldRoot ← pathM gapPath gapIdx oldLeaf
  sameNodeM oldRoot preRoot
  let midRoot ← pathM gapPath gapIdx leftLeaf
  let midCheck ← pathM freePath nextFree emptyLeaf
  sameNodeM midCheck midRoot
  pathM freePath nextFree rightLeaf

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

theorem sameNodeM_bwp {a b : Node} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (sameNodeM a b) (fun _ m _ =>
      n ≤ m ∧ a.val V = b.val V) := by
  obtain ⟨alo, ae, af, ag⟩ := ha
  obtain ⟨blo, be, bf, bg⟩ := hb
  unfold sameNodeM
  refine (sameD_bwp alo blo).step ?_
  intro _ _ _ _ ⟨_, hlo⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hf⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hg⟩
  have hd := hlo rfl
  simp only [DW.v, Dg.mk.injEq] at hd
  refine ⟨by omega, ?_⟩
  simp only [Node.val, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, he rfl, hf rfl, hg rfl]

theorem zeroNodeM_bwp :
    SemBWP mem sponge C V g true n es zeroNodeM (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = d50Zero) := by
  unfold zeroNodeM
  bstep z hz
  refine .pure fun _ _ _ => ⟨by omega, ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
  simp [Node.val, d50Zero, hz]

theorem max400NodeM_bwp :
    SemBWP mem sponge C V g true n es max400NodeM (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = d50Max400) := by
  unfold max400NodeM
  bstep ff hff
  bstep top htop
  refine .pure fun _ _ _ => ⟨by omega, ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_⟩
  simp [Node.val, d50Max400, hff, htop]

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

theorem gapM_bwp (hp : IsPerm P sponge) {lo hi : Node} (hlo : lo.Lt n) (hhi : hi.Lt n) :
    SemBWP mem sponge C V g true n es (gapM lo hi) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ Canonical (lo.val V) ∧ Canonical (hi.val V) ∧
      o.val V = pair P 26 (lo.val V) (hi.val V) ∧ Canonical (o.val V)) := by
  unfold gapM
  refine (checkCanonicalM_bwp hlo).step ?_
  intro _ _ _ _ ⟨_, hclo⟩
  refine (checkCanonicalM_bwp (hhi.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hchi⟩
  refine (pairM_bwp hp 26 (hlo.mono (by omega)) (hhi.mono (by omega))).weaken ?_
  intro o _ _ _ ⟨_, bo, eo, hco⟩
  exact ⟨by omega, bo, hclo, hchi, eo, hco⟩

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

private theorem maskOf_and (a b : Bool) : (maskOf a &&& maskOf b) = maskOf (a && b) := by
  cases a <;> cases b <;> decide

private theorem maskOf_or (a b : Bool) : (maskOf a ||| maskOf b) = maskOf (a || b) := by
  cases a <;> cases b <;> decide

theorem ltLimbsFoldM_bwp (xs ys : List Wire) {prev : W .mask} {p : Bool}
    (hlen : xs.length = ys.length) (hprev : prev.id < n) (hpv : V prev.id = maskOf p)
    (hxs : ∀ w ∈ xs, w.id < n) (hys : ∀ w ∈ ys, w.id < n) :
    SemBWP mem sponge C V g true n es (ltLimbsFoldM prev xs ys) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧
      V o.id = maskOf (decide (limbsNat (xs.map (fun w => V w.id)) < limbsNat (ys.map (fun w => V w.id)) ∨
        (limbsNat (xs.map (fun w => V w.id)) = limbsNat (ys.map (fun w => V w.id)) ∧ p = true)))) := by
  induction xs generalizing ys prev p n es with
  | nil =>
    cases ys with
    | nil =>
      unfold ltLimbsFoldM
      refine .pure fun _ _ _ => ⟨Nat.le_refl n, hprev, ?_⟩
      cases p <;> simp [limbsNat, hpv]
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      obtain ⟨hx, hxs'⟩ := List.forall_mem_cons.mp hxs
      obtain ⟨hy, hys'⟩ := List.forall_mem_cons.mp hys
      unfold ltLimbsFoldM
      refine (SemBWP.of_semWP (wp_ltW hx hy)).step ?_
      intro lt _ _ _ ⟨_, hlt, _, hvlt⟩
      refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
      intro eq _ _ _ ⟨_, heq, _, hveq⟩
      refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
      intro carry _ _ _ ⟨_, hcar, _, hvcar⟩
      refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
      intro next _ _ _ ⟨_, hnext, _, hvnext⟩
      let p' := decide ((V x.id).toNat < (V y.id).toNat) || (decide (V x.id = V y.id) && p)
      have hvn : V next.id = maskOf p' := by
        rw [hvnext, hvlt, hvcar, hveq, hpv, maskOf_and, maskOf_or]
      refine (ih ys (by simpa using hlen) hnext hvn
        (fun w hw => Nat.lt_of_lt_of_le (hxs' w hw) (by omega))
        (fun w hw => Nat.lt_of_lt_of_le (hys' w hw) (by omega))).weaken ?_
      intro o _ _ _ ⟨_, ho, hvo⟩
      refine ⟨by omega, ho, ?_⟩
      rw [hvo]
      congr 1
      have hxb := (V x.id).isLt
      have hyb := (V y.id).isLt
      have hiff :
          (limbsNat (xs.map (fun w => V w.id)) < limbsNat (ys.map (fun w => V w.id)) ∨
            limbsNat (xs.map (fun w => V w.id)) = limbsNat (ys.map (fun w => V w.id)) ∧ p' = true) ↔
          (limbsNat ((x :: xs).map (fun w => V w.id)) < limbsNat ((y :: ys).map (fun w => V w.id)) ∨
            limbsNat ((x :: xs).map (fun w => V w.id)) = limbsNat ((y :: ys).map (fun w => V w.id)) ∧ p = true) := by
        simp only [List.map_cons, limbsNat, p', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨h, hxy | ⟨hxy, hp⟩⟩)
          · exact Or.inl (by omega)
          · exact Or.inl (by omega)
          · have hnat := congrArg BitVec.toNat hxy
            exact Or.inr ⟨by omega, hp⟩
        · rintro (h | ⟨h, hp⟩)
          · by_cases hlt' : limbsNat (xs.map (fun w => V w.id)) < limbsNat (ys.map (fun w => V w.id))
            · exact Or.inl hlt'
            · refine Or.inr ⟨by omega, Or.inl (by omega)⟩
          · refine Or.inr ⟨by omega, Or.inr ⟨BitVec.eq_of_toNat_eq (by omega), hp⟩⟩
      exact decide_eq_decide.mpr hiff

theorem lt50M_bwp {a b : Node} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g true n es (lt50M a b) (fun _ m _ =>
      n ≤ m ∧ d50ToNat (a.val V) < d50ToNat (b.val V)) := by
  unfold lt50M
  refine (SemBWP.of_semWP wp_falseW).step ?_
  intro init _ _ _ ⟨_, hinit, _, hvinit⟩
  refine (ltLimbsFoldM_bwp a.wires b.wires (p := false) rfl hinit hvinit
    (fun w hw => Nat.lt_of_lt_of_le (ha.wires w hw) (by omega))
    (fun w hw => Nat.lt_of_lt_of_le (hb.wires w hw) (by omega))).step ?_
  intro ok _ _ _ ⟨_, hok, hvok⟩
  refine (SemBWP.of_semWP (wp_requireW hok)).weaken ?_
  intro _ _ _ _ ⟨_, _, hreq⟩
  have ht := hreq rfl
  rw [hvok, maskOf_getLsbD_zero] at ht
  have hdisj := of_decide_eq_true ht
  simp only [Node.wires, List.map_cons, List.map_nil, Bool.false_eq_true, and_false, or_false] at hdisj
  exact ⟨by omega, hdisj⟩

set_option maxHeartbeats 2000000 in
theorem insertGapM_bwp (hp : IsPerm P sponge) {preRoot : Node} {gapIdx nextFree : Wire}
    {lo hi key : Node} {gapPath freePath : List Node}
    (hpre : preRoot.Lt n) (hgIdx : gapIdx.id < n) (hnf : nextFree.id < n)
    (hlo : lo.Lt n) (hhi : hi.Lt n) (hkey : key.Lt n)
    (hgp : ∀ u ∈ gapPath, u.Lt n) (hfp : ∀ u ∈ freePath, u.Lt n) :
    SemBWP mem sponge C V g true n es (insertGapM preRoot gapIdx nextFree lo hi key gapPath freePath)
      (fun o m _ =>
        n ≤ m ∧ o.Lt m ∧
        Canonical (lo.val V) ∧ Canonical (hi.val V) ∧ Canonical (key.val V) ∧ Canonical (o.val V) ∧
        0 < d50ToNat (key.val V) ∧ d50ToNat (key.val V) < 2 ^ 400 - 1 ∧
        d50ToNat (lo.val V) < d50ToNat (key.val V) ∧ d50ToNat (key.val V) < d50ToNat (hi.val V) ∧
        (V gapIdx.id).toNat < (V nextFree.id).toNat ∧
        (V gapIdx.id).toNat < 2 ^ gapPath.length ∧ (V nextFree.id).toNat < 2 ^ freePath.length ∧
        (∀ u ∈ gapPath, Canonical (u.val V)) ∧ (∀ u ∈ freePath, Canonical (u.val V)) ∧
        path P (gapPath.map (Node.val V)) (V gapIdx.id) (pair P 26 (lo.val V) (hi.val V)) = preRoot.val V ∧
        let mid := path P (gapPath.map (Node.val V)) (V gapIdx.id) (pair P 26 (lo.val V) (key.val V))
        path P (freePath.map (Node.val V)) (V nextFree.id) (pair P 26 d50Zero d50Zero) = mid ∧
        o.val V = path P (freePath.map (Node.val V)) (V nextFree.id) (pair P 26 (key.val V) (hi.val V))) := by
  unfold insertGapM
  refine (checkCanonicalM_bwp hkey).step ?_
  intro _ _ _ _ ⟨_, hckey⟩
  refine zeroNodeM_bwp.step ?_
  intro zNode _ _ _ ⟨_, hzNode, hvz⟩
  refine max400NodeM_bwp.step ?_
  intro mNode _ _ _ ⟨_, hmNode, hvm⟩
  refine (lt50M_bwp (hzNode.mono (by omega)) (hkey.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hgt0⟩
  refine (lt50M_bwp (hkey.mono (by omega)) (hmNode.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hltMax⟩
  refine (lt50M_bwp (hlo.mono (by omega)) (hkey.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hloKey⟩
  refine (lt50M_bwp (hkey.mono (by omega)) (hhi.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, hkeyHi⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hidxLt⟩
  refine (gapM_bwp hp (hlo.mono (by omega)) (hhi.mono (by omega))).step ?_
  intro oldLeaf _ _ _ ⟨_, bold, hclo, hchi, hvold, _⟩
  refine (gapM_bwp hp (hlo.mono (by omega)) (hkey.mono (by omega))).step ?_
  intro leftLeaf _ _ _ ⟨_, bleft, _, _, hvleft, _⟩
  refine (gapM_bwp hp (hzNode.mono (by omega)) (hzNode.mono (by omega))).step ?_
  intro emptyLeaf _ _ _ ⟨_, bempty, _, _, hvempty, _⟩
  refine (gapM_bwp hp (hkey.mono (by omega)) (hhi.mono (by omega))).step ?_
  intro rightLeaf _ _ _ ⟨_, bright, _, _, hvright, hcr⟩
  refine (pathM_bwp hp gapPath (by omega) (bold.mono (by omega)) (fun u hu => (hgp u hu).mono (by omega))).step ?_
  intro oldRoot _ _ _ ⟨_, boldR, hgapBound, hgpCan, hvoldR⟩
  refine (sameNodeM_bwp boldR (hpre.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, heqPre⟩
  refine (pathM_bwp hp gapPath (by omega) (bleft.mono (by omega)) (fun u hu => (hgp u hu).mono (by omega))).step ?_
  intro midRoot _ _ _ ⟨_, bmidR, _, _, hvmidR⟩
  refine (pathM_bwp hp freePath (by omega) (bempty.mono (by omega)) (fun u hu => (hfp u hu).mono (by omega))).step ?_
  intro midCheck _ _ _ ⟨_, bmidC, hfreeBound, hfpCan, hvmidC⟩
  refine (sameNodeM_bwp bmidC (bmidR.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, heqMid⟩
  refine (pathM_bwp hp freePath (by omega) (bright.mono (by omega)) (fun u hu => (hfp u hu).mono (by omega))).weaken ?_
  intro o _ _ _ ⟨_, bo, _, _, hvo⟩
  have hco : Canonical (o.val V) := by
    rw [hvo]
    clear hvo
    induction freePath generalizing rightLeaf with
    | nil => simpa [path] using hcr
    | cons s rest ih =>
      simp only [List.map_cons, path]
      have hstep : ∀ (acc : D50), Canonical acc →
          ∀ (ls : List D50) (idx : Word), Canonical (path P ls idx acc) := by
        intro acc hacc ls
        induction ls generalizing acc with
        | nil => intro idx; exact hacc
        | cons t ts ihs => intro idx; exact ihs _ (pair_canonical P 27 _ _) _
      exact hstep _ (pair_canonical P 27 _ _) _ _
  rw [hvz, d50Zero_toNat] at hgt0
  rw [hvm, d50Max400_toNat] at hltMax
  rw [hvold] at hvoldR
  rw [hvleft] at hvmidR
  rw [hvempty, hvz] at hvmidC
  rw [hvright] at hvo
  refine ⟨by omega, bo, hclo, hchi, hckey, hco, hgt0, hltMax, hloKey, hkeyHi, hidxLt rfl,
    hgapBound, hfreeBound, hgpCan, hfpCan, hvoldR.symm.trans heqPre,
    hvmidC.symm.trans (heqMid.trans hvmidR), hvo⟩

end

#assert_std_axioms canonical_iff_shr16 d50ToNat_lt_of_canonical d50ToNat_inj pair_canonical
  pairInput_inj tooth_noncanonical_sibling_forges_pair tooth_noncanonical_gap_lo_forges_hi
  checkCanonicalM_bwp sameNodeM_bwp zeroNodeM_bwp max400NodeM_bwp
  pairM_bwp gapM_bwp selectM_bwp pathM_bwp ltLimbsFoldM_bwp lt50M_bwp insertGapM_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryIndex
