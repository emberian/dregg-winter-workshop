import Dsig.Emit.MlDsa.Bits

/-! # One Keccak-f[1600] round on bits

`roundB f rc` is the round output as a function of the input bits `f` (bit `n = 64 l + z` is bit
`z` of lane `l = x + 5 y`, the layout of `ofBits` and `laneBit`): theta as column parities `parB`
and offsets `dB`, `pi ∘ rho` as the index maps `piSrc` and `rhoSrc`, then `chi` and `iota`.
`keccakRound_ofBits` says it is `keccakRound` of FIPS 202 (`Dsig.Emit.MlDsa.keccakRound`).
-/
namespace Dsig.Emit.MlDsa

set_option autoImplicit false

/-- Lane `l`, bit `z`. -/
def kn (l z : Nat) : Nat := 64 * l + z

/-- The source lane of `pi` for destination lane `i`. -/
def piSrc (i : Nat) : Nat := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)

/-- Bit `z` of the `rho` rotation of lane `l` is bit `rhoSrc l z` of the lane before it. -/
def rhoSrc (l z : Nat) : Nat := (z + 64 - (keccakRho.getD l 0).toNat % 64) % 64

/-- Parity of column `x` at bit `z`. -/
def parB (f : Nat → Bool) (x z : Nat) : Bool :=
  f (kn x z) ^^ f (kn (x + 5) z) ^^ f (kn (x + 10) z) ^^ f (kn (x + 15) z) ^^ f (kn (x + 20) z)

/-- The theta offset of column `x` at bit `z`. -/
def dB (f : Nat → Bool) (x z : Nat) : Bool :=
  parB f ((x + 4) % 5) z ^^ parB f ((x + 1) % 5) ((z + 63) % 64)

/-- Bit `z` of lane `l` after theta. -/
def thB (f : Nat → Bool) (l z : Nat) : Bool := f (kn l z) ^^ dB f (l % 5) z

/-- Bit `z` of lane `i` after `pi ∘ rho ∘ theta`. -/
def eB (f : Nat → Bool) (i z : Nat) : Bool := thB f (piSrc i) (rhoSrc (piSrc i) z)

/-- Bit `n` of the round output. -/
def roundB (f : Nat → Bool) (rc : UInt64) (n : Nat) : Bool :=
  let i := n / 64
  let z := n % 64
  let y := 5 * (i / 5)
  let ch := eB f i z ^^ (!eB f ((i + 1) % 5 + y) z && eB f ((i + 2) % 5 + y) z)
  if i = 0 then ch ^^ rc.toNat.testBit z else ch

/-! ## `keccakRound` on bits -/

/-- Bit `z` of a lane. -/
def bt (x : UInt64) (z : Nat) : Bool := x.toBitVec.getLsbD z

theorem bt_xor (a b : UInt64) (z : Nat) : bt (a ^^^ b) z = (bt a z ^^ bt b z) := by
  simp [bt, BitVec.getLsbD_xor]

theorem bt_and (a b : UInt64) (z : Nat) : bt (a &&& b) z = (bt a z && bt b z) := by
  simp [bt, BitVec.getLsbD_and]

theorem bt_not (a : UInt64) (z : Nat) (hz : z < 64) : bt (~~~a) z = !bt a z := by
  simp [bt, hz]

theorem toBitVec_shl64 (x r : UInt64) (h : r.toNat < 64) :
    (x <<< r).toBitVec = x.toBitVec <<< r.toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  exact congrArg _ (Nat.mod_eq_of_lt h)

theorem toBitVec_shr64 (x r : UInt64) (h : r.toNat < 64) :
    (x >>> r).toBitVec = x.toBitVec >>> r.toNat := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod]
  exact congrArg _ (Nat.mod_eq_of_lt h)

theorem bt_rotl64 (x r : UInt64) (h : r.toNat < 64) (z : Nat) (hz : z < 64) :
    bt (rotl64 x r) z = bt x ((z + 64 - r.toNat) % 64) := by
  unfold rotl64
  split
  · rename_i h0
    subst h0
    rw [show (z + 64 - (0 : UInt64).toNat) % 64 = z by simp; omega]
  · rename_i h0
    have hr : r.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have hle : r ≤ 64 := by
      show r.toNat ≤ (64 : UInt64).toNat
      exact Nat.le_of_lt h
    have hsub : (64 - r).toNat = 64 - r.toNat := UInt64.toNat_sub_of_le 64 r hle
    unfold bt
    rw [UInt64.toBitVec_or, toBitVec_shl64 x r h, toBitVec_shr64 x (64 - r) (by omega), hsub,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hc : z < r.toNat
    · rw [show (z + 64 - r.toNat) % 64 = 64 - r.toNat + z by omega]
      simp [hc, hz]
    · rw [show (z + 64 - r.toNat) % 64 = z - r.toNat by omega,
        BitVec.getLsbD_of_ge x.toBitVec (64 - r.toNat + z) (by omega)]
      simp [hc, hz]

theorem ofFn_get! {n : Nat} (g : Fin n → UInt64) (i : Nat) (h : i < n) :
    (Array.ofFn g)[i]! = g ⟨i, h⟩ := by
  rw [get!_eq]; simp [Array.getD, h]

def kC (a : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := 5) fun x =>
    a[x.val]! ^^^ a[x.val + 5]! ^^^ a[x.val + 10]! ^^^ a[x.val + 15]! ^^^ a[x.val + 20]!

def kD (c : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := 5) fun x => c[(x.val + 4) % 5]! ^^^ rotl64 c[(x.val + 1) % 5]! 1

def kA (a d : Array UInt64) : Array UInt64 := Array.ofFn (n := 25) fun i => a[i.val]! ^^^ d[i.val % 5]!

def kB (a : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := 25) fun i =>
    let src := (i.val % 5 + 3 * (i.val / 5)) % 5 + 5 * (i.val % 5)
    rotl64 a[src]! keccakRho[src]!

def kE (b : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := 25) fun i =>
    let y := 5 * (i.val / 5)
    b[i.val]! ^^^ (~~~ b[(i.val + 1) % 5 + y]! &&& b[(i.val + 2) % 5 + y]!)

theorem keccakRound_eq (a : Array UInt64) (rc : UInt64) :
    keccakRound a rc =
      (kE (kB (kA a (kD (kC a))))).set! 0 ((kE (kB (kA a (kD (kC a)))))[0]! ^^^ rc) := rfl

theorem bt_ofBits (f : Nat → Bool) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    bt (ofBits f)[l]! z = f (kn l z) := by
  have := laneBit_ofBits f (kn l z) (by unfold kn; omega)
  unfold laneBit kn at this
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega] at this
  rw [get!_eq]
  exact this

theorem bt_kC (f : Nat → Bool) (x z : Nat) (hx : x < 5) (hz : z < 64) :
    bt (kC (ofBits f))[x]! z = parB f x z := by
  unfold kC
  rw [ofFn_get! _ x hx]
  simp only [bt_xor]
  rw [bt_ofBits f _ _ (by omega) hz, bt_ofBits f _ _ (by omega) hz, bt_ofBits f _ _ (by omega) hz,
    bt_ofBits f _ _ (by omega) hz, bt_ofBits f _ _ (by omega) hz]
  rfl

theorem bt_kD (f : Nat → Bool) (x z : Nat) (hx : x < 5) (hz : z < 64) :
    bt (kD (kC (ofBits f)))[x]! z = dB f x z := by
  unfold kD
  rw [ofFn_get! _ x hx]
  simp only [bt_xor]
  rw [bt_rotl64 _ 1 (by decide) z hz, show (z + 64 - (1 : UInt64).toNat) % 64 = (z + 63) % 64 by
      simp,
    bt_kC f _ _ (by omega) hz, bt_kC f _ _ (by omega) (by omega)]
  rfl

theorem bt_kA (f : Nat → Bool) (l z : Nat) (hl : l < 25) (hz : z < 64) :
    bt (kA (ofBits f) (kD (kC (ofBits f))))[l]! z = thB f l z := by
  unfold kA
  rw [ofFn_get! _ l hl]
  simp only [bt_xor]
  rw [bt_ofBits f _ _ hl hz, bt_kD f _ _ (by omega) hz]
  rfl

theorem keccakRho_lt (s : Nat) (hs : s < 25) : (keccakRho.getD s 0).toNat < 64 := by
  revert s
  decide

theorem bt_kB (f : Nat → Bool) (i z : Nat) (hi : i < 25) (hz : z < 64) :
    bt (kB (kA (ofBits f) (kD (kC (ofBits f)))))[i]! z = eB f i z := by
  unfold kB
  rw [ofFn_get! _ i hi]
  have hs : piSrc i < 25 := by unfold piSrc; omega
  change bt (rotl64 (kA (ofBits f) (kD (kC (ofBits f))))[piSrc i]! keccakRho[piSrc i]!) z = _
  have hr := keccakRho_lt (piSrc i) hs
  rw [get!_eq keccakRho, bt_rotl64 _ _ hr z hz, bt_kA f _ _ hs (Nat.mod_lt _ (by decide))]
  unfold eB rhoSrc
  rw [Nat.mod_eq_of_lt hr]

theorem bt_kE (f : Nat → Bool) (i z : Nat) (hi : i < 25) (hz : z < 64) :
    bt (kE (kB (kA (ofBits f) (kD (kC (ofBits f))))))[i]! z =
      (eB f i z ^^ (!eB f ((i + 1) % 5 + 5 * (i / 5)) z && eB f ((i + 2) % 5 + 5 * (i / 5)) z)) := by
  unfold kE
  rw [ofFn_get! _ i hi]
  simp only [bt_xor, bt_and, bt_not _ _ hz]
  rw [bt_kB f _ _ hi hz, bt_kB f _ _ (by omega) hz, bt_kB f _ _ (by omega) hz]

theorem laneBit_keccakRound_ofBits (f : Nat → Bool) (rc : UInt64) (n : Nat) (hn : n < 1600) :
    laneBit (keccakRound (ofBits f) rc) n = roundB f rc n := by
  have hi : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have he : ∀ m, m < 25 → laneBit (kE (kB (kA (ofBits f) (kD (kC (ofBits f)))))) (64 * m + n % 64) =
      bt (kE (kB (kA (ofBits f) (kD (kC (ofBits f))))))[m]! (n % 64) := by
    intro m _
    unfold laneBit
    rw [get!_eq, show (64 * m + n % 64) / 64 = m by omega, show (64 * m + n % 64) % 64 = n % 64 by omega]
    rfl
  rw [keccakRound_eq, laneBit_set!]
  have hsz : (kE (kB (kA (ofBits f) (kD (kC (ofBits f)))))).size = 25 := Array.size_ofFn
  simp only [hsz, show 0 < 25 by decide, and_true]
  unfold roundB
  by_cases h0 : n / 64 = 0
  · simp only [h0, ite_true]
    show bt _ (n % 64) = _
    simp only [bt_xor]
    rw [bt_kE f 0 _ (by decide) hz]
    rfl
  · simp only [h0, ite_false]
    have := he (n / 64) hi
    rw [show 64 * (n / 64) + n % 64 = n by omega] at this
    rw [this, bt_kE f _ _ hi hz]

theorem array_ext_laneBit (a b : Array UInt64) (ha : a.size = 25) (hb : b.size = 25)
    (h : ∀ n, n < 1600 → laneBit a n = laneBit b n) : a = b := by
  rw [← ofBits_laneBit a ha, ← ofBits_laneBit b hb]
  exact ofBits_congr _ _ h

theorem keccakRound_ofBits (f : Nat → Bool) (rc : UInt64) :
    keccakRound (ofBits f) rc = ofBits (roundB f rc) := by
  rw [← ofBits_laneBit (keccakRound (ofBits f) rc) (keccakRound_size _ _)]
  exact ofBits_congr _ _ (laneBit_keccakRound_ofBits f rc)

end Dsig.Emit.MlDsa
