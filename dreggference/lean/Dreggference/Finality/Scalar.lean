import Std

/-! Scalar checks for the bounded two-period Ethereum receiver. The caller
must authenticate the starting checkpoint, supply the observation slot
independently and compute the five authentication bits from this update.
An accepted status does not by itself certify the origin of those bits.

The network is a parameter, chosen by the receiver with its anchor:
`window` bounds how far past the anchor the observation slot may lie, and
`fork` is the first slot of the signing fork, which every signature slot
must follow. Ethereum mainnet under Fulu used `window = 16384`,
`fork = 411392 * 32`; Sepolia under Gloas has `fork = 353024 * 32`. -/
namespace Dreggference.Finality.Scalar
set_option autoImplicit false

def trust (window anchorSlot observed : Nat) : Prop :=
  anchorSlot < observed ∧ observed - anchorSlot ≤ window

def slots (observed previous signatureSlot attestedSlot finalizedSlot : Nat) : Prop :=
  signatureSlot ≤ observed ∧ attestedSlot < signatureSlot ∧
  finalizedSlot ≤ attestedSlot ∧ previous < finalizedSlot

def period (anchorSlot previous stage signatureSlot attestedSlot finalizedSlot : Nat) : Prop :=
  let target := anchorSlot / 8192 + (if stage = 2 then 1 else 0)
  ((stage = 0 ∨ stage = 1) ∧ previous = anchorSlot ∨
    stage = 2 ∧ anchorSlot < previous ∧ previous / 8192 = anchorSlot / 8192) ∧
  signatureSlot / 8192 = target ∧ attestedSlot / 8192 = target ∧ finalizedSlot / 8192 = target

def quorum (participants : Nat) : Prop :=
  1024 ≤ 3 * participants ∧ participants ≤ 512

def domain (fork signatureSlot : Nat) : Prop := fork < signatureSlot

def Admitted (window fork anchorSlot observed previous stage signatureSlot attestedSlot
    finalizedSlot participants facts : Nat) : Prop :=
  trust window anchorSlot observed ∧
  slots observed previous signatureSlot attestedSlot finalizedSlot ∧
  period anchorSlot previous stage signatureSlot attestedSlot finalizedSlot ∧
  quorum participants ∧ domain fork signatureSlot ∧ facts = 31

instance (w a o : Nat) : Decidable (trust w a o) := by unfold trust; infer_instance
instance (o p s t f : Nat) : Decidable (slots o p s t f) := by unfold slots; infer_instance
instance (a p j s t f : Nat) : Decidable (period a p j s t f) := by unfold period; infer_instance
instance (n : Nat) : Decidable (quorum n) := by unfold quorum; infer_instance
instance (k s : Nat) : Decidable (domain k s) := by unfold domain; infer_instance

def decideNat (window fork anchorSlot observed previous stage signatureSlot attestedSlot
    finalizedSlot participants facts : Nat) : Nat :=
  if trust window anchorSlot observed then
    if slots observed previous signatureSlot attestedSlot finalizedSlot then
      if period anchorSlot previous stage signatureSlot attestedSlot finalizedSlot then
        if quorum participants then
          if domain fork signatureSlot then
            if facts = 31 then 0 else 6
          else 5
        else 4
      else 3
    else 2
  else 1

theorem decideNat_eq_zero_iff (window fork anchorSlot observed previous stage signatureSlot
    attestedSlot finalizedSlot participants facts : Nat) :
    decideNat window fork anchorSlot observed previous stage signatureSlot attestedSlot
      finalizedSlot participants facts = 0 ↔
    Admitted window fork anchorSlot observed previous stage signatureSlot attestedSlot
      finalizedSlot participants facts := by
  unfold decideNat Admitted
  repeat
    first | split | simp_all

/-- No product of a varying machine word is needed for the threshold. -/
theorem quorum_range (n : Nat) : quorum n ↔ 342 ≤ n ∧ n ≤ 512 := by
  unfold quorum
  omega

/-- Native ABI, all parameters and the result unboxed. No slot comparison
adds a trust horizon to a possibly maximal slot. -/
@[export dww_eth_finality_decide]
def decide64 (window fork anchorSlot observed previous : UInt64) (stage : UInt8)
    (signatureSlot attestedSlot finalizedSlot participants : UInt64) (facts : UInt8) : UInt8 :=
  if anchorSlot < observed ∧ observed - anchorSlot ≤ window then
    if signatureSlot ≤ observed ∧ attestedSlot < signatureSlot ∧
       finalizedSlot ≤ attestedSlot ∧ previous < finalizedSlot then
      let target := anchorSlot / 8192 + (if stage = 2 then 1 else 0)
      if ((stage = 0 ∨ stage = 1) ∧ previous = anchorSlot ∨
           stage = 2 ∧ anchorSlot < previous ∧ previous / 8192 = anchorSlot / 8192) ∧
         signatureSlot / 8192 = target ∧ attestedSlot / 8192 = target ∧ finalizedSlot / 8192 = target then
        if 342 ≤ participants ∧ participants ≤ 512 then
          if fork < signatureSlot then
            if facts = 31 then 0 else 6
          else 5
        else 4
      else 3
    else 2
  else 1

private theorem trust64 (w a o : UInt64) :
    (a < o ∧ o - a ≤ w) ↔ trust w.toNat a.toNat o.toNat := by
  unfold trust
  by_cases h : a < o
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h),
        UInt64.lt_iff_toNat_lt]
  · simp [h, ← UInt64.lt_iff_toNat_lt]

private theorem target64 (a : UInt64) (j : UInt8) :
    (a / 8192 + (if j = 2 then 1 else 0)).toNat =
      a.toNat / 8192 + (if j.toNat = 2 then 1 else 0) := by
  rw [UInt64.toNat_add, UInt64.toNat_div]
  have bound := a.toNat_lt
  by_cases h : j = 2
  · subst j
    simp
    omega
  · have hj : j.toNat ≠ 2 := fun e => h (UInt8.toNat_inj.mp e)
    simp [h,hj]
    omega

private theorem period64 (a p : UInt64) (j : UInt8) (s t f : UInt64) :
    (let target := a / 8192 + (if j = 2 then 1 else 0)
     ((j = 0 ∨ j = 1) ∧ p = a ∨ j = 2 ∧ a < p ∧ p / 8192 = a / 8192) ∧
      s / 8192 = target ∧ t / 8192 = target ∧ f / 8192 = target) ↔
    period a.toNat p.toNat j.toNat s.toNat t.toNat f.toNat := by
  simp only [period, ← UInt64.toNat_inj, target64,
    UInt64.toNat_div, UInt64.lt_iff_toNat_lt]
  simp only [← UInt8.toNat_inj]
  rfl

theorem decide64_correct (w k a o p : UInt64) (j : UInt8) (s t f n : UInt64) (b : UInt8) :
    (decide64 w k a o p j s t f n b).toNat =
      decideNat w.toNat k.toNat a.toNat o.toNat p.toNat j.toNat s.toNat t.toNat f.toNat
        n.toNat b.toNat := by
  have slots64 : (s ≤ o ∧ t < s ∧ f ≤ t ∧ p < f) ↔
      slots o.toNat p.toNat s.toNat t.toNat f.toNat := by
    simp only [slots, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  have quorum64 : (342 ≤ n ∧ n ≤ 512) ↔ quorum n.toNat := by
    rw [quorum_range, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
    rfl
  have domain64 : k < s ↔ domain k.toNat s.toNat := by
    unfold domain
    rw [UInt64.lt_iff_toNat_lt]
  have facts64 : b = 31 ↔ b.toNat = 31 := by rw [← UInt8.toNat_inj]; rfl
  simp only [decide64, decideNat, trust64, slots64, period64, quorum64, domain64,
    facts64, apply_ite UInt8.toNat]
  rfl

theorem decide64_eq_zero_iff (w k a o p : UInt64) (j : UInt8) (s t f n : UInt64) (b : UInt8) :
    decide64 w k a o p j s t f n b = 0 ↔
      Admitted w.toNat k.toNat a.toNat o.toNat p.toNat j.toNat s.toNat t.toNat f.toNat
        n.toNat b.toNat := by
  rw [← UInt8.toNat_inj, decide64_correct]
  exact decideNat_eq_zero_iff _ _ _ _ _ _ _ _ _ _ _

/- Regression values at the period and threshold boundaries, under the
mainnet Fulu clock. Crossing into the next period requires an intermediate
checkpoint in the anchor period. A correct stage plus an extra fact bit
still fails. The last two lines move the window and the fork. -/
example :
    decide64 16384 13164544 13164544 13180928 13164544 0 13164546 13164545 13164545 342 31 = 0 ∧
    decide64 16384 13164544 13164544 13180928 13164545 2 13172737 13172736 13172736 512 31 = 0 ∧
    decide64 16384 13164544 13164544 13180929 13164544 3 0 0 0 0 0 = 1 ∧
    decide64 16384 13164544 13164544 13180928 13164544 3 13164546 13164546 13164545 341 0 = 2 ∧
    decide64 16384 13164544 13164544 13180928 13164544 2 13172737 13172736 13172736 341 0 = 3 ∧
    decide64 16384 13164544 13164544 13180928 13164544 1 13164546 13164545 13164545 341 0 = 4 ∧
    decide64 16384 13164544 13164544 13180928 13164544 1 13164546 13164545 13164545 513 31 = 4 ∧
    decide64 16384 13164544 13164540 13164543 13164540 0 13164543 13164542 13164541 342 0 = 5 ∧
    decide64 16384 13164544 13164544 13180928 13164544 1 13164546 13164545 13164545 512 63 = 6 ∧
    decide64 8192 13164544 13164544 13180928 13164544 0 13164546 13164545 13164545 342 31 = 1 ∧
    decide64 16384 13164546 13164544 13180928 13164544 0 13164546 13164545 13164545 342 31 = 5 := by
  decide +kernel

/-- The low five bits name the five checks in ABI order. Only the
canonical success value 1 sets a bit. -/
@[inline] def observedMask (fork finality attested bls shape : UInt8) : UInt8 :=
  (if fork = 1 then 1 else 0) + (if finality = 1 then 2 else 0) +
  (if attested = 1 then 4 else 0) + (if bls = 1 then 8 else 0) +
  (if shape = 1 then 16 else 0)

theorem observedMask_full (fork finality attested bls shape : UInt8) :
    (observedMask fork finality attested bls shape).toNat = 31 ↔
    fork = 1 ∧ finality = 1 ∧ attested = 1 ∧ bls = 1 ∧ shape = 1 := by
  unfold observedMask
  by_cases a : fork = 1 <;> by_cases b : finality = 1 <;>
    by_cases c : attested = 1 <;> by_cases d : bls = 1 <;>
    by_cases e : shape = 1 <;> simp [a,b,c,d,e] <;>
    decide

@[export dww_eth_observed]
def observed64 (window forkSlot anchorSlot observed previous : UInt64) (stage : UInt8)
    (signatureSlot attestedSlot finalizedSlot participants : UInt64)
    (fork finality attested bls shape : UInt8) : UInt8 :=
  decide64 window forkSlot anchorSlot observed previous stage signatureSlot attestedSlot
    finalizedSlot participants (observedMask fork finality attested bls shape)

theorem observed64_eq_zero_iff (w k a o p : UInt64) (j : UInt8) (s t f n : UInt64)
    (fork finality attested bls shape : UInt8) :
    observed64 w k a o p j s t f n fork finality attested bls shape = 0 ↔
    Admitted w.toNat k.toNat a.toNat o.toNat p.toNat j.toNat s.toNat t.toNat f.toNat
        n.toNat 31 ∧
      fork = 1 ∧ finality = 1 ∧ attested = 1 ∧ bls = 1 ∧ shape = 1 := by
  simp [observed64, decide64_eq_zero_iff, Admitted, observedMask_full, and_assoc]

end Dreggference.Finality.Scalar
