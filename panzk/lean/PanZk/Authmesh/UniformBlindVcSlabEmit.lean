import Dsig.Compiler.SlabDsl
import PanZk.Pool.CoReceiptFillSlabEmit

/-!
# A credential and a delegated capability in one circuit (`panzk_zkvm::uniform_blind_vc`)

The holder of a credential proves, against public roots, all of the following. Every hash is one
block of `TurboSHAKE256`.

* **The credential is the issuer's.** `vcHeldLeaf` commits to the schema, the issuer's epoch and key
  digest, six attributes and `vcHold` of a blinding factor, which is all of it that the issuer is given; it is a leaf of the issuer's 4-ary tree of depth
  `dCred` with root `cred_root`.
* **Some attributes.** Attribute `i` is public when bit `i` of `disclose_mask` is set; otherwise its
  public word is `0`. Attribute `0` lies in `[range_lo, range_hi]` as a natural number.
* **A pseudonym for a scope**, when `has_scope` is set: `vcScopeNullifier` of the schema, the
  blinding factor and the scope. Otherwise the public words are `0`.
* **A capability.** A root capability with public digest `cap_root_digest` leads to the effective
  one in at most `hops` steps. Each step names its parent's digest, narrows budget interval, expiry
  and operations, and is unrevoked in the grant registry `reg_root` (4-ary, depth `dReg`). A step may
  be idle, and how many are is not public.
* **A bus port**, when asked for: `bus_port_commit` commits to the credential, the capability's
  holder, budget and operations under the tag `DRGLINK/BUS/v1` that `PanZk.Pool.CoReceiptFill` uses,
  so another proof can refer to this one.

The `4 + dCred + hops * (2 + dReg)` permutations are one uniform block of rows, which keeps the
descriptor small and lets the verifier fold them together.

`uniformBlindVcCircuit_sat_implies_valid` says what a satisfying trace holds, with no assumption on
the hash; `uniformBlindVcCircuit_sound` relates the roots to actual trees, up to a collision among
the hash calls of the trace. The two `tooth_` theorems show that a widened capability and an empty
range have no satisfying trace.
-/

namespace PanZk.Authmesh.UniformBlindVc

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend
  (hash32Lo nodeTag poolDomain quadNode QuadStep StepWF climb climb_zero climb_one climb_two
   climb_three pathRoot treeNode treeNode_length pathIdx pathRoot_extract Pool poolLeaf
   poolLeaf_length TraceCollision TraceCollision.pair emptyLeaf)
open PanZk.Pool.Pool5Spend
  (QuadMemberAt pool5Root four_pow_eq_two_pow digit4_of_two_bits mod_next_four_pow pathIdx_cons_zero)
open PanZk.Pool.CoReceiptFill (busPortLinkTag turboShake1Block32_eq_hash32Lo)
open PanZk.Pool.Pool5Spend.SlabAt

set_option autoImplicit false

/-! ## 1. Domain Tags & Pure Cryptographic Specifications -/

/-- `"DRGVC/ATTR/v1"` (`13` bytes): `13 + 15 * 8 = 133 B ≤ 135 B` (1 block). -/
def vcAttrTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x56, 0x43, 0x2F, 0x41, 0x54, 0x54, 0x52, 0x2F, 0x76, 0x31]

/-- `"DRGVC/SCOPE/v1"` (`14` bytes): `14 + 8 * 8 = 78 B ≤ 135 B` (1 block). -/
def vcScopeTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x56, 0x43, 0x2F, 0x53, 0x43, 0x4F, 0x50, 0x45, 0x2F, 0x76, 0x31]

/-- `"DRGVC/CAP/v1"` (`12` bytes): `12 + 14 * 8 = 124 B ≤ 135 B` (1 block). -/
def vcCapTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x56, 0x43, 0x2F, 0x43, 0x41, 0x50, 0x2F, 0x76, 0x31]

/-- `"DRGVC/RGLF/v1"` (`13` bytes): `13 + 6 * 8 = 61 B ≤ 135 B` (1 block). -/
def vcRegLeafTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x56, 0x43, 0x2F, 0x52, 0x47, 0x4C, 0x46, 0x2F, 0x76, 0x31]

/-- Number of attribute words per 1-block `UniformBlindVC` leaf. -/
def vcAttrCount : Nat := 6

/-- Default credential accumulator 4-ary depth (`4^5 = 1,024` credentials/epoch). -/
def defaultCredDepth : Nat := 5

/-- Default grant registry 4-ary depth (`4^5 = 1,024` unrevoked grant slots). -/
def defaultRegDepth : Nat := 5

/-- Default hidden `CapFold` hop capacity (`0..2` hops, zero hop-count leakage). -/
def defaultCapHops : Nat := 2

/-- `"DRGVC/HOLD/v1"` (`13` bytes): `13 + 3 * 8 = 37 B ≤ 135 B` (1 block). -/
def vcHoldTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x56, 0x43, 0x2F, 0x48, 0x4F, 0x4C, 0x44, 0x2F, 0x76, 0x31]

/-- `"VCHL1"` (`5` bytes): `5 + 16 * 8 = 133 B ≤ 135 B` (1 block). -/
def vcHeldTag : List UInt8 :=
  [0x56, 0x43, 0x48, 0x4C, 0x31]

/-- Total 1-block `Keccak-p[1600,12]` slots in `uniformBlindVcCircuit dCred dReg hops`. -/
def keccakSlotCount (dCred dReg hops : Nat) : Nat :=
  5 + dCred + hops * (2 + dReg)

/-- Decoded 14-word capability record. -/
structure CapRecVal where
  parent : List (BitVec 64)
  holder : List (BitVec 64)
  offset : BitVec 64
  budget : BitVec 64
  expiry : BitVec 64
  ops    : BitVec 64
  salt   : List (BitVec 64)
  hparent : parent.length = 4
  hholder : holder.length = 4
  hsalt   : salt.length = 2

def CapRecVal.words (r : CapRecVal) : List (BitVec 64) :=
  r.parent ++ r.holder ++ [r.offset, r.budget, r.expiry, r.ops] ++ r.salt

theorem CapRecVal.words_length (r : CapRecVal) : r.words.length = 14 := by
  simp only [CapRecVal.words, List.length_append, List.length_cons, List.length_nil,
    r.hparent, r.hholder, r.hsalt]

/-- The capability record held by the `14` trace words from `p`, in `CapRecVal.words` order. -/
def CapRecVal.at (w : Nat → BitVec 64) (p : Nat) : CapRecVal where
  parent := wordsAt w p 4
  holder := wordsAt w (p + 4) 4
  offset := w (p + 8)
  budget := w (p + 9)
  expiry := w (p + 10)
  ops := w (p + 11)
  salt := wordsAt w (p + 12) 2
  hparent := wordsAt_length w p 4
  hholder := wordsAt_length w (p + 4) 4
  hsalt := wordsAt_length w (p + 12) 2

/-- 1-block `TurboSHAKE256` blinded attribute leaf commitment (`133 B`). -/
def vcAttrLeaf (schemaId issuerEpoch : BitVec 64)
    (issuerPkDigest attrs holderBlind : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo vcAttrTag ([schemaId, issuerEpoch] ++ issuerPkDigest ++ attrs ++ holderBlind)

/-- What a holder gives an issuer of the blinding factor (`37 B`). -/
def vcHold (holderBlind : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo vcHoldTag holderBlind

/-- The leaf of a credential whose issuer has `vcHold` of its blinding factor and not that (`133 B`). -/
def vcHeldLeaf (schemaId issuerEpoch : BitVec 64)
    (issuerPkDigest attrs holderBlind : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo vcHeldTag ([schemaId, issuerEpoch] ++ issuerPkDigest ++ attrs ++ vcHold holderBlind)

theorem vcHold_length (holderBlind : List (BitVec 64)) : (vcHold holderBlind).length = 4 := by
  simp [vcHold, hash32Lo]

/-- 1-block `TurboSHAKE256` scope-bound pseudonym/nullifier (`78 B`). -/
def vcScopeNullifier (schemaId : BitVec 64)
    (holderBlind scope : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo vcScopeTag ([schemaId] ++ holderBlind ++ scope)

/-- 1-block `TurboSHAKE256` capability record digest (`124 B`). -/
def vcCapDigest (r : CapRecVal) : List (BitVec 64) :=
  hash32Lo vcCapTag r.words

/-- 1-block `TurboSHAKE256` registry leaf digest (`61 B`, `flag = 0#64` active, `1#64` revoked). -/
def vcRegLeaf (slot : BitVec 64) (capId : List (BitVec 64)) (flag : BitVec 64) : List (BitVec 64) :=
  hash32Lo vcRegLeafTag ([slot] ++ capId ++ [flag])

/-- Canonical 10-word (`80 B`) `DRGLINK/BUS/v1` multi-ZKP bus-port payload:
`attr_leaf (32 B) || leaf_holder (32 B) || eff_budget (8 B) || eff_ops (8 B)`. -/
def vcBusWords (attrLeaf leafHolder : List (BitVec 64))
    (effBudget effOps : BitVec 64) : List (BitVec 64) :=
  attrLeaf ++ leafHolder ++ [effBudget, effOps]

/-- Salted 1-block `DRGLINK/BUS/v1` multi-ZKP bus-port commitment (`134 B`). -/
def vcBusCommit (busSchema : BitVec 64)
    (attrLeaf leafHolder : List (BitVec 64))
    (effBudget effOps : BitVec 64)
    (busSalt : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo busPortLinkTag ([busSchema] ++ vcBusWords attrLeaf leafHolder effBudget effOps ++ busSalt)

theorem vcAttrLeaf_msg_bytes (schemaId issuerEpoch : BitVec 64)
    (issuerPkDigest attrs holderBlind : List (BitVec 64))
    (hpk : issuerPkDigest.length = 4) (ha : attrs.length = 6) (hb : holderBlind.length = 3) :
    vcAttrTag.length + 8 * ([schemaId, issuerEpoch] ++ issuerPkDigest ++ attrs ++ holderBlind).length = 133 := by
  have htag : vcAttrTag.length = 13 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem vcHold_msg_bytes (holderBlind : List (BitVec 64)) (hb : holderBlind.length = 3) :
    vcHoldTag.length + 8 * holderBlind.length = 37 := by
  have htag : vcHoldTag.length = 13 := rfl
  omega

theorem vcHeldLeaf_msg_bytes (schemaId issuerEpoch : BitVec 64)
    (issuerPkDigest attrs holderBlind : List (BitVec 64))
    (hpk : issuerPkDigest.length = 4) (ha : attrs.length = 6) :
    vcHeldTag.length + 8 * ([schemaId, issuerEpoch] ++ issuerPkDigest ++ attrs ++ vcHold holderBlind).length = 133 := by
  have htag : vcHeldTag.length = 5 := rfl
  have hh := vcHold_length holderBlind
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem vcScopeNullifier_msg_bytes (schemaId : BitVec 64)
    (holderBlind scope : List (BitVec 64))
    (hb : holderBlind.length = 3) (hs : scope.length = 4) :
    vcScopeTag.length + 8 * ([schemaId] ++ holderBlind ++ scope).length = 78 := by
  have htag : vcScopeTag.length = 14 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem vcCapDigest_msg_bytes (r : CapRecVal) :
    vcCapTag.length + 8 * r.words.length = 124 := by
  have htag : vcCapTag.length = 12 := rfl
  rw [r.words_length]
  omega

theorem vcRegLeaf_msg_bytes (slot flag : BitVec 64) (capId : List (BitVec 64))
    (hc : capId.length = 4) :
    vcRegLeafTag.length + 8 * ([slot] ++ capId ++ [flag]).length = 61 := by
  have htag : vcRegLeafTag.length = 13 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem vcBusPort_msg_bytes (busSchema effBudget effOps : BitVec 64)
    (attrLeaf leafHolder busSalt : List (BitVec 64))
    (ha : attrLeaf.length = 4) (hl : leafHolder.length = 4) (hs : busSalt.length = 4) :
    busPortLinkTag.length +
      8 * ([busSchema] ++ vcBusWords attrLeaf leafHolder effBudget effOps ++ busSalt).length = 134 := by
  have htag : busPortLinkTag.length = 14 := rfl
  simp only [vcBusWords, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Strict natural-number caveat attenuation `c` narrows `p` (budget interval subset, earlier or
equal expiry, bitwise subset of allowed operations). -/
def CapAttenuates (p c : CapRecVal) : Prop :=
  c.budget.toNat ≤ p.budget.toNat ∧
  p.offset.toNat ≤ c.offset.toNat ∧
  c.offset.toNat + c.budget.toNat ≤ p.offset.toNat + p.budget.toNat ∧
  c.expiry.toNat ≤ p.expiry.toNat ∧
  (c.ops &&& ~~~ p.ops) = 0#64

theorem capAttenuates_refl (r : CapRecVal) : CapAttenuates r r := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem capAttenuates_trans {a b c : CapRecVal}
    (hab : CapAttenuates a b) (hbc : CapAttenuates b c) : CapAttenuates a c := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hab
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hbc
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hb5
  have h2 := congrArg (fun v => v.getLsbD i) hc5
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and] at h1 h2 ⊢
  cases ha : a.ops.getLsbD i <;> cases hb : b.ops.getLsbD i <;> cases hc : c.ops.getLsbD i <;> simp_all

/-- Unrevoked 4-ary grant registry membership (`flag = 0#64`, `slot < 4 ^ dReg`). -/
def RegMember4 (dReg : Nat) (regRoot capId : List (BitVec 64)) : Prop :=
  ∃ slot : BitVec 64, slot.toNat < 4 ^ dReg ∧
    QuadMemberAt dReg regRoot (vcRegLeaf slot capId 0#64) slot.toNat

/-- One admissible attenuating grant hop. -/
def GrantHopOk (Mem : List (BitVec 64) → Prop) (p c : CapRecVal) : Prop :=
  c.parent = vcCapDigest p ∧ CapAttenuates p c ∧ Mem (vcCapDigest c)

/-- A chain of `n` admissible attenuating grants from `a` to `b`. -/
inductive CapReaches (Mem : List (BitVec 64) → Prop) : Nat → CapRecVal → CapRecVal → Prop
  | refl (r : CapRecVal) : CapReaches Mem 0 r r
  | step {n : Nat} {a b c : CapRecVal} :
      CapReaches Mem n a b → GrantHopOk Mem b c → CapReaches Mem (n + 1) a c

theorem capReaches_attenuates {Mem : List (BitVec 64) → Prop} {n : Nat} {a b : CapRecVal}
    (h : CapReaches Mem n a b) : CapAttenuates a b := by
  induction h with
  | refl r => exact capAttenuates_refl r
  | step _ hhop ih => exact capAttenuates_trans ih hhop.2.1

theorem CapReaches.mono {Mem Mem' : List (BitVec 64) → Prop} (h : ∀ c, Mem c → Mem' c)
    {n : Nat} {a b : CapRecVal} (hr : CapReaches Mem n a b) : CapReaches Mem' n a b := by
  induction hr with
  | refl r => exact .refl r
  | step _ hhop ih => exact .step ih ⟨hhop.1, hhop.2.1, h _ hhop.2.2⟩

/-- The outcome of authenticating the unrevoked registry leaf of `capId` against `regLeaves`: at
some slot `< 4 ^ dReg`, the slot holds `vcRegLeaf slot capId 0`; or that leaf digest is the empty
leaf; or that grant's own authentication path collides with the registry tree
(`Pool5Spend.SlotResolved`). -/
def RegResolved (dReg : Nat) (regLeaves : Pool) (capId : List (BitVec 64)) : Prop :=
  ∃ slot : BitVec 64, slot.toNat < 4 ^ dReg ∧
    PanZk.Pool.Pool5Spend.SlotResolved dReg regLeaves (vcRegLeaf slot capId 0#64) slot.toNat

/-! ## 2. Compact `SLBC` v2 `UniformRowBlock` Keccak Bank -/

/-- One `UniformRowBlock` covering `count` contiguous 325-word `Keccak-p[1600,12]` slots
starting at `keccakBase` (`slot r` = `keccakBase + r * 325 ..< keccakBase + (r + 1) * 325`). -/
def keccakBankBlock (keccakBase count : Nat) : UniformRowBlock where
  count := count
  idxBase := 0
  refs := (List.range 325).map fun k => BlockRef.affine (keccakBase + k) 325
  templateAndRows := emitTurboShake12OneBlock 0
  templateShoutReads := []

private theorem keccakBankBlock_view (keccakBase count idx m : Nat) (hm : m < 325)
    (w : Nat → BitVec 64) :
    (keccakBankBlock keccakBase count).view idx w m = w (keccakBase + idx * 325 + m) := by
  unfold keccakBankBlock UniformRowBlock.view
  simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, BlockRef.value]
  congr 1
  omega

/-- Satisfaction of `keccakBankBlock keccakBase count` implies all `300` `Keccak-p[1600,12]` chi
rows hold for every slot `idx < count` at word base `keccakBase + idx * 325`. -/
theorem keccakBankBlock_sat_slot (keccakBase count idx : Nat) (hidx : idx < count)
    (w : Nat → BitVec 64)
    (hblk : (keccakBankBlock keccakBase count).Sat [] w) :
    ∀ r ∈ emitTurboShake12OneBlock (keccakBase + idx * 325), r.Sat w := by
  have hslot := (hblk idx hidx).1
  have hrounds := (turboShake12OneBlock_sat_iff 0 ((keccakBankBlock keccakBase count).view idx w)).1 hslot
  apply (turboShake12OneBlock_sat_iff (keccakBase + idx * 325) w).2
  intro k hk i hi
  have hr := hrounds k hk i hi
  have h1 : (keccakBankBlock keccakBase count).view idx w (0 + 25 * (k + 1) + i) =
      w (keccakBase + idx * 325 + 25 * (k + 1) + i) := by
    have := keccakBankBlock_view keccakBase count idx (0 + 25 * (k + 1) + i) (by omega) w
    rw [this]; congr 1; omega
  have h2 : keccakRoundBV (rc12 k) (fun j => (keccakBankBlock keccakBase count).view idx w (0 + 25 * k + j)) i =
      keccakRoundBV (rc12 k) (fun j => w (keccakBase + idx * 325 + 25 * k + j)) i := by
    apply keccakRoundBV_congr
    intro j hj
    have := keccakBankBlock_view keccakBase count idx (0 + 25 * k + j) (by omega) w
    rw [this]; congr 1; omega
  rw [h1, h2] at hr
  exact hr

/-- Allocate a contiguous bank of `count` 325-word Keccak slots in `SlabM`, returning its base word. -/
def allocKeccakBank (count : Nat) : SlabM Nat :=
  ⟨fun s => (s.nextWord, { s with nextWord := s.nextWord + count * 325 }),
   fun _ => ⟨by dsimp only; omega, fun _ h => h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem allocKeccakBank_pubIoRev (count : Nat) (s : SlabSt) :
    ((allocKeccakBank count).run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocKeccakBank_sound (w : Nat → BitVec 64) (count : Nat) :
    SlabSound w (allocKeccakBank count) (fun _ => True) :=
  ⟨fun _ _ => trivial⟩

/-- Emit ONLY the `25` absorb rows pinning `slotBase ..< slotBase + 25` to `pfx ++ LE(msg)` and
return the 4 output digest words `slotBase + 300 ..< slotBase + 304` (the `300` Keccak round rows
come from `keccakBankBlock`!). -/
def absorbIntoSlotW {n : Nat} (slotBase : Nat) (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8 := 0x1F) : SlabM (WVec 4) :=
  ⟨fun s =>
    let rows := (List.range 25).map (absorbRow slotBase pfx msg.indices domain)
    let out : WVec 4 := ⟨allocRangeWords (slotBase + 300) 4, allocRangeWords_length (slotBase + 300) 4⟩
    (out, { s with rowsRev := rows.reverse ++ s.rowsRev }),
   fun _ => ⟨Nat.le_refl _, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩, fun _ h => h⟩⟩

@[simp] theorem absorbIntoSlotW_pubIoRev {n : Nat} (slotBase : Nat) (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8) (s : SlabSt) :
    ((absorbIntoSlotW slotBase pfx msg domain).run s).2.pubIoRev = s.pubIoRev := rfl

/-- Absorbing into a bank slot only adds rows: the digest words are the slot's own. -/
theorem absorbIntoSlotW_adv {n : Nat} (slotBase : Nat) (pfx : List UInt8) (msg : WVec n)
    (domain : UInt8) : Adv (absorbIntoSlotW slotBase pfx msg domain) 0 := by
  intro s
  rfl

theorem absorbIntoSlotW_sound (w : Nat → BitVec 64) {n : Nat}
    (slotBase : Nat) (pfx : List UInt8) (msg : WVec n) (domain : UInt8 := 0x1F)
    (hperm : ∀ r ∈ emitTurboShake12OneBlock slotBase, r.Sat w) :
    SlabSound w (absorbIntoSlotW slotBase pfx msg domain)
      (fun out => out.vals w = turboShake1Block32 pfx (msg.vals w) domain) := ⟨by
  intro s hsat
  have habs : ∀ j, j < 25 → (absorbRow slotBase pfx msg.indices domain j).Sat w := by
    intro j hj
    exact hsat.1 _ (List.mem_append_left _ (List.mem_reverse.mpr
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
  have h0' : ∀ j, j < 25 →
      w (slotBase + j) = limbOfBytes
        (padBlockByte (pfx ++ (msg.vals w).flatMap le8) domain) j := by
    intro j hj
    have ha := (absorbRow_sat_iff w slotBase pfx msg.indices domain j).1 (habs j hj)
    rwa [WVec.map_indices] at ha
  have hr := (turboShake12OneBlock_sat_iff slotBase w).1 hperm
  have hout : ∀ m, m < 4 →
      w (slotBase + 300 + m) =
        turboShakeOut (pfx ++ (msg.vals w).flatMap le8) domain m := by
    intro m hm
    have h3 := rounds_of_rel slotBase w hr 12 (Nat.le_refl _) m (by omega)
    have he : slotBase + 25 * 12 + m = slotBase + 300 + m := by omega
    rw [he] at h3
    exact h3.trans (keccakRounds_congr h0' 12 m (by omega))
  simp only [absorbIntoSlotW, WVec.vals, allocRangeWords, List.map_cons, List.map_nil,
    WWord.val, turboShake1Block32]
  have e0 := hout 0 (by decide)
  have e1 := hout 1 (by decide)
  have e2 := hout 2 (by decide)
  have e3 := hout 3 (by decide)
  simp only [Nat.add_zero] at e0
  rw [e0, e1, e2, e3]
  rfl⟩

/-! ## 3. Public Statement (`47` Words) & Decoded Validity Structure -/

/-- All `47` public statement handles of `uniformBlindVcCircuit`. -/
structure UniformBlindVcPubWires where
  credRoot       : WVec 4
  issuerPkDigest : WVec 4
  schemaId       : WWord
  issuerEpoch    : WWord
  discloseMask   : WWord
  disclosedAttrs : WVec 6
  rangeLo        : WWord
  rangeHi        : WWord
  scope          : WVec 4
  scopeTag       : WVec 4
  capRootDigest  : WVec 4
  regRoot        : WVec 4
  leafHolder     : WVec 4
  effOffset      : WWord
  effBudget      : WWord
  effExpiry      : WWord
  effOps         : WWord
  busPortCommit  : WVec 4

def UniformBlindVcPubWires.toPubIo (p : UniformBlindVcPubWires) (w : Nat → BitVec 64) :
    List (BitVec 64) :=
  p.credRoot.vals w ++ p.issuerPkDigest.vals w ++
    [p.schemaId.val w, p.issuerEpoch.val w, p.discloseMask.val w] ++
    p.disclosedAttrs.vals w ++
    [p.rangeLo.val w, p.rangeHi.val w] ++
    p.scope.vals w ++ p.scopeTag.vals w ++
    p.capRootDigest.vals w ++ p.regRoot.vals w ++ p.leafHolder.vals w ++
    [p.effOffset.val w, p.effBudget.val w, p.effExpiry.val w, p.effOps.val w] ++
    p.busPortCommit.vals w

/-- Decoded semantic witness of a satisfying `uniformBlindVcCircuit` execution.

`busSchema` is a private word of the trace: it occurs only inside `busPortCommit`, and nothing here
fixes its value. A verifier that links this proof to another through the bus port must itself check
that `busPortCommit` commits to the schema it expects. -/
structure ValidUniformBlindVc (dCred dReg hops : Nat)
    (credRoot issuerPkDigest : List (BitVec 64))
    (schemaId issuerEpoch discloseMask : BitVec 64)
    (disclosedAttrs : List (BitVec 64))
    (rangeLo rangeHi : BitVec 64)
    (scope scopeTag capRootDigest regRoot leafHolder : List (BitVec 64))
    (effOffset effBudget effExpiry effOps : BitVec 64)
    (busPortCommit : List (BitVec 64)) : Type where
  attrs       : List (BitVec 64)
  holderBlind : List (BitVec 64)
  credLeafIdx : BitVec 64
  hasScope    : Bool
  rootCap     : CapRecVal
  leafCap     : CapRecVal
  activeHops  : Nat
  hasBusLink  : Bool
  busSchema   : BitVec 64
  busSalt     : List (BitVec 64)
  hattrs      : attrs.length = 6
  hblind      : holderBlind.length = 3
  hbusSalt    : busSalt.length = 4
  hcredBound  : credLeafIdx.toNat < 4 ^ dCred
  hcredMember : QuadMemberAt dCred credRoot
    (vcHeldLeaf schemaId issuerEpoch issuerPkDigest attrs holderBlind) credLeafIdx.toNat
  hdisclose   : ∀ i : Nat, (hi : i < 6) →
    disclosedAttrs.getD i 0#64 =
      if discloseMask.getLsbD i then attrs.getD i 0#64 else 0#64
  hrangeLo    : rangeLo.toNat ≤ (attrs.getD 0 0#64).toNat
  hrangeHi    : (attrs.getD 0 0#64).toNat ≤ rangeHi.toNat
  hscopeOn    : hasScope = true → scopeTag = vcScopeNullifier schemaId holderBlind scope
  hscopeOff   : hasScope = false → scopeTag = List.replicate 4 0#64
  hrootDigest : capRootDigest = vcCapDigest rootCap
  hhopsBound  : activeHops ≤ hops
  hreaches    : CapReaches (RegMember4 dReg regRoot) activeHops rootCap leafCap
  hleafHolder : leafCap.holder = leafHolder
  hleafOffset : leafCap.offset = effOffset
  hleafBudget : leafCap.budget = effBudget
  hleafExpiry : leafCap.expiry = effExpiry
  hleafOps    : leafCap.ops = effOps
  hbusOn      : hasBusLink = true →
    busPortCommit = vcBusCommit busSchema
      (vcHeldLeaf schemaId issuerEpoch issuerPkDigest attrs holderBlind)
      leafHolder effBudget effOps busSalt
  hbusOff     : hasBusLink = false → busPortCommit = List.replicate 4 0#64

/-! ## 4. Zero-Magic-Offset `SlabM` Circuit Construction -/

/-- Capability record wire bundle (`14` wires). -/
structure CapRecW where
  parent : WVec 4
  holder : WVec 4
  offset : WWord
  budget : WWord
  expiry : WWord
  ops    : WWord
  salt   : WVec 2

def CapRecW.toVec (r : CapRecW) : WVec 14 :=
  r.parent ++w r.holder ++w WVec.ofSingle r.offset ++w WVec.ofSingle r.budget ++w
    WVec.ofSingle r.expiry ++w WVec.ofSingle r.ops ++w r.salt

def CapRecW.eval (r : CapRecW) (w : Nat → BitVec 64) : CapRecVal where
  parent := r.parent.vals w
  holder := r.holder.vals w
  offset := r.offset.val w
  budget := r.budget.val w
  expiry := r.expiry.val w
  ops := r.ops.val w
  salt := r.salt.vals w
  hparent := r.parent.vals_length w
  hholder := r.holder.vals_length w
  hsalt := r.salt.vals_length w

theorem CapRecW.toVec_vals (r : CapRecW) (w : Nat → BitVec 64) :
    r.toVec.vals w = (r.eval w).words := by
  simp [CapRecW.toVec, CapRecW.eval, CapRecVal.words, List.append_assoc]

def allocCapRecW : SlabM CapRecW := do
  let parent ← allocPrivVec 4
  let holder ← allocPrivVec 4
  let offset ← allocPrivWord
  let budget ← allocPrivWord
  let expiry ← allocPrivWord
  let ops ← allocPrivWord
  let salt ← allocPrivVec 2
  return { parent, holder, offset, budget, expiry, ops, salt }

@[simp] theorem allocCapRecW_pubIoRev (s : SlabSt) :
    (allocCapRecW.run s).2.pubIoRev = s.pubIoRev := by
  simp [allocCapRecW]

theorem allocCapRecW_sound (w : Nat → BitVec 64) :
    SlabSound w allocCapRecW (fun _ => True) := by
  unfold allocCapRecW
  apply (allocPrivVec_sound w 4).step; intro _ _
  apply (allocPrivVec_sound w 4).step; intro _ _
  apply (allocPrivWord_sound w).step; intro _ _
  apply (allocPrivWord_sound w).step; intro _ _
  apply (allocPrivWord_sound w).step; intro _ _
  apply (allocPrivWord_sound w).step; intro _ _
  apply (allocPrivVec_sound w 2).step; intro _ _
  exact SlabSound.pure w _ trivial

/-- A capability record takes the `14` words after the entry state, in `CapRecVal.words` order. -/
theorem allocCapRecW_run (w : Nat → BitVec 64) {s s' : SlabSt} {r : CapRecW}
    (e : (r, s') = allocCapRecW.run s) :
    (r.eval w).words = wordsAt w s.nextWord 14 ∧ s'.nextWord = s.nextWord + 14 := by
  have hr : r = (allocCapRecW.run s).1 := congrArg Prod.fst e
  have hs : s' = (allocCapRecW.run s).2 := congrArg Prod.snd e
  subst hr hs
  exact ⟨rfl, rfl⟩

theorem allocCapRecW_adv : Adv allocCapRecW 14 := fun _ => rfl

theorem allocCapRecW_eval (w : Nat → BitVec 64) {s s' : SlabSt} {r : CapRecW}
    (e : (r, s') = allocCapRecW.run s) : r.eval w = CapRecVal.at w s.nextWord := by
  have hr : r = (allocCapRecW.run s).1 := congrArg Prod.fst e
  subst hr
  rfl

/-- Select word-by-word between two `WVec n` bundles using boolean mask `m`. -/
def selectMaskVecAux : List WWord → List WWord → WWord → SlabM (List WWord)
  | [], [], _ => pure []
  | t :: ts, f :: fs, m => do
      let x ← selectMaskW m t f
      let rest ← selectMaskVecAux ts fs m
      return x :: rest
  | _, _, _ => pure []

theorem selectMaskVecAux_pubIoRev (m : WWord) :
    ∀ (ts fs : List WWord) (s : SlabSt), ((selectMaskVecAux ts fs m).run s).2.pubIoRev = s.pubIoRev
  | [], [], _ => rfl
  | _ :: ts, _ :: fs, s => by
      simp [selectMaskVecAux, selectMaskVecAux_pubIoRev m ts fs]
  | _ :: _, [], _ => rfl
  | [], _ :: _, _ => rfl

/-- Selecting between two equal-length word lists allocates one word per position. -/
theorem selectMaskVecAux_adv (m : WWord) :
    ∀ (ts fs : List WWord), ts.length = fs.length → Adv (selectMaskVecAux ts fs m) ts.length
  | [], [], _ => fun _ => rfl
  | _ :: ts, _ :: fs, h => by
    intro s
    simp only [selectMaskVecAux]
    refine Adv.run_bind (fun _ => rfl : Adv (selectMaskW m _ _) 1) fun _ s1 h1 => ?_
    refine Adv.run_bind (selectMaskVecAux_adv m ts fs (Nat.succ.inj h)) fun _ s2 h2 => ?_
    show s2.nextWord = _
    simp only [List.length_cons]
    omega
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h

/-- The selected words are fresh: one per position, from the entry state's next free word. -/
theorem selectMaskVecAux_fst (m : WWord) :
    ∀ (ts fs : List WWord) (s : SlabSt), ts.length = fs.length →
      ((selectMaskVecAux ts fs m).run s).1 = allocRangeWords s.nextWord ts.length
  | [], [], _, _ => rfl
  | _ :: ts, _ :: fs, s, h => by
    simp only [selectMaskVecAux, SlabM.run_bind, SlabM.run_pure, List.length_cons]
    rw [selectMaskVecAux_fst m ts fs _ (Nat.succ.inj h)]
    rfl
  | _ :: _, [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h

theorem selectMaskVecAux_sound (w : Nat → BitVec 64) (m : WWord) :
    ∀ (ts fs : List WWord), ts.length = fs.length →
      SlabSound w (selectMaskVecAux ts fs m) fun out =>
        out.length = ts.length ∧
        (m.val w = BitVec.allOnes 64 → out.map (fun x => x.val w) = ts.map (fun x => x.val w)) ∧
        (m.val w = 0#64 → out.map (fun x => x.val w) = fs.map (fun x => x.val w))
  | [], [], _ => SlabSound.pure w [] ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  | t :: ts, f :: fs, hlen => by
      unfold selectMaskVecAux
      apply (selectMaskW_sound w m t f).step; intro x ⟨_, hx1, hx0⟩
      apply (selectMaskVecAux_sound w m ts fs (Nat.succ.inj hlen)).step; intro rest ⟨hrl, hr1, hr0⟩
      apply SlabSound.pure
      refine ⟨by simp [hrl], fun h1 => ?_, fun h0 => ?_⟩
      · simp [hx1 h1, hr1 h1]
      · simp [hx0 h0, hr0 h0]
  | _ :: _, [], hlen => nomatch hlen
  | [], _ :: _, hlen => nomatch hlen

/-- Select `WVec n` by mask `m`. -/
def selectMaskVec {n : Nat} (m : WWord) (t f : WVec n) : SlabM (WVec n) :=
  ⟨fun s =>
    let r := (selectMaskVecAux t.words f.words m).run s
    have hlen : r.1.length = n := by
      let rec lenAux : ∀ (xs ys : List WWord) (st : SlabSt),
          xs.length = ys.length → ((selectMaskVecAux xs ys m).run st).1.length = xs.length
        | [], [], _, _ => rfl
        | _ :: xs, _ :: ys, st, h => by
            simp only [selectMaskVecAux, SlabM.run_bind, SlabM.run_pure, List.length_cons]
            exact congrArg Nat.succ (lenAux xs ys _ (Nat.succ.inj h))
        | _ :: _, [], _, h => nomatch h
        | [], _ :: _, _, h => nomatch h
      exact (lenAux t.words f.words s (t.len_eq.trans f.len_eq.symm)).trans t.len_eq
    (⟨r.1, hlen⟩, r.2),
   fun s => (selectMaskVecAux t.words f.words m).lawful s⟩

@[simp] theorem selectMaskVec_pubIoRev {n : Nat} (m : WWord) (t f : WVec n) (s : SlabSt) :
    ((selectMaskVec m t f).run s).2.pubIoRev = s.pubIoRev :=
  selectMaskVecAux_pubIoRev m t.words f.words s

theorem selectMaskVec_sound (w : Nat → BitVec 64) {n : Nat} (m : WWord) (t f : WVec n) :
    SlabSound w (selectMaskVec m t f) fun out =>
      (m.val w = BitVec.allOnes 64 → out.vals w = t.vals w) ∧
      (m.val w = 0#64 → out.vals w = f.vals w) := ⟨by
  intro s hsat
  have h := (selectMaskVecAux_sound w m t.words f.words (t.len_eq.trans f.len_eq.symm)).hold s hsat
  exact ⟨h.2.1, h.2.2⟩⟩

theorem selectMaskVec_adv {n : Nat} (m : WWord) (t f : WVec n) : Adv (selectMaskVec m t f) n :=
  fun s => (selectMaskVecAux_adv m t.words f.words (t.len_eq.trans f.len_eq.symm) s).trans
    (by rw [t.len_eq])

/-- Select a full `CapRecW` using boolean mask `m`. -/
def selectCapRecW (m : WWord) (t f : CapRecW) : SlabM CapRecW := do
  let parent ← selectMaskVec m t.parent f.parent
  let holder ← selectMaskVec m t.holder f.holder
  let offset ← selectMaskW m t.offset f.offset
  let budget ← selectMaskW m t.budget f.budget
  let expiry ← selectMaskW m t.expiry f.expiry
  let ops ← selectMaskW m t.ops f.ops
  let salt ← selectMaskVec m t.salt f.salt
  return { parent, holder, offset, budget, expiry, ops, salt }

@[simp] theorem selectCapRecW_pubIoRev (m : WWord) (t f : CapRecW) (s : SlabSt) :
    ((selectCapRecW m t f).run s).2.pubIoRev = s.pubIoRev := by
  simp [selectCapRecW]

theorem selectCapRecW_adv (m : WWord) (t f : CapRecW) : Adv (selectCapRecW m t f) 14 := by
  intro s
  unfold selectCapRecW
  refine Adv.run_bind (selectMaskVec_adv m t.parent f.parent) fun _ s1 h1 => ?_
  refine Adv.run_bind (selectMaskVec_adv m t.holder f.holder) fun _ s2 h2 => ?_
  refine Adv.run_bind (fun _ => rfl : Adv (selectMaskW m t.offset f.offset) 1) fun _ s3 h3 => ?_
  refine Adv.run_bind (fun _ => rfl : Adv (selectMaskW m t.budget f.budget) 1) fun _ s4 h4 => ?_
  refine Adv.run_bind (fun _ => rfl : Adv (selectMaskW m t.expiry f.expiry) 1) fun _ s5 h5 => ?_
  refine Adv.run_bind (fun _ => rfl : Adv (selectMaskW m t.ops f.ops) 1) fun _ s6 h6 => ?_
  refine Adv.run_bind (selectMaskVec_adv m t.salt f.salt) fun _ s7 h7 => ?_
  show s7.nextWord = _
  omega

private theorem capRecVal_ext {a b : CapRecVal}
    (h1 : a.parent = b.parent) (h2 : a.holder = b.holder)
    (h3 : a.offset = b.offset) (h4 : a.budget = b.budget)
    (h5 : a.expiry = b.expiry) (h6 : a.ops = b.ops) (h7 : a.salt = b.salt) :
    a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  rfl

theorem selectMaskVec_vals (w : Nat → BitVec 64) {n : Nat} (m : WWord) (t f : WVec n)
    (s : SlabSt) : ((selectMaskVec m t f).run s).1.vals w = wordsAt w s.nextWord n := by
  show ((selectMaskVecAux t.words f.words m).run s).1.map (fun x => x.val w) = _
  rw [selectMaskVecAux_fst m t.words f.words s (t.len_eq.trans f.len_eq.symm), t.len_eq]
  exact allocRangeWords_vals w s.nextWord n

/-- The selected capability record is the `14` fresh words from the entry state. -/
theorem selectCapRecW_eval (w : Nat → BitVec 64) (m : WWord) (t f : CapRecW) (s : SlabSt) :
    ((selectCapRecW m t f).run s).1.eval w = CapRecVal.at w s.nextWord := by
  unfold selectCapRecW
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun parent s1 e1 => ?_
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun holder s2 e2 => ?_
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun offset s3 e3 => ?_
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun budget s4 e4 => ?_
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun expiry s5 e5 => ?_
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun ops s6 e6 => ?_
  refine run_bind_fst (P := fun r : CapRecW => r.eval w = CapRecVal.at w s.nextWord)
    fun salt s7 e7 => ?_
  have v1 : parent.vals w = wordsAt w s.nextWord 4 := by
    rw [show parent = _ from congrArg Prod.fst e1]; exact selectMaskVec_vals w m _ _ s
  have n1 := (selectMaskVec_adv m t.parent f.parent).of_run e1
  have v2 : holder.vals w = wordsAt w (s.nextWord + 4) 4 := by
    rw [show holder = _ from congrArg Prod.fst e2, selectMaskVec_vals w m _ _ s1, n1]
  have n2 := (selectMaskVec_adv m t.holder f.holder).of_run e2
  have v3 : offset = ⟨s2.nextWord⟩ := congrArg Prod.fst e3
  have n3 : s3.nextWord = s2.nextWord + 1 := congrArg (fun p => p.2.nextWord) e3
  have v4 : budget = ⟨s3.nextWord⟩ := congrArg Prod.fst e4
  have n4 : s4.nextWord = s3.nextWord + 1 := congrArg (fun p => p.2.nextWord) e4
  have v5 : expiry = ⟨s4.nextWord⟩ := congrArg Prod.fst e5
  have n5 : s5.nextWord = s4.nextWord + 1 := congrArg (fun p => p.2.nextWord) e5
  have v6 : ops = ⟨s5.nextWord⟩ := congrArg Prod.fst e6
  have n6 : s6.nextWord = s5.nextWord + 1 := congrArg (fun p => p.2.nextWord) e6
  have v7 : salt.vals w = wordsAt w (s.nextWord + 12) 2 := by
    rw [show salt = _ from congrArg Prod.fst e7, selectMaskVec_vals w m _ _ s6,
      show s6.nextWord = s.nextWord + 12 by omega]
  subst v3 v4 v5 v6
  refine capRecVal_ext v1 v2 ?_ ?_ ?_ ?_ v7
  · show w s2.nextWord = w (s.nextWord + 8); rw [show s2.nextWord = s.nextWord + 8 by omega]
  · show w s3.nextWord = w (s.nextWord + 9); rw [show s3.nextWord = s.nextWord + 9 by omega]
  · show w s4.nextWord = w (s.nextWord + 10); rw [show s4.nextWord = s.nextWord + 10 by omega]
  · show w s5.nextWord = w (s.nextWord + 11); rw [show s5.nextWord = s.nextWord + 11 by omega]

theorem selectCapRecW_sound (w : Nat → BitVec 64) (m : WWord) (t f : CapRecW) :
    SlabSound w (selectCapRecW m t f) fun out =>
      (m.val w = BitVec.allOnes 64 → out.eval w = t.eval w) ∧
      (m.val w = 0#64 → out.eval w = f.eval w) := by
  unfold selectCapRecW
  apply (selectMaskVec_sound w m t.parent f.parent).step; intro parent ⟨hp1, hp0⟩
  apply (selectMaskVec_sound w m t.holder f.holder).step; intro holder ⟨hh1, hh0⟩
  apply (selectMaskW_sound w m t.offset f.offset).step; intro offset ⟨_, ho1, ho0⟩
  apply (selectMaskW_sound w m t.budget f.budget).step; intro budget ⟨_, hb1, hb0⟩
  apply (selectMaskW_sound w m t.expiry f.expiry).step; intro expiry ⟨_, he1, he0⟩
  apply (selectMaskW_sound w m t.ops f.ops).step; intro ops ⟨_, hop1, hop0⟩
  apply (selectMaskVec_sound w m t.salt f.salt).step; intro salt ⟨hs1, hs0⟩
  apply SlabSound.pure
  refine ⟨fun h1 => capRecVal_ext (hp1 h1) (hh1 h1) (ho1 h1) (hb1 h1) (he1 h1) (hop1 h1) (hs1 h1),
          fun h0 => capRecVal_ext (hp0 h0) (hh0 h0) (ho0 h0) (hb0 h0) (he0 h0) (hop0 h0) (hs0 h0)⟩

/-- Constrain `c` to strictly attenuate `p` over `Nat` (zero 64-bit wraparound!). -/
def assertAttenuatesW (p c : CapRecW) : SlabM Unit := do
  let sb ← allocPrivWord
  assertAddNoOverflowW c.budget sb p.budget
  let so ← allocPrivWord
  assertAddNoOverflowW p.offset so c.offset
  let cEnd ← addNoOverflowW c.offset c.budget
  let pEnd ← addNoOverflowW p.offset p.budget
  let sl ← allocPrivWord
  assertAddNoOverflowW cEnd sl pEnd
  let sx ← allocPrivWord
  assertAddNoOverflowW c.expiry sx p.expiry
  emitRow ⟨c.ops.lin, p.ops.lin.not, SlabLin.zero⟩

@[simp] theorem assertAttenuatesW_pubIoRev (p c : CapRecW) (s : SlabSt) :
    ((assertAttenuatesW p c).run s).2.pubIoRev = s.pubIoRev := by
  simp [assertAttenuatesW]

/-- The attenuation check allocates its four slack words and the two interval ends. -/
theorem assertAttenuatesW_adv (p c : CapRecW) : Adv (assertAttenuatesW p c) 6 := by
  intro s
  unfold assertAttenuatesW
  refine Adv.run_bind allocPrivWord_adv fun _ s1 h1 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s2 h2 => ?_
  refine Adv.run_bind allocPrivWord_adv fun _ s3 h3 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s4 h4 => ?_
  refine Adv.run_bind (fun _ => rfl : Adv (addNoOverflowW c.offset c.budget) 1) fun _ s5 h5 => ?_
  refine Adv.run_bind (fun _ => rfl : Adv (addNoOverflowW p.offset p.budget) 1) fun _ s6 h6 => ?_
  refine Adv.run_bind allocPrivWord_adv fun _ s7 h7 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s8 h8 => ?_
  refine Adv.run_bind allocPrivWord_adv fun _ s9 h9 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s10 h10 => ?_
  show s10.nextWord = _
  omega

theorem assertAttenuatesW_sound (w : Nat → BitVec 64) (p c : CapRecW) :
    SlabSound w (assertAttenuatesW p c) fun _ => CapAttenuates (p.eval w) (c.eval w) := by
  unfold assertAttenuatesW
  apply (allocPrivWord_sound w).step; intro sb _
  apply (assertAddNoOverflowW_sound w c.budget sb p.budget).step; intro _ hbud
  apply (allocPrivWord_sound w).step; intro so _
  apply (assertAddNoOverflowW_sound w p.offset so c.offset).step; intro _ hoff
  apply (addNoOverflowW_sound w c.offset c.budget).step; intro cEnd hcEnd
  apply (addNoOverflowW_sound w p.offset p.budget).step; intro pEnd hpEnd
  apply (allocPrivWord_sound w).step; intro sl _
  apply (assertAddNoOverflowW_sound w cEnd sl pEnd).step; intro _ hend
  apply (allocPrivWord_sound w).step; intro sx _
  apply (assertAddNoOverflowW_sound w c.expiry sx p.expiry).step; intro _ hexp
  refine (emitRow_sound w _).weaken fun _ hops => ?_
  rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin] at hops
  dsimp only [CapAttenuates, CapRecW.eval]
  exact ⟨by omega, by omega, by omega, by omega, hops⟩

/-- Selective disclosure gadget for attribute `i < 6`. -/
def selectiveDiscloseAttrW (discloseMask : WWord) (i : Nat) (pubAttr privAttr : WWord) : SlabM Unit := do
  let dm ← allocPrivWord
  assertBoolW dm
  emitRow ⟨SlabLin.const (1#64 <<< i), discloseMask.lin.xor dm.lin, SlabLin.zero⟩
  assertGatedEqW dm pubAttr privAttr
  emitRow ⟨dm.lin.not, pubAttr.lin, SlabLin.zero⟩

@[simp] theorem selectiveDiscloseAttrW_pubIoRev (discloseMask : WWord) (i : Nat)
    (pubAttr privAttr : WWord) (s : SlabSt) :
    ((selectiveDiscloseAttrW discloseMask i pubAttr privAttr).run s).2.pubIoRev = s.pubIoRev := by
  simp [selectiveDiscloseAttrW]

private theorem bit_eq_of_and_mask (i : Nat) (hi : i < 64) (x m : BitVec 64)
    (h : (1#64 <<< i) &&& (x ^^^ m) = 0#64) :
    x.getLsbD i = m.getLsbD i := by
  have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero, hi, decide_true, Nat.sub_self, Nat.not_lt.mpr (Nat.le_refl i),
    decide_false, Bool.not_false, Bool.true_and] at hb
  have h1 : (1#64).getLsbD 0 = true := by decide
  rw [h1, Bool.true_and] at hb
  cases hx : x.getLsbD i <;> cases hm : m.getLsbD i <;> simp_all

theorem selectiveDiscloseAttrW_sound (w : Nat → BitVec 64) (discloseMask : WWord)
    (i : Nat) (hi : i < 64) (pubAttr privAttr : WWord) :
    SlabSound w (selectiveDiscloseAttrW discloseMask i pubAttr privAttr) fun _ =>
      pubAttr.val w = if (discloseMask.val w).getLsbD i then privAttr.val w else 0#64 := by
  unfold selectiveDiscloseAttrW
  apply (allocPrivWord_sound w).step; intro dm _
  apply (assertBoolW_sound w dm).step; intro _ hbool
  apply (emitRow_sound w _).step; intro _ hbit
  apply (assertGatedEqW_sound w dm pubAttr privAttr).step; intro _ heq
  refine (emitRow_sound w _).weaken fun _ hzero => ?_
  rw [andZero_sat_iff, eval_const, eval_xor, WWord.eval_lin, WWord.eval_lin] at hbit
  rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin] at hzero
  have hbi := bit_eq_of_and_mask i hi (discloseMask.val w) (dm.val w) hbit
  rcases hbool with hdm0 | hdm1
  · rw [hdm0] at hbi hzero
    rw [BitVec.getLsbD_zero] at hbi
    rw [BitVec.not_zero, BitVec.allOnes_and] at hzero
    simp [hbi, hzero]
  · rw [hdm1] at hbi
    rw [BitVec.getLsbD_allOnes, decide_eq_true hi] at hbi
    simp [hbi, heq hdm1]

/-- Selective disclosure across all `6` credential attributes. -/
def selectiveDisclose6W (discloseMask : WWord) (pubAttrs privAttrs : WVec 6) : SlabM Unit :=
  match pubAttrs.words, privAttrs.words with
  | [p0, p1, p2, p3, p4, p5], [a0, a1, a2, a3, a4, a5] => do
      selectiveDiscloseAttrW discloseMask 0 p0 a0
      selectiveDiscloseAttrW discloseMask 1 p1 a1
      selectiveDiscloseAttrW discloseMask 2 p2 a2
      selectiveDiscloseAttrW discloseMask 3 p3 a3
      selectiveDiscloseAttrW discloseMask 4 p4 a4
      selectiveDiscloseAttrW discloseMask 5 p5 a5
  | _, _ => pure ()

/-- Selective disclosure allocates one disclosure mask word per attribute. -/
theorem selectiveDisclose6W_adv (discloseMask : WWord) (pubAttrs privAttrs : WVec 6) :
    Adv (selectiveDisclose6W discloseMask pubAttrs privAttrs) 6 := by
  rcases pubAttrs with ⟨ps, hps⟩
  rcases privAttrs with ⟨as, has⟩
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases hps
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases has
  exact fun _ => rfl

@[simp] theorem selectiveDisclose6W_pubIoRev (discloseMask : WWord)
    (pubAttrs privAttrs : WVec 6) (s : SlabSt) :
    ((selectiveDisclose6W discloseMask pubAttrs privAttrs).run s).2.pubIoRev = s.pubIoRev := by
  rcases pubAttrs with ⟨ps, hps⟩
  rcases privAttrs with ⟨as, has⟩
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases hps
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases has
  simp [selectiveDisclose6W]

theorem selectiveDisclose6W_sound (w : Nat → BitVec 64) (discloseMask : WWord)
    (pubAttrs privAttrs : WVec 6) :
    SlabSound w (selectiveDisclose6W discloseMask pubAttrs privAttrs) fun _ =>
      ∀ i : Nat, i < 6 →
        (pubAttrs.vals w).getD i 0#64 =
          if (discloseMask.val w).getLsbD i then (privAttrs.vals w).getD i 0#64 else 0#64 := by
  rcases pubAttrs with ⟨ps, hps⟩
  rcases privAttrs with ⟨as, has⟩
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases hps
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> try cases has
  unfold selectiveDisclose6W
  apply (selectiveDiscloseAttrW_sound w discloseMask 0 (by decide) p0 a0).step; intro _ h0
  apply (selectiveDiscloseAttrW_sound w discloseMask 1 (by decide) p1 a1).step; intro _ h1
  apply (selectiveDiscloseAttrW_sound w discloseMask 2 (by decide) p2 a2).step; intro _ h2
  apply (selectiveDiscloseAttrW_sound w discloseMask 3 (by decide) p3 a3).step; intro _ h3
  apply (selectiveDiscloseAttrW_sound w discloseMask 4 (by decide) p4 a4).step; intro _ h4
  refine (selectiveDiscloseAttrW_sound w discloseMask 5 (by decide) p5 a5).weaken fun _ h5 => ?_
  intro i hi
  match i with
  | 0 => simpa [WVec.vals] using h0
  | 1 => simpa [WVec.vals] using h1
  | 2 => simpa [WVec.vals] using h2
  | 3 => simpa [WVec.vals] using h3
  | 4 => simpa [WVec.vals] using h4
  | 5 => simpa [WVec.vals] using h5
  | k + 6 => omega

/-- Extract word `0` of a `WVec 6` (the range-checked attribute). -/
def attr0Word (attrs : WVec 6) : WWord :=
  attrs.words.getD 0 ⟨0⟩

theorem attr0Word_val (w : Nat → BitVec 64) (attrs : WVec 6) :
    (attr0Word attrs).val w = (attrs.vals w).getD 0 0#64 := by
  rcases attrs with ⟨as, has⟩
  rcases as with _ | ⟨a0, rest⟩
  · cases has
  · rfl

/-- Constrain a single wire `x` to equal `0#64`. -/
def assertZeroWordW (x : WWord) : SlabM Unit :=
  emitRow (SlabAndRow.eqLin x.lin SlabLin.zero)

@[simp] theorem assertZeroWordW_pubIoRev (x : WWord) (s : SlabSt) :
    ((assertZeroWordW x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertZeroWordW_sound (w : Nat → BitVec 64) (x : WWord) :
    SlabSound w (assertZeroWordW x) fun _ => x.val w = 0#64 := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  rw [eqLin_sat_iff, WWord.eval_lin, eval_zero] at h
  exact h

/-- One 4-ary `TurboSHAKE256` Merkle step absorbing into `UniformRowBlock` Keccak slot `slotBase`. -/
def quadMerkleStepSlotW (slotBase : Nat) (leafIdx : WWord) (t : Nat) (cur : WVec 4) : SlabM (WVec 4) := do
  let m0 ← allocPrivWord
  let m1 ← allocPrivWord
  let m2 ← allocPrivWord
  let m3 ← allocPrivWord
  let c0 ← allocPrivVec 4
  let c1 ← allocPrivVec 4
  let c2 ← allocPrivVec 4
  let c3 ← allocPrivVec 4
  assertStrictOneHot4 m0 m1 m2 m3
  assertQuadIndexBits leafIdx t m0 m1 m2 m3
  assertGatedEqVec m0 c0 cur
  assertGatedEqVec m1 c1 cur
  assertGatedEqVec m2 c2 cur
  assertGatedEqVec m3 c3 cur
  absorbIntoSlotW slotBase nodeTag (c0 ++w c1 ++w c2 ++w c3) poolDomain

@[simp] theorem quadMerkleStepSlotW_pubIoRev (slotBase : Nat) (leafIdx : WWord) (t : Nat)
    (cur : WVec 4) (s : SlabSt) :
    ((quadMerkleStepSlotW slotBase leafIdx t cur).run s).2.pubIoRev = s.pubIoRev := by
  simp [quadMerkleStepSlotW]

/-- A bank-slot Merkle step allocates its four masks and four children: `20` words. -/
theorem quadMerkleStepSlotW_adv (slotBase : Nat) (leafIdx : WWord) (t : Nat) (cur : WVec 4) :
    Adv (quadMerkleStepSlotW slotBase leafIdx t cur) 20 :=
  fun _ => rfl

theorem quadMerkleStepSlotW_sound (w : Nat → BitVec 64) (slotBase : Nat)
    (hperm : ∀ r ∈ emitTurboShake12OneBlock slotBase, r.Sat w)
    (leafIdx : WWord) (t : Nat) (ht : 2 * t + 1 < 64) (cur : WVec 4) :
    SlabSound w (quadMerkleStepSlotW slotBase leafIdx t cur)
      (fun out => ∃ s : QuadStep, StepWF s ∧
        out.vals w = climb s (cur.vals w) ∧
        ((leafIdx.val w).toNat / 2 ^ (2 * t)) % 4 = s.1) := by
  unfold quadMerkleStepSlotW
  apply (allocPrivWord_sound w).step; intro m0 _
  apply (allocPrivWord_sound w).step; intro m1 _
  apply (allocPrivWord_sound w).step; intro m2 _
  apply (allocPrivWord_sound w).step; intro m3 _
  apply (allocPrivVec_sound w 4).step; intro c0 _
  apply (allocPrivVec_sound w 4).step; intro c1 _
  apply (allocPrivVec_sound w 4).step; intro c2 _
  apply (allocPrivVec_sound w 4).step; intro c3 _
  apply (assertStrictOneHot4_sound w m0 m1 m2 m3).step; intro _ hOneHot
  apply (assertQuadIndexBits_sound w leafIdx t ht m0 m1 m2 m3).step; intro _ ⟨hBit0, hBit1⟩
  apply (assertGatedEqVec_sound w m0 c0 cur).step; intro _ hSel0
  apply (assertGatedEqVec_sound w m1 c1 cur).step; intro _ hSel1
  apply (assertGatedEqVec_sound w m2 c2 cur).step; intro _ hSel2
  apply (assertGatedEqVec_sound w m3 c3 cur).step; intro _ hSel3
  refine (absorbIntoSlotW_sound w slotBase nodeTag (c0 ++w c1 ++w c2 ++w c3) poolDomain hperm).weaken
    fun out hHash => ?_
  have hNode : out.vals w = quadNode (c0.vals w) (c1.vals w) (c2.vals w) (c3.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, quadNode, List.append_assoc] using hHash
  have h2t : 2 * t < 64 := by omega
  rcases hOneHot with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · refine ⟨(0, c1.vals w, c2.vals w, c3.vals w),
      ⟨(by decide : (0 : Nat) < 4), c1.vals_length w, c2.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel0 h0, climb_zero]
    · rw [h1, h3] at hBit0; rw [h2, h3] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 0 (by decide) ht
        (by simpa using hBit0) (by simpa using hBit1)
  · refine ⟨(1, c0.vals w, c2.vals w, c3.vals w),
      ⟨(by decide : (1 : Nat) < 4), c0.vals_length w, c2.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel1 h1, climb_one]
    · rw [h1, h3, BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true h2t] at hBit0
      rw [h2, h3] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 1 (by decide) ht hBit0 (by simpa using hBit1)
  · refine ⟨(2, c0.vals w, c1.vals w, c3.vals w),
      ⟨(by decide : (2 : Nat) < 4), c0.vals_length w, c1.vals_length w, c3.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel2 h2, climb_two]
    · rw [h1, h3] at hBit0
      rw [h2, h3, BitVec.xor_zero, BitVec.getLsbD_allOnes, decide_eq_true ht] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 2 (by decide) ht (by simpa using hBit0) hBit1
  · refine ⟨(3, c0.vals w, c1.vals w, c2.vals w),
      ⟨(by decide : (3 : Nat) < 4), c0.vals_length w, c1.vals_length w, c2.vals_length w⟩, ?_, ?_⟩
    · rw [hNode, hSel3 h3, climb_three]
    · rw [h1, h3, BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true h2t] at hBit0
      rw [h2, h3, BitVec.zero_xor, BitVec.getLsbD_allOnes, decide_eq_true ht] at hBit1
      exact digit4_of_two_bits (leafIdx.val w) t 3 (by decide) ht hBit0 hBit1

theorem quadMerkleClimbSlotW_sound (w : Nat → BitVec 64) (keccakBase totalSlots startSlot d : Nat)
    (hd : 2 * d < 64) (hbound : startSlot + d ≤ totalSlots)
    (hbank : ∀ idx, idx < totalSlots → ∀ r ∈ emitTurboShake12OneBlock (keccakBase + idx * 325), r.Sat w)
    (leafIdx : WWord) (cmIn : WVec 4) :
    SlabSound w
      (foldRangeM d cmIn (fun t cur => quadMerkleStepSlotW (keccakBase + (startSlot + t) * 325) leafIdx t cur))
      (fun rootW => ∃ ps : List QuadStep,
        ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
        rootW.vals w = pathRoot ps (cmIn.vals w) ∧
        (leafIdx.val w).toNat % 2 ^ (2 * d) = pathIdx ps 0) := by
  refine foldRangeM_sound d cmIn
    (fun t cur => quadMerkleStepSlotW (keccakBase + (startSlot + t) * 325) leafIdx t cur)
    (fun t cur => ∃ ps : List QuadStep,
      ps.length = t ∧ (∀ s ∈ ps, StepWF s) ∧
      cur.vals w = pathRoot ps (cmIn.vals w) ∧
      (leafIdx.val w).toNat % 2 ^ (2 * t) = pathIdx ps 0)
    ⟨[], rfl, (fun _ h => nomatch h), rfl, by simp [pathIdx, Nat.mod_one]⟩
    (fun t cur ht ⟨ps, hlen, hwf, hcur, hmod⟩ => ?_)
  have hperm := hbank (startSlot + t) (by omega)
  refine (quadMerkleStepSlotW_sound w _ hperm leafIdx t (by omega) cur).weaken fun next ⟨s, hs, hstep, hdig⟩ => ?_
  refine ⟨s :: ps, by simp [hlen], ?_, hstep.trans (congrArg (climb s) hcur), ?_⟩
  · intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact hs
    · exact hwf s' hs'
  · rw [pathIdx_cons_zero, hlen, four_pow_eq_two_pow, ← hmod, ← hdig]
    exact mod_next_four_pow (leafIdx.val w).toNat t

/-- One zero-hop-leak masked `CapFold` delegation hop using `2 + dReg` Keccak slots starting at `hopSlot`. -/
def capFoldHopW (keccakBase dReg hopSlot : Nat) (regRoot : WVec 4) (cur : CapRecW × WVec 4) :
    SlabM (CapRecW × WVec 4) := do
  let activeMask ← allocPrivWord
  assertBoolW activeMask
  let g ← allocCapRecW
  assertEqVec g.parent cur.2
  assertAttenuatesW cur.1 g
  let gId ← absorbIntoSlotW (keccakBase + hopSlot * 325) vcCapTag g.toVec poolDomain
  let slot ← allocPrivWord
  assertShiftRightZeroW slot (2 * dReg)
  let flag ← allocPrivWord
  assertZeroWordW flag
  let regLeaf ← absorbIntoSlotW (keccakBase + (hopSlot + 1) * 325) vcRegLeafTag
    (WVec.ofSingle slot ++w gId ++w WVec.ofSingle flag) poolDomain
  let calcRegRoot ← foldRangeM dReg regLeaf
    (fun t c => quadMerkleStepSlotW (keccakBase + (hopSlot + 2 + t) * 325) slot t c)
  assertGatedEqVec activeMask regRoot calcRegRoot
  let nextCap ← selectCapRecW activeMask g cur.1
  let nextId ← selectMaskVec activeMask gId cur.2
  return (nextCap, nextId)

@[simp] theorem capFoldHopW_pubIoRev (keccakBase dReg hopSlot : Nat) (regRoot : WVec 4)
    (cur : CapRecW × WVec 4) (s : SlabSt) :
    ((capFoldHopW keccakBase dReg hopSlot regRoot cur).run s).2.pubIoRev = s.pubIoRev := by
  simp [capFoldHopW, foldRangeM_pubIoRev]

/-- One delegation hop allocates its active mask, the grant record (`14`), the attenuation slack
and interval words (`6`), the registry slot and flag, `dReg` Merkle steps (`20` each), the selected
record (`14`) and the selected grant id (`4`): `41 + 20 * dReg` words. -/
theorem capFoldHopW_adv (keccakBase dReg hopSlot : Nat) (regRoot : WVec 4) (cur : CapRecW × WVec 4) :
    Adv (capFoldHopW keccakBase dReg hopSlot regRoot cur) (41 + 20 * dReg) := by
  intro s
  unfold capFoldHopW
  refine Adv.run_bind allocPrivWord_adv fun activeMask s1 h1 => ?_
  refine Adv.run_bind (emitRow_adv _) fun _ s2 h2 => ?_
  refine Adv.run_bind allocCapRecW_adv fun g s3 h3 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s4 h4 => ?_
  refine Adv.run_bind (assertAttenuatesW_adv cur.1 g) fun _ s5 h5 => ?_
  refine Adv.run_bind (absorbIntoSlotW_adv _ _ _ _) fun gId s6 h6 => ?_
  refine Adv.run_bind allocPrivWord_adv fun slot s7 h7 => ?_
  refine Adv.run_bind (emitRow_adv _) fun _ s8 h8 => ?_
  refine Adv.run_bind allocPrivWord_adv fun flag s9 h9 => ?_
  refine Adv.run_bind (emitRow_adv _) fun _ s10 h10 => ?_
  refine Adv.run_bind (absorbIntoSlotW_adv _ _ _ _) fun regLeaf s11 h11 => ?_
  refine Adv.run_bind (foldRangeM_adv dReg regLeaf _ fun t c =>
    quadMerkleStepSlotW_adv (keccakBase + (hopSlot + 2 + t) * 325) slot t c) fun _ s12 h12 => ?_
  refine Adv.run_bind (emitRows_adv _) fun _ s13 h13 => ?_
  refine Adv.run_bind (selectCapRecW_adv activeMask g cur.1) fun _ s14 h14 => ?_
  refine Adv.run_bind (selectMaskVec_adv activeMask gId cur.2) fun _ s15 h15 => ?_
  show s15.nextWord = _
  omega

/-- One delegation hop read off the trace: when the hop's mask is all-ones the grant `g` is an
admissible attenuating grant from `cur` and the hop leaves `g`; when it is zero the hop leaves
`cur`. -/
def HopStepAt (Mem : List (BitVec 64) → Prop) (mask : BitVec 64) (cur g nxt : CapRecVal) : Prop :=
  (mask = BitVec.allOnes 64 ∧ GrantHopOk Mem cur g ∧ nxt = g) ∨ (mask = 0#64 ∧ nxt = cur)

theorem HopStepAt.mono {Mem Mem' : List (BitVec 64) → Prop} (h : ∀ c, Mem c → Mem' c)
    {mask : BitVec 64} {cur g nxt : CapRecVal} (hs : HopStepAt Mem mask cur g nxt) :
    HopStepAt Mem' mask cur g nxt := by
  rcases hs with ⟨hm, ⟨hp, ha, hmem⟩, hn⟩ | hz
  · exact Or.inl ⟨hm, ⟨hp, ha, h _ hmem⟩, hn⟩
  · exact Or.inr hz

/-- A chain of trace hops is a `CapReaches` chain through the grants of its active hops. -/
theorem capReaches_of_hops {Mem : List (BitVec 64) → Prop} (mask : Nat → BitVec 64)
    (cap g : Nat → CapRecVal) :
    ∀ t, (∀ h, h < t → HopStepAt Mem (mask h) (cap h) (g h) (cap (h + 1))) →
      ∃ n, n ≤ t ∧ CapReaches Mem n (cap 0) (cap t)
  | 0, _ => ⟨0, Nat.le_refl 0, .refl _⟩
  | t + 1, hs => by
    obtain ⟨n, hn, hr⟩ := capReaches_of_hops mask cap g t fun h hh => hs h (by omega)
    rcases hs t (by omega) with ⟨-, hok, he⟩ | ⟨-, he⟩
    · exact ⟨n + 1, by omega, he ▸ .step hr hok⟩
    · exact ⟨n, by omega, he ▸ hr⟩

/-- Hop soundness from the hop's entry state `s`: its mask is word `s.nextWord`, its grant the
`14` words from `s.nextWord + 1`, and the capability it leaves the `14` words from
`s.nextWord + 23 + 20 * dReg` (`HopStepAt`). -/
theorem capFoldHopW_soundAt (w : Nat → BitVec 64)
    (keccakBase totalSlots dReg hopSlot : Nat) (hdReg : 2 * dReg < 64)
    (hbound : hopSlot + (2 + dReg) ≤ totalSlots)
    (hbank : ∀ idx, idx < totalSlots → ∀ r ∈ emitTurboShake12OneBlock (keccakBase + idx * 325), r.Sat w)
    (regRoot : WVec 4) (cur : CapRecW × WVec 4)
    (hCurId : cur.2.vals w = vcCapDigest (cur.1.eval w)) (s : SlabSt) :
    SlabSoundAt w s (capFoldHopW keccakBase dReg hopSlot regRoot cur) fun next =>
      next.2.vals w = vcCapDigest (next.1.eval w) ∧
      next.1.eval w = CapRecVal.at w (s.nextWord + 23 + 20 * dReg) ∧
      HopStepAt (RegMember4 dReg (regRoot.vals w)) (w s.nextWord) (cur.1.eval w)
        (CapRecVal.at w (s.nextWord + 1)) (next.1.eval w) := by
  unfold capFoldHopW
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun activeMask s1 E1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertBoolW_sound w activeMask) s1)
    fun _ s2 E2 hActiveBool => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocCapRecW_sound w) s2) fun g s3 E3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqVec_sound w g.parent cur.2) s3)
    fun _ s4 E4 hParentEq => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertAttenuatesW_sound w cur.1 g) s4)
    fun _ s5 E5 hAtt => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ vcCapTag g.toVec poolDomain
    (hbank hopSlot (by omega))) s5) fun gId s6 E6 hgId => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s6) fun slot s7 E7 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertShiftRightZeroW_sound w slot (2 * dReg) hdReg) s7)
    fun _ s8 E8 hSlotLt => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s8) fun flag s9 E9 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertZeroWordW_sound w flag) s9)
    fun _ s10 E10 hFlagZero => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ vcRegLeafTag
    (WVec.ofSingle slot ++w gId ++w WVec.ofSingle flag) poolDomain
    (hbank (hopSlot + 1) (by omega))) s10) fun regLeaf s11 E11 hRegLeaf => ?_
  refine SlabSoundAt.bind (SlabSound.at (quadMerkleClimbSlotW_sound w keccakBase totalSlots
    (hopSlot + 2) dReg hdReg (by omega) hbank slot regLeaf) s11)
    fun calcRegRoot s12 E12 ⟨ps, hplen, hpwf, hproot, hpmod⟩ => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (assertGatedEqVec_sound w activeMask regRoot calcRegRoot) s12) fun _ s13 E13 hRegRootEq => ?_
  refine SlabSoundAt.bind (SlabSound.at (selectCapRecW_sound w activeMask g cur.1) s13)
    fun nextCap s14 E14 ⟨hCap1, hCap0⟩ => ?_
  have pMask : activeMask = ⟨s.nextWord⟩ := (allocPrivWord_run E1).1
  have m1 := (allocPrivWord_run E1).2
  have n2 := (emitRow_adv _).of_run E2
  have qG : g.eval w = CapRecVal.at w (s.nextWord + 1) := by
    rw [allocCapRecW_eval w E3, n2, m1]
  have m3 := allocCapRecW_adv.of_run E3
  have n4 := (emitRows_adv _).of_run E4
  have n5 := (assertAttenuatesW_adv cur.1 g).of_run E5
  have n6 := (absorbIntoSlotW_adv _ _ _ _).of_run E6
  have m7 := (allocPrivWord_run E7).2
  have n8 := (emitRow_adv _).of_run E8
  have m9 := (allocPrivWord_run E9).2
  have n10 := (emitRow_adv _).of_run E10
  have n11 := (absorbIntoSlotW_adv _ _ _ _).of_run E11
  have n12 := (foldRangeM_adv dReg regLeaf _ fun t c =>
    quadMerkleStepSlotW_adv (keccakBase + (hopSlot + 2 + t) * 325) slot t c).of_run E12
  have n13 := (emitRows_adv _).of_run E13
  have qNext : nextCap.eval w = CapRecVal.at w (s.nextWord + 23 + 20 * dReg) := by
    rw [show nextCap = _ from congrArg Prod.fst E14, selectCapRecW_eval w activeMask g cur.1 s13,
      show s13.nextWord = s.nextWord + 23 + 20 * dReg by omega]
  have qMask : activeMask.val w = w s.nextWord := by rw [pMask]; rfl
  apply SlabSound.at
  apply (selectMaskVec_sound w activeMask gId cur.2).step; intro nextId ⟨hId1, hId0⟩
  apply SlabSound.pure
  have hgId_eq : gId.vals w = vcCapDigest (g.eval w) := by
    rw [hgId, turboShake1Block32_eq_hash32Lo, CapRecW.toVec_vals]
    rfl
  rcases hActiveBool with hOff | hOn
  · refine ⟨?_, qNext, Or.inr ⟨qMask.symm.trans hOff, hCap0 hOff⟩⟩
    rw [hId0 hOff, hCap0 hOff]
    exact hCurId
  · have hSlot4 : (slot.val w).toNat < 4 ^ dReg := by
      rw [four_pow_eq_two_pow]; exact hSlotLt
    have hSlotIdx : (slot.val w).toNat = pathIdx ps 0 := by
      rw [← hpmod, Nat.mod_eq_of_lt hSlotLt]
    have hLeafEq : regLeaf.vals w = vcRegLeaf (slot.val w) (vcCapDigest (g.eval w)) 0#64 := by
      rw [hRegLeaf, turboShake1Block32_eq_hash32Lo]
      simp [vcRegLeaf, hgId_eq, hFlagZero]
    have hMem : RegMember4 dReg (regRoot.vals w) (vcCapDigest (g.eval w)) := by
      refine ⟨slot.val w, hSlot4, ps, hplen, hpwf, ?_, hSlotIdx.symm⟩
      rw [hRegRootEq hOn, hproot, hLeafEq]
    have hHop : GrantHopOk (RegMember4 dReg (regRoot.vals w)) (cur.1.eval w) (g.eval w) :=
      ⟨hParentEq.trans hCurId, hAtt, hMem⟩
    refine ⟨?_, qNext, Or.inl ⟨qMask.symm.trans hOn, qG ▸ hHop, (hCap1 hOn).trans qG⟩⟩
    rw [hId1 hOn, hCap1 hOn]
    exact hgId_eq

/-- Allocate all `47` public statement wires of `uniformBlindVcCircuit`. -/
def allocUniformBlindVcPub : SlabM UniformBlindVcPubWires := do
  let credRoot       ← allocPubVec 4
  let issuerPkDigest ← allocPubVec 4
  let schemaId       ← allocPubWord
  let issuerEpoch    ← allocPubWord
  let discloseMask   ← allocPubWord
  let disclosedAttrs ← allocPubVec 6
  let rangeLo        ← allocPubWord
  let rangeHi        ← allocPubWord
  let scope          ← allocPubVec 4
  let scopeTag       ← allocPubVec 4
  let capRootDigest  ← allocPubVec 4
  let regRoot        ← allocPubVec 4
  let leafHolder     ← allocPubVec 4
  let effOffset      ← allocPubWord
  let effBudget      ← allocPubWord
  let effExpiry      ← allocPubWord
  let effOps         ← allocPubWord
  let busPortCommit  ← allocPubVec 4
  return { credRoot, issuerPkDigest, schemaId, issuerEpoch, discloseMask, disclosedAttrs,
           rangeLo, rangeHi, scope, scopeTag, capRootDigest, regRoot, leafHolder,
           effOffset, effBudget, effExpiry, effOps, busPortCommit }

/-- Private body of `uniformBlindVcCircuit dCred dReg hops` wired to the contiguous Keccak bank at
`keccakBase` (`keccakSlotCount dCred dReg hops` slots). -/
def uniformBlindVcBody (dCred dReg hops keccakBase : Nat) (pub : UniformBlindVcPubWires) :
    SlabM UniformBlindVcPubWires := do
  -- 1. What the issuer has of the blinding factor (the last slot), 1-block TurboSHAKE256 leaf (slot 0) + cred Merkle (slots 1 ..< 1 + dCred):
  let attrs       ← allocPrivVec 6
  let holderBlind ← allocPrivVec 3
  let credLeafIdx ← allocPrivWord
  let hold ← absorbIntoSlotW (keccakBase + (4 + dCred + hops * (2 + dReg)) * 325) vcHoldTag
    holderBlind poolDomain
  let attrLeaf ← absorbIntoSlotW (keccakBase + 0 * 325) vcHeldTag
    (WVec.ofSingle pub.schemaId ++w WVec.ofSingle pub.issuerEpoch ++w
      pub.issuerPkDigest ++w attrs ++w hold) poolDomain
  assertShiftRightZeroW credLeafIdx (2 * dCred)
  let calcCredRoot ← foldRangeM dCred attrLeaf
    (fun t cur => quadMerkleStepSlotW (keccakBase + (1 + t) * 325) credLeafIdx t cur)
  assertEqVec pub.credRoot calcCredRoot
  -- 2. Selective attribute disclosure + range predicate (`rangeLo ≤ attrs[0] ≤ rangeHi`):
  selectiveDisclose6W pub.discloseMask pub.disclosedAttrs attrs
  assertLeW pub.rangeLo (attr0Word attrs)
  assertLeW (attr0Word attrs) pub.rangeHi
  -- 3. Optional scope-bound pseudonym/nullifier (slot 1 + dCred):
  let hasScopeMask ← allocPrivWord
  assertBoolW hasScopeMask
  let scopeCalc ← absorbIntoSlotW (keccakBase + (1 + dCred) * 325) vcScopeTag
    (WVec.ofSingle pub.schemaId ++w holderBlind ++w pub.scope) poolDomain
  assertGatedEqVec hasScopeMask pub.scopeTag scopeCalc
  assertZeroWhenMaskZeroVec hasScopeMask pub.scopeTag
  -- 4. Root capability (slot 2 + dCred) + `hops` masked CapFold hops (slots 3 + dCred + h*(2+dReg)):
  let rootCap ← allocCapRecW
  let rootCapId ← absorbIntoSlotW (keccakBase + (2 + dCred) * 325) vcCapTag rootCap.toVec poolDomain
  assertEqVec pub.capRootDigest rootCapId
  let leafState ← foldRangeM hops (rootCap, rootCapId)
    (fun h cur => capFoldHopW keccakBase dReg (3 + dCred + h * (2 + dReg)) pub.regRoot cur)
  assertEqVec pub.leafHolder leafState.1.holder
  assertEqW pub.effOffset leafState.1.offset
  assertEqW pub.effBudget leafState.1.budget
  assertEqW pub.effExpiry leafState.1.expiry
  assertEqW pub.effOps leafState.1.ops
  -- 5. Optional salted `DRGLINK/BUS/v1` multi-ZKP bus port (slot 3 + dCred + hops*(2 + dReg)):
  let hasBusMask ← allocPrivWord
  assertBoolW hasBusMask
  let busSchema ← allocPrivWord
  let busSalt   ← allocPrivVec 4
  let busCalc ← absorbIntoSlotW (keccakBase + (3 + dCred + hops * (2 + dReg)) * 325) busPortLinkTag
    (WVec.ofSingle busSchema ++w attrLeaf ++w pub.leafHolder ++w
      WVec.ofSingle pub.effBudget ++w WVec.ofSingle pub.effOps ++w busSalt) poolDomain
  assertGatedEqVec hasBusMask pub.busPortCommit busCalc
  assertZeroWhenMaskZeroVec hasBusMask pub.busPortCommit
  return pub

theorem uniformBlindVcBody_pubIoRev (dCred dReg hops keccakBase : Nat)
    (pub : UniformBlindVcPubWires) (s : SlabSt) :
    ((uniformBlindVcBody dCred dReg hops keccakBase pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [uniformBlindVcBody, foldRangeM_pubIoRev]

theorem uniformBlindVcBody_fst (dCred dReg hops keccakBase : Nat)
    (pub : UniformBlindVcPubWires) (s : SlabSt) :
    ((uniformBlindVcBody dCred dReg hops keccakBase pub).run s).1 = pub := by
  simp [uniformBlindVcBody]

/-- Complete zero-offset `SlabM` program returning `(pubWires, keccakBase)`. -/
def uniformBlindVcM (dCred dReg hops : Nat) : SlabM (UniformBlindVcPubWires × Nat) := do
  let pub ← allocUniformBlindVcPub
  let keccakBase ← allocKeccakBank (keccakSlotCount dCred dReg hops)
  let pub' ← uniformBlindVcBody dCred dReg hops keccakBase pub
  return (pub', keccakBase)

/-- Compiled compact `SLBC` v2 `SlabCircuit` for `UniformBlindVC` + `CapFold` (`blocks` holds the
single `UniformRowBlock` covering all `keccakSlotCount dCred dReg hops` Keccak permutations!). -/
def uniformBlindVcCircuit (dCred dReg hops : Nat) : SlabCircuit :=
  let r := (uniformBlindVcM dCred dReg hops).run SlabSt.empty
  { r.2.toCircuit with blocks := [keccakBankBlock r.1.2 (keccakSlotCount dCred dReg hops)] }

/-! ## 5. Compositional `SlabM` Soundness Proofs (`uniformBlindVcCircuit_sound`) -/

theorem allocUniformBlindVcPub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocUniformBlindVcPub
      (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocUniformBlindVcPub, allocPubVec, allocPubWord, UniformBlindVcPubWires.toPubIo,
      WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- First word of the bus-port words when the body runs from a state whose next free word is
`b`: past the credential opening (`10`), the credential climb (`20 * dCred`), the disclosure masks
(`6`), the two range carries, the scope mask, the root capability (`14`) and `hops` delegation hops
(`capFoldHopW_adv`). -/
def vcBusBase (b dCred dReg hops : Nat) : Nat := b + 33 + 20 * dCred + hops * (41 + 20 * dReg)

/-- First word of delegation hop `h` (its active mask; its grant follows at `+ 1`). -/
def vcHopBase (b dCred dReg h : Nat) : Nat := b + 33 + 20 * dCred + h * (41 + 20 * dReg)

/-- First word of the capability held after `h` hops: the root capability for `h = 0`, otherwise
the record hop `h - 1` selects. -/
def vcCapPos (b dCred dReg : Nat) : Nat → Nat
  | 0 => b + 19 + 20 * dCred
  | h + 1 => vcHopBase b dCred dReg h + 23 + 20 * dReg

/-- Every delegation hop of the trace, in its own words: hop `h`'s mask, the capability before
it, its grant and the capability after it (`HopStepAt`). -/
def VcChainAt (w : Nat → BitVec 64) (b dCred dReg hops : Nat) (Mem : List (BitVec 64) → Prop) :
    Prop :=
  ∀ h, h < hops → HopStepAt Mem (w (vcHopBase b dCred dReg h))
    (CapRecVal.at w (vcCapPos b dCred dReg h)) (CapRecVal.at w (vcHopBase b dCred dReg h + 1))
    (CapRecVal.at w (vcCapPos b dCred dReg (h + 1)))

/-- The credential presentation's openings `v` are the trace's own words from the body's first
word `b`: the attributes `b ..< b + 6`, the holder blind `b + 6 ..< b + 9`, the credential leaf index
`b + 9`; after the `20 * dCred` climb words, the six disclosure masks and two range carries, the
scope mask `b + 18 + 20 * dCred` (all-ones exactly when a scope tag is bound) and the root
capability's `14` words from `b + 19 + 20 * dCred`; every delegation hop's mask, grant and resulting
capability at fixed offsets from `vcHopBase` (`VcChainAt`), the leaf capability being the record
the last hop selects; after the hops, the bus mask at `vcBusBase b dCred dReg hops` (all-ones
exactly when the bus port is linked), the bus schema one word later and the bus salt the four
after that. The attribute leaf, the scope tag, the capability digests, the registry leaves and the
bus commitment are therefore functions of these trace words. -/
def VcOpeningAt (w : Nat → BitVec 64) (b : Nat) {dCred dReg hops : Nat}
    {credRoot issuerPkDigest : List (BitVec 64)} {schemaId issuerEpoch discloseMask : BitVec 64}
    {disclosedAttrs : List (BitVec 64)} {rangeLo rangeHi : BitVec 64}
    {scope scopeTag capRootDigest regRoot leafHolder : List (BitVec 64)}
    {effOffset effBudget effExpiry effOps : BitVec 64} {busPortCommit : List (BitVec 64)}
    (v : ValidUniformBlindVc dCred dReg hops credRoot issuerPkDigest schemaId issuerEpoch
      discloseMask disclosedAttrs rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
      effOffset effBudget effExpiry effOps busPortCommit) : Prop :=
  v.attrs = wordsAt w b 6 ∧ v.holderBlind = wordsAt w (b + 6) 3 ∧ v.credLeafIdx = w (b + 9) ∧
  (v.hasScope = false → w (b + 18 + 20 * dCred) = 0#64) ∧
  (v.hasScope = true → w (b + 18 + 20 * dCred) = BitVec.allOnes 64) ∧
  v.rootCap = CapRecVal.at w (vcCapPos b dCred dReg 0) ∧
  v.leafCap = CapRecVal.at w (vcCapPos b dCred dReg hops) ∧
  VcChainAt w b dCred dReg hops (RegMember4 dReg regRoot) ∧
  (v.hasBusLink = false → w (vcBusBase b dCred dReg hops) = 0#64) ∧
  (v.hasBusLink = true → w (vcBusBase b dCred dReg hops) = BitVec.allOnes 64) ∧
  v.busSchema = w (vcBusBase b dCred dReg hops + 1) ∧
  v.busSalt = wordsAt w (vcBusBase b dCred dReg hops + 2) 4

/-- Body soundness from the entry state `s`: a valid presentation whose openings are the trace's
own words from `s.nextWord` (`VcOpeningAt`). -/
theorem uniformBlindVcBody_soundAt (w : Nat → BitVec 64)
    (dCred dReg hops keccakBase : Nat) (hdCred : 2 * dCred < 64) (hdReg : 2 * dReg < 64)
    (hbank : ∀ idx, idx < keccakSlotCount dCred dReg hops →
      ∀ r ∈ emitTurboShake12OneBlock (keccakBase + idx * 325), r.Sat w)
    (pub : UniformBlindVcPubWires) (s : SlabSt) :
    SlabSoundAt w s (uniformBlindVcBody dCred dReg hops keccakBase pub) fun out =>
      out = pub ∧ ∃ v : ValidUniformBlindVc dCred dReg hops
        (pub.credRoot.vals w) (pub.issuerPkDigest.vals w)
        (pub.schemaId.val w) (pub.issuerEpoch.val w) (pub.discloseMask.val w)
        (pub.disclosedAttrs.vals w) (pub.rangeLo.val w) (pub.rangeHi.val w)
        (pub.scope.vals w) (pub.scopeTag.vals w)
        (pub.capRootDigest.vals w) (pub.regRoot.vals w) (pub.leafHolder.vals w)
        (pub.effOffset.val w) (pub.effBudget.val w) (pub.effExpiry.val w) (pub.effOps.val w)
        (pub.busPortCommit.vals w),
        VcOpeningAt w s.nextWord v := by
  unfold uniformBlindVcBody
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 6) s) fun attrs s1 E1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s1) fun holderBlind s2 E2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s2) fun credLeafIdx s3 E3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ vcHoldTag holderBlind poolDomain
    (hbank (4 + dCred + hops * (2 + dReg)) (by unfold keccakSlotCount; omega))) s3) fun hold s3' E3' hHold => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ vcHeldTag
    (WVec.ofSingle pub.schemaId ++w WVec.ofSingle pub.issuerEpoch ++w
      pub.issuerPkDigest ++w attrs ++w hold) poolDomain
    (hbank 0 (by unfold keccakSlotCount; omega))) s3') fun attrLeaf s4 E4 hAttrLeaf => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (assertShiftRightZeroW_sound w credLeafIdx (2 * dCred) hdCred) s4) fun _ s5 E5 hCredLt => ?_
  refine SlabSoundAt.bind (SlabSound.at (quadMerkleClimbSlotW_sound w keccakBase
    (keccakSlotCount dCred dReg hops) 1 dCred hdCred (by unfold keccakSlotCount; omega) hbank
    credLeafIdx attrLeaf) s5) fun calcCredRoot s6 E6 ⟨psCred, hclen, hcwf, hcroot, hcmod⟩ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqVec_sound w pub.credRoot calcCredRoot) s6)
    fun _ s7 E7 hCredRootEq => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (selectiveDisclose6W_sound w pub.discloseMask pub.disclosedAttrs attrs) s7)
    fun _ s8 E8 hDisc => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertLeW_sound w pub.rangeLo (attr0Word attrs)) s8)
    fun _ s9 E9 hLo => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertLeW_sound w (attr0Word attrs) pub.rangeHi) s9)
    fun _ s10 E10 hHi => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s10)
    fun hasScopeMask s11 E11 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertBoolW_sound w hasScopeMask) s11)
    fun _ s12 E12 hScopeBool => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ vcScopeTag
    (WVec.ofSingle pub.schemaId ++w holderBlind ++w pub.scope) poolDomain
    (hbank (1 + dCred) (by unfold keccakSlotCount; omega))) s12) fun scopeCalc s13 E13 hScopeCalc => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (assertGatedEqVec_sound w hasScopeMask pub.scopeTag scopeCalc) s13) fun _ s14 E14 hScopeOn => ?_
  refine SlabSoundAt.bind (SlabSound.at
    (assertZeroWhenMaskZeroVec_sound w hasScopeMask pub.scopeTag) s14) fun _ s15 E15 hScopeOff => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocCapRecW_sound w) s15) fun rootCap s16 E16 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (absorbIntoSlotW_sound w _ vcCapTag rootCap.toVec poolDomain
    (hbank (2 + dCred) (by unfold keccakSlotCount; omega))) s16) fun rootCapId s17 E17 hRootCapId => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqVec_sound w pub.capRootDigest rootCapId) s17)
    fun _ s18 E18 hCapRootEq => ?_
  have hRootIdEq : rootCapId.vals w = vcCapDigest (rootCap.eval w) := by
    rw [hRootCapId, turboShake1Block32_eq_hash32Lo, CapRecW.toVec_vals]; rfl
  have m1 := (allocPrivVec_run w E1).2
  have m2 := (allocPrivVec_run w E2).2
  have m3 := (allocPrivWord_run E3).2
  have n3' := (absorbIntoSlotW_adv _ _ _ _).of_run E3'
  have n4' := (absorbIntoSlotW_adv _ _ _ _).of_run E4
  have n5' := (emitRow_adv _).of_run E5
  have n6' := (foldRangeM_adv dCred attrLeaf _ fun t cur =>
    quadMerkleStepSlotW_adv (keccakBase + (1 + t) * 325) credLeafIdx t cur).of_run E6
  have n7' := (emitRows_adv _).of_run E7
  have n8' := (selectiveDisclose6W_adv pub.discloseMask pub.disclosedAttrs attrs).of_run E8
  have n9' : s9.nextWord = s8.nextWord + 1 := congrArg (fun p => p.2.nextWord) E9
  have n10' : s10.nextWord = s9.nextWord + 1 := congrArg (fun p => p.2.nextWord) E10
  have m11 := (allocPrivWord_run E11).2
  have n12' := (emitRow_adv _).of_run E12
  have n13' := (absorbIntoSlotW_adv _ _ _ _).of_run E13
  have n14' := (emitRows_adv _).of_run E14
  have n15' := (emitRows_adv _).of_run E15
  have qRootCap : rootCap.eval w = CapRecVal.at w (vcCapPos s.nextWord dCred dReg 0) := by
    rw [allocCapRecW_eval w E16]
    show CapRecVal.at w s15.nextWord = CapRecVal.at w (s.nextWord + 19 + 20 * dCred)
    rw [show s15.nextWord = s.nextWord + 19 + 20 * dCred by omega]
  have m16 := allocCapRecW_adv.of_run E16
  have n17' := (absorbIntoSlotW_adv _ _ _ _).of_run E17
  have n18' := (emitRows_adv _).of_run E18
  have hs18 : s18.nextWord = s.nextWord + 33 + 20 * dCred := by omega
  refine SlabSoundAt.bind (foldRangeM_soundAt hops (rootCap, rootCapId)
    (fun h cur => capFoldHopW keccakBase dReg (3 + dCred + h * (2 + dReg)) pub.regRoot cur)
    (fun h cur => capFoldHopW_adv keccakBase dReg (3 + dCred + h * (2 + dReg)) pub.regRoot cur)
    (fun t cur => cur.2.vals w = vcCapDigest (cur.1.eval w) ∧
      cur.1.eval w = CapRecVal.at w (vcCapPos s.nextWord dCred dReg t) ∧
      VcChainAt w s.nextWord dCred dReg t (RegMember4 dReg (pub.regRoot.vals w)))
    s18 ⟨hRootIdEq, qRootCap, fun h hh => absurd hh (Nat.not_lt_zero h)⟩
    (fun t cur s' ht hs' ⟨hId, hPos, hChain⟩ => by
      have hmul : (t + 1) * (2 + dReg) ≤ hops * (2 + dReg) := Nat.mul_le_mul_right _ (by omega)
      have hbnd : 3 + dCred + t * (2 + dReg) + (2 + dReg) ≤ keccakSlotCount dCred dReg hops := by
        unfold keccakSlotCount
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hb : s'.nextWord = vcHopBase s.nextWord dCred dReg t := by
        unfold vcHopBase; omega
      intro hrows
      obtain ⟨hId', hPos', hStep⟩ := capFoldHopW_soundAt w keccakBase
        (keccakSlotCount dCred dReg hops) dReg (3 + dCred + t * (2 + dReg)) hdReg hbnd hbank
        pub.regRoot cur hId s' hrows
      rw [hb] at hPos' hStep
      rw [hPos] at hStep
      refine ⟨hId', hPos', fun h hh => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hlt | heq
      · exact hChain h hlt
      · subst heq
        rw [hPos'] at hStep
        exact hStep)) fun leafState s19 E19 ⟨_, hLeafPos, hChainAll⟩ => ?_
  obtain ⟨activeHops, hHopsLe, hReaches⟩ := capReaches_of_hops
    (fun h => w (vcHopBase s.nextWord dCred dReg h))
    (fun h => CapRecVal.at w (vcCapPos s.nextWord dCred dReg h))
    (fun h => CapRecVal.at w (vcHopBase s.nextWord dCred dReg h + 1)) hops hChainAll
  rw [← qRootCap, ← hLeafPos] at hReaches
  refine SlabSoundAt.bind (SlabSound.at (assertEqVec_sound w pub.leafHolder leafState.1.holder) s19)
    fun _ s20 E20 hLeafHolder => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqW_sound w pub.effOffset leafState.1.offset) s20)
    fun _ s21 E21 hEffOff => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqW_sound w pub.effBudget leafState.1.budget) s21)
    fun _ s22 E22 hEffBud => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqW_sound w pub.effExpiry leafState.1.expiry) s22)
    fun _ s23 E23 hEffExp => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertEqW_sound w pub.effOps leafState.1.ops) s23)
    fun _ s24 E24 hEffOps => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s24) fun hasBusMask s25 E25 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (assertBoolW_sound w hasBusMask) s25)
    fun _ s26 E26 hBusBool => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s26) fun busSchema s27 E27 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s27) fun busSalt s28 E28 _ => ?_
  have pAttrs := (allocPrivVec_run w E1).1
  have pBlind := (allocPrivVec_run w E2).1
  have pCred := (allocPrivWord_run E3).1
  have pScope := (allocPrivWord_run E11).1
  have n19 := (foldRangeM_adv hops (rootCap, rootCapId) _ fun h cur =>
    capFoldHopW_adv keccakBase dReg (3 + dCred + h * (2 + dReg)) pub.regRoot cur).of_run E19
  have n20 := (emitRows_adv _).of_run E20
  have n21 := (emitRow_adv _).of_run E21
  have n22 := (emitRow_adv _).of_run E22
  have n23 := (emitRow_adv _).of_run E23
  have n24 := (emitRow_adv _).of_run E24
  obtain ⟨pBus, m25⟩ := allocPrivWord_run E25
  have n26 := (emitRow_adv _).of_run E26
  obtain ⟨pSchema, m27⟩ := allocPrivWord_run E27
  obtain ⟨pSalt, -⟩ := allocPrivVec_run w E28
  have qAttrs : attrs.vals w = wordsAt w s.nextWord 6 := pAttrs
  have qBlind : holderBlind.vals w = wordsAt w (s.nextWord + 6) 3 := by rw [pBlind, m1]
  have qCred : credLeafIdx.val w = w (s.nextWord + 9) := by
    rw [pCred, show s2.nextWord = s.nextWord + 9 by omega]; rfl
  have qScope : hasScopeMask.val w = w (s.nextWord + 18 + 20 * dCred) := by
    rw [pScope, show s10.nextWord = s.nextWord + 18 + 20 * dCred by omega]; rfl
  have hbb : s24.nextWord = vcBusBase s.nextWord dCred dReg hops := by
    unfold vcBusBase
    omega
  have qBus : hasBusMask.val w = w (vcBusBase s.nextWord dCred dReg hops) := by
    rw [pBus, ← hbb]; rfl
  have qSchema : busSchema.val w = w (vcBusBase s.nextWord dCred dReg hops + 1) := by
    rw [pSchema, show s26.nextWord = vcBusBase s.nextWord dCred dReg hops + 1 by omega]; rfl
  have qSalt : busSalt.vals w = wordsAt w (vcBusBase s.nextWord dCred dReg hops + 2) 4 := by
    rw [pSalt, show s27.nextWord = vcBusBase s.nextWord dCred dReg hops + 2 by omega]
  apply SlabSound.at
  apply (absorbIntoSlotW_sound w _ busPortLinkTag
    (WVec.ofSingle busSchema ++w attrLeaf ++w pub.leafHolder ++w
      WVec.ofSingle pub.effBudget ++w WVec.ofSingle pub.effOps ++w busSalt) poolDomain
    (hbank (3 + dCred + hops * (2 + dReg)) (by unfold keccakSlotCount; omega))).step
  intro busCalc hBusCalc
  apply (assertGatedEqVec_sound w hasBusMask pub.busPortCommit busCalc).step; intro _ hBusOn
  apply (assertZeroWhenMaskZeroVec_sound w hasBusMask pub.busPortCommit).step; intro _ hBusOff
  apply SlabSound.pure
  have hHoldEq : hold.vals w = vcHold (holderBlind.vals w) := by
    rw [hHold, turboShake1Block32_eq_hash32Lo]
    rfl
  have hLeafEq : attrLeaf.vals w =
      vcHeldLeaf (pub.schemaId.val w) (pub.issuerEpoch.val w)
        (pub.issuerPkDigest.vals w) (attrs.vals w) (holderBlind.vals w) := by
    rw [hAttrLeaf, turboShake1Block32_eq_hash32Lo]
    simp [vcHeldLeaf, hHoldEq, List.append_assoc]
  have hCred4 : (credLeafIdx.val w).toNat < 4 ^ dCred := by
    rw [four_pow_eq_two_pow]; exact hCredLt
  have hCredIdxEq : (credLeafIdx.val w).toNat = pathIdx psCred 0 := by
    rw [← hcmod, Nat.mod_eq_of_lt hCredLt]
  have hScopeCalcEq : scopeCalc.vals w =
      vcScopeNullifier (pub.schemaId.val w) (holderBlind.vals w) (pub.scope.vals w) := by
    rw [hScopeCalc, turboShake1Block32_eq_hash32Lo]
    simp [vcScopeNullifier]
  have hBusCalcEq : busCalc.vals w =
      vcBusCommit (busSchema.val w)
        (vcHeldLeaf (pub.schemaId.val w) (pub.issuerEpoch.val w)
          (pub.issuerPkDigest.vals w) (attrs.vals w) (holderBlind.vals w))
        (pub.leafHolder.vals w) (pub.effBudget.val w) (pub.effOps.val w) (busSalt.vals w) := by
    rw [hBusCalc, turboShake1Block32_eq_hash32Lo]
    simp [vcBusCommit, vcBusWords, hLeafEq, List.append_assoc]
  rw [attr0Word_val] at hLo hHi
  refine ⟨rfl, {
    attrs := attrs.vals w
    holderBlind := holderBlind.vals w
    credLeafIdx := credLeafIdx.val w
    hasScope := decide (hasScopeMask.val w = BitVec.allOnes 64)
    rootCap := rootCap.eval w
    leafCap := leafState.1.eval w
    activeHops := activeHops
    hasBusLink := decide (hasBusMask.val w = BitVec.allOnes 64)
    busSchema := busSchema.val w
    busSalt := busSalt.vals w
    hattrs := attrs.vals_length w
    hblind := holderBlind.vals_length w
    hbusSalt := busSalt.vals_length w
    hcredBound := hCred4
    hcredMember := ⟨psCred, hclen, hcwf, by rw [hCredRootEq, hcroot, hLeafEq], hCredIdxEq.symm⟩
    hdisclose := fun i hi => hDisc i hi
    hrangeLo := hLo
    hrangeHi := hHi
    hscopeOn := fun h => by
      have hm : hasScopeMask.val w = BitVec.allOnes 64 := of_decide_eq_true h
      rw [hScopeOn hm, hScopeCalcEq]
    hscopeOff := fun h => by
      have hne : hasScopeMask.val w ≠ BitVec.allOnes 64 := of_decide_eq_false h
      rcases hScopeBool with hz | ho
      · exact hScopeOff hz
      · exact absurd ho hne
    hrootDigest := hCapRootEq.trans hRootIdEq
    hhopsBound := hHopsLe
    hreaches := hReaches
    hleafHolder := hLeafHolder.symm
    hleafOffset := hEffOff.symm
    hleafBudget := hEffBud.symm
    hleafExpiry := hEffExp.symm
    hleafOps := hEffOps.symm
    hbusOn := fun h => by
      have hm : hasBusMask.val w = BitVec.allOnes 64 := of_decide_eq_true h
      rw [hBusOn hm, hBusCalcEq]
    hbusOff := fun h => by
      have hne : hasBusMask.val w ≠ BitVec.allOnes 64 := of_decide_eq_false h
      rcases hBusBool with hz | ho
      · exact hBusOff hz
      · exact absurd ho hne
  }, qAttrs, qBlind, qCred, ?_, fun h => qScope.symm.trans (of_decide_eq_true h),
    qRootCap, hLeafPos, hChainAll, ?_, fun h => qBus.symm.trans (of_decide_eq_true h), qSchema, qSalt⟩
  · intro h
    rcases hScopeBool with hz | ho
    · exact qScope.symm.trans hz
    · exact absurd ho (of_decide_eq_false h)
  · intro h
    rcases hBusBool with hz | ho
    · exact qBus.symm.trans hz
    · exact absurd ho (of_decide_eq_false h)

/-- Assemble the canonical 47-word public statement list. -/
def mkPubIo
    (credRoot issuerPkDigest : List (BitVec 64))
    (schemaId issuerEpoch discloseMask : BitVec 64)
    (disclosedAttrs : List (BitVec 64))
    (rangeLo rangeHi : BitVec 64)
    (scope scopeTag capRootDigest regRoot leafHolder : List (BitVec 64))
    (effOffset effBudget effExpiry effOps : BitVec 64)
    (busPortCommit : List (BitVec 64)) : List (BitVec 64) :=
  credRoot ++ issuerPkDigest ++ [schemaId, issuerEpoch, discloseMask] ++
    disclosedAttrs ++ [rangeLo, rangeHi] ++ scope ++ scopeTag ++
    capRootDigest ++ regRoot ++ leafHolder ++
    [effOffset, effBudget, effExpiry, effOps] ++ busPortCommit

/-- The state `uniformBlindVcM` runs its body from: after the `47` public words and the
`keccakSlotCount dCred dReg hops` bank slots. -/
def vcBodyEntry (dCred dReg hops : Nat) : SlabSt :=
  ((allocKeccakBank (keccakSlotCount dCred dReg hops)).run (allocUniformBlindVcPub.run SlabSt.empty).2).2

theorem vcBodyEntry_nextWord (dCred dReg hops : Nat) :
    (vcBodyEntry dCred dReg hops).nextWord = 47 + 325 * keccakSlotCount dCred dReg hops := by
  show 47 + keccakSlotCount dCred dReg hops * 325 = _
  rw [Nat.mul_comm]

/-- **Circuit Soundness (No Hash Assumption, `SLBC` v2 `UniformRowBlock`):**
Every satisfying trace of `uniformBlindVcCircuit dCred dReg hops` yields a full decoded
`ValidUniformBlindVc` witness whose openings are the trace's own words (`VcOpeningAt`) from the
body's first word, `47 + 325 * keccakSlotCount dCred dReg hops`. -/
theorem uniformBlindVcCircuit_sat_implies_valid
    (dCred dReg hops : Nat) (hdCred : 2 * dCred < 64) (hdReg : 2 * dReg < 64)
    (credRoot issuerPkDigest : List (BitVec 64))
    (schemaId issuerEpoch discloseMask : BitVec 64)
    (disclosedAttrs : List (BitVec 64))
    (rangeLo rangeHi : BitVec 64)
    (scope scopeTag capRootDigest regRoot leafHolder : List (BitVec 64))
    (effOffset effBudget effExpiry effOps : BitVec 64)
    (busPortCommit : List (BitVec 64))
    (hCredR : credRoot.length = 4) (hPk : issuerPkDigest.length = 4)
    (hDiscA : disclosedAttrs.length = 6)
    (hSc : scope.length = 4) (hScT : scopeTag.length = 4)
    (hCapR : capRootDigest.length = 4) (hRegR : regRoot.length = 4)
    (hLeafH : leafHolder.length = 4) (_hBus : busPortCommit.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (uniformBlindVcCircuit dCred dReg hops).Sat
      (mkPubIo credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
        rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
        effOffset effBudget effExpiry effOps busPortCommit) w) :
    ∃ v : ValidUniformBlindVc dCred dReg hops
      credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
      rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
      effOffset effBudget effExpiry effOps busPortCommit,
      VcOpeningAt w (47 + 325 * keccakSlotCount dCred dReg hops) v := by
  -- Extract `UniformRowBlock` satisfaction (all `K` Keccak permutations) and flat `SlabM` rows.
  rw [sat_iff_blocks] at hsat
  obtain ⟨hio_raw, hblks, hand_raw, hmul_raw, _⟩ := hsat
  let rM := (uniformBlindVcM dCred dReg hops).run SlabSt.empty
  have hblk : (keccakBankBlock rM.1.2 (keccakSlotCount dCred dReg hops)).Sat [] w :=
    hblks _ (List.mem_singleton.2 rfl)
  have hbank : ∀ idx, idx < keccakSlotCount dCred dReg hops →
      ∀ r ∈ emitTurboShake12OneBlock (rM.1.2 + idx * 325), r.Sat w :=
    fun idx hidx => keccakBankBlock_sat_slot rM.1.2 (keccakSlotCount dCred dReg hops) idx hidx w hblk
  have hrows : rM.2.RowsSat w := (toCircuit_rows_iff w rM.2).1 ⟨hand_raw, hmul_raw⟩
  -- Extract public wires + `keccakBase` from `uniformBlindVcM`:
  have hpubStep : (allocUniformBlindVcPub.run SlabSt.empty).2.pubIoRev.reverse.map w =
      (allocUniformBlindVcPub.run SlabSt.empty).1.toPubIo w := by
    have hp := (allocUniformBlindVcPub_pubSound w).pub_map SlabSt.empty
    simpa [SlabSt.empty] using hp
  have hrM_eq : rM.1.2 = (allocKeccakBank (keccakSlotCount dCred dReg hops) |>.run (allocUniformBlindVcPub.run SlabSt.empty).2).1 := by
    simp [rM, uniformBlindVcM]
  have hrM_pub : rM.1.1 = (allocUniformBlindVcPub.run SlabSt.empty).1 := by
    simp [rM, uniformBlindVcM, uniformBlindVcBody_fst]
  have hrM_ioRev : rM.2.pubIoRev = (allocUniformBlindVcPub.run SlabSt.empty).2.pubIoRev := by
    simp [rM, uniformBlindVcM, uniformBlindVcBody_pubIoRev]
  have hio : mkPubIo credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
      rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
      effOffset effBudget effExpiry effOps busPortCommit = rM.1.1.toPubIo w := by
    have h1 : (uniformBlindVcCircuit dCred dReg hops).pubIoWords = rM.2.pubIoRev.reverse := rfl
    rw [h1, hrM_ioRev, hpubStep, ← hrM_pub] at hio_raw
    exact hio_raw
  have hbodySat :
      ((uniformBlindVcBody dCred dReg hops rM.1.2 rM.1.1).run
        ((allocKeccakBank (keccakSlotCount dCred dReg hops)).run
          (allocUniformBlindVcPub.run SlabSt.empty).2).2).2.RowsSat w := by
    rw [hrM_pub, hrM_eq]
    simpa [rM, uniformBlindVcM] using hrows
  have ⟨_, V, hV⟩ :=
    uniformBlindVcBody_soundAt w dCred dReg hops rM.1.2 hdCred hdReg hbank rM.1.1 _ hbodySat
  rw [show ((allocKeccakBank (keccakSlotCount dCred dReg hops)).run
      (allocUniformBlindVcPub.run SlabSt.empty).2).2.nextWord =
      47 + 325 * keccakSlotCount dCred dReg hops from vcBodyEntry_nextWord dCred dReg hops] at hV
  let out := rM.1.1
  change mkPubIo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = out.toPubIo w at hio
  unfold mkPubIo UniformBlindVcPubWires.toPubIo at hio
  obtain ⟨h11, eBus⟩ := List.append_inj hio
    (by simp [hCredR, hPk, hDiscA, hSc, hScT, hCapR, hRegR, hLeafH])
  obtain ⟨h10, eEff⟩ := List.append_inj h11
    (by simp [hCredR, hPk, hDiscA, hSc, hScT, hCapR, hRegR, hLeafH])
  obtain ⟨h9, eLeafH⟩ := List.append_inj h10
    (by simp [hCredR, hPk, hDiscA, hSc, hScT, hCapR, hRegR])
  obtain ⟨h8, eRegR⟩ := List.append_inj h9
    (by simp [hCredR, hPk, hDiscA, hSc, hScT, hCapR])
  obtain ⟨h7, eCapR⟩ := List.append_inj h8
    (by simp [hCredR, hPk, hDiscA, hSc, hScT])
  obtain ⟨h6, eScT⟩ := List.append_inj h7
    (by simp [hCredR, hPk, hDiscA, hSc])
  obtain ⟨h5, eSc⟩ := List.append_inj h6
    (by simp [hCredR, hPk, hDiscA])
  obtain ⟨h4, eRange⟩ := List.append_inj h5
    (by simp [hCredR, hPk, hDiscA])
  obtain ⟨h3, eDiscA⟩ := List.append_inj h4
    (by simp [hCredR, hPk])
  obtain ⟨h2, eHdr⟩ := List.append_inj h3
    (by simp [hCredR, hPk])
  obtain ⟨eCredR, ePk⟩ := List.append_inj h2 (by simp [hCredR])
  have eSchema : schemaId = out.schemaId.val w := (List.cons.inj eHdr).1
  have eEpoch : issuerEpoch = out.issuerEpoch.val w := (List.cons.inj (List.cons.inj eHdr).2).1
  have eDMask : discloseMask = out.discloseMask.val w :=
    (List.cons.inj (List.cons.inj (List.cons.inj eHdr).2).2).1
  have eRLo : rangeLo = out.rangeLo.val w := (List.cons.inj eRange).1
  have eRHi : rangeHi = out.rangeHi.val w := (List.cons.inj (List.cons.inj eRange).2).1
  have eOff : effOffset = out.effOffset.val w := (List.cons.inj eEff).1
  have eBud : effBudget = out.effBudget.val w := (List.cons.inj (List.cons.inj eEff).2).1
  have eExp : effExpiry = out.effExpiry.val w :=
    (List.cons.inj (List.cons.inj (List.cons.inj eEff).2).2).1
  have eOps : effOps = out.effOps.val w :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj eEff).2).2).2).1
  rw [eCredR, ePk, eSchema, eEpoch, eDMask, eDiscA, eRLo, eRHi, eSc, eScT,
      eCapR, eRegR, eLeafH, eOff, eBud, eExp, eOps, eBus]
  exact ⟨V, hV⟩

private theorem regMember4_extract (dReg : Nat) (regLeaves : Pool)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (capId : List (BitVec 64))
    (hm : RegMember4 dReg (pool5Root dReg regLeaves) capId) :
    RegResolved dReg regLeaves capId := by
  obtain ⟨slot, hslot, hmem⟩ := hm
  exact ⟨slot, hslot,
    PanZk.Pool.Pool5Spend.slotResolved_of_member dReg regLeaves hreg rfl hmem⟩

private theorem capReaches_extract (dReg : Nat) (regLeaves : Pool)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    {n : Nat} {a b : CapRecVal}
    (h : CapReaches (RegMember4 dReg (pool5Root dReg regLeaves)) n a b) :
    CapReaches (RegResolved dReg regLeaves) n a b :=
  h.mono fun c hc => regMember4_extract dReg regLeaves hreg c hc

/-- **`uniformBlindVcCircuit_sound` (End-to-End Cryptographic Soundness):**
Against any issuer-attested 4-ary credential accumulator `credLeaves` (`pool5Root dCred credLeaves`)
and any 4-ary capability grant registry `regLeaves` (`pool5Root dReg regLeaves`), every satisfying
trace of `uniformBlindVcCircuit dCred dReg hops` yields a valid blinded credential, satisfying
selective disclosure, range predicate, scope binding, and `DRGLINK/BUS/v1` bus binding, whose
attribute leaf is `SlotResolved` at its own `credLeafIdx` in `credLeaves`, together with a
`≤ hops` attenuating chain of grants each `RegResolved` in `regLeaves`. Every opening is the
trace's own words (`VcOpeningAt`): the credential opening, the scope and bus masks, the bus salt,
the root capability, and each hop's mask, grant and resulting capability, the leaf capability
being the last; the chain is stated hop by hop on those words against the registry leaves
(`VcChainAt` with `RegResolved`). Each
resolution is: the slot holds the leaf; or the leaf digest is the empty leaf; or a path from it
reaches the root at its index and every such path, the trace's own included, has two colliding
node calls. -/
theorem uniformBlindVcCircuit_sound
    (dCred dReg hops : Nat) (hdCred : 2 * dCred < 64) (hdReg : 2 * dReg < 64)
    (credLeaves regLeaves : Pool)
    (hcred : ∀ j leaf, credLeaves j = some leaf → leaf.length = 4)
    (hreg : ∀ j leaf, regLeaves j = some leaf → leaf.length = 4)
    (issuerPkDigest : List (BitVec 64))
    (schemaId issuerEpoch discloseMask : BitVec 64)
    (disclosedAttrs : List (BitVec 64))
    (rangeLo rangeHi : BitVec 64)
    (scope scopeTag capRootDigest leafHolder : List (BitVec 64))
    (effOffset effBudget effExpiry effOps : BitVec 64)
    (busPortCommit : List (BitVec 64))
    (hPk : issuerPkDigest.length = 4) (hDiscA : disclosedAttrs.length = 6)
    (hSc : scope.length = 4) (hScT : scopeTag.length = 4)
    (hCapR : capRootDigest.length = 4) (hLeafH : leafHolder.length = 4)
    (hBus : busPortCommit.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (uniformBlindVcCircuit dCred dReg hops).Sat
      (mkPubIo (pool5Root dCred credLeaves) issuerPkDigest schemaId issuerEpoch discloseMask
        disclosedAttrs rangeLo rangeHi scope scopeTag capRootDigest (pool5Root dReg regLeaves)
        leafHolder effOffset effBudget effExpiry effOps busPortCommit) w) :
    ∃ (v : ValidUniformBlindVc dCred dReg hops
        (pool5Root dCred credLeaves) issuerPkDigest schemaId issuerEpoch discloseMask
        disclosedAttrs rangeLo rangeHi scope scopeTag capRootDigest (pool5Root dReg regLeaves)
        leafHolder effOffset effBudget effExpiry effOps busPortCommit),
      VcOpeningAt w (47 + 325 * keccakSlotCount dCred dReg hops) v ∧
      VcChainAt w (47 + 325 * keccakSlotCount dCred dReg hops) dCred dReg hops
        (RegResolved dReg regLeaves) ∧
      PanZk.Pool.Pool5Spend.SlotResolved dCred credLeaves
        (vcHeldLeaf schemaId issuerEpoch issuerPkDigest v.attrs v.holderBlind)
        v.credLeafIdx.toNat ∧
      CapReaches (RegResolved dReg regLeaves) v.activeHops v.rootCap v.leafCap := by
  have hCredLen : (pool5Root dCred credLeaves).length = 4 :=
    treeNode_length (poolLeaf credLeaves) (poolLeaf_length credLeaves hcred) dCred 0
  have hRegLen : (pool5Root dReg regLeaves).length = 4 :=
    treeNode_length (poolLeaf regLeaves) (poolLeaf_length regLeaves hreg) dReg 0
  obtain ⟨v, hv⟩ := uniformBlindVcCircuit_sat_implies_valid dCred dReg hops hdCred hdReg
    (pool5Root dCred credLeaves) issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
    rangeLo rangeHi scope scopeTag capRootDigest (pool5Root dReg regLeaves) leafHolder
    effOffset effBudget effExpiry effOps busPortCommit
    hCredLen hPk hDiscA hSc hScT hCapR hRegLen hLeafH hBus w hsat
  exact ⟨v, hv,
    fun h hh => (hv.2.2.2.2.2.2.2.1 h hh).mono (regMember4_extract dReg regLeaves hreg),
    PanZk.Pool.Pool5Spend.slotResolved_of_member dCred credLeaves hcred rfl v.hcredMember,
    capReaches_extract dReg regLeaves hreg v.hreaches⟩

/-! ## 6. Negative Falsifiability Teeth (`tooth_caveat_escalation_unsat`, `tooth_range_impossible_unsat`) -/

/-- A claimed leaf caveat escalates `rootCap` if ANY of the 5 attenuation bounds is violated. -/
def EscalatesCaveat (rootCap : CapRecVal)
    (effOffset effBudget effExpiry effOps : BitVec 64) : Prop :=
  rootCap.budget.toNat < effBudget.toNat ∨
  effOffset.toNat < rootCap.offset.toNat ∨
  rootCap.offset.toNat + rootCap.budget.toNat < effOffset.toNat + effBudget.toNat ∨
  rootCap.expiry.toNat < effExpiry.toNat ∨
  (effOps &&& ~~~ rootCap.ops) ≠ 0#64

/-- **Negative Tooth (`tooth_caveat_escalation_unsat`):**
Against a pinned root capability `rootCap` (`capRootDigest = vcCapDigest rootCap`), ANY
attenuated-caveat escalation — escalating budget, budget interval end, offset, expiry, or
operations bitmask across ANY number of hidden delegation hops `hops` — forces the witness's own
root capability record to collide with the pinned `rootCap` under `vcCapTag`: a collision between
exactly those two capability-digest calls. -/
theorem tooth_caveat_escalation_unsat
    (dCred dReg hops : Nat) (hdCred : 2 * dCred < 64) (hdReg : 2 * dReg < 64)
    (rootCap : CapRecVal)
    (credRoot issuerPkDigest : List (BitVec 64))
    (schemaId issuerEpoch discloseMask : BitVec 64)
    (disclosedAttrs : List (BitVec 64))
    (rangeLo rangeHi : BitVec 64)
    (scope scopeTag regRoot leafHolder : List (BitVec 64))
    (effOffset effBudget effExpiry effOps : BitVec 64)
    (busPortCommit : List (BitVec 64))
    (hCredR : credRoot.length = 4) (hPk : issuerPkDigest.length = 4)
    (hDiscA : disclosedAttrs.length = 6)
    (hSc : scope.length = 4) (hScT : scopeTag.length = 4)
    (hRegR : regRoot.length = 4) (hLeafH : leafHolder.length = 4)
    (hBus : busPortCommit.length = 4)
    (hesc : EscalatesCaveat rootCap effOffset effBudget effExpiry effOps)
    (w : Nat → BitVec 64)
    (hsat : (uniformBlindVcCircuit dCred dReg hops).Sat
      (mkPubIo credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
        rangeLo rangeHi scope scopeTag (vcCapDigest rootCap) regRoot leafHolder
        effOffset effBudget effExpiry effOps busPortCommit) w) :
    ∃ (v : ValidUniformBlindVc dCred dReg hops
        credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
        rangeLo rangeHi scope scopeTag (vcCapDigest rootCap) regRoot leafHolder
        effOffset effBudget effExpiry effOps busPortCommit),
      TraceCollision [(vcCapTag, v.rootCap.words), (vcCapTag, rootCap.words)] := by
  have hCapR : (vcCapDigest rootCap).length = 4 := rfl
  obtain ⟨v, -⟩ := uniformBlindVcCircuit_sat_implies_valid dCred dReg hops hdCred hdReg
    credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
    rangeLo rangeHi scope scopeTag (vcCapDigest rootCap) regRoot leafHolder
    effOffset effBudget effExpiry effOps busPortCommit
    hCredR hPk hDiscA hSc hScT hCapR hRegR hLeafH hBus w hsat
  by_cases hwords : v.rootCap.words = rootCap.words
  · have hAtt := capReaches_attenuates v.hreaches
    have hEqFields : v.rootCap.offset = rootCap.offset ∧ v.rootCap.budget = rootCap.budget ∧
        v.rootCap.expiry = rootCap.expiry ∧ v.rootCap.ops = rootCap.ops := by
      unfold CapRecVal.words at hwords
      obtain ⟨hpre, _⟩ := List.append_inj hwords
        (by simp [v.rootCap.hparent, v.rootCap.hholder, rootCap.hparent, rootCap.hholder])
      obtain ⟨_, hmid⟩ := List.append_inj hpre
        (by simp [v.rootCap.hparent, v.rootCap.hholder, rootCap.hparent, rootCap.hholder])
      have h1 := (List.cons.inj hmid).1
      have h2 := (List.cons.inj (List.cons.inj hmid).2).1
      have h3 := (List.cons.inj (List.cons.inj (List.cons.inj hmid).2).2).1
      have h4 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hmid).2).2).2).1
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨hb, ho, hend, hexp, hopsM⟩ := hAtt
    rw [v.hleafBudget, hEqFields.2.1] at hb
    rw [v.hleafOffset, hEqFields.1] at ho
    rw [v.hleafOffset, v.hleafBudget, hEqFields.1, hEqFields.2.1] at hend
    rw [v.hleafExpiry, hEqFields.2.2.1] at hexp
    rw [v.hleafOps, hEqFields.2.2.2] at hopsM
    rcases hesc with h | h | h | h | h
    · omega
    · omega
    · omega
    · omega
    · exact absurd hopsM h
  · refine ⟨v, TraceCollision.pair ?_ ?_ hwords v.hrootDigest.symm⟩
    · have := vcCapDigest_msg_bytes v.rootCap; omega
    · have := vcCapDigest_msg_bytes rootCap; omega

/-- **Negative Tooth (`tooth_range_impossible_unsat`):**
An inverted range predicate (`rangeHi < rangeLo`) is unconditionally unsatisfiable for ALL traces `w`. -/
theorem tooth_range_impossible_unsat
    (dCred dReg hops : Nat) (hdCred : 2 * dCred < 64) (hdReg : 2 * dReg < 64)
    (credRoot issuerPkDigest : List (BitVec 64))
    (schemaId issuerEpoch discloseMask : BitVec 64)
    (disclosedAttrs : List (BitVec 64))
    (rangeLo rangeHi : BitVec 64)
    (scope scopeTag capRootDigest regRoot leafHolder : List (BitVec 64))
    (effOffset effBudget effExpiry effOps : BitVec 64)
    (busPortCommit : List (BitVec 64))
    (hCredR : credRoot.length = 4) (hPk : issuerPkDigest.length = 4)
    (hDiscA : disclosedAttrs.length = 6)
    (hSc : scope.length = 4) (hScT : scopeTag.length = 4)
    (hCapR : capRootDigest.length = 4) (hRegR : regRoot.length = 4)
    (hLeafH : leafHolder.length = 4) (hBus : busPortCommit.length = 4)
    (hInv : rangeHi.toNat < rangeLo.toNat)
    (w : Nat → BitVec 64) :
    ¬ (uniformBlindVcCircuit dCred dReg hops).Sat
      (mkPubIo credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
        rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
        effOffset effBudget effExpiry effOps busPortCommit) w := by
  intro hsat
  obtain ⟨v, -⟩ := uniformBlindVcCircuit_sat_implies_valid dCred dReg hops hdCred hdReg
    credRoot issuerPkDigest schemaId issuerEpoch discloseMask disclosedAttrs
    rangeLo rangeHi scope scopeTag capRootDigest regRoot leafHolder
    effOffset effBudget effExpiry effOps busPortCommit
    hCredR hPk hDiscA hSc hScT hCapR hRegR hLeafH hBus w hsat
  have h1 := v.hrangeLo
  have h2 := v.hrangeHi
  omega

/-! ## 7. Production Compact `SLBC` v2 Emission (`(dCred = 5, dReg = 5, hops = 2)`) -/

/-- Default production `UniformBlindVC` + `CapFold` circuit (`1,024` creds × `1,024` grants × `0..2` hops,
`8,268` words, `8,337` AND rows: `1,137` flat and one `UniformRowBlock` of
`keccakSlotCount 5 5 2 = 24` `Keccak-p[1600,12]` slots of `300` rows). -/
def uniformBlindVcProdCircuit : SlabCircuit :=
  uniformBlindVcCircuit defaultCredDepth defaultRegDepth defaultCapHops

/-- Canonical `SLBC` v2 bytes of `uniformBlindVcCircuit dCred dReg hops`. -/
def uniformBlindVcSlbc (dCred dReg hops : Nat) : ByteArray :=
  encodeSlabCircuitSlbc (uniformBlindVcCircuit dCred dReg hops)

/-- Emit `uniformBlindVcSlbc dCred dReg hops` to `outPath` and print exact circuit dimensions. -/
def emitUniformBlindVcSlbc (dCred dReg hops : Nat) (outPath : String) : IO Unit := do
  let c := uniformBlindVcCircuit dCred dReg hops
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile outPath bytes
  IO.println s!"uniform-blind-vc v2 (dCred={dCred}, dReg={dReg}, hops={hops}) slbc: words={c.numWords} pubIo={c.pubIoWords.length} flatAndRows={c.andRows.length} blocks={c.blocks.length} totalAndRows={c.allAndRows.length} bytes={bytes.size}"

end PanZk.Authmesh.UniformBlindVc

#assert_std_axioms
  PanZk.Authmesh.UniformBlindVc.vcAttrLeaf_msg_bytes
  PanZk.Authmesh.UniformBlindVc.vcHold_msg_bytes
  PanZk.Authmesh.UniformBlindVc.vcHeldLeaf_msg_bytes
  PanZk.Authmesh.UniformBlindVc.vcScopeNullifier_msg_bytes
  PanZk.Authmesh.UniformBlindVc.vcCapDigest_msg_bytes
  PanZk.Authmesh.UniformBlindVc.vcRegLeaf_msg_bytes
  PanZk.Authmesh.UniformBlindVc.vcBusPort_msg_bytes
  PanZk.Authmesh.UniformBlindVc.capAttenuates_trans
  PanZk.Authmesh.UniformBlindVc.capReaches_attenuates
  PanZk.Authmesh.UniformBlindVc.keccakBankBlock_sat_slot
  PanZk.Authmesh.UniformBlindVc.absorbIntoSlotW_sound
  PanZk.Authmesh.UniformBlindVc.assertAttenuatesW_sound
  PanZk.Authmesh.UniformBlindVc.selectiveDisclose6W_sound
  PanZk.Authmesh.UniformBlindVc.capFoldHopW_soundAt
  PanZk.Authmesh.UniformBlindVc.selectCapRecW_eval
  PanZk.Authmesh.UniformBlindVc.capReaches_of_hops
  PanZk.Authmesh.UniformBlindVc.uniformBlindVcBody_soundAt
  PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit_sat_implies_valid
  PanZk.Authmesh.UniformBlindVc.uniformBlindVcCircuit_sound
  PanZk.Authmesh.UniformBlindVc.tooth_caveat_escalation_unsat
  PanZk.Authmesh.UniformBlindVc.tooth_range_impossible_unsat
