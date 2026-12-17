import Dsig.Compiler.SlabDsl
import PanZk.Authmesh.Pool5SpendSlabEmit

/-!
# Unified Rolling Partial-Fill `ShieldedCoReceipt` Fill / Cancel / Reclaim (`DRGPOOL5`) in `SlabM`

Single-source Lean 4 specification, zero-magic-offset `SlabM` circuit construction, `WPRG` v1
emitter, negative falsifiability teeth, and machine-checked soundness proofs (`0 sorry`) for
`dreggference_wire::coreceipt_flash`:

1. **1-Note-1-Nullifier Law (`coReceiptFillKey`, `coReceiptNoteOwnerRoot`, `appTag ≠ 0`):**
   * Enforces `pub.appTag ≠ [0, 0, 0, 0]` so standard notes (`appTag = [0; 4]`) can NEVER enter
     this circuit (mirroring `Pool5Spend` / `Pool5Consolidate`, which enforce `appTag = [0; 4]`).
   * Binds `fillKey = TurboSHAKE256("DRGCOREC/FKEY/1" || appTag || fillSecret)[0..32]` and
     `noteOwnerRoot = TurboSHAKE256("DRGCRWN/1" || fillKey || makerOwnerRoot)[0..32]` directly
     into `cmIn = note5Commit(sellMint, remSellBefore, noteOwnerRoot, appTag, saltIn)`.
   * Every action mode (`0 = Fill`, `1 = MakerCancel`, `2 = PostExpiryReclaim`) emits the
     **identical** `111 B` deployment-scoped nullifier
     `nf = note5Nullifier(fillKey, cmIn, leafIdx, poolScope)`.
     By collision resistance of `note5Commit` and `coReceiptNoteOwnerRoot`, each `ShieldedCoReceipt`
     leaf has **one unique canonical nullifier** across solver fills, maker cancels, and
     post-expiry reclaims (`tooth_fill_cancel_same_nullifier`).
2. **Unified `actionMode ∈ {0 = Fill, 1 = MakerCancel, 2 = PostExpiryReclaim}`:**
   * Mode `0` (`Fill`): requires `outAmount = soldAmount > 0`, `soldAmount + remAfter = remSellBefore`,
     derives deterministic remainder salt `remSalt = remSalt5(nf, remAfter)` in-circuit (preventing
     solver salt-griefing!), commits `remainderOrRefundCm` to the rolling `RemainderCoReceiptNote`
     (or `[0; 4]` when `remAfter = 0`), enforces `minBuyReq ≤ buyDelivered`, and commits
     `buyProceedsCm = note5Commit(buyMint, buyDelivered, receivePrecommit, [0; 4], proceedsSalt)`
     with `proceedsSalt = proceedsSalt5(fillKey, nf)` derived in-circuit. The salt is no prover
     input: a solver cannot commit the maker's `BuyProceedsNote` under a salt the maker cannot
     recompute, and outside observers, who lack `fillKey`, cannot open the commitment.
   * Modes `1, 2` (`MakerCancel`, `PostExpiryReclaim`): requires knowledge of `(skSpend, guardRoot)`
     satisfying `makerOwnerRoot = ownerRoot5(pkPrf5(skSpend), guardRoot)`, enforces
     `publicOut + remAfter = remSellBefore`, and commits `remainderOrRefundCm` to a **standard**
     (`appTag = [0; 4]`) maker refund note when `remAfter > 0` (or `[0; 4]` when `remAfter = 0`).
3. **Public `(busSchema, sellMint, buyMint, minBuyReq)` in `DRGLINK/BUS/v1`:**
   * All four bus-port payload fields `(busSchema, sellMint, buyMint, outAmount, minBuyReq)` are
     **public wires** bound on-chain into `statements_root`, closing witness substitution across
     `PQMMRA02` `.zolean` theorem and `pqtlsn` oracle receipts while keeping only `busSalt` private.

Authored end-to-end in `Dsig.Compiler.SlabDsl` (`SlabM`) with **zero** hardcoded magic word offsets.
-/

namespace PanZk.Authmesh.CoReceiptFill

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open Dsig.Compiler.SlabDsl
open PanZk.Authmesh.PoolSpend
  (hash32Lo nodeTag poolDomain quadNode QuadStep StepWF climb climb_zero climb_one climb_two
   climb_three pathRoot treeNode treeNode_length pathIdx pathIdx_lt Pool poolLeaf
   poolLeaf_length SpongeQuery TraceCollision TraceCollision.pair TraceCollision.mono emptyLeaf
   encodeSlabCircuitWprg wprgTotalTerms)
open PanZk.Authmesh.Pool5Spend
  (pk5Tag own5Tag note5Tag nf5Tag pool5Depth pkPrf5 ownerRoot5 note5Words note5Commit note5Nullifier
   QuadMemberAt pool5Root SlotResolved slotResolved_of_member pathIdx_cons_zero four_pow_eq_two_pow
   digit4_of_two_bits mod_next_four_pow pool5_distinct_note_openings_collision)
open PanZk.Authmesh.Pool5Spend.SlabAt

set_option autoImplicit false

/-! ## 1. Domain Tags & Pure Cryptographic Specifications -/

/-- `"DRGCOREC/FKEY/1"` (`15` bytes): `15 + 64 = 79` bytes (`≤ 135`, 1 `Keccak-p[1600,12]` block). -/
def fillKeyTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x4F, 0x52, 0x45, 0x43, 0x2F, 0x46, 0x4B, 0x45, 0x59, 0x2F, 0x31]

/-- `"DRGCRWN/1"` (`9` bytes): `9 + 64 = 73` bytes (`≤ 135`, 1 `Keccak-p[1600,12]` block), binding
both `fillKey` and `makerOwnerRoot` into a `ShieldedCoReceipt` note's `owner_root` slot. -/
def coReceiptOwnerTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x52, 0x57, 0x4E, 0x2F, 0x31]

/-- `"DRGCOREC/RSALT/1"` (`16` bytes): `16 + 40 = 56` bytes (`≤ 135`, 1 `Keccak-p[1600,12]` block)
for deterministic in-circuit rolling remainder-note salts. -/
def remSaltTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x4F, 0x52, 0x45, 0x43, 0x2F, 0x52, 0x53, 0x41, 0x4C, 0x54, 0x2F, 0x31]

/-- `"DRGCOREC/PSALT/1"` (`16` bytes): `16 + 64 = 80` bytes (`≤ 135`, 1 `Keccak-p[1600,12]` block)
for deterministic in-circuit `BuyProceedsNote` salts. -/
def prcsSaltTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x4F, 0x52, 0x45, 0x43, 0x2F, 0x50, 0x53, 0x41, 0x4C, 0x54, 0x2F, 0x31]

/-- `"DRGLINK/BUS/v1"` (`14` bytes): `14 + 8 + 80 + 32 = 134` bytes (`≤ 135`, 1 `Keccak-p[1600,12]` block). -/
def busPortLinkTag : List UInt8 :=
  [0x44, 0x52, 0x47, 0x4C, 0x49, 0x4E, 0x4B, 0x2F, 0x42, 0x55, 0x53, 0x2F, 0x76, 0x31]

/-- Order-scoped solver fill authorization key (`79 B`, 1 block), isolating the maker's `sk_spend`. -/
def coReceiptFillKey (appTag fillSecret : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo fillKeyTag (appTag ++ fillSecret)

/-- Canonical `ShieldedCoReceipt` note `owner_root` (`73 B`, 1 block), binding both `fillKey`
(for solver fills and canonical nullifier uniqueness) and `makerOwnerRoot` (for owner cancel/reclaim). -/
def coReceiptNoteOwnerRoot (fillKey makerOwnerRoot : List (BitVec 64)) : List (BitVec 64) :=
  hash32Lo coReceiptOwnerTag (fillKey ++ makerOwnerRoot)

/-- Deterministic `24 B` (`3`-word) remainder-note salt derived in-circuit from `(nf, remAfter)`. -/
def remSalt5 (nf : List (BitVec 64)) (remAfter : BitVec 64) : List (BitVec 64) :=
  (hash32Lo remSaltTag (nf ++ [remAfter])).take 3

/-- Deterministic `24 B` (`3`-word) `BuyProceedsNote` salt derived in-circuit from
`(fillKey, nf)`. `fillKey` is known to the maker and to solvers holding `fillSecret`, never to
chain observers; `nf` is unique per consumed note, so each fill of an order gets a fresh salt. -/
def proceedsSalt5 (fillKey nf : List (BitVec 64)) : List (BitVec 64) :=
  (hash32Lo prcsSaltTag (fillKey ++ nf)).take 3

/-- Canonical 10-word (`80 B`) in-circuit bus-port witness payload
`sell_mint (32 B) || buy_mint (32 B) || sold_amount (8 B) || min_buy_req (8 B)`. -/
def coReceiptBusWords (sellMint buyMint : List (BitVec 64))
    (soldAmount minBuyReq : BitVec 64) : List (BitVec 64) :=
  sellMint ++ buyMint ++ [soldAmount] ++ [minBuyReq]

/-- Salted `32 B` `DRGLINK/BUS/v1` multi-ZKP port commitment (`134 B`, 1 block), matching
`dreggference_wire::coreceipt_flash::bus_port_commitment`. -/
def coReceiptBusCommit (schema : BitVec 64) (portWords busSalt : List (BitVec 64)) :
    List (BitVec 64) :=
  hash32Lo busPortLinkTag ([schema] ++ portWords ++ busSalt)

theorem coReceiptFillKey_msg_bytes (appTag fillSecret : List (BitVec 64))
    (ha : appTag.length = 4) (hf : fillSecret.length = 4) :
    fillKeyTag.length + 8 * (appTag ++ fillSecret).length = 79 := by
  have htag : fillKeyTag.length = 15 := rfl
  simp only [List.length_append]
  omega

theorem coReceiptNoteOwnerRoot_msg_bytes (fillKey makerOwnerRoot : List (BitVec 64))
    (hf : fillKey.length = 4) (hm : makerOwnerRoot.length = 4) :
    coReceiptOwnerTag.length + 8 * (fillKey ++ makerOwnerRoot).length = 73 := by
  have htag : coReceiptOwnerTag.length = 9 := rfl
  simp only [List.length_append]
  omega

theorem remSalt5_msg_bytes (nf : List (BitVec 64)) (remAfter : BitVec 64)
    (hnf : nf.length = 4) :
    remSaltTag.length + 8 * (nf ++ [remAfter]).length = 56 := by
  have htag : remSaltTag.length = 16 := rfl
  simp only [List.length_append, List.length_singleton]
  omega

theorem proceedsSalt5_msg_bytes (fillKey nf : List (BitVec 64))
    (hf : fillKey.length = 4) (hnf : nf.length = 4) :
    prcsSaltTag.length + 8 * (fillKey ++ nf).length = 80 := by
  have htag : prcsSaltTag.length = 16 := rfl
  simp only [List.length_append]
  omega

theorem coReceiptBusPort_msg_bytes (schema soldAmount minBuyReq : BitVec 64)
    (sellMint buyMint busSalt : List (BitVec 64))
    (hs : sellMint.length = 4) (hb : buyMint.length = 4) (hr : busSalt.length = 4) :
    busPortLinkTag.length +
      8 * ([schema] ++ coReceiptBusWords sellMint buyMint soldAmount minBuyReq ++ busSalt).length = 134 := by
  have htag : busPortLinkTag.length = 14 := rfl
  simp only [coReceiptBusWords, List.length_append, List.length_singleton]
  omega

/-- Bridge between `SlabDsl.turboShake1Block32` (`domain = poolDomain`) and `PoolSpend.hash32Lo`. -/
theorem turboShake1Block32_eq_hash32Lo (tag : List UInt8) (ws : List (BitVec 64)) :
    turboShake1Block32 tag ws poolDomain = hash32Lo tag ws := rfl

/-! ## 2. Local `SlabM` Helpers (3-Way One-Hot, Non-Zero 4-Vec, Gated Comparisons & Muxes) -/

/-- Strictly one of `(a, b, c)` is `BitVec.allOnes 64` and the other two are `0#64`. -/
def StrictOneHot3 (a b c : BitVec 64) : Prop :=
  (a = BitVec.allOnes 64 ∧ b = 0#64 ∧ c = 0#64) ∨
  (a = 0#64 ∧ b = BitVec.allOnes 64 ∧ c = 0#64) ∨
  (a = 0#64 ∧ b = 0#64 ∧ c = BitVec.allOnes 64)

private theorem strictOneHot3_of_rows {a b c : BitVec 64}
    (ha : a = 0#64 ∨ a = BitVec.allOnes 64)
    (hb : b = 0#64 ∨ b = BitVec.allOnes 64)
    (hc : c = 0#64 ∨ c = BitVec.allOnes 64)
    (hxor : a ^^^ b ^^^ c = BitVec.allOnes 64)
    (hab : a &&& b = 0#64) (hbc : b &&& c = 0#64) (hac : a &&& c = 0#64) :
    StrictOneHot3 a b c := by
  unfold StrictOneHot3
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | exact absurd hxor (by decide)
    | exact absurd hab (by decide)
    | exact absurd hbc (by decide)
    | exact absurd hac (by decide)

/-- Constrain `(m0, m1, m2)` to be strictly one-hot 64-bit masks (7 AND rows, 0 scratch words). -/
def assertStrictOneHot3 (m0 m1 m2 : WWord) : SlabM Unit :=
  emitRows
    [ boolRow m0.idx
    , boolRow m1.idx
    , boolRow m2.idx
    , SlabAndRow.eqLin ((m0.lin.xor m1.lin).xor m2.lin) (SlabLin.const (BitVec.allOnes 64))
    , ⟨m0.lin, m1.lin, SlabLin.zero⟩
    , ⟨m1.lin, m2.lin, SlabLin.zero⟩
    , ⟨m0.lin, m2.lin, SlabLin.zero⟩ ]

@[simp] theorem assertStrictOneHot3_pubIoRev (m0 m1 m2 : WWord) (s : SlabSt) :
    ((assertStrictOneHot3 m0 m1 m2).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertStrictOneHot3_sound (w : Nat → BitVec 64) (m0 m1 m2 : WWord) :
    SlabSound w (assertStrictOneHot3 m0 m1 m2)
      (fun _ => StrictOneHot3 (m0.val w) (m1.val w) (m2.val w)) := by
  refine (emitRows_sound w _).weaken fun _ h => ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨hb0, hb1, hb2, hxor, hab, hbc, hac⟩ := h
  rw [eqLin_sat_iff] at hxor
  simp only [eval_xor, WWord.eval_lin, eval_const] at hxor
  rw [andZero_sat_iff] at hab hbc hac
  simp only [WWord.eval_lin] at hab hbc hac
  exact strictOneHot3_of_rows
    (boolRow_sound m0.idx w hb0) (boolRow_sound m1.idx w hb1) (boolRow_sound m2.idx w hb2)
    hxor hab hbc hac

/-- Mask-gated constant equality: when `mask = allOnes`, forces `x = c`. -/
def assertGatedEqConstW (mask x : WWord) (c : BitVec 64) : SlabM Unit :=
  emitRow ⟨mask.lin, x.lin.xor (SlabLin.const c), SlabLin.zero⟩

@[simp] theorem assertGatedEqConstW_pubIoRev (mask x : WWord) (c : BitVec 64) (s : SlabSt) :
    ((assertGatedEqConstW mask x c).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertGatedEqConstW_sound (w : Nat → BitVec 64) (mask x : WWord) (c : BitVec 64) :
    SlabSound w (assertGatedEqConstW mask x c)
      (fun _ => mask.val w = BitVec.allOnes 64 → x.val w = c) := by
  refine (emitRow_sound w _).weaken fun _ h hm => ?_
  rw [andZero_sat_iff, eval_xor, eval_const, WWord.eval_lin, WWord.eval_lin,
    hm, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h
  exact h

/-- Complement-gated zero word: when `mask = 0`, forces `x = 0`. -/
def assertZeroWhenMaskZeroW (mask x : WWord) : SlabM Unit :=
  emitRow ⟨mask.lin.not, x.lin, SlabLin.zero⟩

@[simp] theorem assertZeroWhenMaskZeroW_pubIoRev (mask x : WWord) (s : SlabSt) :
    ((assertZeroWhenMaskZeroW mask x).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertZeroWhenMaskZeroW_sound (w : Nat → BitVec 64) (mask x : WWord) :
    SlabSound w (assertZeroWhenMaskZeroW mask x)
      (fun _ => mask.val w = 0#64 → x.val w = 0#64) := by
  refine (emitRow_sound w _).weaken fun _ h hm => ?_
  rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin, hm,
    BitVec.not_zero, BitVec.allOnes_and] at h
  exact h

/-- Constrain a 4-word vector `v` to be non-zero (`v.vals w ≠ [0, 0, 0, 0]`, 10 priv words, 11 rows). -/
def assertNonZeroVec4 (v : WVec 4) : SlabM Unit := do
  let w0 := v.words[0]'(by rw [v.len_eq]; decide)
  let w1 := v.words[1]'(by rw [v.len_eq]; decide)
  let w2 := v.words[2]'(by rw [v.len_eq]; decide)
  let w3 := v.words[3]'(by rw [v.len_eq]; decide)
  let m0 ← isNonZeroMaskW w0
  let m1 ← isNonZeroMaskW w1
  let m2 ← isNonZeroMaskW w2
  let m3 ← isNonZeroMaskW w3
  let z01 ← allocPrivWord
  let z23 ← allocPrivWord
  emitRows
    [ ⟨m0.lin.not, m1.lin.not, z01.lin⟩
    , ⟨m2.lin.not, m3.lin.not, z23.lin⟩
    , ⟨z01.lin, z23.lin, SlabLin.zero⟩ ]

@[simp] theorem assertNonZeroVec4_pubIoRev (v : WVec 4) (s : SlabSt) :
    ((assertNonZeroVec4 v).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertNonZeroVec4_sound (w : Nat → BitVec 64) (v : WVec 4) :
    SlabSound w (assertNonZeroVec4 v) (fun _ => v.vals w ≠ List.replicate 4 0#64) := by
  rcases v with ⟨ws, hlen⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · unfold assertNonZeroVec4
    dsimp only
    apply (isNonZeroMaskW_sound w w0).step; intro m0 hm0
    apply (isNonZeroMaskW_sound w w1).step; intro m1 hm1
    apply (isNonZeroMaskW_sound w w2).step; intro m2 hm2
    apply (isNonZeroMaskW_sound w w3).step; intro m3 hm3
    apply (allocPrivWord_sound w).step; intro z01 _
    apply (allocPrivWord_sound w).step; intro z23 _
    refine (emitRows_sound w _).weaken fun _ h hzero => ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
    obtain ⟨h01, h23, h0123⟩ := h
    simp only [WVec.vals, List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero,
      List.cons.injEq, and_true] at hzero
    obtain ⟨hw0, hw1, hw2, hw3⟩ := hzero
    rw [hw0] at hm0; rw [hw1] at hm1; rw [hw2] at hm2; rw [hw3] at hm3
    simp only [↓reduceIte] at hm0 hm1 hm2 hm3
    unfold SlabAndRow.Sat at h01 h23
    simp only [eval_not, WWord.eval_lin, hm0, hm1, hm2, hm3, BitVec.not_zero,
      BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at h01 h23
    rw [andZero_sat_iff, WWord.eval_lin, WWord.eval_lin, ← h01, ← h23, BitVec.allOnes_and] at h0123
    exact absurd h0123 (by decide)
  · simp at hlen

/-- Mask-gated `≤`: when `mask = allOnes`, enforces `(a.val w).toNat ≤ (b.val w).toNat`
(1 carry word, 2 AND rows). -/
def assertGatedLeW (mask a b : WWord) : SlabM Unit := do
  let c ← allocPrivWord
  emitRows [carryRow b.lin a.lin.not (SlabLin.const 1#64) c.idx,
            topBitRow (.sel mask.idx) c.idx 1#64]

@[simp] theorem assertGatedLeW_pubIoRev (mask a b : WWord) (s : SlabSt) :
    ((assertGatedLeW mask a b).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertGatedLeW_sound (w : Nat → BitVec 64) (mask a b : WWord) :
    SlabSound w (assertGatedLeW mask a b)
      (fun _ => mask.val w = BitVec.allOnes 64 → (a.val w).toNat ≤ (b.val w).toNat) := by
  unfold assertGatedLeW
  apply (allocPrivWord_sound w).step; intro c _
  refine (emitRows_sound w _).weaken fun _ h hm => ?_
  have hAtom := Atom.compile_sound (.sel mask.idx) c.idx (.le (.word a.idx) (.word b.idx)) [] w h
    (by simp [Atom.compile]) hm
  simpa [Atom.Holds, Op.val, Op.lin, eval_word, WWord.val] using hAtom

/-- Elementwise mask-selected `WVec` multiplexer (`t` when `mask = allOnes`, `f` when `mask = 0`). -/
def selectMaskVec {n : Nat} (mask : WWord) (t f : WVec n) : SlabM (WVec n) := do
  let dst ← allocPrivVec n
  emitRows (((t.words.zip f.words).zip dst.words).map fun ((tw, fw), dw) =>
    ⟨mask.lin, tw.lin.xor fw.lin, dw.lin.xor fw.lin⟩)
  return dst

@[simp] theorem selectMaskVec_pubIoRev {n : Nat} (mask : WWord) (t f : WVec n) (s : SlabSt) :
    ((selectMaskVec mask t f).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem list_mux_sat (w : Nat → BitVec 64) (mask : WWord) :
    ∀ (ts fs ds : List WWord), ts.length = fs.length → fs.length = ds.length →
      (∀ r ∈ (((ts.zip fs).zip ds).map fun ((tw, fw), dw) =>
        (⟨mask.lin, tw.lin.xor fw.lin, dw.lin.xor fw.lin⟩ : SlabAndRow)), r.Sat w) →
      (mask.val w = BitVec.allOnes 64 → ds.map (fun x => x.val w) = ts.map (fun x => x.val w)) ∧
      (mask.val w = 0#64 → ds.map (fun x => x.val w) = fs.map (fun x => x.val w))
  | [], [], [], _, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | t :: ts, f :: fs, d :: ds, h1, h2, hsat => by
    simp only [List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at hsat
    have hhead := hsat.1
    have hrest := list_mux_sat w mask ts fs ds (Nat.succ.inj h1) (Nat.succ.inj h2) hsat.2
    unfold SlabAndRow.Sat at hhead
    simp only [eval_xor, WWord.eval_lin] at hhead
    refine ⟨fun hm1 => ?_, fun hm0 => ?_⟩
    · rw [hm1, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hhead
      have hd : d.val w = t.val w := by
        apply BitVec.eq_of_getLsbD_eq; intro i _
        have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) hhead
        simp only [BitVec.getLsbD_xor] at hb
        cases ht : (t.val w).getLsbD i <;> cases hf : (f.val w).getLsbD i <;>
          cases hd' : (d.val w).getLsbD i <;> simp_all
      simp [hd, hrest.1 hm1]
    · rw [hm0, BitVec.zero_and, BitVec.zero_xor, BitVec.xor_eq_zero_iff] at hhead
      simp [hhead, hrest.2 hm0]
  | [], _ :: _, _, h1, _, _ => nomatch h1
  | _ :: _, [], _, h1, _, _ => nomatch h1
  | _ :: _, _ :: _, [], _, h2, _ => nomatch h2
  | [], [], _ :: _, _, h2, _ => nomatch h2

theorem selectMaskVec_sound (w : Nat → BitVec 64) {n : Nat} (mask : WWord) (t f : WVec n) :
    SlabSound w (selectMaskVec mask t f)
      (fun dst =>
        (mask.val w = BitVec.allOnes 64 → dst.vals w = t.vals w) ∧
        (mask.val w = 0#64 → dst.vals w = f.vals w)) := by
  unfold selectMaskVec
  apply (allocPrivVec_sound w n).step; intro dst _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  exact list_mux_sat w mask t.words f.words dst.words
    (t.len_eq.trans f.len_eq.symm) (f.len_eq.trans dst.len_eq.symm) hrows

/-- Elementwise mask-AND vector (`a` when `mask = allOnes`, `0` when `mask = 0`). -/
def maskVec {n : Nat} (mask : WWord) (a : WVec n) : SlabM (WVec n) := do
  let dst ← allocPrivVec n
  emitRows ((a.words.zip dst.words).map fun (aw, dw) => ⟨mask.lin, aw.lin, dw.lin⟩)
  return dst

@[simp] theorem maskVec_pubIoRev {n : Nat} (mask : WWord) (a : WVec n) (s : SlabSt) :
    ((maskVec mask a).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem list_mask_sat (w : Nat → BitVec 64) (mask : WWord) :
    ∀ (xs ds : List WWord), xs.length = ds.length →
      (∀ r ∈ ((xs.zip ds).map fun (aw, dw) => (⟨mask.lin, aw.lin, dw.lin⟩ : SlabAndRow)), r.Sat w) →
      (mask.val w = BitVec.allOnes 64 → ds.map (fun x => x.val w) = xs.map (fun x => x.val w)) ∧
      (mask.val w = 0#64 → ds.map (fun x => x.val w) = List.replicate ds.length 0#64)
  | [], [], _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: xs, d :: ds, hlen, hsat => by
    simp only [List.zip_cons_cons, List.map_cons, List.forall_mem_cons] at hsat
    have hhead := hsat.1
    have hrest := list_mask_sat w mask xs ds (Nat.succ.inj hlen) hsat.2
    unfold SlabAndRow.Sat at hhead
    simp only [WWord.eval_lin] at hhead
    refine ⟨fun hm1 => ?_, fun hm0 => ?_⟩
    · rw [hm1, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at hhead
      simp [hhead.symm, hrest.1 hm1]
    · rw [hm0, BitVec.zero_and, BitVec.zero_xor] at hhead
      simp [hhead, List.replicate_succ, hrest.2 hm0]
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

theorem maskVec_sound (w : Nat → BitVec 64) {n : Nat} (mask : WWord) (a : WVec n) :
    SlabSound w (maskVec mask a)
      (fun dst =>
        (mask.val w = BitVec.allOnes 64 → dst.vals w = a.vals w) ∧
        (mask.val w = 0#64 → dst.vals w = List.replicate n 0#64)) := by
  unfold maskVec
  apply (allocPrivVec_sound w n).step; intro dst _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  have h := list_mask_sat w mask a.words dst.words (a.len_eq.trans dst.len_eq.symm) hrows
  refine ⟨h.1, fun hm0 => ?_⟩
  simpa [WVec.vals, dst.len_eq] using h.2 hm0

/-! ## 3. Public Statement (`50` Words) & Validated Transition Witness -/

/-- Public statement handles of the unified `coReceiptFillCircuit` (`50` `u64` words, aligned with
`dreggference_wire::coreceipt_flash::CoReceiptFillPublic`). -/
structure CoReceiptFillPubWires where
  poolRoot            : WVec 4
  poolScope           : WVec 4
  nf                  : WVec 4
  appTag              : WVec 4
  sellMint            : WVec 4
  actionMode          : WWord
  remSellBefore       : WWord
  outAmount           : WWord
  remainderOrRefundCm : WVec 4
  busSchema           : WWord
  buyMint             : WVec 4
  minBuyReq           : WWord
  buyDelivered        : WWord
  receivePrecommit    : WVec 4
  buyProceedsCm       : WVec 4
  busPortCommit       : WVec 4
  binding             : WVec 4

/-- Evaluate all `50` public statement words in wire order. -/
def CoReceiptFillPubWires.toPubIo (p : CoReceiptFillPubWires) (w : Nat → BitVec 64) :
    List (BitVec 64) :=
  p.poolRoot.vals w ++ p.poolScope.vals w ++ p.nf.vals w ++ p.appTag.vals w ++
    p.sellMint.vals w ++ [p.actionMode.val w, p.remSellBefore.val w, p.outAmount.val w] ++
    p.remainderOrRefundCm.vals w ++ [p.busSchema.val w] ++ p.buyMint.vals w ++
    [p.minBuyReq.val w, p.buyDelivered.val w] ++
    p.receivePrecommit.vals w ++ p.buyProceedsCm.vals w ++
    p.busPortCommit.vals w ++ p.binding.vals w

/-- Decoded validity witness of a unified `DRGPOOL5` `ShieldedCoReceipt` transition across
all three canonical action modes (`0 = Fill`, `1 = MakerCancel`, `2 = PostExpiryReclaim`). -/
structure ValidCoReceiptFill (d : Nat)
    (poolRoot poolScope nf appTag sellMint : List (BitVec 64))
    (actionMode remSellBefore outAmount : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit : List (BitVec 64)) : Type where
  makerOwnerRoot : List (BitVec 64)
  skSpend        : List (BitVec 64)
  guardRoot      : List (BitVec 64)
  saltIn         : List (BitVec 64)
  leafIdx        : BitVec 64
  fillSecret     : List (BitVec 64)
  remAfter       : BitVec 64
  refundSalt     : List (BitVec 64)
  hasBusLink     : Bool
  busSalt        : List (BitVec 64)
  hmaker         : makerOwnerRoot.length = 4
  hsk            : skSpend.length = 4
  hguard         : guardRoot.length = 4
  hsaltIn        : saltIn.length = 3
  hfillSec       : fillSecret.length = 4
  hrefSalt       : refundSalt.length = 3
  hbusSalt       : busSalt.length = 4
  hmode          : actionMode = 0#64 ∨ actionMode = 1#64 ∨ actionMode = 2#64
  happNonZero    : appTag ≠ List.replicate 4 0#64
  hleafBound     : leafIdx.toNat < 4 ^ d
  hremBeforePos  : 0 < remSellBefore.toNat
  hconserve      : outAmount.toNat + remAfter.toNat = remSellBefore.toNat
  hfillOutPos    : actionMode = 0#64 → 0 < outAmount.toNat
  hmember        : QuadMemberAt d poolRoot
    (note5Commit sellMint remSellBefore
      (coReceiptNoteOwnerRoot (coReceiptFillKey appTag fillSecret) makerOwnerRoot)
      appTag saltIn)
    leafIdx.toNat
  hnf            : nf = note5Nullifier (coReceiptFillKey appTag fillSecret)
    (note5Commit sellMint remSellBefore
      (coReceiptNoteOwnerRoot (coReceiptFillKey appTag fillSecret) makerOwnerRoot)
      appTag saltIn)
    leafIdx poolScope
  hownerAuth     : actionMode ≠ 0#64 → makerOwnerRoot = ownerRoot5 (pkPrf5 skSpend) guardRoot
  hfillRemPos    : actionMode = 0#64 → remAfter ≠ 0#64 →
    remainderOrRefundCm = note5Commit sellMint remAfter
      (coReceiptNoteOwnerRoot (coReceiptFillKey appTag fillSecret) makerOwnerRoot)
      appTag (remSalt5 nf remAfter)
  hownerRefPos   : actionMode ≠ 0#64 → remAfter ≠ 0#64 →
    remainderOrRefundCm = note5Commit sellMint remAfter
      makerOwnerRoot (List.replicate 4 0#64) refundSalt
  hremZero       : remAfter = 0#64 → remainderOrRefundCm = List.replicate 4 0#64
  hfillBuyMin    : actionMode = 0#64 → minBuyReq.toNat ≤ buyDelivered.toNat
  hfillProceeds  : actionMode = 0#64 →
    buyProceedsCm = note5Commit buyMint buyDelivered
      receivePrecommit (List.replicate 4 0#64)
      (proceedsSalt5 (coReceiptFillKey appTag fillSecret) nf)
  hownerZeroFillFields : actionMode ≠ 0#64 →
    buyProceedsCm = List.replicate 4 0#64 ∧
    buyMint = List.replicate 4 0#64 ∧
    receivePrecommit = List.replicate 4 0#64 ∧
    busSchema = 0#64 ∧ minBuyReq = 0#64 ∧ buyDelivered = 0#64 ∧
    hasBusLink = false
  hbusOn         : hasBusLink = true →
    actionMode = 0#64 ∧
    busPortCommit = coReceiptBusCommit busSchema
      (coReceiptBusWords sellMint buyMint outAmount minBuyReq) busSalt
  hbusOff        : hasBusLink = false → busPortCommit = List.replicate 4 0#64

/-! ## 4. Zero-Magic-Offset `SlabM` Circuit Construction -/

/-- Allocate the `50`-word public statement of `coReceiptFillCircuit`. -/
def allocCoReceiptFillPub : SlabM CoReceiptFillPubWires := do
  let poolRoot            ← allocPubVec 4
  let poolScope           ← allocPubVec 4
  let nf                  ← allocPubVec 4
  let appTag              ← allocPubVec 4
  let sellMint            ← allocPubVec 4
  let actionMode          ← allocPubWord
  let remSellBefore       ← allocPubWord
  let outAmount           ← allocPubWord
  let remainderOrRefundCm ← allocPubVec 4
  let busSchema           ← allocPubWord
  let buyMint             ← allocPubVec 4
  let minBuyReq           ← allocPubWord
  let buyDelivered        ← allocPubWord
  let receivePrecommit    ← allocPubVec 4
  let buyProceedsCm       ← allocPubVec 4
  let busPortCommit       ← allocPubVec 4
  let binding             ← allocPubVec 4
  return { poolRoot, poolScope, nf, appTag, sellMint, actionMode, remSellBefore, outAmount,
           remainderOrRefundCm, busSchema, buyMint, minBuyReq, buyDelivered,
           receivePrecommit, buyProceedsCm, busPortCommit, binding }

/-- One 4-ary `TurboSHAKE256` Merkle climb step in `SlabM` (zero word-offset arithmetic). -/
def quadMerkleStepW (leafIdx : WWord) (t : Nat) (cur : WVec 4) : SlabM (WVec 4) := do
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
  turboShake1BlockW nodeTag (c0 ++w c1 ++w c2 ++w c3) poolDomain

@[simp] theorem quadMerkleStepW_pubIoRev (leafIdx : WWord) (t : Nat) (cur : WVec 4) (s : SlabSt) :
    ((quadMerkleStepW leafIdx t cur).run s).2.pubIoRev = s.pubIoRev := by
  simp [quadMerkleStepW]

/-- A Merkle step allocates its four masks, four children and the node hash's `325` words. -/
theorem quadMerkleStepW_adv (leafIdx : WWord) (t : Nat) (cur : WVec 4) :
    PanZk.Authmesh.Pool5Spend.SlabAt.Adv (quadMerkleStepW leafIdx t cur) 345 :=
  fun _ => rfl

/-- Private body of the unified `coReceiptFillCircuit` at 4-ary tree depth `d`. -/
def coReceiptFillBody (d : Nat) (pub : CoReceiptFillPubWires) : SlabM CoReceiptFillPubWires := do
  -- 1. Allocate private primary witness handles (37 words, zero magic indices):
  let isFill         ← allocPrivWord
  let isCancel       ← allocPrivWord
  let isReclaim      ← allocPrivWord
  let isOwnerMask    ← allocPrivWord
  let makerOwnerRoot ← allocPrivVec 4
  let skSpend        ← allocPrivVec 4
  let guardRoot      ← allocPrivVec 4
  let saltIn         ← allocPrivVec 3
  let leafIdx        ← allocPrivWord
  let fillSecret     ← allocPrivVec 4
  let remAfter       ← allocPrivWord
  let refundSalt     ← allocPrivVec 3
  let zeroAppTag     ← allocPrivVec 4
  let hasBusMask     ← allocPrivWord
  let busSalt        ← allocPrivVec 4
  -- 2. Strict actionMode ∈ {0, 1, 2}, non-zero appTag (1-Note-1-Nullifier Law), zero tag constant:
  assertStrictOneHot3 isFill isCancel isReclaim
  emitRow (SlabAndRow.eqLin isOwnerMask.lin (isCancel.lin.xor isReclaim.lin))
  assertGatedEqConstW isFill pub.actionMode 0#64
  assertGatedEqConstW isCancel pub.actionMode 1#64
  assertGatedEqConstW isReclaim pub.actionMode 2#64
  assertNonZeroVec4 pub.appTag
  assertZeroVec zeroAppTag
  -- 3. Order FillKey, bound CoReceipt noteOwnerRoot, 135 B cmIn, and canonical 111 B nullifier:
  let fillKey ← turboShake1BlockW fillKeyTag (pub.appTag ++w fillSecret) poolDomain
  let noteOwnerRoot ← turboShake1BlockW coReceiptOwnerTag (fillKey ++w makerOwnerRoot) poolDomain
  let cmIn ← turboShake1BlockW note5Tag
    (pub.sellMint ++w WVec.ofSingle pub.remSellBefore ++w noteOwnerRoot ++w pub.appTag ++w saltIn)
    poolDomain
  let nfCalc ← turboShake1BlockW nf5Tag
    (fillKey ++w cmIn ++w WVec.ofSingle leafIdx ++w pub.poolScope)
    poolDomain
  assertEqVec pub.nf nfCalc
  -- 4. Depth-`d` 4-ary DRGPOOL5 Merkle path authenticated at exact `leafIdx`:
  assertShiftRightZeroW leafIdx (2 * d)
  let calcRoot ← foldRangeM d cmIn (fun t cur => quadMerkleStepW leafIdx t cur)
  assertEqVec pub.poolRoot calcRoot
  -- 5. Maker `sk_spend` two-branch authorization for Cancel/Reclaim (`actionMode ∈ {1, 2}`):
  let pkPrf ← turboShake1BlockW pk5Tag skSpend poolDomain
  let derivedMakerOwner ← turboShake1BlockW own5Tag (pkPrf ++w guardRoot) poolDomain
  assertGatedEqVec isOwnerMask makerOwnerRoot derivedMakerOwner
  -- 6. Overflow-free conservation (`outAmount + remAfter = remSellBefore`, `outAmount > 0` in Fill),
  --    deterministic in-circuit remainder salt, and muxed RemainderCoReceiptNote / RefundNote:
  assertNonZeroW pub.remSellBefore
  let nzOutMask ← isNonZeroMaskW pub.outAmount
  emitRow ⟨isFill.lin, nzOutMask.lin.not, SlabLin.zero⟩
  assertAddNoOverflowW pub.outAmount remAfter pub.remSellBefore
  let hasRemMask ← isNonZeroMaskW remAfter
  let remSaltFull ← turboShake1BlockW remSaltTag (pub.nf ++w WVec.ofSingle remAfter) poolDomain
  let remSaltDet : WVec 3 := ⟨remSaltFull.words.take 3, by simp [remSaltFull.len_eq]⟩
  let outOwner ← selectMaskVec isFill noteOwnerRoot makerOwnerRoot
  let outTag   ← maskVec isFill pub.appTag
  let outSalt  ← selectMaskVec isFill remSaltDet refundSalt
  let remOrRefCmCalc ← turboShake1BlockW note5Tag
    (pub.sellMint ++w WVec.ofSingle remAfter ++w outOwner ++w outTag ++w outSalt)
    poolDomain
  assertGatedEqVec hasRemMask pub.remainderOrRefundCm remOrRefCmCalc
  assertZeroWhenMaskZeroVec hasRemMask pub.remainderOrRefundCm
  -- 7. Blinded `BuyProceedsNote` commitment (`minBuyReq ≤ buyDelivered`) under the deterministic
  --    in-circuit salt `proceedsSalt5 fillKey nf` (never a free prover input):
  assertGatedLeW isFill pub.minBuyReq pub.buyDelivered
  let prcsSaltFull ← turboShake1BlockW prcsSaltTag (fillKey ++w pub.nf) poolDomain
  let prcsSaltDet : WVec 3 := ⟨prcsSaltFull.words.take 3, by simp [prcsSaltFull.len_eq]⟩
  let buyProcCalc ← turboShake1BlockW note5Tag
    (pub.buyMint ++w WVec.ofSingle pub.buyDelivered ++w pub.receivePrecommit ++w
      zeroAppTag ++w prcsSaltDet)
    poolDomain
  assertGatedEqVec isFill pub.buyProceedsCm buyProcCalc
  assertZeroWhenMaskZeroVec isFill pub.buyProceedsCm
  assertZeroWhenMaskZeroVec isFill pub.buyMint
  assertZeroWhenMaskZeroVec isFill pub.receivePrecommit
  assertZeroWhenMaskZeroW isFill pub.busSchema
  assertZeroWhenMaskZeroW isFill pub.minBuyReq
  assertZeroWhenMaskZeroW isFill pub.buyDelivered
  -- 8. Optional salted `DRGLINK/BUS/v1` multi-ZKP bus-port commitment (all payload words PUBLIC!):
  assertBoolW hasBusMask
  emitRow ⟨isFill.lin.not, hasBusMask.lin, SlabLin.zero⟩
  let busCmCalc ← turboShake1BlockW busPortLinkTag
    (WVec.ofSingle pub.busSchema ++w pub.sellMint ++w pub.buyMint ++w
      WVec.ofSingle pub.outAmount ++w WVec.ofSingle pub.minBuyReq ++w busSalt)
    poolDomain
  assertGatedEqVec hasBusMask pub.busPortCommit busCmCalc
  assertZeroWhenMaskZeroVec hasBusMask pub.busPortCommit
  return pub

theorem coReceiptFillBody_pubIoRev (d : Nat) (pub : CoReceiptFillPubWires) (s : SlabSt) :
    ((coReceiptFillBody d pub).run s).2.pubIoRev = s.pubIoRev := by
  simp [coReceiptFillBody, foldRangeM_pubIoRev]

theorem coReceiptFillBody_fst (d : Nat) (pub : CoReceiptFillPubWires) (s : SlabSt) :
    ((coReceiptFillBody d pub).run s).1 = pub := by
  simp [coReceiptFillBody]

/-- Complete `SlabM` program for unified `DRGPOOL5` `ShieldedCoReceipt` Fill/Cancel/Reclaim. -/
def coReceiptFillM (d : Nat) : SlabM CoReceiptFillPubWires := do
  let pub ← allocCoReceiptFillPub
  coReceiptFillBody d pub

/-- Compiled `SlabCircuit` for unified `DRGPOOL5` `ShieldedCoReceipt` Fill/Cancel/Reclaim at depth `d`. -/
def coReceiptFillCircuit (d : Nat) : SlabCircuit :=
  SlabM.build (coReceiptFillM d)

/-! ## 5. Compositional `SlabM` Soundness Proofs (Zero Hardcoded Word Indices) -/

theorem allocCoReceiptFillPub_pubSound (w : Nat → BitVec 64) :
    SlabSoundPub w allocCoReceiptFillPub
      (fun p => p.toPubIo w) (fun _ => True) where
  pub_map s := by
    simp [allocCoReceiptFillPub, allocPubVec, allocPubWord, CoReceiptFillPubWires.toPubIo,
      WWord.val, List.append_assoc]
  sound := ⟨fun _ _ => trivial⟩

/-- Soundness of one 4-ary `SlabM` Merkle step: produces a `QuadStep` climbing from `cur` to `out`
whose 2-bit base-4 digit equals `((leafIdx.val w).toNat / 2 ^ (2 * t)) % 4`. -/
theorem quadMerkleStepW_sound (w : Nat → BitVec 64) (leafIdx : WWord) (t : Nat)
    (ht : 2 * t + 1 < 64) (cur : WVec 4) :
    SlabSound w (quadMerkleStepW leafIdx t cur)
      (fun out => ∃ s : QuadStep, StepWF s ∧
        out.vals w = climb s (cur.vals w) ∧
        ((leafIdx.val w).toNat / 2 ^ (2 * t)) % 4 = s.1) := by
  unfold quadMerkleStepW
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
  refine (turboShake1BlockW_sound w nodeTag (c0 ++w c1 ++w c2 ++w c3) poolDomain).weaken fun out hHash => ?_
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

/-- Inductive soundness of `d` levels of `quadMerkleStepW` via `SlabDsl.foldRangeM_sound`. -/
theorem quadMerkleClimbW_sound (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (leafIdx : WWord) (cmIn : WVec 4) :
    SlabSound w (foldRangeM d cmIn (fun t cur => quadMerkleStepW leafIdx t cur))
      (fun rootW => ∃ ps : List QuadStep,
        ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
        rootW.vals w = pathRoot ps (cmIn.vals w) ∧
        (leafIdx.val w).toNat % 2 ^ (2 * d) = pathIdx ps 0) := by
  refine foldRangeM_sound d cmIn (fun t cur => quadMerkleStepW leafIdx t cur)
    (fun t cur => ∃ ps : List QuadStep,
      ps.length = t ∧ (∀ s ∈ ps, StepWF s) ∧
      cur.vals w = pathRoot ps (cmIn.vals w) ∧
      (leafIdx.val w).toNat % 2 ^ (2 * t) = pathIdx ps 0)
    ⟨[], rfl, (fun _ h => nomatch h), rfl, by simp [pathIdx, Nat.mod_one]⟩
    (fun t cur ht ⟨ps, hlen, hwf, hcur, hmod⟩ => ?_)
  refine (quadMerkleStepW_sound w leafIdx t (by omega) cur).weaken fun next ⟨s, hs, hstep, hdig⟩ => ?_
  refine ⟨s :: ps, by simp [hlen], ?_, hstep.trans (congrArg (climb s) hcur), ?_⟩
  · intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact hs
    · exact hwf s' hs'
  · rw [pathIdx_cons_zero, hlen, four_pow_eq_two_pow, ← hmod, ← hdig]
    exact mod_next_four_pow (leafIdx.val w).toNat t

/-- The transition's openings `v` are the trace's own words from the body's first word `b`, in
the order `coReceiptFillBody` allocates them: `makerOwnerRoot` `b + 4 ..< b + 8`, `skSpend`
`b + 8 ..< b + 12`, `guardRoot` `b + 12 ..< b + 16`, `saltIn` `b + 16 ..< b + 19`, `leafIdx` `b + 19`,
`fillSecret` `b + 20 ..< b + 24`, `remAfter` `b + 24`, `refundSalt` `b + 25 ..< b + 28`, the bus mask
`b + 32` (all-ones exactly when the bus port is linked) and `busSalt` `b + 33 ..< b + 37`. The
consumed co-receipt commitment, its nullifier, the remainder or refund note and the bus
commitment are therefore functions of these trace words and the public statement. -/
def CoReceiptOpeningAt (w : Nat → BitVec 64) (b : Nat) {d : Nat}
    {poolRoot poolScope nf appTag sellMint : List (BitVec 64)}
    {actionMode remSellBefore outAmount : BitVec 64} {remainderOrRefundCm : List (BitVec 64)}
    {busSchema : BitVec 64} {buyMint : List (BitVec 64)} {minBuyReq buyDelivered : BitVec 64}
    {receivePrecommit buyProceedsCm busPortCommit : List (BitVec 64)}
    (v : ValidCoReceiptFill d poolRoot poolScope nf appTag sellMint actionMode remSellBefore
      outAmount remainderOrRefundCm busSchema buyMint minBuyReq buyDelivered receivePrecommit
      buyProceedsCm busPortCommit) : Prop :=
  v.makerOwnerRoot = wordsAt w (b + 4) 4 ∧ v.skSpend = wordsAt w (b + 8) 4 ∧
  v.guardRoot = wordsAt w (b + 12) 4 ∧ v.saltIn = wordsAt w (b + 16) 3 ∧ v.leafIdx = w (b + 19) ∧
  v.fillSecret = wordsAt w (b + 20) 4 ∧ v.remAfter = w (b + 24) ∧
  v.refundSalt = wordsAt w (b + 25) 3 ∧
  (v.hasBusLink = false → w (b + 32) = 0#64) ∧ (v.hasBusLink = true → w (b + 32) = BitVec.allOnes 64) ∧
  v.busSalt = wordsAt w (b + 33) 4

/-- Body soundness from the entry state `s`: a valid transition whose openings are the trace's own
words from `s.nextWord` (`CoReceiptOpeningAt`). -/
theorem coReceiptFillBody_soundAt (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64)
    (pub : CoReceiptFillPubWires) (s : SlabSt) :
    SlabSoundAt w s (coReceiptFillBody d pub)
      (fun out => out = pub ∧
        ∃ v : ValidCoReceiptFill d
          (pub.poolRoot.vals w) (pub.poolScope.vals w) (pub.nf.vals w)
          (pub.appTag.vals w) (pub.sellMint.vals w)
          (pub.actionMode.val w) (pub.remSellBefore.val w) (pub.outAmount.val w)
          (pub.remainderOrRefundCm.vals w)
          (pub.busSchema.val w) (pub.buyMint.vals w)
          (pub.minBuyReq.val w) (pub.buyDelivered.val w)
          (pub.receivePrecommit.vals w) (pub.buyProceedsCm.vals w)
          (pub.busPortCommit.vals w),
          CoReceiptOpeningAt w s.nextWord v) := by
  unfold coReceiptFillBody
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s) fun isFill s1 E1 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s1) fun isCancel s2 E2 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s2) fun isReclaim s3 E3 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s3) fun isOwnerMask s4 E4 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s4) fun makerOwnerRoot s5 E5 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s5) fun skSpend s6 E6 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s6) fun guardRoot s7 E7 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s7) fun saltIn s8 E8 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s8) fun leafIdx s9 E9 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s9) fun fillSecret s10 E10 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s10) fun remAfter s11 E11 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 3) s11) fun refundSalt s12 E12 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s12) fun zeroAppTag s13 E13 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivWord_sound w) s13) fun hasBusMask s14 E14 _ => ?_
  refine SlabSoundAt.bind (SlabSound.at (allocPrivVec_sound w 4) s14) fun busSalt s15 E15 _ => ?_
  obtain ⟨p1, m1⟩ := allocPrivWord_run E1
  obtain ⟨p2, m2⟩ := allocPrivWord_run E2
  obtain ⟨p3, m3⟩ := allocPrivWord_run E3
  obtain ⟨p4, m4⟩ := allocPrivWord_run E4
  obtain ⟨p5, m5⟩ := allocPrivVec_run w E5
  obtain ⟨p6, m6⟩ := allocPrivVec_run w E6
  obtain ⟨p7, m7⟩ := allocPrivVec_run w E7
  obtain ⟨p8, m8⟩ := allocPrivVec_run w E8
  obtain ⟨p9, m9⟩ := allocPrivWord_run E9
  obtain ⟨p10, m10⟩ := allocPrivVec_run w E10
  obtain ⟨p11, m11⟩ := allocPrivWord_run E11
  obtain ⟨p12, m12⟩ := allocPrivVec_run w E12
  obtain ⟨p13, m13⟩ := allocPrivVec_run w E13
  obtain ⟨p14, m14⟩ := allocPrivWord_run E14
  obtain ⟨p15, m15⟩ := allocPrivVec_run w E15
  have q_makerOwnerRoot : makerOwnerRoot.vals w = wordsAt w (s.nextWord + 4) 4 := by
    rw [p5, show s4.nextWord = s.nextWord + 4 by omega]
  have q_skSpend : skSpend.vals w = wordsAt w (s.nextWord + 8) 4 := by
    rw [p6, show s5.nextWord = s.nextWord + 8 by omega]
  have q_guardRoot : guardRoot.vals w = wordsAt w (s.nextWord + 12) 4 := by
    rw [p7, show s6.nextWord = s.nextWord + 12 by omega]
  have q_saltIn : saltIn.vals w = wordsAt w (s.nextWord + 16) 3 := by
    rw [p8, show s7.nextWord = s.nextWord + 16 by omega]
  have q_leafIdx : leafIdx.val w = w (s.nextWord + 19) := by
    rw [p9, show s8.nextWord = s.nextWord + 19 by omega]; rfl
  have q_fillSecret : fillSecret.vals w = wordsAt w (s.nextWord + 20) 4 := by
    rw [p10, show s9.nextWord = s.nextWord + 20 by omega]
  have q_remAfter : remAfter.val w = w (s.nextWord + 24) := by
    rw [p11, show s10.nextWord = s.nextWord + 24 by omega]; rfl
  have q_refundSalt : refundSalt.vals w = wordsAt w (s.nextWord + 25) 3 := by
    rw [p12, show s11.nextWord = s.nextWord + 25 by omega]
  have q_hasBusMask : hasBusMask.val w = w (s.nextWord + 32) := by
    rw [p14, show s13.nextWord = s.nextWord + 32 by omega]; rfl
  have q_busSalt : busSalt.vals w = wordsAt w (s.nextWord + 33) 4 := by
    rw [p15, show s14.nextWord = s.nextWord + 33 by omega]
  apply SlabSound.at
  apply (assertStrictOneHot3_sound w isFill isCancel isReclaim).step; intro _ hModes
  apply (emitRow_sound w _).step; intro _ hOwnMaskRow
  apply (assertGatedEqConstW_sound w isFill pub.actionMode 0#64).step; intro _ hM0
  apply (assertGatedEqConstW_sound w isCancel pub.actionMode 1#64).step; intro _ hM1
  apply (assertGatedEqConstW_sound w isReclaim pub.actionMode 2#64).step; intro _ hM2
  apply (assertNonZeroVec4_sound w pub.appTag).step; intro _ hAppNz
  apply (assertZeroVec_sound w zeroAppTag).step; intro _ hZeroTag
  apply (turboShake1BlockW_sound w fillKeyTag (pub.appTag ++w fillSecret) poolDomain).step
  intro fillKey hFillKey
  apply (turboShake1BlockW_sound w coReceiptOwnerTag (fillKey ++w makerOwnerRoot) poolDomain).step
  intro noteOwnerRoot hNoteOwn
  apply (turboShake1BlockW_sound w note5Tag
    (pub.sellMint ++w WVec.ofSingle pub.remSellBefore ++w noteOwnerRoot ++w pub.appTag ++w saltIn)
    poolDomain).step
  intro cmIn hCmIn
  apply (turboShake1BlockW_sound w nf5Tag
    (fillKey ++w cmIn ++w WVec.ofSingle leafIdx ++w pub.poolScope)
    poolDomain).step
  intro nfCalc hNfCalc
  apply (assertEqVec_sound w pub.nf nfCalc).step; intro _ hNfEq
  apply (assertShiftRightZeroW_sound w leafIdx (2 * d) hd).step; intro _ hLeafLt2d
  apply (quadMerkleClimbW_sound w d hd leafIdx cmIn).step
  intro calcRoot ⟨ps, hplen, hpwf, hpcur, hpmod⟩
  apply (assertEqVec_sound w pub.poolRoot calcRoot).step; intro _ hRootEq
  apply (turboShake1BlockW_sound w pk5Tag skSpend poolDomain).step; intro pkPrf hPk
  apply (turboShake1BlockW_sound w own5Tag (pkPrf ++w guardRoot) poolDomain).step
  intro derivedMakerOwner hDerOwn
  apply (assertGatedEqVec_sound w isOwnerMask makerOwnerRoot derivedMakerOwner).step
  intro _ hMakerAuth
  apply (assertNonZeroW_sound w pub.remSellBefore).step; intro _ hRemBeforeNz
  apply (isNonZeroMaskW_sound w pub.outAmount).step; intro nzOutMask hNzOut
  apply (emitRow_sound w _).step; intro _ hFillNzOutRow
  apply (assertAddNoOverflowW_sound w pub.outAmount remAfter pub.remSellBefore).step
  intro _ hConserve
  apply (isNonZeroMaskW_sound w remAfter).step; intro hasRemMask hHasRem
  apply (turboShake1BlockW_sound w remSaltTag (pub.nf ++w WVec.ofSingle remAfter) poolDomain).step
  intro remSaltFull hRemSaltFull
  let remSaltDet : WVec 3 := ⟨remSaltFull.words.take 3, by simp [remSaltFull.len_eq]⟩
  apply (selectMaskVec_sound w isFill noteOwnerRoot makerOwnerRoot).step
  intro outOwner ⟨hOutOwnFill, hOutOwnCancel⟩
  apply (maskVec_sound w isFill pub.appTag).step
  intro outTag ⟨hOutTagFill, hOutTagCancel⟩
  apply (selectMaskVec_sound w isFill remSaltDet refundSalt).step
  intro outSalt ⟨hOutSaltFill, hOutSaltCancel⟩
  apply (turboShake1BlockW_sound w note5Tag
    (pub.sellMint ++w WVec.ofSingle remAfter ++w outOwner ++w outTag ++w outSalt)
    poolDomain).step
  intro remOrRefCmCalc hRemOrRef
  apply (assertGatedEqVec_sound w hasRemMask pub.remainderOrRefundCm remOrRefCmCalc).step
  intro _ hRemOn
  apply (assertZeroWhenMaskZeroVec_sound w hasRemMask pub.remainderOrRefundCm).step
  intro _ hRemOff
  apply (assertGatedLeW_sound w isFill pub.minBuyReq pub.buyDelivered).step; intro _ hBuyLe
  apply (turboShake1BlockW_sound w prcsSaltTag (fillKey ++w pub.nf) poolDomain).step
  intro prcsSaltFull hPrcsSaltFull
  let prcsSaltDet : WVec 3 := ⟨prcsSaltFull.words.take 3, by simp [prcsSaltFull.len_eq]⟩
  apply (turboShake1BlockW_sound w note5Tag
    (pub.buyMint ++w WVec.ofSingle pub.buyDelivered ++w pub.receivePrecommit ++w
      zeroAppTag ++w prcsSaltDet)
    poolDomain).step
  intro buyProcCalc hBuyProc
  apply (assertGatedEqVec_sound w isFill pub.buyProceedsCm buyProcCalc).step; intro _ hProcOn
  apply (assertZeroWhenMaskZeroVec_sound w isFill pub.buyProceedsCm).step; intro _ hProcOff
  apply (assertZeroWhenMaskZeroVec_sound w isFill pub.buyMint).step; intro _ hBuyMintOff
  apply (assertZeroWhenMaskZeroVec_sound w isFill pub.receivePrecommit).step; intro _ hRcvOff
  apply (assertZeroWhenMaskZeroW_sound w isFill pub.busSchema).step; intro _ hSchemaOff
  apply (assertZeroWhenMaskZeroW_sound w isFill pub.minBuyReq).step; intro _ hMinBuyOff
  apply (assertZeroWhenMaskZeroW_sound w isFill pub.buyDelivered).step; intro _ hBuyDelOff
  apply (assertBoolW_sound w hasBusMask).step; intro _ hBusBool
  apply (emitRow_sound w _).step; intro _ hBusOnlyFillRow
  apply (turboShake1BlockW_sound w busPortLinkTag
    (WVec.ofSingle pub.busSchema ++w pub.sellMint ++w pub.buyMint ++w
      WVec.ofSingle pub.outAmount ++w WVec.ofSingle pub.minBuyReq ++w busSalt)
    poolDomain).step
  intro busCmCalc hBusCm
  apply (assertGatedEqVec_sound w hasBusMask pub.busPortCommit busCmCalc).step; intro _ hBusOn
  apply (assertZeroWhenMaskZeroVec_sound w hasBusMask pub.busPortCommit).step; intro _ hBusOff
  apply SlabSound.pure
  refine ⟨rfl, ?_⟩
  -- Basic mode classification facts:
  have hOwnMaskEq : isOwnerMask.val w = isCancel.val w ^^^ isReclaim.val w := by
    rw [eqLin_sat_iff, eval_xor, WWord.eval_lin, WWord.eval_lin, WWord.eval_lin] at hOwnMaskRow
    exact hOwnMaskRow
  have hModeTri : pub.actionMode.val w = 0#64 ∨ pub.actionMode.val w = 1#64 ∨ pub.actionMode.val w = 2#64 := by
    rcases hModes with ⟨hf, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hr⟩
    · exact Or.inl (hM0 hf)
    · exact Or.inr (Or.inl (hM1 hc))
    · exact Or.inr (Or.inr (hM2 hr))
  have hFillIff : pub.actionMode.val w = 0#64 → isFill.val w = BitVec.allOnes 64 := by
    intro h0
    rcases hModes with ⟨hf, _, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hr⟩
    · exact hf
    · exact absurd (h0.symm.trans (hM1 hc)) (by decide)
    · exact absurd (h0.symm.trans (hM2 hr)) (by decide)
  have hOwnerIff : pub.actionMode.val w ≠ 0#64 →
      isFill.val w = 0#64 ∧ isOwnerMask.val w = BitVec.allOnes 64 := by
    intro hne
    rcases hModes with ⟨hf, _, _⟩ | ⟨hf, hc, hr⟩ | ⟨hf, hc, hr⟩
    · exact absurd (hM0 hf) hne
    · refine ⟨hf, ?_⟩; rw [hOwnMaskEq, hc, hr, BitVec.xor_zero]
    · refine ⟨hf, ?_⟩; rw [hOwnMaskEq, hc, hr, BitVec.zero_xor]
  -- Core cryptographic equalities:
  have hFkEq : fillKey.vals w = coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, coReceiptFillKey] using hFillKey
  have hNoteOwnEq : noteOwnerRoot.vals w =
      coReceiptNoteOwnerRoot (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
        (makerOwnerRoot.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, coReceiptNoteOwnerRoot, hFkEq] using hNoteOwn
  have hCmInEq : cmIn.vals w = note5Commit (pub.sellMint.vals w) (pub.remSellBefore.val w)
      (coReceiptNoteOwnerRoot (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
        (makerOwnerRoot.vals w))
      (pub.appTag.vals w) (saltIn.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hNoteOwnEq,
      List.append_assoc] using hCmIn
  have hNfFull : pub.nf.vals w = note5Nullifier
      (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
      (note5Commit (pub.sellMint.vals w) (pub.remSellBefore.val w)
        (coReceiptNoteOwnerRoot (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
          (makerOwnerRoot.vals w))
        (pub.appTag.vals w) (saltIn.vals w))
      (leafIdx.val w) (pub.poolScope.vals w) := by
    rw [hNfEq, hNfCalc, turboShake1Block32_eq_hash32Lo]
    simp [note5Nullifier, hFkEq, hCmInEq, List.append_assoc]
  have hLeafLt4d : (leafIdx.val w).toNat < 4 ^ d := by
    rw [four_pow_eq_two_pow]; exact hLeafLt2d
  have hRemBeforePos : 0 < (pub.remSellBefore.val w).toNat := by
    rcases Nat.eq_zero_or_pos (pub.remSellBefore.val w).toNat with h0 | hpos
    · exact absurd (BitVec.eq_of_toNat_eq h0) hRemBeforeNz
    · exact hpos
  have hFillOutPos : pub.actionMode.val w = 0#64 → 0 < (pub.outAmount.val w).toNat := by
    intro h0
    have hf := hFillIff h0
    rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin, hf, BitVec.allOnes_and] at hFillNzOutRow
    have hne : pub.outAmount.val w ≠ 0#64 := by
      intro hz
      simp only [hz, ↓reduceIte] at hNzOut
      rw [hNzOut, BitVec.not_zero] at hFillNzOutRow
      exact absurd hFillNzOutRow (by decide)
    rcases Nat.eq_zero_or_pos (pub.outAmount.val w).toNat with h0' | hpos
    · exact absurd (BitVec.eq_of_toNat_eq h0') hne
    · exact hpos
  have hMem : QuadMemberAt d (pub.poolRoot.vals w)
      (note5Commit (pub.sellMint.vals w) (pub.remSellBefore.val w)
        (coReceiptNoteOwnerRoot (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
          (makerOwnerRoot.vals w))
        (pub.appTag.vals w) (saltIn.vals w))
      (leafIdx.val w).toNat := by
    refine ⟨ps, hplen, hpwf, ?_, ?_⟩
    · rw [← hCmInEq, ← hpcur, hRootEq]
    · rw [← hpmod, Nat.mod_eq_of_lt hLeafLt2d]
  have hOwnerAuth : pub.actionMode.val w ≠ 0#64 →
      makerOwnerRoot.vals w = ownerRoot5 (pkPrf5 (skSpend.vals w)) (guardRoot.vals w) := by
    intro hne
    have hm := (hOwnerIff hne).2
    have hpkEq : pkPrf.vals w = pkPrf5 (skSpend.vals w) := by
      simpa [turboShake1Block32_eq_hash32Lo, pkPrf5] using hPk
    rw [hMakerAuth hm]
    simpa [turboShake1Block32_eq_hash32Lo, ownerRoot5, hpkEq] using hDerOwn
  have hRemSaltDetEq : remSaltDet.vals w = remSalt5 (pub.nf.vals w) (remAfter.val w) := by
    have ht : remSaltDet.vals w = (remSaltFull.vals w).take 3 := by
      simp [remSaltDet, WVec.vals, List.map_take]
    rw [ht, hRemSaltFull, turboShake1Block32_eq_hash32Lo]
    simp [remSalt5]
  have hFillRemPos : pub.actionMode.val w = 0#64 → remAfter.val w ≠ 0#64 →
      pub.remainderOrRefundCm.vals w = note5Commit (pub.sellMint.vals w) (remAfter.val w)
        (coReceiptNoteOwnerRoot (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
          (makerOwnerRoot.vals w))
        (pub.appTag.vals w) (remSalt5 (pub.nf.vals w) (remAfter.val w)) := by
    intro h0 hnz
    have hf := hFillIff h0
    have hMask1 : hasRemMask.val w = BitVec.allOnes 64 := by simp [hHasRem, hnz]
    rw [hRemOn hMask1]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words,
      hOutOwnFill hf, hOutTagFill hf, hOutSaltFill hf, hNoteOwnEq, hRemSaltDetEq,
      List.append_assoc] using hRemOrRef
  have hOwnerRefPos : pub.actionMode.val w ≠ 0#64 → remAfter.val w ≠ 0#64 →
      pub.remainderOrRefundCm.vals w = note5Commit (pub.sellMint.vals w) (remAfter.val w)
        (makerOwnerRoot.vals w) (List.replicate 4 0#64) (refundSalt.vals w) := by
    intro hne hnz
    have hf0 := (hOwnerIff hne).1
    have hMask1 : hasRemMask.val w = BitVec.allOnes 64 := by simp [hHasRem, hnz]
    rw [hRemOn hMask1]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words,
      hOutOwnCancel hf0, hOutTagCancel hf0, hOutSaltCancel hf0,
      List.append_assoc] using hRemOrRef
  have hRemZero : remAfter.val w = 0#64 → pub.remainderOrRefundCm.vals w = List.replicate 4 0#64 := by
    intro hz
    have hMask0 : hasRemMask.val w = 0#64 := by simp [hHasRem, hz]
    exact hRemOff hMask0
  have hFillBuyMin : pub.actionMode.val w = 0#64 →
      (pub.minBuyReq.val w).toNat ≤ (pub.buyDelivered.val w).toNat :=
    fun h0 => hBuyLe (hFillIff h0)
  have hPrcsSaltDetEq : prcsSaltDet.vals w =
      proceedsSalt5 (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w)) (pub.nf.vals w) := by
    have ht : prcsSaltDet.vals w = (prcsSaltFull.vals w).take 3 := by
      simp [prcsSaltDet, WVec.vals, List.map_take]
    rw [ht, hPrcsSaltFull, turboShake1Block32_eq_hash32Lo]
    simp [proceedsSalt5, hFkEq]
  have hFillProc : pub.actionMode.val w = 0#64 →
      pub.buyProceedsCm.vals w = note5Commit (pub.buyMint.vals w) (pub.buyDelivered.val w)
        (pub.receivePrecommit.vals w) (List.replicate 4 0#64)
        (proceedsSalt5 (coReceiptFillKey (pub.appTag.vals w) (fillSecret.vals w))
          (pub.nf.vals w)) := by
    intro h0
    rw [hProcOn (hFillIff h0)]
    simpa [turboShake1Block32_eq_hash32Lo, note5Commit, note5Words, hZeroTag, hPrcsSaltDetEq,
      List.append_assoc] using hBuyProc
  have hBusCmEq : busCmCalc.vals w = coReceiptBusCommit (pub.busSchema.val w)
      (coReceiptBusWords (pub.sellMint.vals w) (pub.buyMint.vals w)
        (pub.outAmount.val w) (pub.minBuyReq.val w))
      (busSalt.vals w) := by
    simpa [turboShake1Block32_eq_hash32Lo, coReceiptBusCommit, coReceiptBusWords,
      List.append_assoc] using hBusCm
  have hBusForcesFill : hasBusMask.val w = BitVec.allOnes 64 → pub.actionMode.val w = 0#64 := by
    intro hb1
    rw [andZero_sat_iff, eval_not, WWord.eval_lin, WWord.eval_lin, hb1, BitVec.and_allOnes] at hBusOnlyFillRow
    rcases hModes with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ | ⟨hf, _, _⟩
    · exact hM0 hf
    · rw [hf, BitVec.not_zero] at hBusOnlyFillRow; exact absurd hBusOnlyFillRow (by decide)
    · rw [hf, BitVec.not_zero] at hBusOnlyFillRow; exact absurd hBusOnlyFillRow (by decide)
  rcases hBusBool with hBus0 | hBus1
  · exact ⟨⟨makerOwnerRoot.vals w, skSpend.vals w, guardRoot.vals w, saltIn.vals w,
      leafIdx.val w, fillSecret.vals w, remAfter.val w, refundSalt.vals w,
      false, busSalt.vals w,
      makerOwnerRoot.vals_length w, skSpend.vals_length w, guardRoot.vals_length w,
      saltIn.vals_length w, fillSecret.vals_length w, refundSalt.vals_length w,
      busSalt.vals_length w,
      hModeTri, hAppNz, hLeafLt4d, hRemBeforePos, hConserve, hFillOutPos, hMem, hNfFull,
      hOwnerAuth, hFillRemPos, hOwnerRefPos, hRemZero, hFillBuyMin, hFillProc,
      (fun hne =>
        let hf0 := (hOwnerIff hne).1
        ⟨hProcOff hf0, hBuyMintOff hf0, hRcvOff hf0, hSchemaOff hf0, hMinBuyOff hf0,
          hBuyDelOff hf0, rfl⟩),
      (fun h => nomatch h), (fun _ => hBusOff hBus0)⟩,
      q_makerOwnerRoot, q_skSpend, q_guardRoot, q_saltIn, q_leafIdx, q_fillSecret, q_remAfter,
      q_refundSalt, fun _ => q_hasBusMask.symm.trans hBus0, fun h => Bool.noConfusion h, q_busSalt⟩
  · exact ⟨⟨makerOwnerRoot.vals w, skSpend.vals w, guardRoot.vals w, saltIn.vals w,
      leafIdx.val w, fillSecret.vals w, remAfter.val w, refundSalt.vals w,
      true, busSalt.vals w,
      makerOwnerRoot.vals_length w, skSpend.vals_length w, guardRoot.vals_length w,
      saltIn.vals_length w, fillSecret.vals_length w, refundSalt.vals_length w,
      busSalt.vals_length w,
      hModeTri, hAppNz, hLeafLt4d, hRemBeforePos, hConserve, hFillOutPos, hMem, hNfFull,
      hOwnerAuth, hFillRemPos, hOwnerRefPos, hRemZero, hFillBuyMin, hFillProc,
      (fun hne => absurd (hBusForcesFill hBus1) hne),
      (fun _ => ⟨hBusForcesFill hBus1, (hBusOn hBus1).trans hBusCmEq⟩),
      (fun h => nomatch h)⟩,
      q_makerOwnerRoot, q_skSpend, q_guardRoot, q_saltIn, q_leafIdx, q_fillSecret, q_remAfter,
      q_refundSalt, fun h => Bool.noConfusion h, fun _ => q_hasBusMask.symm.trans hBus1, q_busSalt⟩

/-- The public handles of `coReceiptFillM` and the state its body starts from (after the `50`
public words). -/
def crPub : CoReceiptFillPubWires := (allocCoReceiptFillPub.run SlabSt.empty).1

def crBodyEntry : SlabSt := (allocCoReceiptFillPub.run SlabSt.empty).2

theorem crBodyEntry_nextWord : crBodyEntry.nextWord = 50 := rfl

/-- The program's public words are the statement: `SlabSoundPub` with no private claim. -/
theorem coReceiptFillM_pubSound (w : Nat → BitVec 64) (d : Nat) :
    SlabSoundPub w (coReceiptFillM d) (fun out => out.toPubIo w) (fun _ => True) := by
  unfold coReceiptFillM
  exact (allocCoReceiptFillPub_pubSound w).then_priv
    (fun pub s => coReceiptFillBody_pubIoRev d pub s)
    (fun pub s => by rw [coReceiptFillBody_fst])
    (fun _ _ => ⟨fun _ _ => trivial⟩)

/-- The whole program from the empty state: a valid transition whose openings are the trace's
words from `50` (`CoReceiptOpeningAt`). -/
theorem coReceiptFillM_soundAt (w : Nat → BitVec 64) (d : Nat) (hd : 2 * d < 64) :
    SlabSoundAt w SlabSt.empty (coReceiptFillM d)
      (fun out => ∃ v : ValidCoReceiptFill d
        (out.poolRoot.vals w) (out.poolScope.vals w) (out.nf.vals w)
        (out.appTag.vals w) (out.sellMint.vals w)
        (out.actionMode.val w) (out.remSellBefore.val w) (out.outAmount.val w)
        (out.remainderOrRefundCm.vals w)
        (out.busSchema.val w) (out.buyMint.vals w)
        (out.minBuyReq.val w) (out.buyDelivered.val w)
        (out.receivePrecommit.vals w) (out.buyProceedsCm.vals w)
        (out.busPortCommit.vals w),
        CoReceiptOpeningAt w 50 v) := by
  unfold coReceiptFillM
  refine SlabSoundAt.bind (SlabSound.at (allocCoReceiptFillPub_pubSound w).sound SlabSt.empty)
    fun pub s e _ => ?_
  have hpub : pub = crPub := congrArg Prod.fst e
  have hs : s = crBodyEntry := congrArg Prod.snd e
  subst hpub hs
  intro hrows
  obtain ⟨hout, v, hv⟩ := coReceiptFillBody_soundAt w d hd crPub crBodyEntry hrows
  rw [hout]
  rw [crBodyEntry_nextWord] at hv
  exact ⟨v, hv⟩

/-- **Circuit Soundness (no hash assumption):**
Every satisfying trace of `coReceiptFillCircuit d` (`2 * d < 64`) yields a `ValidCoReceiptFill`
whose openings are the trace's own words from word `50` (`CoReceiptOpeningAt`): the maker owner
root at `54`, `skSpend` `58`, `guardRoot` `62`, the co-receipt salt `66`, `leafIdx` `69`,
`fillSecret` `70`, `remAfter` `74`, the refund salt `75`, the bus mask `82` and `busSalt` `83`. -/
theorem coReceiptFillCircuit_sat_implies_valid (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf appTag sellMint : List (BitVec 64))
    (actionMode remSellBefore outAmount : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf : nf.length = 4) (hApp : appTag.length = 4) (hSell : sellMint.length = 4)
    (hRemCm : remainderOrRefundCm.length = 4) (hBuy : buyMint.length = 4)
    (hRcv : receivePrecommit.length = 4) (hProc : buyProceedsCm.length = 4)
    (hBusCm : busPortCommit.length = 4) (_hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (coReceiptFillCircuit d).Sat
      (poolRoot ++ poolScope ++ nf ++ appTag ++ sellMint ++
        [actionMode, remSellBefore, outAmount] ++
        remainderOrRefundCm ++ [busSchema] ++ buyMint ++ [minBuyReq, buyDelivered] ++
        receivePrecommit ++ buyProceedsCm ++ busPortCommit ++ binding) w) :
    ∃ v : ValidCoReceiptFill d poolRoot poolScope nf appTag sellMint
      actionMode remSellBefore outAmount remainderOrRefundCm
      busSchema buyMint minBuyReq buyDelivered
      receivePrecommit buyProceedsCm busPortCommit,
      CoReceiptOpeningAt w 50 v := by
  obtain ⟨hio, -⟩ := SlabM.run_sound (coReceiptFillM_pubSound w d) hsat
  have hValid := SlabM.run_soundAt (coReceiptFillM_soundAt w d hd) hsat
  let out := ((coReceiptFillM d).run SlabSt.empty).1
  change _ = out.toPubIo w at hio
  unfold CoReceiptFillPubWires.toPubIo at hio
  obtain ⟨h13, _⟩ := List.append_inj hio
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm, hBuy, hRcv, hProc, hBusCm])
  obtain ⟨h12, eBusCm⟩ := List.append_inj h13
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm, hBuy, hRcv, hProc])
  obtain ⟨h11, eProc⟩ := List.append_inj h12
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm, hBuy, hRcv])
  obtain ⟨h10, eRcv⟩ := List.append_inj h11
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm, hBuy])
  obtain ⟨h9, eBuyPair⟩ := List.append_inj h10
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm, hBuy])
  obtain ⟨h8, eBuy⟩ := List.append_inj h9
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm])
  obtain ⟨h7, eSchema⟩ := List.append_inj h8
    (by simp [hRoot, hScope, hNf, hApp, hSell, hRemCm])
  obtain ⟨h6, eRemCm⟩ := List.append_inj h7
    (by simp [hRoot, hScope, hNf, hApp, hSell])
  obtain ⟨h5, eTri⟩ := List.append_inj h6
    (by simp [hRoot, hScope, hNf, hApp, hSell])
  obtain ⟨h4, eSell⟩ := List.append_inj h5
    (by simp [hRoot, hScope, hNf, hApp])
  obtain ⟨h3, eApp⟩ := List.append_inj h4
    (by simp [hRoot, hScope, hNf])
  obtain ⟨h2, eNf⟩ := List.append_inj h3
    (by simp [hRoot, hScope])
  obtain ⟨eRoot, eScope⟩ := List.append_inj h2 (by simp [hRoot])
  have eMode : actionMode = out.actionMode.val w := (List.cons.inj eTri).1
  have eRemBefore : remSellBefore = out.remSellBefore.val w := (List.cons.inj (List.cons.inj eTri).2).1
  have eOut : outAmount = out.outAmount.val w := (List.cons.inj (List.cons.inj (List.cons.inj eTri).2).2).1
  have eBusSch : busSchema = out.busSchema.val w := (List.cons.inj eSchema).1
  have eMinBuy : minBuyReq = out.minBuyReq.val w := (List.cons.inj eBuyPair).1
  have eBuyDel : buyDelivered = out.buyDelivered.val w := (List.cons.inj (List.cons.inj eBuyPair).2).1
  rw [eRoot, eScope, eNf, eApp, eSell, eMode, eRemBefore, eOut, eRemCm,
    eBusSch, eBuy, eMinBuy, eBuyDel, eRcv, eProc, eBusCm]
  exact hValid

/-- **`coReceiptFillCircuit_sound` (`DRGPOOL5` Pool Soundness):**
Against any `DRGPOOL5` pool `leaves` with root `pool5Root d leaves`, a satisfying trace of
`coReceiptFillCircuit d` yields an authentic Fill / MakerCancel / PostExpiryReclaim transition
whose openings are the trace's own words (`CoReceiptOpeningAt w 50`) and whose consumed
`ShieldedCoReceipt` commitment is `SlotResolved` at its own `leafIdx`: the slot holds that
commitment, or the commitment is the empty leaf, or a path from it reaches the root at its index
and every such path, the trace's own included, has two colliding calls among its `2 * d` node
calls. -/
theorem coReceiptFillCircuit_sound (d : Nat) (hd : 2 * d < 64) (leaves : Pool)
    (hleaves : ∀ j leaf, leaves j = some leaf → leaf.length = 4)
    (poolScope nf appTag sellMint : List (BitVec 64))
    (actionMode remSellBefore outAmount : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit binding : List (BitVec 64))
    (hScope : poolScope.length = 4) (hNf : nf.length = 4)
    (hApp : appTag.length = 4) (hSell : sellMint.length = 4)
    (hRemCm : remainderOrRefundCm.length = 4) (hBuy : buyMint.length = 4)
    (hRcv : receivePrecommit.length = 4) (hProc : buyProceedsCm.length = 4)
    (hBusCm : busPortCommit.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64)
    (hsat : (coReceiptFillCircuit d).Sat
      (pool5Root d leaves ++ poolScope ++ nf ++ appTag ++ sellMint ++
        [actionMode, remSellBefore, outAmount] ++
        remainderOrRefundCm ++ [busSchema] ++ buyMint ++ [minBuyReq, buyDelivered] ++
        receivePrecommit ++ buyProceedsCm ++ busPortCommit ++ binding) w) :
    ∃ (v : ValidCoReceiptFill d (pool5Root d leaves) poolScope nf appTag sellMint
        actionMode remSellBefore outAmount remainderOrRefundCm
        busSchema buyMint minBuyReq buyDelivered
        receivePrecommit buyProceedsCm busPortCommit),
      CoReceiptOpeningAt w 50 v ∧
      SlotResolved d leaves
        (note5Commit sellMint remSellBefore
          (coReceiptNoteOwnerRoot (coReceiptFillKey appTag v.fillSecret) v.makerOwnerRoot)
          appTag v.saltIn)
        v.leafIdx.toNat := by
  have hRootLen : (pool5Root d leaves).length = 4 :=
    treeNode_length (poolLeaf leaves) (poolLeaf_length leaves hleaves) d 0
  obtain ⟨v, hv⟩ := coReceiptFillCircuit_sat_implies_valid d hd
    (pool5Root d leaves) poolScope nf appTag sellMint
    actionMode remSellBefore outAmount remainderOrRefundCm
    busSchema buyMint minBuyReq buyDelivered
    receivePrecommit buyProceedsCm busPortCommit binding
    hRootLen hScope hNf hApp hSell hRemCm hBuy hRcv hProc hBusCm hBind w hsat
  exact ⟨v, hv, slotResolved_of_member d leaves hleaves rfl v.hmember⟩

/-! ## 6. Negative Falsifiability Teeth & 1-Note-1-Nullifier Uniqueness Across Fill vs Cancel -/

/-- **Negative Tooth (`tooth_overfill_unsat`):**
Overfilling or over-reclaiming (`outAmount > remSellBefore`) is **provably unsatisfiable** for any
action mode and any witness `w` (no 64-bit unsigned subtraction wraparound!). -/
theorem tooth_overfill_unsat (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf appTag sellMint : List (BitVec 64))
    (actionMode remSellBefore outAmount : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf : nf.length = 4) (hApp : appTag.length = 4) (hSell : sellMint.length = 4)
    (hRemCm : remainderOrRefundCm.length = 4) (hBuy : buyMint.length = 4)
    (hRcv : receivePrecommit.length = 4) (hProc : buyProceedsCm.length = 4)
    (hBusCm : busPortCommit.length = 4) (hBind : binding.length = 4)
    (hover : remSellBefore.toNat < outAmount.toNat)
    (w : Nat → BitVec 64) :
    ¬ (coReceiptFillCircuit d).Sat
      (poolRoot ++ poolScope ++ nf ++ appTag ++ sellMint ++
        [actionMode, remSellBefore, outAmount] ++
        remainderOrRefundCm ++ [busSchema] ++ buyMint ++ [minBuyReq, buyDelivered] ++
        receivePrecommit ++ buyProceedsCm ++ busPortCommit ++ binding) w := by
  intro hsat
  obtain ⟨v, -⟩ := coReceiptFillCircuit_sat_implies_valid d hd
    poolRoot poolScope nf appTag sellMint
    actionMode remSellBefore outAmount remainderOrRefundCm
    busSchema buyMint minBuyReq buyDelivered
    receivePrecommit buyProceedsCm busPortCommit binding
    hRoot hScope hNf hApp hSell hRemCm hBuy hRcv hProc hBusCm hBind w hsat
  have hcon := v.hconserve
  omega

/-- **Negative Tooth (`tooth_zero_fill_unsat`):**
A zero-value grief fill (`actionMode = 0`, `outAmount = 0#64`) is **provably unsatisfiable** for any
witness `w`. -/
theorem tooth_zero_fill_unsat (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf appTag sellMint : List (BitVec 64))
    (remSellBefore : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf : nf.length = 4) (hApp : appTag.length = 4) (hSell : sellMint.length = 4)
    (hRemCm : remainderOrRefundCm.length = 4) (hBuy : buyMint.length = 4)
    (hRcv : receivePrecommit.length = 4) (hProc : buyProceedsCm.length = 4)
    (hBusCm : busPortCommit.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (coReceiptFillCircuit d).Sat
      (poolRoot ++ poolScope ++ nf ++ appTag ++ sellMint ++
        [0#64, remSellBefore, 0#64] ++
        remainderOrRefundCm ++ [busSchema] ++ buyMint ++ [minBuyReq, buyDelivered] ++
        receivePrecommit ++ buyProceedsCm ++ busPortCommit ++ binding) w := by
  intro hsat
  obtain ⟨v, -⟩ := coReceiptFillCircuit_sat_implies_valid d hd
    poolRoot poolScope nf appTag sellMint
    0#64 remSellBefore 0#64 remainderOrRefundCm
    busSchema buyMint minBuyReq buyDelivered
    receivePrecommit buyProceedsCm busPortCommit binding
    hRoot hScope hNf hApp hSell hRemCm hBuy hRcv hProc hBusCm hBind w hsat
  have hpos := v.hfillOutPos rfl
  simp at hpos

/-- **Negative Tooth (`tooth_fill_standard_note_unsat`):**
A standard note (`appTag = [0, 0, 0, 0]`) can NEVER satisfy `coReceiptFillCircuit` under any action
mode (`0, 1, 2`), enforcing strict domain disjointness with `pool5SpendCircuit` / `pool5ConsolidateCircuit`. -/
theorem tooth_fill_standard_note_unsat (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf sellMint : List (BitVec 64))
    (actionMode remSellBefore outAmount : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf : nf.length = 4) (hSell : sellMint.length = 4)
    (hRemCm : remainderOrRefundCm.length = 4) (hBuy : buyMint.length = 4)
    (hRcv : receivePrecommit.length = 4) (hProc : buyProceedsCm.length = 4)
    (hBusCm : busPortCommit.length = 4) (hBind : binding.length = 4)
    (w : Nat → BitVec 64) :
    ¬ (coReceiptFillCircuit d).Sat
      (poolRoot ++ poolScope ++ nf ++ List.replicate 4 0#64 ++ sellMint ++
        [actionMode, remSellBefore, outAmount] ++
        remainderOrRefundCm ++ [busSchema] ++ buyMint ++ [minBuyReq, buyDelivered] ++
        receivePrecommit ++ buyProceedsCm ++ busPortCommit ++ binding) w := by
  intro hsat
  obtain ⟨v, -⟩ := coReceiptFillCircuit_sat_implies_valid d hd
    poolRoot poolScope nf (List.replicate 4 0#64) sellMint
    actionMode remSellBefore outAmount remainderOrRefundCm
    busSchema buyMint minBuyReq buyDelivered
    receivePrecommit buyProceedsCm busPortCommit binding
    hRoot hScope hNf rfl hSell hRemCm hBuy hRcv hProc hBusCm hBind w hsat
  exact v.happNonZero rfl

/-- **Negative Tooth (`tooth_fill_underpay_buy_unsat`):**
Underpaying a solver fill (`buyDelivered < minBuyReq` in `actionMode = 0`) is **provably
unsatisfiable** for any witness `w`. -/
theorem tooth_fill_underpay_buy_unsat (d : Nat) (hd : 2 * d < 64)
    (poolRoot poolScope nf appTag sellMint : List (BitVec 64))
    (remSellBefore outAmount : BitVec 64)
    (remainderOrRefundCm : List (BitVec 64))
    (busSchema : BitVec 64) (buyMint : List (BitVec 64))
    (minBuyReq buyDelivered : BitVec 64)
    (receivePrecommit buyProceedsCm busPortCommit binding : List (BitVec 64))
    (hRoot : poolRoot.length = 4) (hScope : poolScope.length = 4)
    (hNf : nf.length = 4) (hApp : appTag.length = 4) (hSell : sellMint.length = 4)
    (hRemCm : remainderOrRefundCm.length = 4) (hBuy : buyMint.length = 4)
    (hRcv : receivePrecommit.length = 4) (hProc : buyProceedsCm.length = 4)
    (hBusCm : busPortCommit.length = 4) (hBind : binding.length = 4)
    (hshort : buyDelivered.toNat < minBuyReq.toNat)
    (w : Nat → BitVec 64) :
    ¬ (coReceiptFillCircuit d).Sat
      (poolRoot ++ poolScope ++ nf ++ appTag ++ sellMint ++
        [0#64, remSellBefore, outAmount] ++
        remainderOrRefundCm ++ [busSchema] ++ buyMint ++ [minBuyReq, buyDelivered] ++
        receivePrecommit ++ buyProceedsCm ++ busPortCommit ++ binding) w := by
  intro hsat
  obtain ⟨v, -⟩ := coReceiptFillCircuit_sat_implies_valid d hd
    poolRoot poolScope nf appTag sellMint
    0#64 remSellBefore outAmount remainderOrRefundCm
    busSchema buyMint minBuyReq buyDelivered
    receivePrecommit buyProceedsCm busPortCommit binding
    hRoot hScope hNf hApp hSell hRemCm hBuy hRcv hProc hBusCm hBind w hsat
  have hle := v.hfillBuyMin rfl
  omega

/-- The four sponge calls that open two `ShieldedCoReceipt` leaves: each side's `noteOwnerRoot`
call and each side's note-commitment call. -/
def coReceiptLeafQueries
    (sellMint1 sellMint2 appTag1 appTag2 fillSecret1 fillSecret2 maker1 maker2 salt1 salt2 :
      List (BitVec 64)) (rem1 rem2 : BitVec 64) : List SpongeQuery :=
  [(coReceiptOwnerTag, coReceiptFillKey appTag1 fillSecret1 ++ maker1),
   (coReceiptOwnerTag, coReceiptFillKey appTag2 fillSecret2 ++ maker2),
   (note5Tag, note5Words sellMint1 rem1
      (coReceiptNoteOwnerRoot (coReceiptFillKey appTag1 fillSecret1) maker1) appTag1 salt1),
   (note5Tag, note5Words sellMint2 rem2
      (coReceiptNoteOwnerRoot (coReceiptFillKey appTag2 fillSecret2) maker2) appTag2 salt2)]

/-- Two openings of one `ShieldedCoReceipt` leaf digest carry the same `fillKey`, or two of the
four calls that open them collide. -/
theorem coReceipt_same_leaf_fillKey
    {sellMint1 sellMint2 appTag1 appTag2 fillSecret1 fillSecret2 maker1 maker2 salt1 salt2 :
      List (BitVec 64)} {rem1 rem2 : BitVec 64}
    (hSell1 : sellMint1.length = 4) (hSell2 : sellMint2.length = 4)
    (hApp1 : appTag1.length = 4) (hApp2 : appTag2.length = 4)
    (hMk1 : maker1.length = 4) (hMk2 : maker2.length = 4)
    (hSalt1 : salt1.length = 3) (hSalt2 : salt2.length = 3)
    (hSameLeaf :
      note5Commit sellMint1 rem1
        (coReceiptNoteOwnerRoot (coReceiptFillKey appTag1 fillSecret1) maker1) appTag1 salt1 =
      note5Commit sellMint2 rem2
        (coReceiptNoteOwnerRoot (coReceiptFillKey appTag2 fillSecret2) maker2) appTag2 salt2) :
    coReceiptFillKey appTag1 fillSecret1 = coReceiptFillKey appTag2 fillSecret2 ∨
      TraceCollision (coReceiptLeafQueries sellMint1 sellMint2 appTag1 appTag2
        fillSecret1 fillSecret2 maker1 maker2 salt1 salt2 rem1 rem2) := by
  let fk1 := coReceiptFillKey appTag1 fillSecret1
  let fk2 := coReceiptFillKey appTag2 fillSecret2
  by_cases hfk : fk1 = fk2
  · exact Or.inl hfk
  · right
    let own1 := coReceiptNoteOwnerRoot fk1 maker1
    let own2 := coReceiptNoteOwnerRoot fk2 maker2
    by_cases hown : own1 = own2
    · have hmsg : fk1 ++ maker1 ≠ fk2 ++ maker2 := by
        intro heq
        have hfkLen1 : fk1.length = 4 := rfl
        have hfkLen2 : fk2.length = 4 := rfl
        obtain ⟨efk, _⟩ := List.append_inj heq (hfkLen1.trans hfkLen2.symm)
        exact hfk efk
      have b1 := coReceiptNoteOwnerRoot_msg_bytes fk1 maker1 rfl hMk1
      have b2 := coReceiptNoteOwnerRoot_msg_bytes fk2 maker2 rfl hMk2
      refine (TraceCollision.pair (tag := coReceiptOwnerTag) (by omega) (by omega) hmsg hown).mono
        fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [coReceiptLeafQueries, fk1, fk2]
    · refine (pool5_distinct_note_openings_collision
        sellMint1 own1 appTag1 salt1
        sellMint2 own2 appTag2 salt2 rem1 rem2
        hSell1 rfl hApp1 hSalt1 hSell2 rfl hApp2 hSalt2 hSameLeaf
        (fun heq => hown (congrArg (fun x => x.2.2.1) heq))).mono fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [coReceiptLeafQueries, own1, own2, fk1, fk2]

/-- **1-Note-1-Nullifier Uniqueness Across Solver Fill & Maker Cancel/Reclaim
(`tooth_fill_cancel_same_nullifier`):**
If two `ValidCoReceiptFill` witnesses (e.g., a solver fill in `actionMode = 0` and a maker cancel
or post-expiry reclaim in `actionMode ∈ {1, 2}`) consume the **exact same `DRGPOOL5` leaf** at the
same `leafIdx` and `poolScope`, then either their nullifiers are **identical** (`nf1 = nf2`, so the
second transaction collides on the `[SEED_POOL_NULLIFIER, pool_id, nf]` PDA), or two of the four
sponge calls that open the two witnesses' leaves collide (`coReceiptLeafQueries`). -/
theorem tooth_fill_cancel_same_nullifier {d : Nat}
    {poolRoot1 poolRoot2 poolScope nf1 nf2 appTag1 appTag2 sellMint1 sellMint2 : List (BitVec 64)}
    {mode1 mode2 rem1 rem2 out1 out2 : BitVec 64}
    {remCm1 remCm2 : List (BitVec 64)}
    {sch1 sch2 : BitVec 64} {buy1 buy2 : List (BitVec 64)}
    {minB1 minB2 delB1 delB2 : BitVec 64}
    {rcv1 rcv2 proc1 proc2 bus1 bus2 : List (BitVec 64)}
    (hSell1 : sellMint1.length = 4) (hSell2 : sellMint2.length = 4)
    (hApp1 : appTag1.length = 4) (hApp2 : appTag2.length = 4)
    (v1 : ValidCoReceiptFill d poolRoot1 poolScope nf1 appTag1 sellMint1
      mode1 rem1 out1 remCm1 sch1 buy1 minB1 delB1 rcv1 proc1 bus1)
    (v2 : ValidCoReceiptFill d poolRoot2 poolScope nf2 appTag2 sellMint2
      mode2 rem2 out2 remCm2 sch2 buy2 minB2 delB2 rcv2 proc2 bus2)
    (hSameLeaf :
      note5Commit sellMint1 rem1
        (coReceiptNoteOwnerRoot (coReceiptFillKey appTag1 v1.fillSecret) v1.makerOwnerRoot)
        appTag1 v1.saltIn =
      note5Commit sellMint2 rem2
        (coReceiptNoteOwnerRoot (coReceiptFillKey appTag2 v2.fillSecret) v2.makerOwnerRoot)
        appTag2 v2.saltIn)
    (hSameIdx : v1.leafIdx = v2.leafIdx) :
    nf1 = nf2 ∨
      TraceCollision (coReceiptLeafQueries sellMint1 sellMint2 appTag1 appTag2
        v1.fillSecret v2.fillSecret v1.makerOwnerRoot v2.makerOwnerRoot v1.saltIn v2.saltIn
        rem1 rem2) := by
  rcases coReceipt_same_leaf_fillKey hSell1 hSell2 hApp1 hApp2 v1.hmaker v2.hmaker
      v1.hsaltIn v2.hsaltIn hSameLeaf with hfk | hc
  · left
    rw [v1.hnf, v2.hnf, hSameLeaf, hfk, hSameIdx]
  · exact Or.inr hc

/-- **Maker-Openable Proceeds (`tooth_fill_proceeds_openable_by_maker`):**
The maker who created the order leaf with `(fillSecret, makerOwnerRoot, salt)` can always open
the `BuyProceedsNote` a solver fill commits to: for any accepted fill consuming that leaf,
`buyProceedsCm` is the commitment under the salt `proceedsSalt5 (coReceiptFillKey appTag
fillSecret) nf`, which the maker recomputes from its own `fillSecret` and the public `nf`; or two
of the four sponge calls opening the maker's leaf and the fill's leaf collide. No solver-chosen
salt enters the commitment. -/
theorem tooth_fill_proceeds_openable_by_maker {d : Nat}
    {poolRoot poolScope nf appTag sellMint : List (BitVec 64)}
    {rem out : BitVec 64} {remCm : List (BitVec 64)}
    {sch : BitVec 64} {buy : List (BitVec 64)} {minB delB : BitVec 64}
    {rcv proc bus : List (BitVec 64)}
    (hSell : sellMint.length = 4) (hApp : appTag.length = 4)
    (v : ValidCoReceiptFill d poolRoot poolScope nf appTag sellMint
      0#64 rem out remCm sch buy minB delB rcv proc bus)
    (fillSecret makerOwnerRoot salt : List (BitVec 64))
    (hMk : makerOwnerRoot.length = 4) (hSalt : salt.length = 3)
    (hSameLeaf :
      note5Commit sellMint rem
        (coReceiptNoteOwnerRoot (coReceiptFillKey appTag fillSecret) makerOwnerRoot) appTag salt =
      note5Commit sellMint rem
        (coReceiptNoteOwnerRoot (coReceiptFillKey appTag v.fillSecret) v.makerOwnerRoot)
        appTag v.saltIn) :
    proc = note5Commit buy delB rcv (List.replicate 4 0#64)
        (proceedsSalt5 (coReceiptFillKey appTag fillSecret) nf) ∨
      TraceCollision (coReceiptLeafQueries sellMint sellMint appTag appTag
        fillSecret v.fillSecret makerOwnerRoot v.makerOwnerRoot salt v.saltIn rem rem) := by
  rcases coReceipt_same_leaf_fillKey hSell hSell hApp hApp hMk v.hmaker hSalt v.hsaltIn
      hSameLeaf with hfk | hc
  · left
    rw [hfk]
    exact v.hfillProceeds rfl
  · exact Or.inr hc

/-! ## 7. Production (`d = 12`) & Fast-Test (`d = 2`) `WPRG` v1 Emission -/

/-- Fast test depth-2 unified `CoReceipt` Fill/Cancel/Reclaim circuit (`16` leaves, `4,379` words). -/
def coReceiptFillCircuit2 : SlabCircuit := coReceiptFillCircuit 2

/-- Production depth-12 unified `CoReceipt` Fill/Cancel/Reclaim circuit (`16,777,216` leaves, `7,829` words). -/
def coReceiptFillCircuit12 : SlabCircuit := coReceiptFillCircuit pool5Depth

/-- Canonical `WPRG` v1 bytes of `coReceiptFillCircuit d` (`50` public words at offset `0`). -/
def coReceiptFillWprg (d : Nat) : ByteArray :=
  encodeSlabCircuitWprg (coReceiptFillCircuit d) 50 0 50

/-- Emit `coReceiptFillWprg d` to `outPath`. -/
def emitCoReceiptFillWprg (d : Nat) (outPath : String) : IO Unit := do
  let c := coReceiptFillCircuit d
  let bytes := coReceiptFillWprg d
  IO.FS.writeBinFile outPath bytes
  IO.println s!"coreceipt-fill d={d} wprg: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} terms={wprgTotalTerms c} bytes={bytes.size}"

end PanZk.Authmesh.CoReceiptFill

#assert_std_axioms
  PanZk.Authmesh.CoReceiptFill.coReceiptFillKey_msg_bytes
  PanZk.Authmesh.CoReceiptFill.coReceiptNoteOwnerRoot_msg_bytes
  PanZk.Authmesh.CoReceiptFill.remSalt5_msg_bytes
  PanZk.Authmesh.CoReceiptFill.proceedsSalt5_msg_bytes
  PanZk.Authmesh.CoReceiptFill.coReceiptBusPort_msg_bytes
  PanZk.Authmesh.CoReceiptFill.quadMerkleStepW_sound
  PanZk.Authmesh.CoReceiptFill.quadMerkleClimbW_sound
  PanZk.Authmesh.CoReceiptFill.coReceiptFillBody_soundAt
  PanZk.Authmesh.CoReceiptFill.coReceiptFillM_soundAt
  PanZk.Authmesh.CoReceiptFill.coReceiptFillCircuit_sat_implies_valid
  PanZk.Authmesh.CoReceiptFill.coReceiptFillCircuit_sound
  PanZk.Authmesh.CoReceiptFill.tooth_overfill_unsat
  PanZk.Authmesh.CoReceiptFill.tooth_zero_fill_unsat
  PanZk.Authmesh.CoReceiptFill.tooth_fill_standard_note_unsat
  PanZk.Authmesh.CoReceiptFill.tooth_fill_underpay_buy_unsat
  PanZk.Authmesh.CoReceiptFill.coReceipt_same_leaf_fillKey
  PanZk.Authmesh.CoReceiptFill.tooth_fill_cancel_same_nullifier
  PanZk.Authmesh.CoReceiptFill.tooth_fill_proceeds_openable_by_maker
