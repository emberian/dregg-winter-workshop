-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxPlainCircuit
import Dreggference.Evm.TxCall
import PanZk.Zkvm.Word256Mul

/-!
# A call to lifted code as one circuit between two state roots

`callCircuit F S` checks one EIP-1559 transaction with no access list that calls an account
holding the code of a frame circuit `F` (`FrameCircuit`: the frame's rows on the call's words and
a proof that an accepted frame establishes `TxCall.FrameRuns`), between the state root before
and the state root after it. Its public words, as 256-bit values of four little-endian limbs
(`Sym.pubNat pubIo i`; the two roots as 32 bytes, `pubBytes pubIo 0` and `1`):

| `i` | value |
| --- | --- |
| 0, 1 | state root before, after |
| 2, 3, 4 | sender, target, block coinbase (addresses) |
| 5 | value |
| 6, 7 | the fee cap and priority fee per gas |
| 8 | the block's base fee |
| 9, 10, 11 | nonce, gas limit, gas used |
| `12 + j` | the call data's word `j` after the selector |

The call data is `F.sel` followed by the 32 bytes of each argument word. Which of those bytes
are zero is shape data (`TxShape.zps`) that the circuit checks, so the intrinsic gas and the call
data floor are constants of the shape (`igOf`, `flOf`, Prague's pricing).

Over one witness: the frame's rows (`F.body`) on the sender, the value and the argument words,
which return the storage slots the frame reads and writes (slot, word before, word after) and its
gas and refund; the slots pairwise distinct; one storage-trie update per slot (`TrieKey.updateBodyK`,
the trie key Keccak-256 of the slot's 32 bytes computed in the circuit) chained from the target's
storage root before to its storage root after; three account updates (`TrieAcct.acctBodyK`):
the sender's leaf from the root before to `R1`, the target's from `R1` to `R2` (its code hash the
constant Keccak-256 of `F.code`, its storage root moved by the slot chain), the coinbase's from
`R2` to the root after. The arithmetic is the transaction's: admission as in `TxPlainCircuit`,
gas used `max (used − min (used / 5, refund), floor)` with `used` the intrinsic gas plus the
frame's, the sender charged the gas used at the effective price and the value, the coinbase paid
the gas used at the priority fee, the target credited the value. Products use the multiplier
rows of `PanZk.Zkvm.Word256Mul`.

`call_root` states Jaune's run: on Prague, Osaka, BPO1 and BPO2, for every `State` held by a trie
with the published root before and every EIP-1559 transaction with the published words whose
call data is the published one and whose signature recovers to the published sender, the witness
spells openings (`CallOk`: three account paths and one storage path per slot), and
`Transaction.run` succeeds with the published gas used and a receipt with status 1 and the
frame's logs, and every trie holding the state after it has the published root after; or two of
the byte strings the statement hashes have one Keccak-256 digest (`callSeen`).
-/

namespace Dreggference.Evm.TxCallCircuit
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds Dreggference.Evm.TxWords
open Dreggference.Evm.TxPlainCircuit Dreggference.Evm.TxCall
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256 Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Words -/

/-- The value of four words' limbs. -/
def lv (w : Nat → BitVec 64) (x : List WWord) : Nat := linsVal w (x.map (·.lin))

/-- The first four words (defaults past the end). -/
def fit4 (l : List WWord) : List WWord := [l.getD 0 default, l.getD 1 default, l.getD 2 default, l.getD 3 default]

theorem fit4_eq (l : List WWord) (h : l.length = 4) : fit4 l = l := by
  match l, h with
  | [_, _, _, _], _ => rfl

theorem fit4_length (l : List WWord) : (fit4 l).length = 4 := rfl

/-- Sixteen words from four groups. -/
def v16 (a b c d : List WWord) : WVec 16 := ⟨fit4 a ++ fit4 b ++ fit4 c ++ fit4 d, rfl⟩

theorem v16_parts (a b c d : List WWord) :
    (v16 a b c d).words.take 4 = fit4 a ∧ ((v16 a b c d).words.drop 4).take 4 = fit4 b ∧
      Sym.chunk (v16 a b c d).words 2 = (fit4 c).map (·.lin) ∧
      Sym.chunk (v16 a b c d).words 3 = (fit4 d).map (·.lin) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Words `4 i ..< 4 i + 4` of `ws`. -/
def wseg (ws : List WWord) (i : Nat) : List WWord := (ws.drop (4 * i)).take 4

theorem wseg_length (ws : List WWord) (i : Nat) (h : 4 * i + 4 ≤ ws.length) : (wseg ws i).length = 4 := by
  simp [wseg]; omega

theorem lv_wseg (w : Nat → BitVec 64) (ws : List WWord) (i : Nat) :
    lv w (wseg ws i) = Sym.pubNat (ws.map (·.val w)) i := by
  rw [lv, wseg, ← Sym.linsVal_chunk]; rfl

theorem lv_lt (w : Nat → BitVec 64) (x : List WWord) (h : x.length = 4) : lv w x < 2 ^ 256 := by
  have := linsVal_lt w (x.map (·.lin)); unfold lv; simpa [h] using this

/-! ## Constant bytes as words -/

/-- The four little-endian 64-bit words of 32 bytes, as constants. -/
def constWords (bs : Raw) : List SlabLin :=
  (List.range 4).map fun i => SlabLin.const (BitVec.ofNat 64 (pack8 ((bs.drop (8 * i)).take 8)))

theorem constWords_bytes (w : Nat → BitVec 64) (bs : Raw) (h : bs.length = 32) :
    ((constWords bs).map (·.eval w)).flatMap le8 = bs := by
  have e : ∀ i, i < 4 → ((bs.drop (8 * i)).take 8).length = 8 := fun i hi => by simp [h]; omega
  have hb : bs = (bs.take 8) ++ ((bs.drop 8).take 8) ++ ((bs.drop 16).take 8) ++ ((bs.drop 24).take 8) := by
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_append, List.length_take,
        List.length_drop, h]
      repeat' split
      all_goals (congr 1; try omega)
  simp only [constWords, List.range, List.range.loop, List.map_cons, List.map_nil, eval_const,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [le8_pack8 _ (e 0 (by decide)), le8_pack8 _ (e 1 (by decide)), le8_pack8 _ (e 2 (by decide)),
    le8_pack8 _ (e 3 (by decide))]
  conv => rhs; rw [hb]
  simp [List.append_assoc]

theorem constWords_length (bs : Raw) : (constWords bs).length = 4 := rfl

/-! ## Zero bytes of a word -/

/-- The mask of little-endian byte `j` of a 64-bit word. -/
def byteMask (j : Nat) : BitVec 64 := 255#64 <<< (8 * j)

theorem byteMask_bit (j u : Nat) (hj : j < 8) (hu : u < 8) : (byteMask j).getLsbD (8 * j + u) = true := by
  have h : ∀ u, u < 8 → (255#64).getLsbD u = true := by decide
  simp only [byteMask, BitVec.getLsbD_shiftLeft]
  rw [show 8 * j + u - 8 * j = u by omega, h u hu]
  simp; omega

theorem byteMask_off (j i : Nat) (hj : j < 8) (hi : i < 64) (h : ¬ (8 * j ≤ i ∧ i < 8 * j + 8)) :
    (byteMask j).getLsbD i = false := by
  have h255 : ∀ u, u < 64 → 8 ≤ u → (255#64).getLsbD u = false := by decide
  simp only [byteMask, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < 8 * j
  · simp [hlt]
  · rw [h255 (i - 8 * j) (by omega) (by omega)]; simp

theorem byteOf_zero_of_and (x : BitVec 64) (j : Nat) (hj : j < 8) (h : x &&& byteMask j = 0#64) :
    byteOf x j = 0 := by
  apply KeccakBridge.u8_ext
  intro u hu
  rw [byteOf_bit _ _ _ hu]
  have := congrArg (fun y : BitVec 64 => y.getLsbD (8 * j + u)) h
  simp only [BitVec.getLsbD_and, byteMask_bit j u hj hu, Bool.and_true, BitVec.getLsbD_zero] at this
  rw [this]; simp

theorem and_zero_of_byteOf (x : BitVec 64) (j : Nat) (hj : j < 8) (h : byteOf x j = 0) :
    x &&& byteMask j = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hin : 8 * j ≤ i ∧ i < 8 * j + 8
  · have e := byteOf_bit x j (i - 8 * j) (by omega)
    rw [show 8 * j + (i - 8 * j) = i by omega, h] at e
    rw [← e]; simp
  · rw [byteMask_off j i hj hi hin]; simp

/-- The byte checks of one word whose 32 big-endian bytes the words `m` hold (`wordMsgW`): byte
`i` is zero when `zp[i]` and not zero otherwise. -/
def byteW (m : List WWord) (i : Nat) (z : Bool) : SlabM Unit :=
  if z then emitRow ⟨(m.getD (i / 8) default).lin, SlabLin.const (byteMask (i % 8)), SlabLin.zero⟩
  else do
    let t ← allocPrivWord
    emitRow ⟨(m.getD (i / 8) default).lin, SlabLin.const (byteMask (i % 8)), t.lin⟩
    let k ← isNonZeroMaskW t
    emitRow (SlabAndRow.eqLin k.lin (SlabLin.const (BitVec.allOnes 64)))

def bytesW (m : List WWord) : List Bool → Nat → SlabM Unit
  | [], _ => pure ()
  | z :: zs, i => do byteW m i z; bytesW m zs (i + 1)

theorem byteW_noPub (m : List WWord) (i : Nat) (z : Bool) : Sym.NoPub (byteW m i z) := by
  unfold byteW
  split
  · exact Sym.NoPub.of fun _ => rfl
  · refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of (isNonZeroMaskW_pubIoRev _)) fun _ => ?_
    exact Sym.NoPub.of fun _ => rfl

theorem bytesW_noPub (m : List WWord) : ∀ (zs : List Bool) (i : Nat), Sym.NoPub (bytesW m zs i)
  | [], _ => Sym.NoPub.pure _
  | _ :: zs, i => Sym.NoPub.bind (byteW_noPub _ _ _) fun _ => bytesW_noPub m zs (i + 1)

theorem byteW_sound (w : Nat → BitVec 64) (m : List WWord) (hm : m.length = 4) (i : Nat) (hi : i < 32) (z : Bool) :
    SlabSound w (byteW m i z) (fun _ => ((wordBytes w (m.map (·.idx))).getD i 0 = 0 ↔ z = true)) := by
  have hgd : (wordBytes w (m.map (·.idx))).getD i 0 = byteOf ((m.getD (i / 8) default).val w) (i % 8) := by
    rw [wordBytes_getD w _ i (by simp [hm]; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, show i / 8 < m.length by omega, WWord.val]
  have hj : i % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold byteW
  cases z with
  | true =>
    refine (emitRow_sound w _).weaken fun _ hr => ?_
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const, eval_zero, BitVec.xor_zero] at hr
    simp only [iff_true, hgd]
    exact byteOf_zero_of_and _ _ hj hr
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply (allocPrivWord_sound w).step; intro t _
    apply (emitRow_sound w _).step; intro _ hr
    apply (isNonZeroMaskW_sound w t).step; intro k hk
    refine (emitRow_sound w _).weaken fun _ hr2 => ?_
    rw [eqLin_sat_iff, WWord.eval_lin, eval_const, hk] at hr2
    simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const] at hr
    have ht : t.val w = (m.getD (i / 8) default).val w &&& byteMask (i % 8) := by
      have := congrArg (· ^^^ t.val w) hr
      simpa [BitVec.xor_assoc, WWord.val] using this.symm
    simp only [Bool.false_eq_true, iff_false, hgd]
    intro hb
    have := and_zero_of_byteOf _ _ hj hb
    rw [← ht] at this
    rw [if_pos this] at hr2
    exact absurd hr2 (by decide)

theorem bytesW_sound (w : Nat → BitVec 64) (m : List WWord) (hm : m.length = 4) :
    ∀ (zs : List Bool) (i : Nat), i + zs.length ≤ 32 →
      SlabSound w (bytesW m zs i) (fun _ => ∀ j, j < zs.length →
        ((wordBytes w (m.map (·.idx))).getD (i + j) 0 = 0 ↔ zs.getD j false = true))
  | [], _, _ => SlabSound.pure w _ (fun j hj => absurd hj (by simp))
  | z :: zs, i, h => by
    simp only [List.length_cons] at h
    apply (byteW_sound w m hm i (by omega) z).step; intro _ h0
    refine (bytesW_sound w m hm zs (i + 1) (by omega)).weaken fun _ h1 j hj => ?_
    cases j with
    | zero => simpa using h0
    | succ j =>
      have := h1 j (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega]; simpa using this

/-! ## Call data and its intrinsic gas -/

/-- The call data: the selector, then the 32 big-endian bytes of each argument. -/
def calldataOf (sel : List UInt8) (args : List Nat) : Bytes :=
  sel ++ (args.map fun a => (Nat.toU256 a).toBytes).flatten

/-- The cost of a byte string by zero and nonzero bytes. -/
def costOf (c0 c1 : Nat) (bs : List UInt8) : Nat := bs.foldl (fun acc x => acc + (if x = 0 then c0 else c1)) 0

/-- The cost of the zero-byte patterns. -/
def patCost (c0 c1 : Nat) (zps : List (List Bool)) : Nat :=
  (zps.map fun zp => zp.foldl (fun acc z => acc + (if z then c0 else c1)) 0).sum

theorem foldl_add_start {α : Type} (f : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_add_start f l (a + f x), foldl_add_start f l (0 + f x)]; omega

theorem costOf_append (c0 c1 : Nat) (a b : List UInt8) : costOf c0 c1 (a ++ b) = costOf c0 c1 a + costOf c0 c1 b := by
  unfold costOf; rw [List.foldl_append, foldl_add_start]

/-- A word's bytes cost what its zero pattern says. -/
theorem costOf_pat (c0 c1 : Nat) : ∀ (bs : List UInt8) (zp : List Bool), bs.length = zp.length →
    (∀ j, j < bs.length → (bs.getD j 0 = 0 ↔ zp.getD j false = true)) →
    costOf c0 c1 bs = zp.foldl (fun acc z => acc + (if z then c0 else c1)) 0
  | [], [], _, _ => rfl
  | b :: bs, z :: zp, hl, h => by
    unfold costOf
    simp only [List.foldl_cons]
    rw [foldl_add_start, foldl_add_start (fun z : Bool => if z then c0 else c1)]
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ih := costOf_pat c0 c1 bs zp (by simpa using hl) (fun j hj => by simpa using h (j + 1) (by simp; omega))
    unfold costOf at ih
    rw [ih]
    congr 1
    by_cases hb : b = 0
    · rw [if_pos hb, if_pos (h0.1 hb)]
    · rw [if_neg hb, if_neg (fun hz => hb (h0.2 hz))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem costOf_args (c0 c1 : Nat) : ∀ (args : List Nat) (zps : List (List Bool)), args.length = zps.length →
    (∀ j, j < args.length → (zps.getD j []).length = 32 ∧ ∀ i, i < 32 →
      ((Nat.toU256 (args.getD j 0)).toBytes.getD i 0 = 0 ↔ (zps.getD j []).getD i false = true)) →
    costOf c0 c1 (args.map fun a => (Nat.toU256 a).toBytes).flatten = patCost c0 c1 zps
  | [], [], _, _ => rfl
  | a :: args, zp :: zps, hl, h => by
    simp only [List.map_cons, List.flatten_cons, costOf_append, patCost, List.sum_cons]
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    rw [costOf_pat c0 c1 _ zp (by rw [U256.length_toBytes, h0.1]) (fun j hj => h0.2 j (by
      rw [U256.length_toBytes] at hj; exact hj))]
    rw [costOf_args c0 c1 args zps (by simpa using hl) (fun j hj => by simpa using h (j + 1) (by simp; omega))]
    rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The intrinsic gas of a call with the selector `sel` and arguments of zero patterns `zps`
(Prague: 4 per zero byte, 16 per other byte, 21,000 base). -/
def igOf (sel : List UInt8) (zps : List (List Bool)) : Nat := 21000 + costOf 4 16 sel + patCost 4 16 zps

/-- The call data floor (EIP-7623: 10 per token, a zero byte one token, another four). -/
def flOf (sel : List UInt8) (zps : List (List Bool)) : Nat := 21000 + 10 * (costOf 1 4 sel + patCost 1 4 zps)

/-- The forks this circuit prices: Prague's call data costs and floor, refund quotient 5. -/
def CallFork (f : Fork) : Prop := f = .prague ∨ f = .osaka ∨ f = .bpo1 ∨ f = .bpo2

/-- Fork whitelist shared with the plain-template emitter. -/
def callForkB (f : Fork) : Bool := [Fork.prague, .osaka, .bpo1, .bpo2].contains f

theorem callFork_of_check {f : Fork} (ok : callForkB f = true) : CallFork f := by
  simpa [callForkB, CallFork] using ok

structure ForkFacts (r : ForkRules) : Prop where
  stateGas : r.stateGas = none
  priced : Dreggference.Evm.Sym.Priced r
  net : r.sstore.netMetering = true
  sentry : r.sstore.stipendSentry = true
  base : r.gas.txBase = 21000
  nonZero : r.transactionRules.dataNonZero = 16
  floor : r.transactionRules.calldataFloor = true
  floorCost : r.gas.floorTokenCost = 10
  quotient : r.settlement.refundQuotient = 5
  initLimit : r.creation.initCodeLimit = true

theorem forkFacts {f : Fork} (h : CallFork f) : ForkFacts f.ruleSet := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem callFork_ne {f : Fork} (h : CallFork f) : f ≠ .amsterdam := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- **The intrinsic gas and floor of such a call.** -/
theorem intrinsic_call {rules : ForkRules} (hF : ForkFacts rules) {tx : Jaune.Transaction} {cid : UInt64}
    {prio maxFee : Nat} {t : Address} (htype : tx.type = .eip1559 cid prio maxFee (some t) [])
    {sel : List UInt8} {args : List Nat} {zps : List (List Bool)} (hd : tx.data = calldataOf sel args)
    (hl : args.length = zps.length)
    (hz : ∀ j, j < args.length → (zps.getD j []).length = 32 ∧ ∀ i, i < 32 →
      ((Nat.toU256 (args.getD j 0)).toBytes.getD i 0 = 0 ↔ (zps.getD j []).getD i false = true)) :
    Transaction.intrinsicGas rules tx 0 = (igOf sel zps, flOf sel zps) := by
  have hdc : costOf 4 16 tx.data = costOf 4 16 sel + patCost 4 16 zps := by
    rw [hd, calldataOf, costOf_append, costOf_args 4 16 args zps hl hz]
  have htc : costOf 1 4 tx.data = costOf 1 4 sel + patCost 1 4 zps := by
    rw [hd, calldataOf, costOf_append, costOf_args 1 4 args zps hl hz]
  unfold costOf at hdc htc
  simp only [Transaction.intrinsicGas, hF.stateGas, htype, TransactionType.to?, hF.initLimit, hF.floor,
    hF.base, hF.nonZero, hF.floorCost, Gas.standardTokenCost] at hdc ⊢
  simp [hdc, htc, igOf, flOf, costOf]
  omega


/-! ## A storage trie holding a storage function -/

/-- `S` is the storage trie of the slot words `f`, as `StateHolds.StorageTrie` for a Jaune
`Storage`. -/
def SF (S : Node) (f : U256 → U256) : Prop :=
  CanonRoot 64 S ∧ (∀ x : U256, f x ≠ 0 → S.get (slotKey x.toNat) = some (cell (f x).toNat)) ∧
    ∀ k, k.length = 64 → (∀ x : U256, f x ≠ 0 → slotKey x.toNat ≠ k) → S.get k = some none

theorem sf_iff (S : Node) (st : Storage) : StorageTrie S st ↔ SF S (fun x => st.get x) := Iff.rfl

theorem sf_congr {S : Node} {f g : U256 → U256} (h : SF S f) (hfg : ∀ x, f x = g x) : SF S g := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun x hx => by rw [← hfg x] at hx ⊢; exact h2 x hx, fun k hk hn => h3 k hk fun x hx => hn x (by rwa [← hfg x])⟩

/-- What a storage trie of `f` holds at a slot's key: the slot's word, when the slot's bytes and
those of every slot `f` holds a word at are among `Q` and no two byte strings of `Q` have one
digest. -/
theorem sf_get {S : Node} {f : U256 → U256} (h : SF S f) {Q : List Raw} (nb : ¬ Clash Q)
    (hs : ∀ y, f y ≠ 0 → y.toBytes ∈ Q) {x : U256} (hx : x.toBytes ∈ Q) :
    S.get (slotKey x.toNat) = some (cell (f x).toNat) := by
  by_cases h0 : f x = 0
  · rw [h.2.2 _ (slotKey_shape x).1 fun y hy e => hy (by rw [slot_eq_of_key nb (hs y hy) hx e]; exact h0), h0]; rfl
  · exact h.2.1 x h0

theorem rlp_beBytes_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (h : rlpBytes (beBytes a) = rlpBytes (beBytes b)) : a = b := by
  have la := beBytes_length_le 32 a (by simpa using ha)
  have lb := beBytes_length_le 32 b (by simpa using hb)
  exact StateHolds.beBytes_inj (rlpBytes_inj (by omega) (by omega) h)

theorem sf_vals {S : Node} {f : U256 → U256} (h : SF S f) : Vals S := by
  intro k v hk
  have hl := StateHolds.shaped_get_length (canonRoot_shaped h.1) k v hk
  by_cases hx : ∃ x : U256, f x ≠ 0 ∧ slotKey x.toNat = k
  · obtain ⟨x, hx0, rfl⟩ := hx
    rw [h.2.1 x hx0] at hk
    unfold cell at hk
    split at hk
    · cases hk
    · cases hk
      have := beBytes_length_le 32 (f x).toNat (by simpa using U256.toNat_lt (f x))
      have := rlpBytes_length_le (beBytes (f x).toNat) (by omega)
      omega
  · rw [h.2.2 k hl (fun x h0 hx' => hx ⟨x, h0, hx'⟩)] at hk; cases hk

/-- **One slot write on a whole storage trie.** An opened path `P` with the root of the storage
trie `S` of `f`, holding the word `b` at slot `x` and giving `P'` when `a ≠ 0` is written there,
when `P`'s nodes, `S`'s, the slot's bytes and those of the slots `f` holds a word at are among `Q`
and no two byte strings of `Q` have one digest: `f x = b`, and a storage trie of `f` with `x` set to
`a` has `P'`'s root and is made of `P'`'s nodes and `S`'s. -/
theorem sf_write {S P P' : Node} {f : U256 → U256} (hS : SF S f) {Q : List Raw} (nb : ¬ Clash Q)
    (hPq : ∀ z ∈ P.nodes, z ∈ Q) (hSq : ∀ z ∈ S.nodes, z ∈ Q) (hfq : ∀ y, f y ≠ 0 → y.toBytes ∈ Q)
    (hwf : Wf true P) (hst : P.isStub = false) (hroot : rootOf P = rootOf S)
    {x : U256} (hxq : x.toBytes ∈ Q) {b a : Nat} (hb : b < 2 ^ 256) (ha : a < 2 ^ 256) (ha0 : a ≠ 0)
    (hg : P.get (slotKey x.toNat) = some (some (rlpBytes (beBytes b))))
    (hs : P.storeAll [(slotKey x.toNat, a)] = some P') :
    (f x).toNat = b ∧ ∃ S', SF S' (fun y => if y = x then Nat.toU256 a else f y) ∧ rootOf S' = rootOf P' ∧
      ∀ z ∈ S'.nodes, z ∈ P'.nodes ∨ z ∈ S.nodes := by
  obtain ⟨hk, hkn⟩ := slotKey_shape x
  have nPS : ¬ Clash (P.nodes ++ S.nodes) := fun c =>
    nb (c.mono fun z hz => (List.mem_append.mp hz).elim (hPq z) (hSq z))
  have href : Refines P S :=
    (refines_of_root hwf (canonRoot_wf hS.1 (by decide) (sf_vals hS)) hst hroot).resolve_right nPS
  rcases write_root hwf hst hS.1 (sf_vals hS) hroot hk hkn hg hs with hcol | ⟨hTg, hV⟩
  · exact absurd hcol nPS
  have hfx : (f x).toNat = b := by
    have h1 := sf_get hS nb hfq hxq
    rw [hTg] at h1
    unfold cell at h1
    split at h1
    · cases h1
    · exact (rlp_beBytes_inj hb (U256.toNat_lt _) (Option.some.inj (Option.some.inj h1))).symm
  obtain ⟨S', hput, _, hget⟩ := store_shaped (canonRoot_shaped hS.1) hk hkn a
  have hc' : CanonRoot 64 S' := store_canonRoot hS.1 hk hkn hput
  have hxa : (if x = x then Nat.toU256 a else f x) ≠ 0 := by
    rw [if_pos rfl]; intro h0; apply ha0
    rw [← U256.toNat_toU256_of_lt ha, h0]; rfl
  have hP' : P.put (slotKey x.toNat) (rlpBytes (beBytes a)) = some P' := by
    obtain ⟨P2, hP2, hP2s⟩ := Option.bind_eq_some_iff.mp hs
    cases hP2s
    unfold Node.store at hP2
    rwa [if_neg ha0] at hP2
  have hS' : S.put (slotKey x.toNat) (rlpBytes (beBytes a)) = some S' := by
    unfold Node.store at hput
    rwa [if_neg ha0] at hput
  refine ⟨hfx, S', ⟨hc', fun y hy0 => ?_, fun k hk' hno => ?_⟩, ?_, nodes_put href hP' hS'⟩
  · rw [hget _ (slotKey_shape y).1]
    show _ = some (cell (if y = x then Nat.toU256 a else f y).toNat)
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl, if_pos rfl, if_neg ha0]
      unfold cell; rw [U256.toNat_toU256_of_lt ha, if_neg ha0]
    · have hfy : f y ≠ 0 := by simpa [hy] using hy0
      rw [if_neg (fun h => hy (slot_eq_of_key nb (hfq y hfy) hxq h)), if_neg hy]
      exact hS.2.1 y hfy
  · have hkx : slotKey x.toNat ≠ k := hno x hxa
    rw [hget k hk', if_neg (fun h => hkx h.symm)]
    refine hS.2.2 k hk' fun y hy e => ?_
    by_cases hyx : y = x
    · subst hyx; exact hkx e
    · exact hno y (by simpa [hyx] using hy) e
  · exact hV S' hc' fun k hk' => by rw [hget k hk']; simp [readAfter]

/-! ## The slot chain, on values -/

/-- The slot updates on values, on the opened paths `ps` (before and after each write): each path
has the chain's root, holds the slot's word before at its key and gives the next path once the word
after (not zero) is written there. -/
def SlotsV : List (Nat × Nat × Nat) → List (Node × Node) → Raw → Raw → Prop
  | [], [], r, r' => r' = r
  | (x, b, a) :: as, (P, P') :: ps, r, r' => Wf true P ∧ P.isStub = false ∧ rootOf P = r ∧
      P.get (slotKey x) = some (some (rlpBytes (beBytes b))) ∧ P.storeAll [(slotKey x, a)] = some P' ∧
      a ≠ 0 ∧ SlotsV as ps (rootOf P') r'
  | _, _, _, _ => False

/-- The words a frame reads at its slots. -/
def readsV (as : List (Nat × Nat × Nat)) : List (U256 × U256) := as.map fun e => (Nat.toU256 e.1, Nat.toU256 e.2.1)

/-- The words a frame writes at its slots. -/
def writesV (as : List (Nat × Nat × Nat)) : List (U256 × U256) := as.map fun e => (Nat.toU256 e.1, Nat.toU256 e.2.2)

/-- **The slot chain on a whole storage trie.** For distinct slots, from the storage trie `S` of
`f` with the chain's first root, when the opened paths' nodes, `S`'s, the slots' bytes and those of
the slots `f` holds a word at are among `Q` and no two byte strings of `Q` have one digest: `f`
holds every word before, and a storage trie of `f` with the words after written in order has the
chain's last root. -/
theorem slots_sf {Q : List Raw} (nb : ¬ Clash Q) : ∀ (as : List (Nat × Nat × Nat)) (ps : List (Node × Node))
    (r r' : Raw) (S : Node) (f : U256 → U256),
    SF S f → rootOf S = r → (∀ z ∈ S.nodes, z ∈ Q) → (∀ y, f y ≠ 0 → y.toBytes ∈ Q) →
    (∀ p ∈ ps, (∀ z ∈ p.1.nodes, z ∈ Q) ∧ ∀ z ∈ p.2.nodes, z ∈ Q) → (∀ e ∈ as, (Nat.toU256 e.1).toBytes ∈ Q) →
    (∀ e ∈ as, e.1 < 2 ^ 256 ∧ e.2.1 < 2 ^ 256 ∧ e.2.2 < 2 ^ 256) →
    (as.map (·.1)).Nodup → SlotsV as ps r r' →
    (∀ e ∈ as, f (Nat.toU256 e.1) = Nat.toU256 e.2.1) ∧
      ∃ S', SF S' (Sym.applyPairs (writesV as) f) ∧ rootOf S' = r' := by
  intro as
  induction as with
  | nil =>
    intro ps r r' S f hS hr _ _ _ _ _ _ h
    cases ps with
    | nil => exact ⟨fun _ he => absurd he List.not_mem_nil, S, hS, hr.trans h.symm⟩
    | cons _ _ => exact False.elim h
  | cons e as ih =>
    intro ps r r' S f hS hr hSq hfq hpq hxq hlt hnd h
    obtain ⟨x, b, a⟩ := e
    cases ps with
    | nil => exact False.elim h
    | cons p ps =>
    obtain ⟨P, P'⟩ := p
    obtain ⟨hwf, hst, hrt, hg, hs, ha0, hrest⟩ := h
    obtain ⟨hx, hb, ha⟩ := hlt _ List.mem_cons_self
    have hxk : slotKey (Nat.toU256 x).toNat = slotKey x := by rw [U256.toNat_toU256_of_lt hx]
    obtain ⟨hPq, hP'q⟩ := hpq (P, P') List.mem_cons_self
    have hxb : (Nat.toU256 x).toBytes ∈ Q := hxq (x, b, a) List.mem_cons_self
    obtain ⟨hfx, S1, hS1, hr1, hn1⟩ := sf_write hS nb hPq hSq hfq hwf hst (hrt.trans hr.symm) hxb hb ha ha0
      (by rw [hxk]; exact hg) (by rw [hxk]; exact hs)
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hreads, S2, hS2, hr2⟩ := ih ps _ r' S1 _ hS1 hr1
      (fun z hz => (hn1 z hz).elim (hP'q z) (hSq z))
      (fun y hy => by
        by_cases hyx : y = Nat.toU256 x
        · rw [hyx]; exact hxb
        · exact hfq y (by simpa [hyx] using hy))
      (fun p hp => hpq p (List.mem_cons_of_mem _ hp)) (fun e he => hxq e (List.mem_cons_of_mem _ he))
      (fun e he => hlt e (List.mem_cons_of_mem _ he)) hnd'.2 hrest
    refine ⟨fun e he => ?_, S2, hS2, hr2⟩
    rcases List.mem_cons.mp he with rfl | he
    · show f (Nat.toU256 x) = Nat.toU256 b
      rw [← toU256_toNat (f _), hfx]
    · have h1 := hreads e he
      have hex : e.1 ≠ x := fun h => hnd'.1 (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
      have hne : Nat.toU256 e.1 ≠ Nat.toU256 x := fun h => hex (by
        rw [← U256.toNat_toU256_of_lt (hlt e (List.mem_cons_of_mem _ he)).1, h, U256.toNat_toU256_of_lt hx])
      simp only [hne, ite_false] at h1
      exact h1

/-! ## The slot chain, in the circuit -/

/-- The trie key of the slot held in four words: Keccak-256 of its 32 big-endian bytes. -/
def slotKeyW (ws : List WWord) : SlabM (WVec 4) := do
  let m ← Sym.wordMsgW (ws.map (·.lin))
  keccakLayW (segsLen [Seg.r (m.map (·.idx)) 0 32]) (segLay 0 [Seg.r (m.map (·.idx)) 0 32])

theorem slotKeyW_noPub (ws : List WWord) : Sym.NoPub (slotKeyW ws) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

theorem slotKeyW_sound (w : Nat → BitVec 64) (ws : List WWord) (hl : ws.length = 4) :
    SlabSound w (slotKeyW ws) (fun kw => keyNibs (wordBytes w kw.indices) = slotKey (lv w ws)) := by
  unfold slotKeyW
  apply (wordMsg_bytes w _ (by simp [hl])).step; intro m ⟨hm, hmx⟩
  have hok : segsOk w 0 [Seg.r (m.map (·.idx)) 0 32] := by
    refine ⟨⟨Nat.le_refl 0, by simp [hm], fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length]; simp [hm]; omega)]; rfl
  refine (keccakLayW_bytes w _ hok).weaken fun kw h => ?_
  have hml : (wordBytes w (m.map (·.idx))).length = 32 := by rw [wordBytes_length]; simp [hm]
  rw [h]
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil]
  rw [List.take_of_length_le (by omega), hmx, ← slotKey_eq, ← (holds_u256Of w _ (by simp [hl])).2]
  rfl

/-- The slot updates: from the storage root words `r`, one update per slot, each at the trie key
of its slot; returns the storage root words after the last, and for each slot the words of its
trie key and the first word of its path's child digests. -/
def slotsBody : List UpdateK → List (List WWord × List WWord × List WWord) → List WWord →
    SlabM (List WWord × List (List Nat × Nat))
  | U :: us, e :: es, r => do
    let r' ← allocPrivVec 4
    let st ← allocPrivVec (64 * U.shape.length)
    let kw ← slotKeyW e.1
    updateBodyK U (v16 r r'.words e.2.1 e.2.2) kw st
    let res ← slotsBody us es r'.words
    return (res.1, (kw.indices, (st.words.headD default).idx) :: res.2)
  | _, _, r => pure (r, [])

theorem slotsBody_noPub : ∀ (us : List UpdateK) (es : List (List WWord × List WWord × List WWord))
    (r : List WWord), Sym.NoPub (slotsBody us es r)
  | U :: us, e :: es, r => by
    unfold slotsBody
    refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
    refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
    refine Sym.NoPub.bind (slotKeyW_noPub _) fun _ => ?_
    refine Sym.NoPub.bind (updateBodyK_noPub _ _ _ _) fun _ => ?_
    exact Sym.NoPub.bind (slotsBody_noPub us es _) fun _ => Sym.NoPub.pure _
  | [], _, r => by unfold slotsBody; exact Sym.NoPub.pure _
  | _ :: _, [], r => by unfold slotsBody; exact Sym.NoPub.pure _

/-- The values of a frame's slot words. -/
def accV (w : Nat → BitVec 64) (es : List (List WWord × List WWord × List WWord)) : List (Nat × Nat × Nat) :=
  es.map fun e => (lv w e.1, lv w e.2.1, lv w e.2.2)

def AccsOk (es : List (List WWord × List WWord × List WWord)) : Prop :=
  ∀ e ∈ es, e.1.length = 4 ∧ e.2.1.length = 4 ∧ e.2.2.length = 4

/-- The storage paths a witness spells, before and after each slot's write: over the stub words
from each slot's first word `k.2`, at the key in its words `k.1`, holding the slot's word before
and after. -/
def slotPaths (w : Nat → BitVec 64) : List UpdateK → List (List WWord × List WWord × List WWord) →
    List (List Nat × Nat) → List (Node × Node)
  | U :: us, e :: es, k :: ks =>
    (slotPathK U.shape w k.2 (wordBytes w k.1) (lv w e.2.1), slotPathK U.shape w k.2 (wordBytes w k.1) (lv w e.2.2)) ::
      slotPaths w us es ks
  | _, _, _ => []

theorem slotsBody_sound (w : Nat → BitVec 64) : ∀ (us : List UpdateK)
    (es : List (List WWord × List WWord × List WWord)) (r : List WWord), us.length = es.length →
    (∀ U ∈ us, U.ok = true) → AccsOk es → r.length = 4 →
    SlabSound w (slotsBody us es r) (fun res => res.1.length = 4 ∧
      SlotsV (accV w es) (slotPaths w us es res.2) (wordBytes w (r.map (·.idx))) (wordBytes w (res.1.map (·.idx))))
  | [], [], r, _, _, _, hr => by unfold slotsBody; exact SlabSound.pure w (r, []) ⟨hr, rfl⟩
  | U :: us, e :: es, r, hl, hU, he, hr => by
    unfold slotsBody
    apply (allocPrivVec_sound w _).step; intro r' _
    apply (allocPrivVec_sound w _).step; intro st _
    obtain ⟨h1, h2, h3⟩ := he e List.mem_cons_self
    apply (slotKeyW_sound w e.1 h1).step; intro kw hkw
    apply (updateBodyK_soundAt w U (hU U List.mem_cons_self) _ kw st).step; intro _ hu
    apply (slotsBody_sound w us es r'.words (by simpa using hl) (fun U h => hU U (List.mem_cons_of_mem _ h))
      (fun e h => he e (List.mem_cons_of_mem _ h)) r'.len_eq).step; intro res ⟨hle, hrest⟩
    refine SlabSound.pure w _ ⟨hle, ?_⟩
    obtain ⟨P, P', hp, hp', hwf, hst, hrt, hg, hs, hrt', _, ha0⟩ := hu
    obtain ⟨p0, p1, p2, p3⟩ := v16_parts r r'.words e.2.1 e.2.2
    rw [p0, fit4_eq _ hr] at hrt
    rw [p1, fit4_eq _ r'.len_eq] at hrt'
    rw [p2, fit4_eq _ h2] at hg hp
    rw [p3, fit4_eq _ h3] at hs ha0 hp'
    rw [hkw] at hg hs
    have hq : P = slotPathK U.shape w (st.words.headD default).idx (wordBytes w kw.indices) (lv w e.2.1) := hp
    have hq' : P' = slotPathK U.shape w (st.words.headD default).idx (wordBytes w kw.indices) (lv w e.2.2) := hp'
    subst hq hq'
    refine ⟨hwf, hst, hrt, hg, hs, ha0, ?_⟩
    rw [hrt']; exact hrest
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl

/-! ## Distinct values -/

def neAllW (x : List SlabLin) : List (List SlabLin) → SlabM Unit
  | [] => pure ()
  | y :: ys => do neW x y; neAllW x ys

def distinctW : List (List SlabLin) → SlabM Unit
  | [] => pure ()
  | x :: xs => do neAllW x xs; distinctW xs

theorem neAllW_noPub (x : List SlabLin) : ∀ ys, Sym.NoPub (neAllW x ys)
  | [] => Sym.NoPub.pure _
  | _ :: ys => Sym.NoPub.bind (neW_noPub _ _) fun _ => neAllW_noPub x ys

theorem distinctW_noPub : ∀ xs, Sym.NoPub (distinctW xs)
  | [] => Sym.NoPub.pure _
  | x :: xs => Sym.NoPub.bind (neAllW_noPub x xs) fun _ => distinctW_noPub xs

theorem neAllW_sound (w : Nat → BitVec 64) (x : List SlabLin) (hx : x.length = 4) :
    ∀ ys, (∀ y ∈ ys, y.length = 4) → SlabSound w (neAllW x ys) (fun _ => ∀ y ∈ ys, linsVal w x ≠ linsVal w y)
  | [], _ => SlabSound.pure w _ (fun _ h => by cases h)
  | y :: ys, hy => by
    unfold neAllW
    apply (neW_sound w x y (by rw [hx, hy y List.mem_cons_self])).step; intro _ h1
    refine (neAllW_sound w x hx ys (fun z hz => hy z (List.mem_cons_of_mem _ hz))).weaken fun _ h2 z hz => ?_
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h1
    · exact h2 z hz

theorem distinctW_sound (w : Nat → BitVec 64) : ∀ xs : List (List SlabLin), (∀ x ∈ xs, x.length = 4) →
    SlabSound w (distinctW xs) (fun _ => (xs.map (linsVal w)).Nodup)
  | [], _ => SlabSound.pure w _ List.nodup_nil
  | x :: xs, hx => by
    unfold distinctW
    apply (neAllW_sound w x (hx x List.mem_cons_self) xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))).step
    intro _ h1
    refine (distinctW_sound w xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))).weaken fun _ h2 => ?_
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact h1 y hy he.symm


/-! ## The frame circuit -/

/-- What a frame's rows return: its slots (the slot, its word before and after, four words
each), its gas and its refund (four limbs each). -/
structure FrameW where
  accs : List (List WWord × List WWord × List WWord)
  gas : List SlabLin
  refund : List SlabLin

structure FrameW.Ok (n : Nat) (o : FrameW) : Prop where
  len : o.accs.length = n
  accs : AccsOk o.accs
  gas : o.gas.length = 4
  refund : o.refund.length = 4

/-- **A frame circuit**: the rows of a lifted frame on the call's words (the caller, the value
and the argument words after the selector, four words each), the code they are about, the
selector, the logs as a function of the target, caller, value and arguments, and the proof that
an accepted frame establishes `TxCall.FrameRuns` for every target and caller. -/
structure FrameCircuit where
  code : ByteArray
  code_ne : code.size ≠ 0
  code_nd : ¬ isValidDelegation code
  sel : List UInt8
  nargs : Nat
  nacc : Nat
  logs : Address → Address → Nat → List Nat → List Log
  body : List WWord → List WWord → List (List WWord) → SlabM FrameW
  noPub : ∀ c v as, Sym.NoPub (body c v as)
  sound : ∀ (w : Nat → BitVec 64) (c v : List WWord) (as : List (List WWord)),
    c.length = 4 → v.length = 4 → as.length = nargs → (∀ a ∈ as, a.length = 4) →
    SlabSound w (body c v as) (fun o => o.Ok nacc ∧ ∀ t caller : Address, caller.toNat = lv w c →
      FrameRuns t code (calldataOf sel (as.map (lv w))) caller (Nat.toU256 (lv w v)) (readsV (accV w o.accs))
        ⟨writesV (accV w o.accs), linsVal w o.gas, linsVal w o.refund, logs t caller (lv w v) (as.map (lv w))⟩)

/-- The circuit's shape: the three account paths, one storage path per slot, the zero bytes of
each argument word. -/
structure TxShape where
  snd : AcctK
  tgt : AcctK
  cb : AcctK
  slots : List UpdateK
  zps : List (List Bool)
  deriving Repr

def TxShape.ok (F : FrameCircuit) (S : TxShape) : Bool :=
  S.snd.ok && S.tgt.ok && S.cb.ok && S.slots.all (·.ok) && S.slots.length == F.nacc &&
    S.zps.length == F.nargs && S.zps.all (·.length == 32) && decide (igOf F.sel S.zps < 2 ^ 24) &&
    decide (flOf F.sel S.zps < 2 ^ 24)

/-- The argument words: public words `12 + j`. -/
def argWords (P : List WWord) (n : Nat) : List (List WWord) := (List.range n).map fun j => wseg P (12 + j)

/-- The published arguments. -/
def pa (pubIo : List (BitVec 64)) (n : Nat) : List Nat := (List.range n).map fun j => Sym.pubNat pubIo (12 + j)

/-- The zero-byte checks of the argument words. -/
def zerosW : List (List WWord) → List (List Bool) → SlabM Unit
  | a :: as, zp :: zps => do
    let m ← Sym.wordMsgW (a.map (·.lin))
    bytesW m zp 0
    zerosW as zps
  | _, _ => pure ()

theorem zerosW_noPub : ∀ (as : List (List WWord)) (zps : List (List Bool)), Sym.NoPub (zerosW as zps)
  | a :: as, zp :: zps => by
    unfold zerosW
    exact Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
      Sym.NoPub.bind (bytesW_noPub _ _ _) fun _ => zerosW_noPub as zps
  | [], _ => by unfold zerosW; exact Sym.NoPub.pure _
  | _ :: _, [] => by unfold zerosW; exact Sym.NoPub.pure _

/-- What the zero-byte checks say of argument `j`. -/
def ZerosOk (args : List Nat) (zps : List (List Bool)) : Prop :=
  ∀ j, j < args.length → (zps.getD j []).length = 32 ∧ ∀ i, i < 32 →
    ((Nat.toU256 (args.getD j 0)).toBytes.getD i 0 = 0 ↔ (zps.getD j []).getD i false = true)

theorem zerosW_sound (w : Nat → BitVec 64) : ∀ (as : List (List WWord)) (zps : List (List Bool)),
    as.length = zps.length → (∀ a ∈ as, a.length = 4) → (∀ zp ∈ zps, zp.length = 32) →
    SlabSound w (zerosW as zps) (fun _ => ZerosOk (as.map (lv w)) zps)
  | [], [], _, _, _ => by unfold zerosW; exact SlabSound.pure w _ (fun j hj => absurd hj (by simp))
  | a :: as, zp :: zps, hl, ha, hz => by
    unfold zerosW
    have ha4 := ha a List.mem_cons_self
    apply (wordMsg_bytes w _ (by simp [ha4])).step; intro m ⟨hm, hmx⟩
    apply (bytesW_sound w m hm zp 0 (by rw [hz zp List.mem_cons_self])).step; intro _ h0
    refine (zerosW_sound w as zps (by simpa using hl) (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      (fun z hz' => hz z (List.mem_cons_of_mem _ hz'))).weaken fun _ h1 j hj => ?_
    cases j with
    | zero =>
      refine ⟨hz zp List.mem_cons_self, fun i hi => ?_⟩
      have := h0 i (by rw [hz zp List.mem_cons_self]; exact hi)
      rw [Nat.zero_add, hmx] at this
      have hu : u256Of ((a.map (·.lin)).map (·.eval w)) = Nat.toU256 (lv w a) := by
        rw [← toU256_toNat (u256Of _), ← (holds_u256Of w _ (by simp [ha4])).2]; rfl
      rw [hu] at this
      simpa using this
    | succ j => simpa using h1 j (by simpa using hj)
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-! ## The transaction's arithmetic -/

/-- Gas used: the intrinsic gas plus the frame's, less the refund capped at a fifth of it, and at
least the call data floor. -/
def gasUsedOf (ig fl g rf : Nat) : Nat := max (ig + g - min ((ig + g) / 5) rf) fl

theorem low64 (w : Nat → BitVec 64) (P : List WWord) (i : Nat) (hP : 4 * i + 4 ≤ P.length)
    (h : linsVal w (Sym.chunk P i) < 2 ^ 64) :
    linsVal w [(P.getD (4 * i) default).lin] = linsVal w (Sym.chunk P i) := by
  have hc : Sym.chunk P i = [(P.getD (4 * i) default).lin, (P.getD (4 * i + 1) default).lin,
      (P.getD (4 * i + 2) default).lin, (P.getD (4 * i + 3) default).lin] := by
    unfold Sym.chunk
    rw [take4 default _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hc] at h ⊢
  simp only [linsVal] at h ⊢
  omega

theorem max_of_flag (w : Nat → BitVec 64) (f : SlabLin) (hf : CarryBit w f) (a b : Nat) (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) (hv : (f.eval w).toNat = if a < b then 1 else 0) :
    (if bit0 w f = 1 then Nat.toU256 b else Nat.toU256 a).toNat = max a b := by
  rcases carryBit_cases hf with ⟨he, hb0⟩ | ⟨he, hb0⟩
  · rw [he] at hv
    have : ¬ a < b := by intro h; rw [if_pos h] at hv; exact absurd hv (by decide)
    rw [hb0, if_neg (by decide), U256.toNat_toU256_of_lt ha]; omega
  · rw [he] at hv
    have : a < b := Decidable.byContradiction fun h => by rw [if_neg h] at hv; exact absurd hv (by decide)
    rw [hb0, if_pos rfl, U256.toNat_toU256_of_lt hb]; omega

theorem five_take (w : Nat → BitVec 64) (m : List SlabLin) (hm : m.length = 5)
    (h : linsVal w [m.getD 4 SlabLin.zero] = linsVal w [SlabLin.zero]) :
    linsVal w (m.take 4) = linsVal w m := by
  rw [linsVal_five w m hm, h]; simp [linsVal, eval_zero]

/-- Admission's comparisons on the public words, and the floor against the gas limit. -/
def admitW (P : List WWord) (fl : Nat) : SlabM Unit := do
  neW (Sym.chunk P 9) (constLins (2 ^ 64 - 1))
  leW (Sym.chunk P 10) (constLins (2 ^ 24 - 1))
  leW (constLins fl) (Sym.chunk P 10)
  leW (Sym.chunk P 7) (Sym.chunk P 6)
  leW (Sym.chunk P 8) (Sym.chunk P 6)
  leW (constLins 65536) (Sym.chunk P 3)
  neW (Sym.chunk P 2) (Sym.chunk P 3)
  neW (Sym.chunk P 2) (Sym.chunk P 4)
  neW (Sym.chunk P 3) (Sym.chunk P 4)

structure AdmitOk (pubIo : List (BitVec 64)) (fl : Nat) : Prop where
  nonce : Sym.pubNat pubIo 9 ≠ 2 ^ 64 - 1
  gasLe : Sym.pubNat pubIo 10 ≤ 2 ^ 24 - 1
  flLe : fl ≤ Sym.pubNat pubIo 10
  prio : Sym.pubNat pubIo 7 ≤ Sym.pubNat pubIo 6
  base : Sym.pubNat pubIo 8 ≤ Sym.pubNat pubIo 6
  rcpBig : 65536 ≤ Sym.pubNat pubIo 3
  dst : Sym.pubNat pubIo 2 ≠ Sym.pubNat pubIo 3
  dsc : Sym.pubNat pubIo 2 ≠ Sym.pubNat pubIo 4
  dtc : Sym.pubNat pubIo 3 ≠ Sym.pubNat pubIo 4

theorem admitW_noPub (P : List WWord) (fl : Nat) : Sym.NoPub (admitW P fl) := by
  unfold admitW
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (neW_noPub _ _) fun _ => ?_
  exact neW_noPub _ _

theorem admitW_sound (w : Nat → BitVec 64) (P : List WWord) (hP : 48 ≤ P.length) (fl : Nat) (hfl : fl < 2 ^ 64) :
    SlabSound w (admitW P fl) (fun _ => AdmitOk (P.map (·.val w)) fl) := by
  have hc : ∀ i, i < 12 → (Sym.chunk P i).length = 4 := fun i hi => Sym.chunk_length _ _ (by omega)
  have hv : ∀ i, linsVal w (Sym.chunk P i) = Sym.pubNat (P.map (·.val w)) i := Sym.linsVal_chunk w P
  unfold admitW
  apply (neW_sound w _ _ (by rw [hc 9 (by decide)]; rfl)).step; intro _ h1
  apply (leW_sound w _ _ (by rw [hc 10 (by decide)]; rfl)).step; intro _ h2
  apply (leW_sound w _ _ (by rw [hc 10 (by decide)]; rfl)).step; intro _ h3
  apply (leW_sound w _ _ (by rw [hc 7 (by decide), hc 6 (by decide)])).step; intro _ h4
  apply (leW_sound w _ _ (by rw [hc 8 (by decide), hc 6 (by decide)])).step; intro _ h5
  apply (leW_sound w _ _ (by rw [hc 3 (by decide)]; rfl)).step; intro _ h6
  apply (neW_sound w _ _ (by rw [hc 2 (by decide), hc 3 (by decide)])).step; intro _ h7
  apply (neW_sound w _ _ (by rw [hc 2 (by decide), hc 4 (by decide)])).step; intro _ h8
  refine (neW_sound w _ _ (by rw [hc 3 (by decide), hc 4 (by decide)])).weaken fun _ h9 => ?_
  rw [hv, linsVal_constLins w _ (by decide)] at h1 h2
  rw [hv, linsVal_constLins w _ hfl] at h3
  rw [hv, linsVal_constLins w _ (by decide)] at h6
  rw [hv, hv] at h4 h5 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Gas used, checked against the word `U`: `used = ig + g` (at most `G`), `q = used / 5` (a
prover's word: `5 q ≤ used ≤ 5 q + 4`), `max (used − min (q, r), fl)`. -/
def gasW (ig fl : Nat) (g r G U : List SlabLin) : SlabM Unit := do
  let q ← allocPrivVec 4
  let used ← addExactW (constLins ig) g
  leW used G
  let q2 ← addExactW (q.words.map (·.lin)) (q.words.map (·.lin))
  let q4 ← addExactW q2 q2
  let q5 ← addExactW q4 (q.words.map (·.lin))
  leW q5 used
  let q9 ← addExactW q5 (constLins 4)
  leW used q9
  let f1 ← subW (q.words.map (·.lin)) r
  let mn ← Sym.selectW f1.2 (q.words.map (·.lin)) r
  let u ← subExactW used mn
  let f2 ← subW u (constLins fl)
  let gu ← Sym.selectW f2.2 (constLins fl) u
  eqW gu U

theorem gasW_noPub (ig fl : Nat) (g r G U : List SlabLin) : Sym.NoPub (gasW ig fl g r G U) := by
  unfold gasW
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (subW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.selectW_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (subW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.selectW_noPub _ _ _) fun _ => ?_
  exact eqW_noPub _ _

theorem gasW_sound (w : Nat → BitVec 64) (ig fl : Nat) (hig : ig < 2 ^ 64) (hfl : fl < 2 ^ 64)
    (g r G U : List SlabLin) (hg : g.length = 4) (hr : r.length = 4) (hG : G.length = 4) (hU : U.length = 4) :
    SlabSound w (gasW ig fl g r G U) (fun _ => ig + linsVal w g ≤ linsVal w G ∧
      linsVal w U = gasUsedOf ig fl (linsVal w g) (linsVal w r)) := by
  unfold gasW
  apply (allocPrivVec_sound w _).step; intro q _
  have hql : (q.words.map (·.lin)).length = 4 := by simp [q.len_eq]
  apply (addExactW_sound w _ g (by rw [hg]; rfl)).step; intro used ⟨husl, husv⟩
  apply (leW_sound w used G (by rw [husl, hG]; rfl)).step; intro _ hUG
  apply (addExactW_sound w (q.words.map (·.lin)) (q.words.map (·.lin)) rfl).step; intro q2 ⟨hq2l, hq2v⟩
  apply (addExactW_sound w q2 q2 rfl).step; intro q4 ⟨hq4l, hq4v⟩
  apply (addExactW_sound w q4 (q.words.map (·.lin)) (by rw [hq4l, hq2l])).step; intro q5 ⟨hq5l, hq5v⟩
  apply (leW_sound w q5 used (by rw [hq5l, hq4l, hq2l, hql, husl]; rfl)).step; intro _ h5le
  apply (addExactW_sound w q5 (constLins 4) (by rw [hq5l, hq4l, hq2l, hql]; rfl)).step; intro q9 ⟨hq9l, hq9v⟩
  apply (leW_sound w used q9 (by rw [hq9l, hq5l, hq4l, hq2l, hql, husl]; rfl)).step; intro _ hle9
  apply (subW_sound w (q.words.map (·.lin)) r (by rw [hql, hr])).step; intro f1 ⟨_, _, hf1c, hf1v⟩
  apply (Sym.selectW_sound w f1.2 (q.words.map (·.lin)) r (Nat.toU256 (linsVal w (q.words.map (·.lin))))
    (Nat.toU256 (linsVal w r)) hf1c
    ⟨hql, (U256.toNat_toU256_of_lt (lt256 w _ hql)).symm⟩
    ⟨hr, (U256.toNat_toU256_of_lt (lt256 w _ hr)).symm⟩).step; intro mn ⟨hmnl, hmnv⟩
  rw [min_of_flag w f1.2 hf1c _ _ (lt256 w _ hql) (lt256 w _ hr) hf1v] at hmnv
  apply (subExactW_sound w used mn (by rw [husl, hmnl]; simp [constLins])).step; intro u ⟨hul, humn, huv⟩
  have hul4 : u.length = 4 := by rw [hul, husl]; simp [constLins]
  apply (subW_sound w u (constLins fl) (by rw [hul4]; rfl)).step; intro f2 ⟨_, _, hf2c, hf2v⟩
  rw [linsVal_constLins w _ hfl] at hf2v
  apply (Sym.selectW_sound w f2.2 _ u (Nat.toU256 fl) (Nat.toU256 (linsVal w u)) hf2c
    ⟨rfl, by rw [linsVal_constLins w _ hfl, U256.toNat_toU256_of_lt (by omega)]⟩
    ⟨hul4, (U256.toNat_toU256_of_lt (lt256 w _ hul4)).symm⟩).step
  intro gu ⟨hgul, hguv⟩
  rw [max_of_flag w f2.2 hf2c _ _ (lt256 w _ hul4) (by omega) hf2v] at hguv
  refine (eqW_sound w gu U (by rw [hgul, hU])).weaken fun _ hGU => ?_
  rw [husv, linsVal_constLins w _ hig] at hUG humn huv hle9 h5le
  rw [hq9v, linsVal_constLins w _ (by decide), hq5v, hq4v, hq2v] at hle9
  rw [hq5v, hq4v, hq2v] at h5le
  have hqv : linsVal w (q.words.map (·.lin)) = (ig + linsVal w g) / 5 := by omega
  rw [hqv] at hmnv
  refine ⟨hUG, ?_⟩
  rw [← hGU, hguv, huv, hmnv]; rfl

/-- The fees and balances: the nonce plus one; the effective price; `gasLimit × feeCap` plus the
value at most the sender's balance `bs`; the sender's balance less `gasUsed × price` and the
value; the coinbase's `bc` plus `gasUsed × (price − baseFee)`; the target's `bt` plus the value.
Returns the nonce after and the three balances after. -/
def feeW (P : List WWord) (bs bc bt : List SlabLin) :
    SlabM (List SlabLin × List SlabLin × List SlabLin × List SlabLin) := do
  let n1 ← addExactW (Sym.chunk P 9) (constLins 1)
  let d ← subExactW (Sym.chunk P 6) (Sym.chunk P 8)
  let f ← subW (Sym.chunk P 7) d
  let e0 ← Sym.selectW f.2 (Sym.chunk P 7) d
  let e ← addExactW e0 (Sym.chunk P 8)
  let m ← mulW (Sym.chunk P 6) [(P.getD 40 default).lin]
  eqW [m.getD 4 SlabLin.zero] [SlabLin.zero]
  let sm ← addExactW (m.take 4) (Sym.chunk P 5)
  leW sm bs
  let c1 ← mulW e [(P.getD 44 default).lin]
  eqW [c1.getD 4 SlabLin.zero] [SlabLin.zero]
  let bs1 ← subExactW bs (c1.take 4)
  let bs' ← subExactW bs1 (Sym.chunk P 5)
  let pe ← subExactW e (Sym.chunk P 8)
  let c2 ← mulW pe [(P.getD 44 default).lin]
  eqW [c2.getD 4 SlabLin.zero] [SlabLin.zero]
  let bc' ← addExactW bc (c2.take 4)
  let bt' ← addExactW bt (Sym.chunk P 5)
  return (n1, bs', bc', bt')

theorem feeW_noPub (P : List WWord) (bs bc bt : List SlabLin) : Sym.NoPub (feeW P bs bc bt) := by
  unfold feeW
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (subW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.selectW_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (mulW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (mulW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (mulW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (addExactW_noPub _ _) fun _ => ?_
  exact Sym.NoPub.pure _

/-- What `feeW` says, given the gas limit and gas used below `2 ^ 64`. -/
structure FeeOk (pubIo : List (BitVec 64)) (bs bc bt : Nat) (n1 bs' bc' bt' : Nat) : Prop where
  nonce' : n1 = Sym.pubNat pubIo 9 + 1
  over : Sym.pubNat pubIo 10 * Sym.pubNat pubIo 6 < 2 ^ 256
  cover : Sym.pubNat pubIo 10 * Sym.pubNat pubIo 6 + Sym.pubNat pubIo 5 ≤ bs
  pay : Sym.pubNat pubIo 11 * effPrice pubIo + Sym.pubNat pubIo 5 ≤ bs
  bal' : bs' = bs - Sym.pubNat pubIo 11 * effPrice pubIo - Sym.pubNat pubIo 5
  cbFit : bc + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8) < 2 ^ 256
  cb' : bc' = bc + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8)
  tFit : bt + Sym.pubNat pubIo 5 < 2 ^ 256
  t' : bt' = bt + Sym.pubNat pubIo 5

theorem feeW_sound (w : Nat → BitVec 64) (P : List WWord) (hP : 48 ≤ P.length) (bs bc bt : List SlabLin)
    (hbs : bs.length = 4) (hbc : bc.length = 4) (hbt : bt.length = 4) :
    SlabSound w (feeW P bs bc bt) (fun r => r.1.length = 4 ∧ r.2.1.length = 4 ∧ r.2.2.1.length = 4 ∧
      r.2.2.2.length = 4 ∧ (Sym.pubNat (P.map (·.val w)) 10 < 2 ^ 64 → Sym.pubNat (P.map (·.val w)) 11 < 2 ^ 64 →
      FeeOk (P.map (·.val w)) (linsVal w bs) (linsVal w bc) (linsVal w bt)
        (linsVal w r.1) (linsVal w r.2.1) (linsVal w r.2.2.1) (linsVal w r.2.2.2))) := by
  have hc : ∀ i, i < 12 → (Sym.chunk P i).length = 4 := fun i hi => Sym.chunk_length _ _ (by omega)
  have hv : ∀ i, linsVal w (Sym.chunk P i) = Sym.pubNat (P.map (·.val w)) i := Sym.linsVal_chunk w P
  unfold feeW
  apply (addExactW_sound w _ _ (by rw [hc 9 (by decide)]; rfl)).step; intro n1 ⟨hn1l, hn1⟩
  apply (subExactW_sound w _ _ (by rw [hc 6 (by decide), hc 8 (by decide)])).step; intro d ⟨hdl, hdle, hd⟩
  apply (subW_sound w _ d (by rw [hc 7 (by decide), hdl, hc 6 (by decide)])).step; intro f ⟨_, _, hfc, hfv⟩
  rw [hc 6 (by decide)] at hdl
  apply (Sym.selectW_sound w f.2 _ d (Nat.toU256 (linsVal w (Sym.chunk P 7)))
    (Nat.toU256 (linsVal w d)) hfc
    ⟨hc 7 (by decide), (U256.toNat_toU256_of_lt (lt256 w _ (hc 7 (by decide)))).symm⟩
    ⟨hdl, (U256.toNat_toU256_of_lt (lt256 w _ hdl)).symm⟩).step; intro e0 ⟨he0l, he0⟩
  rw [min_of_flag w f.2 hfc _ _ (lt256 w _ (hc 7 (by decide))) (lt256 w _ hdl) hfv] at he0
  apply (addExactW_sound w e0 _ (by rw [he0l, hc 8 (by decide)])).step; intro e ⟨hel, he⟩
  rw [he0l] at hel
  apply (mulW_sound w _ [(P.getD 40 default).lin]).step; intro m ⟨hmlen, hm⟩
  rw [hc 6 (by decide)] at hmlen
  apply (eqW_sound w [m.getD 4 SlabLin.zero] [SlabLin.zero] rfl).step; intro _ hm4
  have hm4l : (m.take 4).length = 4 := by simp [hmlen]
  apply (addExactW_sound w (m.take 4) _ (by rw [hm4l, hc 5 (by decide)])).step; intro sm ⟨hsml, hsm⟩
  apply (leW_sound w sm bs (by rw [hsml, hm4l, hbs])).step; intro _ hcover
  apply (mulW_sound w e [(P.getD 44 default).lin]).step; intro c1 ⟨hc1len, hc1v⟩
  rw [hel] at hc1len
  apply (eqW_sound w [c1.getD 4 SlabLin.zero] [SlabLin.zero] rfl).step; intro _ hc14
  have hc14l : (c1.take 4).length = 4 := by simp [hc1len]
  apply (subExactW_sound w bs (c1.take 4) (by rw [hbs, hc14l])).step; intro bs1 ⟨hbs1l, hle1, hbs1⟩
  apply (subExactW_sound w bs1 _ (by rw [hbs1l, hbs, hc 5 (by decide)])).step; intro bs' ⟨hbs'l, hle2, hbs'⟩
  apply (subExactW_sound w e _ (by rw [hel, hc 8 (by decide)])).step; intro pe ⟨hpel, hle3, hpe⟩
  rw [hel] at hpel
  apply (mulW_sound w pe [(P.getD 44 default).lin]).step; intro c2 ⟨hc2len, hc2v⟩
  rw [hpel] at hc2len
  apply (eqW_sound w [c2.getD 4 SlabLin.zero] [SlabLin.zero] rfl).step; intro _ hc24
  have hc24l : (c2.take 4).length = 4 := by simp [hc2len]
  apply (addExactW_sound w bc (c2.take 4) (by rw [hbc, hc24l])).step; intro bc' ⟨hbc'l, hbc'⟩
  apply (addExactW_sound w bt _ (by rw [hbt, hc 5 (by decide)])).step; intro bt' ⟨hbt'l, hbt'⟩
  refine SlabSound.pure w _ ⟨by rw [hn1l, hc 9 (by decide)], by rw [hbs'l, hbs1l, hbs], by rw [hbc'l, hbc],
    by rw [hbt'l, hbt], fun hG64 hU64 => ?_⟩
  dsimp only
  rw [hv, linsVal_constLins w _ (by decide)] at hn1
  rw [hv, hv] at hd hdle
  rw [hv] at he0 he hbs' hle2 hle3 hpe hbt' hsm
  have hGlow := low64 w P 10 (by omega) (by rw [hv]; exact hG64)
  have hUlow := low64 w P 11 (by omega) (by rw [hv]; exact hU64)
  rw [show 4 * 10 = 40 from rfl, hv] at hGlow
  rw [show 4 * 11 = 44 from rfl, hv] at hUlow
  rw [hGlow, hv] at hm
  rw [hUlow] at hc1v hc2v
  have hmv := (five_take w m hmlen hm4).trans hm
  have hc1v' := (five_take w c1 hc1len hc14).trans hc1v
  have hc2v' := (five_take w c2 hc2len hc24).trans hc2v
  rw [hmv] at hsm
  rw [hc1v'] at hle1 hbs1
  rw [hc2v', hpe] at hbc'
  have heff : linsVal w e = effPrice (P.map (·.val w)) := by rw [he, he0, hd]; rfl
  rw [heff] at hbs1 hle1 hbc'
  have hover : Sym.pubNat (P.map (·.val w)) 6 * Sym.pubNat (P.map (·.val w)) 10 < 2 ^ 256 := by
    rw [← hmv]; exact lt256 w _ hm4l
  refine ⟨hn1, by rw [Nat.mul_comm]; exact hover, by rw [Nat.mul_comm, ← hsm]; exact hcover,
    by rw [Nat.mul_comm]; omega, by rw [hbs', hbs1, Nat.mul_comm], ?_, by rw [hbc', Nat.mul_comm],
    by rw [← hbt']; exact lt256 w _ (hbt'l.trans hbt), hbt'⟩
  rw [Nat.mul_comm, ← hbc']; exact lt256 w _ (hbc'l.trans hbc)

/-! ## The transaction circuit -/

/-- Where a call circuit puts its prover's words: the roots between the pieces (`mid`), the
sender's (`sA`), target's (`tA`) and coinbase's (`cA`) account words, the target's storage root
after the slots (`sE`), the first word of each account path's child digests (`sbS`, `sbT`, `sbC`),
the frame's words (`o`), and each slot's key words and first child-digest word (`ks`). -/
structure CallVecs where
  mid : List WWord
  sA : List WWord
  tA : List WWord
  cA : List WWord
  sE : List WWord
  sbS : Nat
  sbT : Nat
  sbC : Nat
  o : FrameW
  ks : List (List Nat × Nat)

/-- The rows after the public words: the prover's words (the roots between the account pieces,
the sender's balance and storage root, the target's nonce, balance and storage root before, the
coinbase's nonce, balance, storage root and code hash, the target's code hash, the child digests
of the three paths), the frame, the call data's zero bytes, admission, gas, fees, the code hash,
the slots and the three accounts. -/
def callBody (F : FrameCircuit) (S : TxShape) (pub : WVec (48 + 4 * F.nargs)) : SlabM CallVecs := do
  let mid ← allocPrivVec 8
  let sA ← allocPrivVec 8
  let tA ← allocPrivVec 12
  let cA ← allocPrivVec 16
  let ch ← allocPrivVec 4
  let stS ← allocPrivVec (64 * S.snd.shape.length)
  let stT ← allocPrivVec (64 * S.tgt.shape.length)
  let stC ← allocPrivVec (64 * S.cb.shape.length)
  let o ← F.body (wseg pub.words 2) (wseg pub.words 5) (argWords pub.words F.nargs)
  zerosW (argWords pub.words F.nargs) S.zps
  admitW pub.words (flOf F.sel S.zps)
  gasW (igOf F.sel S.zps) (flOf F.sel S.zps) o.gas o.refund (Sym.chunk pub.words 10) (Sym.chunk pub.words 11)
  let r ← feeW pub.words (Sym.chunk sA.words 0) (Sym.chunk cA.words 1) (Sym.chunk tA.words 1)
  emitRows (List.zipWith SlabAndRow.eqLin (ch.words.map (·.lin)) (constWords (kec F.code.data.toList)))
  distinctW (o.accs.map fun a => a.1.map (·.lin))
  let sE ← slotsBody S.slots o.accs (wseg tA.words 2)
  let ks ← addrKeyW (Sym.chunk pub.words 2)
  let kt ← addrKeyW (Sym.chunk pub.words 3)
  let kc ← addrKeyW (Sym.chunk pub.words 4)
  let ec ← keccakLayW (segsLen []) (segLay 0 [])
  acctBodyK S.snd ⟨pub.words.take 4, mid.words.take 4, Sym.chunk pub.words 9, Sym.chunk sA.words 0, r.1, r.2.1,
    si sA.words 1, ec.indices, si sA.words 1, ec.indices⟩ ks stS
  acctBodyK S.tgt ⟨mid.words.take 4, (mid.words.drop 4).take 4, Sym.chunk tA.words 0, Sym.chunk tA.words 1,
    Sym.chunk tA.words 0, r.2.2.2, si tA.words 2, ch.indices, sE.1.map (·.idx), ch.indices⟩ kt stT
  acctBodyK S.cb ⟨(mid.words.drop 4).take 4, (pub.words.drop 4).take 4, Sym.chunk cA.words 0, Sym.chunk cA.words 1,
    Sym.chunk cA.words 0, r.2.2.1, si cA.words 2, si cA.words 3, si cA.words 2, si cA.words 3⟩ kc stC
  return ⟨mid.words, sA.words, tA.words, cA.words, sE.1, (stS.words.headD default).idx, (stT.words.headD default).idx,
    (stC.words.headD default).idx, o, sE.2⟩

def callM (F : FrameCircuit) (S : TxShape) : SlabM (WVec (48 + 4 * F.nargs)) := do
  let pub ← allocPubVec (48 + 4 * F.nargs)
  let _ ← callBody F S pub
  return pub

/-- The circuit of a call to `F`'s code with the shape `S`. -/
def callCircuit (F : FrameCircuit) (S : TxShape) : SlabCircuit := SlabM.build (callM F S)

theorem callBody_noPub (F : FrameCircuit) (S : TxShape) (pub : WVec (48 + 4 * F.nargs)) :
    Sym.NoPub (callBody F S pub) := by
  unfold callBody
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (F.noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (zerosW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (admitW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (gasW_noPub _ _ _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (feeW_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (distinctW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (slotsBody_noPub _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (addrKeyW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (addrKeyW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (addrKeyW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (acctBodyK_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (acctBodyK_noPub _ _ _ _) fun _ => ?_
  exact Sym.NoPub.bind (acctBodyK_noPub _ _ _ _) fun _ => Sym.NoPub.pure _


/-! ## What an accepted circuit says, on numbers and bytes -/

/-- The values the witness chooses. -/
structure CallWit where
  R1 : Raw
  R2 : Raw
  bs : Nat
  ss : Raw
  nt : Nat
  bt : Nat
  s0 : Raw
  sE : Raw
  nc : Nat
  bc : Nat
  sc : Raw
  cc : Raw
  accs : List (Nat × Nat × Nat)
  g : Nat
  rf : Nat
  P1 : Node
  P1' : Node
  P2 : Node
  P2' : Node
  P3 : Node
  P3' : Node
  /-- The opened storage paths, one per slot, before and after its write. -/
  ps : List (Node × Node)

/-- **What an accepted `callCircuit F S` says.** -/
structure CallOk (F : FrameCircuit) (S : TxShape) (pubIo : List (BitVec 64)) (z : CallWit) : Prop where
  admit : AdmitOk pubIo (flOf F.sel S.zps)
  usedLe : igOf F.sel S.zps + z.g ≤ Sym.pubNat pubIo 10
  used : Sym.pubNat pubIo 11 = gasUsedOf (igOf F.sel S.zps) (flOf F.sel S.zps) z.g z.rf
  fee : FeeOk pubIo z.bs z.bc z.bt (Sym.pubNat pubIo 9 + 1)
    (z.bs - Sym.pubNat pubIo 11 * effPrice pubIo - Sym.pubNat pubIo 5)
    (z.bc + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8)) (z.bt + Sym.pubNat pubIo 5)
  zeros : ZerosOk (pa pubIo F.nargs) S.zps
  lens : z.R1.length = 32 ∧ z.R2.length = 32 ∧ z.ss.length = 32 ∧ z.s0.length = 32 ∧ z.sE.length = 32 ∧
    z.sc.length = 32 ∧ z.cc.length = 32
  small : z.bs < 2 ^ 256 ∧ z.nt < 2 ^ 256 ∧ z.bt < 2 ^ 256 ∧ z.nc < 2 ^ 256 ∧ z.bc < 2 ^ 256
  accsSmall : ∀ e ∈ z.accs, e.1 < 2 ^ 256 ∧ e.2.1 < 2 ^ 256 ∧ e.2.2 < 2 ^ 256
  nodup : (z.accs.map (·.1)).Nodup
  slots : SlotsV z.accs z.ps z.s0 z.sE
  snd : Step z.P1 z.P1' (pubBytes pubIo 0) z.R1 (keyOfNat (Sym.pubNat pubIo 2))
    (acctVal (Sym.pubNat pubIo 9) z.bs z.ss (kec []))
    (acctVal (Sym.pubNat pubIo 9 + 1) (z.bs - Sym.pubNat pubIo 11 * effPrice pubIo - Sym.pubNat pubIo 5) z.ss (kec []))
  tgt : Step z.P2 z.P2' z.R1 z.R2 (keyOfNat (Sym.pubNat pubIo 3))
    (acctVal z.nt z.bt z.s0 (kec F.code.data.toList))
    (acctVal z.nt (z.bt + Sym.pubNat pubIo 5) z.sE (kec F.code.data.toList))
  cb : Step z.P3 z.P3' z.R2 (pubBytes pubIo 1) (keyOfNat (Sym.pubNat pubIo 4))
    (acctVal z.nc z.bc z.sc z.cc)
    (acctVal z.nc (z.bc + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8)) z.sc z.cc)
  frame : ∀ t caller : Address, caller.toNat = Sym.pubNat pubIo 2 →
    FrameRuns t F.code (calldataOf F.sel (pa pubIo F.nargs)) caller (Nat.toU256 (Sym.pubNat pubIo 5))
      (readsV z.accs) ⟨writesV z.accs, z.g, z.rf, F.logs t caller (Sym.pubNat pubIo 5) (pa pubIo F.nargs)⟩

/-- **The openings a witness spells.** The values and paths of `CallWit` that a witness `w` of a
call circuit holds in the words `v` it allocates: the roots between the pieces, the account words
and the frame's slots, gas and refund are those words; each account path is built over its stub
words (`acctPathK`) at the key of the published address, with the leaf before and after the
published call; each storage path over its slot's stub words (`slotPaths`). -/
def callWitV (F : FrameCircuit) (S : TxShape) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) (v : CallVecs) :
    CallWit where
  R1 := wordBytes w ((v.mid.take 4).map (·.idx))
  R2 := wordBytes w (((v.mid.drop 4).take 4).map (·.idx))
  bs := linsVal w (Sym.chunk v.sA 0)
  ss := pubBytes (v.sA.map (·.val w)) 1
  nt := linsVal w (Sym.chunk v.tA 0)
  bt := linsVal w (Sym.chunk v.tA 1)
  s0 := wordBytes w ((wseg v.tA 2).map (·.idx))
  sE := wordBytes w (v.sE.map (·.idx))
  nc := linsVal w (Sym.chunk v.cA 0)
  bc := linsVal w (Sym.chunk v.cA 1)
  sc := pubBytes (v.cA.map (·.val w)) 2
  cc := pubBytes (v.cA.map (·.val w)) 3
  accs := accV w v.o.accs
  g := linsVal w v.o.gas
  rf := linsVal w v.o.refund
  P1 := acctPathK S.snd.shape w v.sbS (keyBytes (Sym.pubNat pubIo 2))
    (acctVal (Sym.pubNat pubIo 9) (linsVal w (Sym.chunk v.sA 0)) (pubBytes (v.sA.map (·.val w)) 1) (kec []))
  P1' := acctPathK S.snd.shape w v.sbS (keyBytes (Sym.pubNat pubIo 2))
    (acctVal (Sym.pubNat pubIo 9 + 1)
      (linsVal w (Sym.chunk v.sA 0) - Sym.pubNat pubIo 11 * effPrice pubIo - Sym.pubNat pubIo 5)
      (pubBytes (v.sA.map (·.val w)) 1) (kec []))
  P2 := acctPathK S.tgt.shape w v.sbT (keyBytes (Sym.pubNat pubIo 3))
    (acctVal (linsVal w (Sym.chunk v.tA 0)) (linsVal w (Sym.chunk v.tA 1)) (wordBytes w ((wseg v.tA 2).map (·.idx)))
      (kec F.code.data.toList))
  P2' := acctPathK S.tgt.shape w v.sbT (keyBytes (Sym.pubNat pubIo 3))
    (acctVal (linsVal w (Sym.chunk v.tA 0)) (linsVal w (Sym.chunk v.tA 1) + Sym.pubNat pubIo 5)
      (wordBytes w (v.sE.map (·.idx))) (kec F.code.data.toList))
  P3 := acctPathK S.cb.shape w v.sbC (keyBytes (Sym.pubNat pubIo 4))
    (acctVal (linsVal w (Sym.chunk v.cA 0)) (linsVal w (Sym.chunk v.cA 1)) (pubBytes (v.cA.map (·.val w)) 2)
      (pubBytes (v.cA.map (·.val w)) 3))
  P3' := acctPathK S.cb.shape w v.sbC (keyBytes (Sym.pubNat pubIo 4))
    (acctVal (linsVal w (Sym.chunk v.cA 0))
      (linsVal w (Sym.chunk v.cA 1) + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8))
      (pubBytes (v.cA.map (·.val w)) 2) (pubBytes (v.cA.map (·.val w)) 3))
  ps := slotPaths w S.slots v.o.accs v.ks

theorem argWords_spec (P : List WWord) (n : Nat) (hP : P.length = 48 + 4 * n) :
    (argWords P n).length = n ∧ ∀ a ∈ argWords P n, a.length = 4 := by
  refine ⟨by simp [argWords], fun a ha => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  exact wseg_length _ _ (by simp at hj; omega)

theorem argWords_vals (w : Nat → BitVec 64) (P : List WWord) (n : Nat) :
    (argWords P n).map (lv w) = pa (P.map (·.val w)) n := by
  simp only [argWords, pa, List.map_map]
  apply List.map_congr_left
  intro j _
  exact lv_wseg w P (12 + j)

theorem callBody_sound (w : Nat → BitVec 64) (F : FrameCircuit) (S : TxShape) (hS : S.ok F = true)
    (pub : WVec (48 + 4 * F.nargs)) :
    SlabSound w (callBody F S pub) (fun v => ∃ z, z = callWitV F S w (pub.words.map (·.val w)) v ∧
      CallOk F S (pub.words.map (·.val w)) z) := by
  simp only [TxShape.ok, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hU⟩, hUl⟩, hZl⟩, hZ32⟩, hig⟩, hfl⟩ := hS
  have hPl : pub.words.length = 48 + 4 * F.nargs := pub.len_eq
  have hc : ∀ i, i < 12 → (Sym.chunk pub.words i).length = 4 := fun i hi => chunk_len _ _ i hPl (by omega)
  have hv : ∀ i, linsVal w (Sym.chunk pub.words i) = Sym.pubNat (pub.words.map (·.val w)) i :=
    Sym.linsVal_chunk w pub.words
  obtain ⟨hAl, hAe⟩ := argWords_spec pub.words F.nargs hPl
  unfold callBody
  apply (allocPrivVec_sound w _).step; intro mid _
  apply (allocPrivVec_sound w _).step; intro sA _
  apply (allocPrivVec_sound w _).step; intro tA _
  apply (allocPrivVec_sound w _).step; intro cA _
  apply (allocPrivVec_sound w _).step; intro ch _
  apply (allocPrivVec_sound w _).step; intro stS _
  apply (allocPrivVec_sound w _).step; intro stT _
  apply (allocPrivVec_sound w _).step; intro stC _
  have hml := mid.len_eq
  have hsl := sA.len_eq
  have htl := tA.len_eq
  have hcl := cA.len_eq
  have hs0 : (Sym.chunk sA.words 0).length = 4 := chunk_len _ 8 0 hsl (by omega)
  have ht0 : (Sym.chunk tA.words 0).length = 4 := chunk_len _ 12 0 htl (by omega)
  have ht1 : (Sym.chunk tA.words 1).length = 4 := chunk_len _ 12 1 htl (by omega)
  have hc0 : (Sym.chunk cA.words 0).length = 4 := chunk_len _ 16 0 hcl (by omega)
  have hc1 : (Sym.chunk cA.words 1).length = 4 := chunk_len _ 16 1 hcl (by omega)
  apply (F.sound w (wseg pub.words 2) (wseg pub.words 5) (argWords pub.words F.nargs)
    (wseg_length _ _ (by omega)) (wseg_length _ _ (by omega)) hAl hAe).step
  intro o ⟨hoOk, hframe⟩
  apply (zerosW_sound w _ S.zps (by rw [hAl, hZl]) hAe hZ32).step; intro _ hzeros
  apply (admitW_sound w pub.words (by omega) _ (by omega)).step; intro _ hadm
  apply (gasW_sound w _ _ (by omega) (by omega) o.gas o.refund _ _ hoOk.gas hoOk.refund (hc 10 (by decide))
    (hc 11 (by decide))).step; intro _ ⟨hUG, hGU⟩
  apply (feeW_sound w pub.words (by omega) _ _ _ hs0 hc1 ht1).step; intro r ⟨hr1, hr2, hr3, hr4, hfee⟩
  apply (emitRows_sound w _).step; intro _ hch
  have hchv := eqRowsLin_vals w _ _ (by simp [ch.len_eq, constWords_length]) hch
  have hchB : wordBytes w ch.indices = kec F.code.data.toList := by
    rw [WVec.indices, wordBytes_idx]
    have : ch.words.map (·.val w) = (constWords (kec F.code.data.toList)).map (·.eval w) := by
      rw [← hchv]; simp [List.map_map, Function.comp_def, WWord.eval_lin]
    rw [this, constWords_bytes w _ (kec_length _)]
  have hacc := hoOk.accs
  apply (distinctW_sound w _ (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; simp [(hacc a ha).1])).step; intro _ hnd
  apply (slotsBody_sound w S.slots o.accs (wseg tA.words 2) (by rw [hUl, hoOk.len]) hU hacc
    (wseg_length _ _ (by omega))).step; intro sE ⟨hsEl, hslots⟩
  apply (addrKeyW_sound w _ (hc 2 (by decide))).step; intro ks hks
  apply (addrKeyW_sound w _ (hc 3 (by decide))).step; intro kt hkt
  apply (addrKeyW_sound w _ (hc 4 (by decide))).step; intro kc hkc
  apply (keccakLayW_bytes w [] trivial).step; intro ec hec
  simp only [List.flatMap_nil] at hec
  have hecl : ec.indices.length = 4 := WVec.indices_length ec
  have hchl : ch.indices.length = 4 := WVec.indices_length ch
  have hmidA : (mid.words.take 4).length = 4 := by simp [hml]
  have hmidB : ((mid.words.drop 4).take 4).length = 4 := by simp [hml]
  have hP0 : (pub.words.take 4).length = 4 := by simp [hPl]; omega
  have hP1 : ((pub.words.drop 4).take 4).length = 4 := by simp [hPl]; omega
  apply (acctBodyK_sound w _ hA1 _ ⟨hP0, hmidA, hc 9 (by decide), hs0, hr1, hr2,
    si_len _ 8 1 hsl (by omega), hecl, si_len _ 8 1 hsl (by omega), hecl⟩ ks stS).step; intro _ h1
  apply (acctBodyK_sound w _ hA2 _ ⟨hmidA, hmidB, ht0, ht1, ht0, hr4,
    si_len _ 12 2 htl (by omega), hchl, by simp [hsEl], hchl⟩ kt stT).step; intro _ h2
  apply (acctBodyK_sound w _ hA3 _ ⟨hmidB, hP1, hc0, hc1, hc0, hr3,
    si_len _ 16 2 hcl (by omega), si_len _ 16 3 hcl (by omega), si_len _ 16 2 hcl (by omega),
    si_len _ 16 3 hcl (by omega)⟩ kc stC).step; intro _ h3
  refine SlabSound.pure w _ ?_
  -- the numbers
  rw [hv 10] at hUG
  rw [hv 11] at hGU
  have hG64 : Sym.pubNat (pub.words.map (·.val w)) 10 < 2 ^ 64 := by have := hadm.gasLe; omega
  have hU64 : Sym.pubNat (pub.words.map (·.val w)) 11 < 2 ^ 64 := by
    rw [hGU, gasUsedOf]; have := hadm.flLe; omega
  have fee := hfee hG64 hU64
  -- the pieces
  obtain ⟨P1, P1', p1, p1', w1, s1, s1', r1, r1', g1, u1⟩ := h1
  obtain ⟨P2, P2', p2, p2', w2, s2, s2', r2, r2', g2, u2⟩ := h2
  obtain ⟨P3, P3', p3, p3', w3, s3, s3', r3, r3', g3, u3⟩ := h3
  rw [keyBytes_of_word w _ (hc 2 (by decide)) ks hks] at p1 p1'
  rw [keyBytes_of_word w _ (hc 3 (by decide)) kt hkt] at p2 p2'
  rw [keyBytes_of_word w _ (hc 4 (by decide)) kc hkc] at p3 p3'
  rw [fee.nonce', fee.bal'] at p1'
  rw [fee.t'] at p2'
  rw [fee.cb'] at p3'
  simp only [hv, hec, si_bytes] at p1 p1' p3 p3'
  simp only [hv, hchB] at p2 p2'
  rw [key_of_word w _ (hc 2 (by decide)) ks hks, hv] at g1 u1
  rw [key_of_word w _ (hc 3 (by decide)) kt hkt, hv] at g2 u2
  rw [key_of_word w _ (hc 4 (by decide)) kc hkc, hv] at g3 u3
  simp only [hec, hchB, si_bytes] at g1 u1 g2 u2 g3 u3
  rw [hv] at g1
  rw [fee.nonce', fee.bal'] at u1
  rw [fee.t'] at u2
  rw [fee.cb'] at u3
  have hb0 : wordBytes w ((pub.words.take 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 0 := by
    rw [wordBytes_idx, pubBytes]; simp [List.map_take]
  have hb1 : wordBytes w (((pub.words.drop 4).take 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 1 := by
    rw [wordBytes_idx, pubBytes]; simp [List.map_take, List.map_drop]
  rw [hb0] at r1
  rw [hb1] at r3'
  have hlen32 : ∀ xs : List Nat, xs.length = 4 → (wordBytes w xs).length = 32 := fun xs h => by
    rw [wordBytes_length, h]
  have hs2 : (pubBytes (sA.words.map (·.val w)) 1).length = 32 := pubBytes_len _ 8 1 (by simp [hsl]) (by omega)
  have hc2' : (pubBytes (cA.words.map (·.val w)) 2).length = 32 := pubBytes_len _ 16 2 (by simp [hcl]) (by omega)
  have hc3' : (pubBytes (cA.words.map (·.val w)) 3).length = 32 := pubBytes_len _ 16 3 (by simp [hcl]) (by omega)
  have hsi2 : pubBytes (tA.words.map (·.val w)) 2 = wordBytes w ((wseg tA.words 2).map (·.idx)) := by
    rw [← si_bytes]; rfl
  rw [hsi2] at g2
  have hargs := argWords_vals w pub.words F.nargs
  refine ⟨⟨wordBytes w ((mid.words.take 4).map (·.idx)), wordBytes w (((mid.words.drop 4).take 4).map (·.idx)),
    linsVal w (Sym.chunk sA.words 0), pubBytes (sA.words.map (·.val w)) 1,
    linsVal w (Sym.chunk tA.words 0), linsVal w (Sym.chunk tA.words 1),
    wordBytes w ((wseg tA.words 2).map (·.idx)), wordBytes w (sE.1.map (·.idx)),
    linsVal w (Sym.chunk cA.words 0), linsVal w (Sym.chunk cA.words 1), pubBytes (cA.words.map (·.val w)) 2,
    pubBytes (cA.words.map (·.val w)) 3, accV w o.accs, linsVal w o.gas, linsVal w o.refund,
    P1, P1', P2, P2', P3, P3', slotPaths w S.slots o.accs sE.2⟩, ?_, ?_⟩
  · subst p1 p1' p2 p2' p3 p3'
    rfl
  have hsnd : Step P1 P1' (pubBytes (pub.words.map (·.val w)) 0) _ _ _ _ := ⟨w1, s1, s1', r1, r1', g1, u1⟩
  have htgt : Step P2 P2' _ _ _ _ _ := ⟨w2, s2, s2', r2, r2', g2, u2⟩
  have hcbs : Step P3 P3' _ (pubBytes (pub.words.map (·.val w)) 1) _ _ _ := ⟨w3, s3, s3', r3, r3', g3, u3⟩
  refine { admit := hadm, usedLe := hUG, used := hGU, fee := ?_, zeros := ?_, lens := ?_, small := ?_, accsSmall := ?_, nodup := ?_, slots := hslots, snd := hsnd, tgt := htgt, cb := hcbs, frame := ?_ }
  · have := fee
    rw [fee.nonce', fee.bal', fee.cb', fee.t'] at this
    exact this
  · rw [← hargs]; exact hzeros
  · exact ⟨hlen32 _ (by simp [hml]), hlen32 _ (by simp [hml]), hs2,
      hlen32 _ (by simp [wseg_length _ 2 (show 4 * 2 + 4 ≤ tA.words.length by omega)]),
      hlen32 _ (by simp [hsEl]), hc2', hc3'⟩
  · exact ⟨lt256 w _ hs0, lt256 w _ ht0, lt256 w _ ht1, lt256 w _ hc0, lt256 w _ hc1⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1', h2', h3'⟩ := hacc a ha
    exact ⟨lv_lt w _ h1', lv_lt w _ h2', lv_lt w _ h3'⟩
  · have : (accV w o.accs).map (·.1) = (o.accs.map fun a => a.1.map (·.lin)).map (linsVal w) := by
      simp [accV, lv, List.map_map, Function.comp_def]
    rw [this]; exact hnd
  · intro t caller hcl'
    have := hframe t caller (by rw [hcl', lv_wseg])
    rw [lv_wseg, hargs] at this
    exact this

theorem callM_sound (w : Nat → BitVec 64) (F : FrameCircuit) (S : TxShape) (hS : S.ok F = true) :
    SlabSoundPub w (callM F S) (fun pub => pub.vals w)
      (fun pub => ∃ z, CallOk F S (pub.words.map (·.val w)) z) := by
  unfold callM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w _) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (callBody_noPub F S pub) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (callBody_sound w F S hS pub).step fun _ ⟨z, _, h⟩ =>
      SlabSound.pure w pub (P := fun r : WVec (48 + 4 * F.nargs) => ∃ z, CallOk F S (r.words.map (·.val w)) z) ⟨z, h⟩

/-- Where `callCircuit F S` puts its prover's words, as the circuit is built. -/
def callVecs (F : FrameCircuit) (S : TxShape) : CallVecs :=
  ((callBody F S ((allocPubVec (48 + 4 * F.nargs)).run SlabSt.empty).1).run
    ((allocPubVec (48 + 4 * F.nargs)).run SlabSt.empty).2).1

/-- The openings a witness `w` of `callCircuit F S` with public words `pubIo` spells: its paths
built over the stub words of `callVecs F S`. -/
def callWit (F : FrameCircuit) (S : TxShape) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) : CallWit :=
  callWitV F S w pubIo (callVecs F S)

/-- **What an accepted call circuit says, on its public words**: of the openings its witness
spells (`callWit`). Who discharges `hS`: `decide` on the concrete shape. -/
theorem call_proved (F : FrameCircuit) (S : TxShape) (hS : S.ok F = true) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (callCircuit F S).Sat pubIo w) :
    ∃ z, z = callWit F S w pubIo ∧ CallOk F S pubIo z := by
  obtain ⟨hpub, -⟩ := SlabM.run_sound (callM_sound w F S hS) hsat
  obtain ⟨-, hand, hmul, -⟩ := (sat_iff_pubIo (SlabM.build (callM F S)) pubIo w).1 hsat
  have hrows : ((callM F S).run SlabSt.empty).2.RowsSat w := (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  simp only [callM, SlabM.run_bind, SlabM.run_pure] at hrows hpub
  rw [hpub]
  exact (callBody_sound w F S hS _).hold _ hrows

/-- Recover the ordered slot paths of the decoded witness, with distinct
keys and the field bounds needed to lift them to actual storage. -/
theorem slots_of_call (F : FrameCircuit) (S : TxShape) (hS : S.ok F = true) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (callCircuit F S).Sat pubIo w) {z : CallWit}
    (hz : z = callWit F S w pubIo) :
    (∀ e ∈ z.accs, e.1 < 2 ^ 256 ∧ e.2.1 < 2 ^ 256 ∧ e.2.2 < 2 ^ 256) ∧
      (z.accs.map (·.1)).Nodup ∧ SlotsV z.accs z.ps z.s0 z.sE := by
  obtain ⟨z', hz', ok⟩ := call_proved F S hS hsat
  rw [hz, ← hz']
  exact ⟨ok.accsSmall, ok.nodup, ok.slots⟩

#assert_std_axioms call_proved


/-! ## From the circuit to Jaune's run -/

theorem TxShape.ok_zps {F : FrameCircuit} {S : TxShape} (hS : S.ok F = true) : S.zps.length = F.nargs := by
  simp only [TxShape.ok, Bool.and_eq_true, beq_iff_eq] at hS
  exact hS.1.1.1.2

theorem bytes_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  rcases a with ⟨da⟩
  rcases b with ⟨db⟩
  have : da = db := Array.ext' h
  rw [this]

/-- An account whose code hashes to the hash of `c` holds `c`, when both codes are among `Q` and no
two byte strings of `Q` have one digest. -/
theorem code_eq_of_kec {Q : List Raw} (nb : ¬ Clash Q) {acc : Account} {c : ByteArray}
    (ha : acc.code.data.toList ∈ Q) (hc : c.data.toList ∈ Q) (h : kec acc.code.data.toList = kec c.data.toList) :
    acc.code = c :=
  bytes_eq (kec_inj_in nb ha hc h)

/-- What a call's statement hashes: the witness's opened account paths (each of the three pieces'
before, and the first two's after, which the next piece's trie is made of), the trie before, the
three addresses, the frame's code, the state's addresses and codes; then the opened storage paths
before and after their writes, the slots the frame reads and writes, the storage trie Ethereum
builds of the target's storage before, and the slots that storage holds words at. -/
def callSeen (z : CallWit) (T : Node) (state : State) (snd t cb : Address) (code : ByteArray) : List Raw :=
  (z.P1.nodes ++ z.P1'.nodes ++ z.P2.nodes ++ z.P2'.nodes ++ z.P3.nodes ++ T.nodes ++
    [snd.toBytes, t.toBytes, cb.toBytes, code.data.toList] ++ addrBytes state ++ codeBytes state) ++
  (z.ps.flatMap (fun p => p.1.nodes ++ p.2.nodes) ++ z.accs.map (fun e => (Nat.toU256 e.1).toBytes) ++
    (storTrie (state.get t).storage).nodes ++ slotBytes (state.get t).storage)

/-- **A call to lifted code between two state roots, as Jaune runs it.** Let a witness satisfy
`callCircuit F S` with public words `pubIo`. On Prague, Osaka, BPO1 or BPO2, for every Jaune
`State` held by a trie `T` whose root is the published root before, and every EIP-1559
transaction to `t` with no access list whose fields, sender, block base fee and coinbase are the
published words, whose call data is `F`'s selector and the published argument words, and whose
signature recovers to the published sender: the witness spells openings `z` (`callWit`, built over the stub words the circuit allocates;
`CallOk`: the three
account paths, one storage path per slot the frame touches), and either two of the byte strings
the statement hashes have one Keccak-256 digest (`callSeen`: the openings' nodes, `T`'s, the three
addresses, the frame's code, the state's addresses and codes, the touched slots, the target's
storage trie and slots), or `Transaction.run` succeeds, uses the published gas, adds it to the block
output's execution and cumulative gas, writes a receipt with status 1 and the frame's logs, and a
trie with the published root after holds the state after it (the only one:
`StateHolds.holds_unique`).

Who discharges the hypotheses: `hS` is `decide` on the shape; `hsat` is the proof's
verification; `hrec` is the signature (`sidecar`'s secp256k1 statement over the transaction's
signing hash, bridged by `TxSig`); `hblock` is the block statement's running gas count; `hfork`,
`htype`, `hdata` and the word equations are the block statement's decoding of the transaction it
commits to and of its header; `hT` and `hroot` are the chain's state at the root before. The
frame's own statement is `F.sound`, proved once per frame circuit. -/
theorem call_root (F : FrameCircuit) (S : TxShape) (hS : S.ok F = true) {pubIo : List (BitVec 64)}
    {w : Nat → BitVec 64} (hsat : (callCircuit F S).Sat pubIo w)
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address} {prio maxFee : Nat}
    (hfork : CallFork block.fork)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hdata : tx.data = calldataOf F.sel (pa pubIo F.nargs))
    (hrec : recoverSender block.chainId tx = .ok snd)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hs : Sym.pubNat pubIo 2 = snd.toNat) (ht : Sym.pubNat pubIo 3 = t.toNat)
    (hcb : Sym.pubNat pubIo 4 = block.coinbase.toNat) (hval : Sym.pubNat pubIo 5 = tx.value)
    (hF : Sym.pubNat pubIo 6 = maxFee) (hP : Sym.pubNat pubIo 7 = prio)
    (hB : Sym.pubNat pubIo 8 = block.baseFeePerGas) (hN : Sym.pubNat pubIo 9 = tx.nonce.toNat)
    (hG : Sym.pubNat pubIo 10 = tx.gasLimit)
    (T : Node) (hT : Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ z, z = callWit F S w pubIo ∧ CallOk F S pubIo z ∧
      (Clash (callSeen z T state snd t block.coinbase F.code) ∨
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = Sym.pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + Sym.pubNat pubIo 11)
        (F.logs t snd (Sym.pubNat pubIo 5) (pa pubIo F.nargs)) ∧
      out'.blockGasUsed = bout.blockGasUsed + Sym.pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + Sym.pubNat pubIo 11 ∧
      ∃ U, Holds U r.state ∧ rootOf U = pubBytes pubIo 1) := by
  obtain ⟨z, hz, ok⟩ := call_proved F S hS hsat
  refine ⟨z, hz, ok, ?_⟩
  by_cases hcol : Clash (callSeen z T state snd t block.coinbase F.code)
  · exact .inl hcol
  right
  have inA : ∀ x, x ∈ z.P1.nodes ∨ x ∈ z.P1'.nodes ∨ x ∈ z.P2.nodes ∨ x ∈ z.P2'.nodes ∨ x ∈ z.P3.nodes ∨
      x ∈ T.nodes ∨ x = snd.toBytes ∨ x = t.toBytes ∨ x = block.coinbase.toBytes ∨ x = F.code.data.toList ∨
      x ∈ addrBytes state ∨ x ∈ codeBytes state → x ∈ callSeen z T state snd t block.coinbase F.code := by
    intro x hx
    refine List.mem_append_left _ ?_
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    rcases hx with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have inPs : ∀ p ∈ z.ps, ∀ x, x ∈ p.1.nodes ∨ x ∈ p.2.nodes → x ∈ callSeen z T state snd t block.coinbase F.code :=
    fun p hp x hx => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨p, hp, List.mem_append.2 hx⟩))))
  have inAcc : ∀ e ∈ z.accs, (Nat.toU256 e.1).toBytes ∈ callSeen z T state snd t block.coinbase F.code :=
    fun e he => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨e, he, rfl⟩))))
  have inSto : ∀ x ∈ (storTrie (state.get t).storage).nodes, x ∈ callSeen z T state snd t block.coinbase F.code :=
    fun x hx => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have inSl : ∀ x ∈ slotBytes (state.get t).storage, x ∈ callSeen z T state snd t block.coinbase F.code :=
    fun x hx => List.mem_append_right _ (List.mem_append_right _ hx)
  generalize callSeen z T state snd t block.coinbase F.code = Q at hcol inA inPs inAcc inSto inSl
  have nodesQ : ∀ A B : Node, (∀ x ∈ A.nodes, x ∈ Q) → (∀ x ∈ B.nodes, x ∈ Q) → ¬ Clash (A.nodes ++ B.nodes) :=
    fun A B hA hB c => hcol (c.mono fun x hx => (List.mem_append.mp hx).elim (hA x) (hB x))
  have qs : snd.toBytes ∈ Q := inA _ (by simp)
  have qt : t.toBytes ∈ Q := inA _ (by simp)
  have qc : block.coinbase.toBytes ∈ Q := inA _ (by simp)
  have qF : F.code.data.toList ∈ Q := inA _ (by simp)
  have hcodes : ∀ x ∈ codeBytes state, x ∈ Q := fun x hx => inA x (by simp [hx])
  have qT : ∀ x ∈ T.nodes, x ∈ Q := fun x hx => inA x (by simp [hx])
  have qP1 : ∀ x ∈ z.P1.nodes, x ∈ Q := fun x hx => inA x (by simp [hx])
  have qP1' : ∀ x ∈ z.P1'.nodes, x ∈ Q := fun x hx => inA x (by simp [hx])
  have qP2 : ∀ x ∈ z.P2.nodes, x ∈ Q := fun x hx => inA x (by simp [hx])
  have qP2' : ∀ x ∈ z.P2'.nodes, x ∈ Q := fun x hx => inA x (by simp [hx])
  have qP3 : ∀ x ∈ z.P3.nodes, x ∈ Q := fun x hx => inA x (by simp [hx])
  have kdist : ∀ a b : Address, a.toBytes ∈ Q → b.toBytes ∈ Q → a ≠ b → addrKey a ≠ addrKey b :=
    fun a b ha hb hab he => (addrKey_inj he).elim hab fun c => hcol (c.mono fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  have ff : ForkFacts block.rules := forkFacts hfork
  have hsg := ff.stateGas
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hal : tx.accessList = [] := by unfold Transaction.accessList; rw [htype]; rfl
  have hauth : tx.authorizationList = [] := by unfold Transaction.authorizationList; rw [htype]
  have hA := ok.admit
  have fee := ok.fee
  have hts : t ≠ snd := fun h => hA.dst (by rw [hs, ht, h])
  have hsc : snd ≠ block.coinbase := fun h => hA.dsc (by rw [hs, hcb, h])
  have htc : t ≠ block.coinbase := fun h => hA.dtc (by rw [ht, hcb, h])
  have snd1 := ok.snd; rw [hs, keyOfNat_addr] at snd1
  have tgt1 := ok.tgt; rw [ht, keyOfNat_addr] at tgt1
  have cb1 := ok.cb; rw [hcb, keyOfNat_addr] at cb1
  obtain ⟨_, _, lss, ls0, lsE, lsc, lcc⟩ := ok.lens
  obtain ⟨sbs, snt, sbt, snc, sbc⟩ := ok.small
  have hN64 : Sym.pubNat pubIo 9 < 2 ^ 64 := by rw [hN]; exact tx.nonce.toNat_lt_size
  have hk0 : (kec []).length = 32 := kec_length _
  have hkc : (kec F.code.data.toList).length = 32 := kec_length _
  -- the three steps on the whole trie
  rcases step_root hT.1 (holds_vals hT) hroot (addrKey_shape snd).1 (addrKey_shape snd).2
    (acctVal_small _ _ _ _ (by omega) (by omega) lss hk0) snd1 with hc | ⟨hTs, T1, c1, v1, r1, g1, n1⟩
  · exact absurd hc (nodesQ _ _ qP1 qT)
  have q1 : ∀ x ∈ T1.nodes, x ∈ Q := fun x hx => (n1 x hx).elim (qP1' x) (qT x)
  have held : ∀ a : Address, a.toBytes ∈ Q → ∀ v, T.get (addrKey a) = some (some v) →
      ¬ (state.get a).isEmpty ∧ AcctHeld (state.get a) v := by
    intro a ha v hv
    by_cases he : (state.get a).isEmpty
    · rw [holds_empty_in hcol hT he ha fun b hb => inA b (by simp [hb])] at hv; cases hv
    · obtain ⟨v', hv', hav⟩ := hT.2.2.1 a he
      rw [hv] at hv'; cases hv'
      exact ⟨he, hav⟩
  have hT1get : ∀ k, k.length = 64 → k ≠ addrKey snd → T1.get k = T.get k := fun k hk hne => by
    rw [g1 k hk, if_neg hne]
  rcases step_root c1 v1 r1 (addrKey_shape t).1 (addrKey_shape t).2
    (acctVal_small _ _ _ _ snt fee.tFit lsE hkc) tgt1 with hc | ⟨hT1t, T2, c2, v2, r2, g2, n2⟩
  · exact absurd hc (nodesQ _ _ qP2 q1)
  have q2 : ∀ x ∈ T2.nodes, x ∈ Q := fun x hx => (n2 x hx).elim (qP2' x) (q1 x)
  rw [hT1get _ (addrKey_shape t).1 (kdist _ _ qt qs hts)] at hT1t
  obtain ⟨htE, htH⟩ := held t qt _ hT1t
  obtain ⟨htn, htb, hts0, htc0⟩ := acctHeld_fields snt sbt ls0 hkc htH
  have hcodeT : (state.get t).code = F.code := code_eq_of_kec hcol (hcodes _ (mem_codeBytes state t)) qF htc0
  rcases step_root c2 v2 r2 (addrKey_shape block.coinbase).1 (addrKey_shape block.coinbase).2
    (acctVal_small _ _ _ _ snc fee.cbFit lsc lcc) cb1 with hc | ⟨hT2c, T3, c3, _, r3, g3, _⟩
  · exact absurd hc (nodesQ _ _ qP3 q2)
  rw [g2 _ (addrKey_shape block.coinbase).1, if_neg (kdist _ _ qc qt (Ne.symm htc)),
    hT1get _ (addrKey_shape _).1 (kdist _ _ qc qs hsc.symm)] at hT2c
  obtain ⟨hsE, hsH⟩ := held snd qs _ hTs
  obtain ⟨hsn, hsb, hss, hsc'⟩ := acctHeld_fields (by omega) sbs lss hk0 hsH
  obtain ⟨hcE, hcH⟩ := held block.coinbase qc _ hT2c
  obtain ⟨hcn, hcbl, hcs, hcc⟩ := acctHeld_fields snc sbc lsc lcc hcH
  -- the target's storage: the trie Ethereum builds of it, and the slot chain on it
  obtain ⟨S0, hS0, hr0⟩ := hts0
  have hS0e : S0 = storTrie (state.get t).storage :=
    storageTrie_unique hS0 (storageTrie_of _ fun c => hcol (c.mono inSl))
  obtain ⟨bounds, unique, paths⟩ := slots_of_call F S hS hsat hz
  obtain ⟨hrd, S', hS', hr'⟩ := slots_sf hcol z.accs z.ps z.s0 z.sE S0 (fun x => (state.get t).storage.get x)
    ((sf_iff _ _).mp hS0) hr0 (fun x hx => inSto x (by rw [← hS0e]; exact hx))
    (fun y hy => inSl _ (mem_slotBytes (st := (state.get t).storage) hy))
    (fun p hp => ⟨fun x hx => inPs p hp x (.inl hx), fun x hx => inPs p hp x (.inr hx)⟩)
    inAcc bounds unique paths
  -- admission
  have hig := intrinsic_call ff htype hdata (by simp [pa, TxShape.ok_zps hS]) ok.zeros
  have hnmax : tx.nonce ≠ UInt64.max := fun h => hA.nonce (by rw [hN, h]; rfl)
  have hadm := TxEnvelope.admit_eip1559 (index := index) hsg htype rfl hrec hblock
    (by rw [hig, ← hG]; have := ok.usedLe; omega) (by rw [hig, ← hG]; exact hA.flLe)
    (fun m hm => by have := maxGas_ge block.fork (callFork_ne hfork) m hm; have := hA.gasLe; omega)
    hnmax (by rw [← hP, ← hF]; exact hA.prio) (by rw [← hB, ← hF]; exact hA.base)
    (by rw [show U256.max.toNat = 2 ^ 256 - 1 by decide, ← hG, ← hF]; have := fee.over; omega)
    (UInt64.toNat_inj.mp (by rw [hsn, hN])) (by rw [hsb, ← hG, ← hF, ← hval]; exact fee.cover)
    (.inl (code_empty hsc' (code_pair_in hcol state hcodes snd)))
  rw [hig] at hadm
  have hpre : ¬ block.rules.isPrecompile t := fun h => by
    have := pre_small block.fork t h; have := hA.rcpBig; omega
  have hFr : FrameRuns t F.code tx.data snd tx.value.toU256 (readsV z.accs)
      ⟨writesV z.accs, z.g, z.rf, F.logs t snd (Sym.pubNat pubIo 5) (pa pubIo F.nargs)⟩ := by
    rw [hdata, ← hval]; exact ok.frame t snd hs.symm
  have hreads : ∀ r ∈ readsV z.accs, (state.get t).storage.get r.1 = r.2 := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact hrd e he
  obtain ⟨r, out', hrun, hgu, hn', hb', hscode', hsstor', htb', htn', htc'', htstor, hcb', hcn', hcc', hoth,
      hstorage, hrec', hcum', hblk'⟩ :=
    call_run (a := ⟨_, snd, min prio (maxFee - block.baseFeePerGas) + block.baseFeePerGas, [], 0,
      igOf F.sel S.zps, flOf F.sel S.zps⟩) hsg hto hauth hpre hadm ff.priced ff.net ff.sentry
      (fun k => warmKeys_nil hal _) hcodeT F.code_ne F.code_nd hts hsc htc hFr hreads
      (by show z.g ≤ tx.gasLimit - igOf F.sel S.zps; have := ok.usedLe; omega)
  have hgas : max (igOf F.sel S.zps + z.g - min ((igOf F.sel S.zps + z.g) / block.rules.settlement.refundQuotient) z.rf)
      (flOf F.sel S.zps) = Sym.pubNat pubIo 11 := by rw [ff.quotient, ok.used]; rfl
  have heff : min prio (maxFee - block.baseFeePerGas) + block.baseFeePerGas = effPrice pubIo := by
    rw [effPrice, hP, hF, hB]
  simp only [hgas, heff] at hgu hb' hcb' hrec' hcum' hblk'
  refine ⟨r, out', hrun, hgu, hrec', hblk', hcum', ?_⟩
  -- the state after is held by the trie after the three steps
  have hblob : TxEnvelope.blobFee block tx = 0 := by
    unfold TxEnvelope.blobFee; simp [Transaction.isEip4844, htype]
  rw [hblob] at hb'
  have hsnE : ¬ (r.state.get snd).isEmpty := fun h => TxEnvelope.nonce_succ_ne_zero hnmax (hn' ▸ h.2.1)
  have hcbal : (r.state.get block.coinbase).balance.toNat =
      z.bc + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8) := by
    rw [hcb', ← hB, ← hcbl]; exact U256.toNat_add_toU256_of_lt (by rw [hcbl]; exact fee.cbFit)
  have htbal : (r.state.get t).balance.toNat = z.bt + Sym.pubNat pubIo 5 := by
    rw [htb', ← htb, hval]
    exact U256.toNat_add_toU256_of_lt (by rw [htb, ← hval]; exact fee.tFit)
  have htnE : ¬ (r.state.get t).isEmpty := fun h => F.code_ne (by rw [← hcodeT, ← htc'']; exact h.1)
  have hcnE : ¬ (r.state.get block.coinbase).isEmpty := not_empty_of hcE hcn' hcc' (by rw [hcbal, hcbl]; omega)
  have hnonce' : (r.state.get snd).nonce.toNat = Sym.pubNat pubIo 9 + 1 := by
    rw [hn', UInt64.toNat_add, hN]
    have := tx.nonce.toNat_lt_size
    have hne : tx.nonce.toNat ≠ 2 ^ 64 - 1 := fun h => hnmax (UInt64.toNat_inj.mp (by rw [h]; rfl))
    show (tx.nonce.toNat + 1) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)]
  have hG3 : ∀ k, k.length = 64 → T3.get k =
      if k = addrKey block.coinbase then
        some (some (acctVal z.nc (z.bc + Sym.pubNat pubIo 11 * (effPrice pubIo - Sym.pubNat pubIo 8)) z.sc z.cc))
      else if k = addrKey t then some (some (acctVal z.nt (z.bt + Sym.pubNat pubIo 5) z.sE (kec F.code.data.toList)))
      else if k = addrKey snd then some (some (acctVal (Sym.pubNat pubIo 9 + 1)
        (z.bs - Sym.pubNat pubIo 11 * effPrice pubIo - Sym.pubNat pubIo 5) z.ss (kec [])))
      else T.get k := by
    intro k hk; rw [g3 k hk, g2 k hk, g1 k hk]
  have h3 : Holds T3 r.state := by
    refine ⟨c3, fun a he => ?_, fun a hne => ?_, fun k hk hnot => ?_⟩
    · have hs' : a ≠ snd := fun h => hsnE (h ▸ he)
      have ht' : a ≠ t := fun h => htnE (h ▸ he)
      have hc' : a ≠ block.coinbase := fun h => hcnE (h ▸ he)
      rw [hoth a hs' ht' hc']
      exact hT.2.1 a (hoth a hs' ht' hc' ▸ he)
    · by_cases hac : a = block.coinbase
      · subst hac
        rw [hG3 _ (addrKey_shape _).1, if_pos rfl]
        refine ⟨_, rfl, z.sc, hstorage _ (Ne.symm htc) hne ▸ hcs, ?_⟩
        rw [hcn', hcbal, hcc', hcc, hcn]
      by_cases hat : a = t
      · subst hat
        rw [hG3 _ (addrKey_shape _).1, if_neg (kdist _ _ qt qc hac), if_pos rfl]
        refine ⟨_, rfl, z.sE, ⟨S', (sf_iff _ _).mpr (sf_congr hS' fun k => (htstor k).symm), hr'⟩, ?_⟩
        rw [htn', htn, htbal, htc'', htc0]
      by_cases has : a = snd
      · subst has
        rw [hG3 _ (addrKey_shape _).1, if_neg (kdist _ _ qs qc hac), if_neg (kdist _ _ qs qt hat), if_pos rfl]
        refine ⟨_, rfl, z.ss, hsstor' ▸ hss, ?_⟩
        rw [hnonce', hb', hscode', hsc', hsb, Nat.sub_zero, hval]
      · have haQ : a.toBytes ∈ Q := inA _ (by
          have := mem_addrBytes (show ¬ (state.get a).isEmpty from hoth a has hat hac ▸ hne); simp [this])
        rw [hG3 _ (addrKey_shape _).1, if_neg (kdist _ _ haQ qc hac), if_neg (kdist _ _ haQ qt hat),
          if_neg (kdist _ _ haQ qs has)]
        rw [hoth a has hat hac] at hne ⊢
        exact hT.2.2.1 a hne
    · have hks : addrKey snd ≠ k := hnot snd hsnE
      have hkt : addrKey t ≠ k := hnot t htnE
      have hkc : addrKey block.coinbase ≠ k := hnot _ hcnE
      rw [hG3 k hk, if_neg (fun h => hkc h.symm), if_neg (fun h => hkt h.symm), if_neg (fun h => hks h.symm)]
      refine hT.2.2.2 k hk fun a hne => ?_
      by_cases has : a = snd
      · subst has; exact hks
      by_cases hat : a = t
      · subst hat; exact hkt
      by_cases hac : a = block.coinbase
      · subst hac; exact hkc
      exact hnot a (by rw [hoth a has hat hac]; exact hne)
  exact ⟨T3, h3, r3⟩

#assert_std_axioms sf_write slots_sf call_root

end Dreggference.Evm.TxCallCircuit
