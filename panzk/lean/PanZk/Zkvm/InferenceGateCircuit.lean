-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.InferenceGateCell

/-!
# The circuits of a gate account's key

A gate's key is three circuits over the same public words (`publicOf`): the transaction's digest, the account's commitment
before and after, the account's address, the slot, and the lamports paid. Each opens the commitment before to a cell
(`InferenceGateCell`), checks one move of the gate machine and that the commitment after is the moved cell's:

* `settleCircuit`: the action is pending and in time. The gate's network runs on the withdrawal inside the circuit. Clean:
  the amount is paid. Suspicious: nothing is paid and the review starts;
* `fallbackCircuit`: the action is pending and late. The review starts. No model, no transaction, no payment;
* `releaseCircuit`: a review is over. The amount is paid.

**The payee.** Where the amount is paid, the circuit builds the Solana message that transfers this amount from this account to
this recipient, for a payer and a lifetime of the prover's choice, and its digest must be the transaction's. So a leg with
another payee in its transaction has no witness, short of two messages with one digest
(`InferenceGateComplete.substituted_payee`): the message that moves the lamports is the one the circuit hashed.

`settle_sound`, `fallback_sound`, `release_sound`: what satisfies one of them is a move of the gate (`GateMove`).
-/

namespace PanZk.Zkvm.InferenceGateCircuit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak (le8 byteOf flatMap_le8_length)
open PanZk.Keccak.TurboShake50Slab
open PanZk.Keccak.Keccak256Slab (andRow_sat_iff)
open PanZk.Bushel (DeltaVec AssetDelta)
open PanZk.Zkvm.SolanaSquared (Digest Key native LegStatement)
open PanZk.Zkvm.InferenceActionGate (GateMove SettledByClaim Ground claimOf wrappedValidityProof)
open PanZk.Zkvm.WithdrawalScreen PanZk.Zkvm.InferenceGateCell
set_option autoImplicit false

/-! ## The statement -/

/-- Public words of a leg that pays `paid` lamports. -/
def publicOf (st : LegStatement) (paid : Nat) : List (BitVec 64) :=
  st.tx.toWords ++ (st.before.toWords ++ (st.after.toWords ++ (addressWords st.key ++ [BitVec.ofNat 64 st.slot, BitVec.ofNat 64 paid])))

/-- What a leg's movements must be, when it pays `paid`. -/
def deltasOf (paid : Nat) : DeltaVec := if paid = 0 then [] else [⟨native, BitVec.ofInt 64 (-(paid : Int))⟩]

/-- The part of a statement the receiver checks beside the circuit: its movements are the payment and its slot is a number of 62 bits. -/
structure Shape (st : LegStatement) (paid : Nat) : Prop where
  deltas : st.deltas = deltasOf paid
  paid_lt : paid < 2 ^ 48
  slot : st.slot < 2 ^ 62

theorem deltas_net {st : LegStatement} {paid : Nat} (h : Shape st paid) :
    DeltaVec.net st.deltas native = -(paid : Int) ∧ ∀ a, a ≠ native → DeltaVec.net st.deltas a = 0 := by
  have hp := h.paid_lt
  rw [h.deltas]
  unfold deltasOf
  split
  · next e => subst e; exact ⟨rfl, fun _ _ => rfl⟩
  · constructor
    · show (if native = native then (BitVec.ofInt 64 (-(paid : Int))).toInt else 0) + 0 = _
      rw [ite_eq_left rfl, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega
    · intro a ha
      show (if native = a then _ else 0) + 0 = (0 : Int)
      rw [ite_eq_right (Ne.symm ha)]; rfl

/-! ## Wires -/

structure Pubs where
  tx : WVec 7
  before : WVec 7
  after : WVec 7
  gate : WVec 4
  slot : WWord
  paid : WWord

def pubs : SlabM Pubs := do
  let tx ← allocPubVec 7
  let before ← allocPubVec 7
  let after ← allocPubVec 7
  let gate ← allocPubVec 4
  let slot ← allocPubWord
  let paid ← allocPubWord
  return ⟨tx, before, after, gate, slot, paid⟩

/-- The words of a cell that a prover brings, and the words that are constants or computed. -/
structure Wires where
  r : WVec 4
  amount : WWord
  balance : WWord
  isNew : WWord
  queuedAt : WWord
  deadline : WWord

def wires : SlabM Wires := do
  let r ← allocPrivVec 4
  let amount ← allocPrivWord
  let balance ← allocPrivWord
  let isNew ← allocPrivWord
  let queuedAt ← allocPrivWord
  let deadline ← allocPrivWord
  return ⟨r, amount, balance, isNew, queuedAt, deadline⟩

def Wires.msg (c : Wires) (unlockAt status released : WWord) : WVec 12 :=
  ⟨c.r.words ++ [c.amount, c.balance, c.isNew, c.queuedAt, c.deadline, unlockAt, status, released], by simp [c.r.len_eq]⟩

/-- The cell on the wires. -/
def Wires.cell (c : Wires) (w : Nat → BitVec 64) (unlockAt status released : BitVec 64) : Cell :=
  let r := fun i => (c.r.vals w).getD i 0#64
  ⟨r 0, r 1, r 2, r 3, c.amount.val w, c.balance.val w, c.isNew.val w, c.queuedAt.val w, c.deadline.val w, unlockAt, status, released⟩

theorem vals4 {v : WVec 4} (w : Nat → BitVec 64) : v.vals w = [(v.vals w).getD 0 0#64, (v.vals w).getD 1 0#64, (v.vals w).getD 2 0#64, (v.vals w).getD 3 0#64] := by
  have h := v.vals_length w
  match v.vals w, h with
  | [a, b, c, d], _ => rfl

theorem msg_vals (c : Wires) (w : Nat → BitVec 64) (u s r : WWord) : (c.msg u s r).vals w = (c.cell w (u.val w) (s.val w) (r.val w)).words := by
  show (c.r.words ++ _).map (fun x => x.val w) = _
  rw [List.map_append, show c.r.words.map (fun x => x.val w) = c.r.vals w from rfl, vals4 w]
  rfl

/-- `digest = commitment of the cell`. -/
def openW (c : Wires) (u s r : WWord) (digest : WVec 7) : SlabM Unit := do
  let h ← turbo50W cellFrame (c.msg u s r) []
  assertEqVec h digest

theorem openW_sound (w : Nat → BitVec 64) (c : Wires) (u s r : WWord) (digest : WVec 7) (d : Digest) (hd : digest.vals w = d.toWords) :
    SlabSound w (openW c u s r digest) (fun _ => d = (c.cell w (u.val w) (s.val w) (r.val w)).digest) := by
  unfold openW
  apply (turbo50W_sound w _ _ _).step; intro h hh
  refine (assertEqVec_sound w _ _).weaken fun _ e => ?_
  rw [hd, hh, msg_vals] at e
  apply toWords_inj
  rw [← e]; exact (toWords_ofList _).symm

def zeroVec (z : WWord) : WVec 4 := ⟨[z, z, z, z], rfl⟩

/-- The digest of the message that pays `amount` from `gate` to `r`. The amount's bytes begin at the third of a word, so the
word is the amount shifted by 16 bits, and its last two bytes, which `amount < 2^48` makes zero, end the message. -/
def payW (gate : WVec 4) (r : WVec 4) (amount : WWord) : SlabM (WVec 7) := do
  let payer ← allocPrivVec 4
  let lifetime ← allocPrivVec 4
  let z ← linW (.const 0)
  let head ← linW (.const 0x00020c0201020301#64)
  let tail ← linW (amount.shift (.sll 16))
  turbo50W txFrame (payer ++w (gate ++w (r ++w (zeroVec z ++w (lifetime ++w (.cons head (.ofSingle tail))))))) [0, 0]

theorem tail_bytes {a : BitVec 64} (h : a.toNat < 2 ^ 48) : le8 (a <<< 16) ++ [0, 0] = [0, 0] ++ le8 a := by
  have e : (a <<< 16).toNat = a.toNat * 2 ^ 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have b : ∀ n t : Nat, UInt8.ofNat n = UInt8.ofNat t ↔ n % 256 = t % 256 := fun n t => by
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have z : (0 : UInt8) = UInt8.ofNat 0 := rfl
  simp only [le8, byteOf, e, List.cons_append, List.nil_append, List.cons.injEq, and_true, z, b]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem payW_sound (w : Nat → BitVec 64) (gate r : WVec 4) (amount : WWord) (ha : (amount.val w).toNat < 2 ^ 48) :
    SlabSound w (payW gate r amount) (fun o => ∃ payer lifetime : List (BitVec 64), payer.length = 4 ∧ lifetime.length = 4 ∧
      o.vals w = (txDigest (payMessage payer (gate.vals w) (r.vals w) lifetime (amount.val w).toNat)).toWords) := by
  unfold payW
  apply (allocPrivVec_sound w _).step; intro payer _
  apply (allocPrivVec_sound w _).step; intro life _
  apply (linW_sound w _).step; intro z hz
  apply (linW_sound w _).step; intro head hh
  apply (linW_sound w _).step; intro tail ht
  refine (turbo50W_sound w _ _ _).weaken fun o ho => ⟨payer.vals w, life.vals w, payer.vals_length w, life.vals_length w, ?_⟩
  rw [ho]
  unfold txDigest
  rw [toWords_ofList]
  congr 1
  have hz' : z.val w = 0#64 := hz
  have hh' : head.val w = 0x00020c0201020301#64 := hh
  have ht' : tail.val w = amount.val w <<< 16 := by rw [ht, WWord.eval_shift]; exact eval_sll 16 _ (by decide)
  have lz : (zeroVec z).vals w = List.replicate 4 0#64 := by
    show [z.val w, z.val w, z.val w, z.val w] = _; rw [hz']; rfl
  have hu : u64 (amount.val w).toNat = le8 (amount.val w) := by unfold u64; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl : (payMessage (payer.vals w) (gate.vals w) (r.vals w) (life.vals w) (amount.val w).toNat).length = 182 := by
    simp only [payMessage, List.length_append, flatMap_le8_length, WVec.vals_length, List.length_replicate, hu]; rfl
  rw [hl]
  simp only [WVec.vals_append, WVec.vals_cons, WVec.vals_ofSingle, lz, hh', ht', payMessage, txFrame, hu]
  have h8 : le8 0x00020c0201020301#64 = [1, 3, 2, 1, 2, 12, 2, 0] := by decide
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, h8]
  rw [tail_bytes ha]
  rfl

/-- Each word of `a` is the word of `b` wherever the mask is one. -/
def gatedEqW (m : SlabLin) (a b : WVec 7) : SlabM Unit :=
  emitRows ((a.words.zip b.words).map fun p => ⟨m, p.1.lin.xor p.2.lin, SlabLin.zero⟩)

theorem gatedEqW_sound (w : Nat → BitVec 64) (m : SlabLin) (a b : WVec 7) :
    SlabSound w (gatedEqW m a b) (fun _ => m.eval w = BitVec.allOnes 64 → a.vals w = b.vals w) := by
  refine (emitRows_sound w _).weaken fun _ h hm => ?_
  have key : ∀ (xs ys : List WWord), xs.length = ys.length →
      (∀ r ∈ (xs.zip ys).map (fun p => (⟨m, p.1.lin.xor p.2.lin, SlabLin.zero⟩ : SlabAndRow)), r.Sat w) →
      xs.map (·.val w) = ys.map (·.val w) := by
    intro xs
    induction xs with
    | nil => intro ys hl _; cases ys with | nil => rfl | cons y ys => simp at hl
    | cons x xs ih =>
      intro ys hl hs
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have h1 := (andZero_sat_iff w _ _).1 (hs _ List.mem_cons_self)
        rw [hm, BitVec.allOnes_and, eval_xor, WWord.eval_lin, WWord.eval_lin, BitVec.xor_eq_zero_iff] at h1
        rw [List.map_cons, List.map_cons, h1, ih ys (by simpa using hl) fun r hr => hs r (List.mem_cons_of_mem _ hr)]
  exact key a.words b.words (a.len_eq.trans b.len_eq.symm) h

theorem maskOf_true : maskOf true = BitVec.allOnes 64 := rfl

/-! ## The circuits -/

/-- A verdict's mask as a payment: `paid` is the amount where the mask is one, else zero. -/
def paidW (m : SlabLin) (amount paid : WWord) : SlabM Unit := emitRow ⟨m, amount.lin, paid.lin⟩

theorem paidW_sound (w : Nat → BitVec 64) (m : SlabLin) (amount paid : WWord) :
    SlabSound w (paidW m amount paid) (fun _ => paid.val w = m.eval w &&& amount.val w) := by
  refine (emitRow_sound w _).weaken fun _ h => ?_
  have := (andRow_sat_iff w _ _ _).1 h
  rwa [WWord.eval_lin, WWord.eval_lin] at this

/-- Bounds on what a prover brings. -/
def boundsW (c : Wires) (slot : WWord) : SlabM Unit := do
  assertShiftRightZeroW c.amount 48
  assertShiftRightZeroW c.balance 56
  assertShiftRightZeroW c.queuedAt 62
  assertShiftRightZeroW c.deadline 62
  assertShiftRightZeroW slot 62

theorem boundsW_sound (w : Nat → BitVec 64) (c : Wires) (slot : WWord) : SlabSound w (boundsW c slot) (fun _ =>
    (c.amount.val w).toNat < 2 ^ 48 ∧ (c.balance.val w).toNat < 2 ^ 56 ∧ (c.queuedAt.val w).toNat < 2 ^ 62 ∧
      (c.deadline.val w).toNat < 2 ^ 62 ∧ (slot.val w).toNat < 2 ^ 62) := by
  unfold boundsW
  apply (assertShiftRightZeroW_sound w _ _ (by decide)).step; intro _ h1
  apply (assertShiftRightZeroW_sound w _ _ (by decide)).step; intro _ h2
  apply (assertShiftRightZeroW_sound w _ _ (by decide)).step; intro _ h3
  apply (assertShiftRightZeroW_sound w _ _ (by decide)).step; intro _ h4
  exact (assertShiftRightZeroW_sound w _ _ (by decide)).weaken fun _ h5 => ⟨h1, h2, h3, h4, h5⟩

def settleW (S : Setup) (p : Pubs) (c : Wires) : SlabM Unit := do
  let zero ← linW (.const 0)
  let one ← linW (.const 1)
  let two ← linW (.const 2)
  boundsW c p.slot
  openW c zero one zero p.before
  assertLeW p.slot c.deadline
  let y ← logitW S.model ⟨p.gate, c.r.words.getD 0 default, c.r.words.getD 1 default, c.r.words.getD 2 default, c.amount, c.balance, c.isNew⟩
  let m := signOf y
  paidW m c.amount p.paid
  let released ← andW m (.const 1)
  let over ← addW (.word p.slot) (.const (BitVec.ofNat 64 S.lock))
  let unlock ← andW over.lin m.not
  openW c unlock two released p.after
  let tx ← payW p.gate c.r c.amount
  gatedEqW m tx p.tx

def releaseW (p : Pubs) (c : Wires) : SlabM Unit := do
  let zero ← linW (.const 0)
  let one ← linW (.const 1)
  let status ← allocPrivWord
  let unlock ← allocPrivWord
  boundsW c p.slot
  openW c unlock status zero p.before
  -- settled or fallen back
  emitRow (SlabAndRow.eqLin (status.shift (.srl 1)) (.const 1))
  assertNonZeroW unlock
  assertLeW unlock p.slot
  assertEqW p.paid c.amount
  openW c unlock status one p.after
  let tx ← payW p.gate c.r c.amount
  assertEqVec tx p.tx

/-- `a < b`, for words below `2^62`. -/
def beforeW (a b : WWord) : SlabM Unit := do
  let m ← leW (.word b) (.word a)
  emitRow (SlabAndRow.eqLin m SlabLin.zero)

/-- The later of two sums: `a + x` and `b + y`. -/
def laterW (a b : WWord) (x y : Nat) : SlabM WWord := do
  let u ← addW (.word a) (.const (BitVec.ofNat 64 x))
  let v ← addW (.word b) (.const (BitVec.ofNat 64 y))
  let m ← leW (.word u) (.word v)
  let d ← andW m (u.lin.xor v.lin)
  linW (u.lin.xor d.lin)

def fallbackW (S : Setup) (p : Pubs) (c : Wires) : SlabM Unit := do
  let zero ← linW (.const 0)
  let one ← linW (.const 1)
  let three ← linW (.const 3)
  boundsW c p.slot
  openW c zero one zero p.before
  beforeW c.deadline p.slot
  assertEqW p.paid zero
  let unlock ← laterW c.queuedAt p.slot S.lock S.review
  openW c unlock three zero p.after

def circuitOf (m : Pubs → Wires → SlabM Unit) : SlabM (Pubs × Wires) := do
  let p ← pubs
  let c ← wires
  m p c
  return (p, c)

def settleCircuit (S : Setup) : SlabCircuit := SlabM.build (circuitOf (settleW S))
def fallbackCircuit (S : Setup) : SlabCircuit := SlabM.build (circuitOf (fallbackW S))
def releaseCircuit : SlabCircuit := SlabM.build (circuitOf releaseW)

/-! ## The public words on the wires -/

def Pubs.read (p : Pubs) (w : Nat → BitVec 64) : List (BitVec 64) :=
  p.tx.vals w ++ (p.before.vals w ++ (p.after.vals w ++ (p.gate.vals w ++ [p.slot.val w, p.paid.val w])))

/-- What holds on the wires of a leg's statement. -/
structure Reads (w : Nat → BitVec 64) (p : Pubs) (st : LegStatement) (paid : Nat) : Prop where
  tx : p.tx.vals w = st.tx.toWords
  before : p.before.vals w = st.before.toWords
  after : p.after.vals w = st.after.toWords
  gate : p.gate.vals w = addressWords st.key
  slot : p.slot.val w = BitVec.ofNat 64 st.slot
  paid : p.paid.val w = BitVec.ofNat 64 paid

theorem addressWords_length (k : Key) : (addressWords k).length = 4 := rfl

theorem reads_of {w : Nat → BitVec 64} {p : Pubs} {st : LegStatement} {paid : Nat} (h : publicOf st paid = p.read w) : Reads w p st paid := by
  unfold publicOf Pubs.read at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h⟩ := List.append_inj h (by simp)
  obtain ⟨h4, h⟩ := List.append_inj h (by simp [addressWords_length])
  simp only [List.cons.injEq, and_true] at h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h.1.symm, h.2.symm⟩

/-- A circuit whose moves are sound on the wires is sound on its public words. -/
theorem circuit_sound {m : Pubs → Wires → SlabM Unit} (hm : ∀ p c s, ((m p c).run s).2.pubIoRev = s.pubIoRev) {st : LegStatement} {paid : Nat}
    {w : Nat → BitVec 64} {C : Prop} (sound : ∀ p c, Reads w p st paid → SlabSound w (m p c) (fun _ => C))
    (h : (SlabM.build (circuitOf m)).Sat (publicOf st paid) w) : C := by
  obtain ⟨hio, hand, hmul, -⟩ := (sat_iff_pubIo _ _ w).1 h
  have hrows : ((circuitOf m).run SlabSt.empty).2.RowsSat w := (toCircuit_rows_iff w _).1 ⟨hand, hmul⟩
  have hp : ((circuitOf m).run SlabSt.empty).2.pubIoRev.reverse.map w = ((circuitOf m).run SlabSt.empty).1.1.read w := by
    unfold circuitOf
    simp only [SlabM.run_bind, SlabM.run_pure]
    rw [hm]
    simp [pubs, wires, allocPubVec, allocPubWord, allocPrivVec, allocPrivWord, SlabSt.empty, WVec.indices, WVec.vals, Pubs.read, WWord.val,
      List.map_map, Function.comp_def]
  have hr := reads_of (hio.trans hp)
  have key : SlabSound w (circuitOf m) (fun q => Reads w q.1 st paid → C) := by
    unfold circuitOf
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro p _
    apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro c _
    by_cases q : Reads w p st paid
    · apply (sound p c q).step; intro _ hc
      exact .pure w _ fun _ => hc
    · apply SlabSound.step (P := fun _ => True) ⟨fun _ _ => trivial⟩; intro _ _
      exact .pure w _ fun q' => absurd q' q
  exact key.hold SlabSt.empty hrows hr

/-! ## Soundness -/

variable {w : Nat → BitVec 64}

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem owed_open {a : InferenceGate.Action} (h0 : a.status ≠ 0) (h4 : a.status ≠ 4) (hr : a.released = 0) : a.owed = a.amount := by
  simp [InferenceGate.Action.owed, h0, h4, hr]

theorem mask_ok (S : Setup) : S.config.mask / 2 ^ wrappedValidityProof % 2 = 1 := (by decide : 2 ^ 2 / 2 ^ 2 % 2 = 1)

theorem recipient_words (c : Cell) : limbs 4 c.action.recipient = [c.r0, c.r1, c.r2, c.r3] := limbs_number [c.r0, c.r1, c.r2, c.r3]

theorem settleW_pub (S : Setup) (p : Pubs) (c : Wires) (s : SlabSt) : ((settleW S p c).run s).2.pubIoRev = s.pubIoRev := by
  unfold settleW boundsW openW paidW payW gatedEqW assertLeW
  simp only [SlabM.run_bind, SlabM.run_pure, emitRows_pubIoRev, turbo50W_pub, assertEqVec_pubIoRev, emitRow_pubIoRev]
  show ((logitW _ _).run _).2.pubIoRev = _
  rw [logitW_pub]; rfl

theorem fallbackW_pub (S : Setup) (p : Pubs) (c : Wires) (s : SlabSt) : ((fallbackW S p c).run s).2.pubIoRev = s.pubIoRev := rfl
theorem releaseW_pub (p : Pubs) (c : Wires) (s : SlabSt) : ((releaseW p c).run s).2.pubIoRev = s.pubIoRev := rfl

theorem cell_recipient (c : Wires) (u s r : BitVec 64) : limbs 4 (c.cell w u s r).action.recipient = c.r.vals w := by
  rw [recipient_words]; exact (vals4 w).symm

/-- **What satisfies `settleCircuit` is a move of the gate**: a pending withdrawal, in time, on which the gate's network was run; paid
to its recipient by this transaction when the verdict is clean, held for review otherwise. -/
theorem settle_sound (S : Setup) {st : LegStatement} {paid : Nat} (shape : Shape st paid)
    (h : (settleCircuit S).Sat (publicOf st paid) w) : GateMove (cellGate S) st := by
  refine circuit_sound (settleW_pub S) (fun p c rd => ?_) h
  unfold settleW
  apply (linW_sound w _).step; intro zero hz
  apply (linW_sound w _).step; intro one h1
  apply (linW_sound w _).step; intro two h2
  apply (boundsW_sound w c p.slot).step; intro _ ⟨ba, bb, bq, bd, bs⟩
  apply (openW_sound w c zero one zero p.before st.before rd.before).step; intro _ hb
  apply (assertLeW_sound w _ _).step; intro _ intime
  have ex : ∀ i : Fin 4, (c.r.words.getD i.val default).val w = (c.r.vals w).getD i.val 0#64 := by
    intro i
    have hl := c.r.len_eq
    show _ = (c.r.words.map (fun x => x.val w)).getD i.val 0#64
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega : i.val < c.r.words.length)]; rfl
  apply (logitW_sound S.ok w ⟨p.gate, c.r.words.getD 0 default, c.r.words.getD 1 default, c.r.words.getD 2 default, c.amount, c.balance, c.isNew⟩
    (Nat.lt_trans ba (by decide)) bb).step; intro y hy
  apply (paidW_sound w _ _ _).step; intro _ hpaid
  apply (andW_sound w _ _).step; intro released hrel
  apply (addW_sound w _ _).step; intro over hover
  apply (andW_sound w _ _).step; intro unlock hunl
  apply (openW_sound w c unlock two released p.after st.after rd.after).step; intro _ ha
  apply (payW_sound w p.gate c.r c.amount ba).step; intro tx ⟨payer, life, hp, hl, htx⟩
  refine (gatedEqW_sound w _ _ _).weaken fun _ hgate => ?_
  -- the wires as numbers
  have z0 : zero.val w = 0#64 := hz
  have z1 : one.val w = 1#64 := h1
  have z2 : two.val w = 2#64 := h2
  have slotN : (p.slot.val w).toNat = st.slot := by rw [rd.slot, ofNat_toNat_lt (Nat.lt_trans shape.slot (by decide))]
  have paidN : (p.paid.val w).toNat = paid := by rw [rd.paid, ofNat_toNat_lt (Nat.lt_trans shape.paid_lt (by decide))]
  rw [z0, z1] at hb
  rw [z2] at ha
  generalize hbc : c.cell w 0#64 1#64 0#64 = b at hb
  have ew : (Pub.read ⟨p.gate, c.r.words.getD 0 default, c.r.words.getD 1 default, c.r.words.getD 2 default, c.amount, c.balance, c.isNew⟩ w) = b.withdrawal := by
    rw [← hbc]
    simp only [Pub.read, Cell.withdrawal, Wires.cell]
    have e0 := ex 0; have e1 := ex 1; have e2 := ex 2
    simp only [show ((0 : Fin 4) : Nat) = 0 from rfl, show ((1 : Fin 4) : Nat) = 1 from rfl, show ((2 : Fin 4) : Nat) = 2 from rfl] at e0 e1 e2
    rw [e0, e1, e2]
  rw [ew] at hy
  have st1 : b.status = 1#64 := by rw [← hbc]; rfl
  have st0 : b.unlockAt = 0#64 ∧ b.released = 0#64 := by rw [← hbc]; exact ⟨rfl, rfl⟩
  have bN : b.amount = c.amount.val w ∧ b.balance = c.balance.val w ∧ b.queuedAt = c.queuedAt.val w ∧ b.deadline = c.deadline.val w := by
    rw [← hbc]; exact ⟨rfl, rfl, rfl, rfl⟩
  have inv : InferenceGate.Inv (view S b) := view_inv S (by rw [st1]; decide) (by rw [st1]; decide) (by rw [bN.2.2.1]; omega)
    (fun _ => by rw [st0.1, st0.2]; exact ⟨rfl, rfl⟩) (fun h => by rw [st1] at h; rcases h with h | h <;> cases h)
  have pend : ((view S b).action 1).status = 1 := by show b.status.toNat = 1; rw [st1]; rfl
  have late : st.slot ≤ ((view S b).action 1).deadline := by
    show st.slot ≤ b.deadline.toNat; rw [bN.2.2.2, ← slotN]; exact intime
  have overN : (over.val w).toNat = st.slot + S.lock := by
    have := S.lock_lt; have := shape.slot
    rw [hover, Opd.val_word, Opd.val_const, BitVec.toNat_add, Fin.val_zero, BitVec.shiftLeft_zero, slotN, ofNat_toNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have owedB : b.action.owed = b.amount.toNat := by
    show (if b.status.toNat = 0 ∨ b.status.toNat = 4 ∨ b.released.toNat ≠ 0 then 0 else b.amount.toNat) = _
    rw [st1, st0.2]; rfl
  have ground : InferenceActionGate.Ground (cellGate S) st.slot ((view S b).action 1).amount 0 (claimOf (cellGate S) st.key (view S b) 1 (verdict S.model b.withdrawal))
      wrappedValidityProof := .proof ⟨rfl, rfl, b.withdrawal, rfl, by show b.amount.toNat < _; rw [bN.1]; omega, by show b.balance.toNat < _; rw [bN.2.1]; exact bb, rfl⟩
  have hm := eval_signOf y w
  rw [hy] at hm
  rw [hm] at hpaid hgate hrel
  have hunl' : unlock.val w = over.val w &&& ~~~(maskOf (decide (logit S.model b.withdrawal ≤ 0))) := by
    rw [hunl, WWord.eval_lin, eval_not, hm]
  by_cases q : logit S.model b.withdrawal ≤ 0
  · -- clean
    have v1 : verdict S.model b.withdrawal = 1 := by unfold verdict; rw [ite_eq_right (by omega)]
    rw [decide_eq_true q, maskOf_true] at hpaid hgate hrel hunl'
    rw [BitVec.allOnes_and] at hpaid hrel
    rw [BitVec.not_allOnes, BitVec.and_zero] at hunl'
    have hrel' : released.val w = 1#64 := hrel
    rw [hunl', hrel'] at ha
    generalize hac : c.cell w 0#64 2#64 1#64 = a at ha
    have hac' : a.action = { b.action with status := 2, released := 1 } := by rw [← hac, ← hbc]; rfl
    have paidA : paid = b.amount.toNat := by rw [← paidN, hpaid, bN.1]
    have owedA : a.action.owed = (view S b).reserved - ((view S b).action 1).amount := by
      rw [hac']; show 0 = b.action.owed - b.amount.toNat; rw [owedB]; omega
    have step : InferenceGate.Step S.timing st.slot 0 (view S b) (view S a) ((view S b).action 1).amount := by
      rw [view_step S (c := b) owedA, hac']; exact .settlePaid 1 pend late
    have a2 : ((view S a).action 1).status = 2 ∧ ((view S a).action 1).released = 1 := by
      show a.action.status = 2 ∧ a.action.released = 1; rw [hac']; exact ⟨rfl, rfl⟩
    refine ⟨view S b, view S a, 0, paid, (commit_view S b).trans hb.symm, (commit_view S a).trans ha.symm, inv,
      by rw [paidA]; exact step, fun id h1 h2 => ?_, (deltas_net shape).1, (deltas_net shape).2, fun _ => ⟨1, ?_, a2.2, paidA, ?_⟩⟩
    · have e : id = 1 := by
        apply Classical.byContradiction; intro e
        simp [view, e, InferenceGate.Action.none] at h1
      subst e
      exact ⟨_, _, ground, by decide, mask_ok S, fun _ => v1⟩
    · show b.released.toNat = 0; rw [st0.2]; rfl
    · refine ⟨payer, life, hp, hl, ?_⟩
      apply toWords_inj
      rw [← rd.tx, ← hgate rfl, htx, rd.gate, paidA, bN.1]
      have := cell_recipient (w := w) c 0#64 1#64 0#64
      rw [hbc] at this
      show _ = (txDigest (payMessage payer (addressWords st.key) (limbs 4 b.action.recipient) life _)).toWords
      rw [this]
  · -- suspicious
    rw [decide_eq_false q, show maskOf false = 0#64 from rfl] at hpaid hrel hunl'
    rw [BitVec.zero_and] at hpaid hrel
    rw [BitVec.not_zero, BitVec.and_allOnes] at hunl'
    have hrel' : released.val w = 0#64 := hrel
    rw [hrel'] at ha
    generalize hac : c.cell w (unlock.val w) 2#64 0#64 = a at ha
    have hac' : a.action = { b.action with status := 2, unlockAt := st.slot + S.timing.lock } := by
      rw [← hac, ← hbc]
      show (InferenceGate.Action.mk _ _ _ _ (unlock.val w).toNat _ _ _ _) = _
      rw [hunl', overN]; rfl
    have paid0 : paid = 0 := by rw [← paidN, hpaid]; rfl
    have owedA : a.action.owed = (view S b).reserved := by
      show _ = b.action.owed
      rw [owedB, hac', owed_open (show (2 : Nat) ≠ 0 by decide) (show (2 : Nat) ≠ 4 by decide) (by show b.released.toNat = 0; rw [st0.2]; rfl)]; rfl
    have step : InferenceGate.Step S.timing st.slot 0 (view S b) (view S a) 0 := by
      rw [view_step S (c := b) owedA, hac']; exact .settleLocked 1 pend late
    have a0 : ((view S a).action 1).released = 0 := by show a.action.released = 0; rw [hac']; show b.released.toNat = 0; rw [st0.2]; rfl
    refine ⟨view S b, view S a, 0, paid, (commit_view S b).trans hb.symm, (commit_view S a).trans ha.symm, inv,
      by rw [paid0]; exact step, fun id h1 h2 => ?_, (deltas_net shape).1, (deltas_net shape).2, fun ne => absurd paid0 ne⟩
    have e : id = 1 := by
      apply Classical.byContradiction; intro e
      simp [view, e, InferenceGate.Action.none] at h1
    subst e
    exact ⟨_, _, ground, by decide, mask_ok S, fun h => by rw [a0] at h; cases h⟩

theorem beforeW_sound (a b : WWord) (ha : (a.val w).toNat < 2 ^ 62) (hb : (b.val w).toNat < 2 ^ 62) :
    SlabSound w (beforeW a b) (fun _ => (a.val w).toNat < (b.val w).toNat) := by
  unfold beforeW
  apply (leW_sound w _ _ (b.val w).toNat (a.val w).toNat (by rw [Opd.val_word]; simp) (by rw [Opd.val_word]; simp) (by omega) (by omega)).step
  intro m hm
  refine (emitRow_sound w _).weaken fun _ h => ?_
  have h := (eqLin_sat_iff w _ _).1 h
  rw [hm, eval_zero] at h
  by_cases q : (b.val w).toNat ≤ (a.val w).toNat
  · rw [decide_eq_true q, maskOf_true] at h; exact absurd h (by decide)
  · omega

theorem laterW_sound (a b : WWord) (x y : Nat) (ha : (a.val w).toNat < 2 ^ 62) (hb : (b.val w).toNat < 2 ^ 62) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    SlabSound w (laterW a b x y) (fun o => (o.val w).toNat = max ((a.val w).toNat + x) ((b.val w).toNat + y)) := by
  have sum : ∀ (v : BitVec 64) (n : Nat), v.toNat < 2 ^ 62 → n < 2 ^ 32 → v + BitVec.ofNat 64 n = BitVec.ofNat 64 (v.toNat + n) := fun v n _ _ => by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold laterW
  apply (addW_sound w _ _).step; intro u hu
  apply (addW_sound w _ _).step; intro v hv
  rw [Opd.val_word, Opd.val_const, Fin.val_zero, BitVec.shiftLeft_zero, sum _ _ ha hx] at hu
  rw [Opd.val_word, Opd.val_const, Fin.val_zero, BitVec.shiftLeft_zero, sum _ _ hb hy] at hv
  apply (leW_sound w _ _ ((a.val w).toNat + x) ((b.val w).toNat + y) (by rw [Opd.val_word]; simpa using hu) (by rw [Opd.val_word]; simpa using hv)
    (by omega) (by omega)).step; intro m hm
  apply (andW_sound w _ _).step; intro d hd
  refine (linW_sound w _).weaken fun o ho => ?_
  rw [ho, eval_xor, WWord.eval_lin, WWord.eval_lin, hd, eval_xor, WWord.eval_lin, WWord.eval_lin, hm]
  by_cases q : (a.val w).toNat + x ≤ (b.val w).toNat + y
  · rw [decide_eq_true q, maskOf_true, BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, hv, ofNat_toNat_lt (by omega),
      Nat.max_eq_right q]
  · rw [decide_eq_false q, show maskOf false = 0#64 from rfl, BitVec.zero_and, BitVec.xor_zero, hu, ofNat_toNat_lt (by omega), Nat.max_eq_left (by omega)]

/-- The cell a fallback leaves. -/
def fallenCell (S : Setup) (slot : Nat) (c : Cell) : Cell :=
  { c with status := 3#64, unlockAt := BitVec.ofNat 64 (max (c.queuedAt.toNat + S.lock) (slot + S.review)) }

theorem view_fallen (S : Setup) {b : Cell} {slot : Nat} (hq : b.queuedAt.toNat < 2 ^ 62) (hs : slot < 2 ^ 62) (h1 : b.status = 1#64) (h0 : b.released = 0#64) :
    view S (fallenCell S slot b) = InferenceGate.fallen S.timing slot (view S b) 1 := by
  have l := S.lock_lt; have r := S.review_lt
  have ha : (fallenCell S slot b).action = { b.action with status := 3, unlockAt := max (b.action.queuedAt + S.timing.lock) (slot + S.timing.review) } := by
    show (InferenceGate.Action.mk _ _ _ _ (BitVec.ofNat 64 _).toNat _ _ _ _) = _
    rw [ofNat_toNat_lt (by omega)]; rfl
  rw [view_step S (c := b) (r := (view S b).reserved), ha]
  · rfl
  · have hr : b.action.released = 0 := by show b.released.toNat = 0; rw [h0]; rfl
    have hst : b.action.status = 1 := by show b.status.toNat = 1; rw [h1]; rfl
    show _ = b.action.owed
    rw [owed_open (a := b.action) (by rw [hst]; decide) (by rw [hst]; decide) hr]
    exact owed_open (show (3 : Nat) ≠ 0 by decide) (show (3 : Nat) ≠ 4 by decide) hr

/-- **What satisfies `fallbackCircuit` is a move of the gate**: a pending withdrawal past its deadline goes to review. -/
theorem fallback_sound (S : Setup) {st : LegStatement} {paid : Nat} (shape : Shape st paid)
    (h : (fallbackCircuit S).Sat (publicOf st paid) w) : GateMove (cellGate S) st := by
  refine circuit_sound (fallbackW_pub S) (fun p c rd => ?_) h
  unfold fallbackW
  apply (linW_sound w _).step; intro zero hz
  apply (linW_sound w _).step; intro one h1
  apply (linW_sound w _).step; intro three h3
  apply (boundsW_sound w c p.slot).step; intro _ ⟨ba, bb, bq, bd, bs⟩
  apply (openW_sound w c zero one zero p.before st.before rd.before).step; intro _ hb
  apply (beforeW_sound _ _ bd bs).step; intro _ late
  apply (assertEqW_sound w _ _).step; intro _ hpaid
  apply (laterW_sound c.queuedAt p.slot S.lock S.review bq bs S.lock_lt S.review_lt).step; intro unlock hu
  refine (openW_sound w c unlock three zero p.after st.after rd.after).weaken fun _ ha => ?_
  have z0 : zero.val w = 0#64 := hz
  have z1 : one.val w = 1#64 := h1
  have z3 : three.val w = 3#64 := h3
  have slotN : (p.slot.val w).toNat = st.slot := by rw [rd.slot, ofNat_toNat_lt (Nat.lt_trans shape.slot (by decide))]
  have paid0 : paid = 0 := by
    have : (p.paid.val w).toNat = paid := by rw [rd.paid, ofNat_toNat_lt (Nat.lt_trans shape.paid_lt (by decide))]
    rw [← this, hpaid, z0]; rfl
  rw [z0, z1] at hb
  rw [z0, z3] at ha
  have hac : c.cell w (unlock.val w) 3#64 0#64 = fallenCell S st.slot (c.cell w 0#64 1#64 0#64) := by
    have : unlock.val w = BitVec.ofNat 64 (max ((c.queuedAt.val w).toNat + S.lock) (st.slot + S.review)) := by
      rw [← slotN, ← hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this]; rfl
  rw [hac] at ha
  generalize hbc : c.cell w 0#64 1#64 0#64 = b at hb ha
  have st1 : b.status = 1#64 := by rw [← hbc]; rfl
  have st0 : b.unlockAt = 0#64 ∧ b.released = 0#64 := by rw [← hbc]; exact ⟨rfl, rfl⟩
  have bQ : b.queuedAt.toNat < 2 ^ 62 := by rw [← hbc]; exact bq
  have inv : InferenceGate.Inv (view S b) := view_inv S (by rw [st1]; decide) (by rw [st1]; decide) (by omega)
    (fun _ => by rw [st0.1, st0.2]; exact ⟨rfl, rfl⟩) (fun h => by rw [st1] at h; rcases h with h | h <;> cases h)
  have pend : ((view S b).action 1).status = 1 := by show b.status.toNat = 1; rw [st1]; rfl
  have step : InferenceGate.Step S.timing st.slot 0 (view S b) (view S (fallenCell S st.slot b)) 0 := by
    rw [view_fallen S bQ shape.slot st1 st0.2]
    exact .fallback 1 pend (by show b.deadline.toNat < _; rw [← hbc, ← slotN]; exact late)
  refine ⟨view S b, _, 0, paid, (commit_view S b).trans hb.symm, (commit_view S _).trans ha.symm, inv, by rw [paid0]; exact step, fun id h1 h2 => ?_,
    (deltas_net shape).1, (deltas_net shape).2, fun ne => absurd paid0 ne⟩
  by_cases e : id = 1
  · subst e; cases (show (3 : Nat) = 2 from h2)
  · simp [view, e, InferenceGate.Action.none] at h1

/-- **What satisfies `releaseCircuit` is a move of the gate**: a review is over and its withdrawal is paid to its recipient by this
transaction. -/
theorem release_sound (S : Setup) {st : LegStatement} {paid : Nat} (shape : Shape st paid)
    (h : releaseCircuit.Sat (publicOf st paid) w) : GateMove (cellGate S) st := by
  refine circuit_sound releaseW_pub (fun p c rd => ?_) h
  unfold releaseW
  apply (linW_sound w _).step; intro zero hz
  apply (linW_sound w _).step; intro one h1
  apply (allocPrivWord_sound w).step; intro status _
  apply (allocPrivWord_sound w).step; intro unlock _
  apply (boundsW_sound w c p.slot).step; intro _ ⟨ba, bb, bq, bd, bs⟩
  apply (openW_sound w c unlock status zero p.before st.before rd.before).step; intro _ hb
  apply (emitRow_sound w _).step; intro _ hst
  apply (assertNonZeroW_sound w _).step; intro _ hnz
  apply (assertLeW_sound w _ _).step; intro _ over
  apply (assertEqW_sound w _ _).step; intro _ hpaid
  apply (openW_sound w c unlock status one p.after st.after rd.after).step; intro _ ha
  apply (payW_sound w p.gate c.r c.amount ba).step; intro tx ⟨payer, life, hp, hl, htx⟩
  refine (assertEqVec_sound w _ _).weaken fun _ hgate => ?_
  have z0 : zero.val w = 0#64 := hz
  have z1 : one.val w = 1#64 := h1
  have slotN : (p.slot.val w).toNat = st.slot := by rw [rd.slot, ofNat_toNat_lt (Nat.lt_trans shape.slot (by decide))]
  have stN : (status.val w).toNat = 2 ∨ (status.val w).toNat = 3 := by
    have e := (eqLin_sat_iff w _ _).1 hst
    rw [WWord.eval_shift, eval_srl 1 _ (by decide), eval_const] at e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
    have : (status.val w).toNat / 2 ^ 1 = 1 := this
    omega
  have unN : (unlock.val w).toNat ≠ 0 := fun e => hnz (BitVec.eq_of_toNat_eq e)
  rw [z0] at hb
  rw [z1] at ha
  generalize hbc : c.cell w (unlock.val w) (status.val w) 0#64 = b at hb
  generalize hac : c.cell w (unlock.val w) (status.val w) 1#64 = a at ha
  have bS : b.status = status.val w ∧ b.unlockAt = unlock.val w ∧ b.released = 0#64 ∧ b.amount = c.amount.val w ∧ b.queuedAt = c.queuedAt.val w := by
    rw [← hbc]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have inv : InferenceGate.Inv (view S b) := view_inv S (by rw [bS.1]; omega) (by rw [bS.1]; omega) (by rw [bS.2.2.2.2]; omega)
    (fun h => by rw [bS.1] at h; omega) (fun _ _ => by rw [bS.2.1]; exact unN)
  have hac' : a.action = { b.action with released := 1 } := by rw [← hac, ← hbc]; rfl
  have paidA : paid = b.amount.toNat := by
    have : (p.paid.val w).toNat = paid := by rw [rd.paid, ofNat_toNat_lt (Nat.lt_trans shape.paid_lt (by decide))]
    rw [← this, hpaid, bS.2.2.2.1]
  have owedB : b.action.owed = b.amount.toNat := by
    show (if b.status.toNat = 0 ∨ b.status.toNat = 4 ∨ b.released.toNat ≠ 0 then 0 else b.amount.toNat) = _
    rw [ite_eq_right]; rw [bS.1, bS.2.2.1]
    rintro (h | h | h)
    · omega
    · omega
    · exact h rfl
  have owedA : a.action.owed = (view S b).reserved - ((view S b).action 1).amount := by
    have : (view S b).reserved - ((view S b).action 1).amount = 0 := by show b.action.owed - b.amount.toNat = 0; rw [owedB]; omega
    rw [this, hac']
    show (if b.status.toNat = 0 ∨ b.status.toNat = 4 ∨ (1 : Nat) ≠ 0 then 0 else b.amount.toNat) = 0
    rw [ite_eq_left (.inr (.inr (by decide)))]
  have step : InferenceGate.Step S.timing st.slot 0 (view S b) (view S a) ((view S b).action 1).amount := by
    rw [view_step S (c := b) owedA, hac']
    refine .release 1 (by show b.unlockAt.toNat ≠ 0; rw [bS.2.1]; exact unN) (by show b.unlockAt.toNat ≤ _; rw [bS.2.1, ← slotN]; exact over)
      (by show b.released.toNat = 0; rw [bS.2.2.1]; rfl) (by show b.status.toNat ≠ 4; rw [bS.1]; omega) (by show b.status.toNat ≠ 0; rw [bS.1]; omega)
  refine ⟨view S b, view S a, 0, paid, (commit_view S b).trans hb.symm, (commit_view S a).trans ha.symm, inv, by rw [paidA]; exact step, fun id h1 h2 => ?_,
    (deltas_net shape).1, (deltas_net shape).2, fun _ => ⟨1, by show b.released.toNat = 0; rw [bS.2.2.1]; rfl, by show a.action.released = 1; rw [hac'], paidA, ?_⟩⟩
  · by_cases e : id = 1
    · subst e
      have : b.status.toNat = 1 := h1
      rw [bS.1] at this; omega
    · simp [view, e, InferenceGate.Action.none] at h1
  · refine ⟨payer, life, hp, hl, ?_⟩
    apply toWords_inj
    rw [← rd.tx, ← hgate, htx, rd.gate, paidA, bS.2.2.2.1]
    have := cell_recipient (w := w) c (unlock.val w) (status.val w) 0#64
    rw [hbc] at this
    show _ = (txDigest (payMessage payer (addressWords st.key) (limbs 4 b.action.recipient) life _)).toWords
    rw [this]

#assert_std_axioms settle_sound fallback_sound release_sound

end PanZk.Zkvm.InferenceGateCircuit
