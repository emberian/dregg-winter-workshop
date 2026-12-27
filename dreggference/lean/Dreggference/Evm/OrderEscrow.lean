-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateMain

/-!
# The escrow of an order filled on Solana, and who vouches for the record

A maker locks ether for lamports. A solver makes the deposit the terms ask for in a SolanaSquared vault, whose program keeps one permanent
record of the order: filled, for this payee, at this time, or expired (`PanZk.Zkvm.SolanaSquaredBook.OrderFill`: never both, never two payees,
a filled order is delivered, an expired one never is). `escrow` pays the payee on the first and the maker on the second.

* `fund`: call data is the selector, `DRGXC/TERMS/v1` and the 376 bytes of terms, whose hash is the order's id. The caller is the maker and sends the
  amount. It takes no terms the Solana program would not read, or the order could be neither filled nor expired there.
* `settle`: the same terms, then the record as the evidence path has it: `JSP2REV1/ACCOUNT/v1`, program, genesis hash, the record's address, its 101
  bytes. Anybody may send it. The escrow asks one question of one contract, `known(leaf)`, of the hash of those bytes.

`clockEscrow` adds `refund()` followed by exactly the funding preimage. After the Solana fill deadline plus
the deployed settlement window, anyone can return the amount to the maker without consulting the gate.
A proved record remains payable until the first successful closure. A Solana fill on its own does not guarantee payment. The record-only `escrow` remains available
for integrations that require a Solana expiry record.

`escrow_outcome` is of the compiled bytes as Jaune runs them. The escrow's storage is one word an order, at its id: 1 funded, 2 settled.

`vouch` is a gate: `t` of the listed members have sent it the leaf. A proof of Solana's finality can take its place without the escrow changing.
-/

namespace Dreggference.Evm.OrderEscrow

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
set_option autoImplicit false

/-- What an escrow is deployed with. The scopes name this chain's side of its orders and the Solana vault. -/
structure Params where
  origin : Nat
  target : Nat
  program : Nat
  genesis : Nat
  gate : Nat
  small : origin < 2 ^ 256 ∧ target < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ gate < 2 ^ 160

def termsTag : Nat := 0x44524758432f5445524d532f7631
def accountTag : Nat := 0x4a535032524556312f4143434f554e542f7631
def recordTag : Nat := 0x4a53503252455631

namespace Sel
def fund : Nat := 0xb60d4288
def settle : Nat := 0x11da60b4
def refund : Nat := 0x590e1ae3
def known : Nat := 0x1f414f7f
def vouch : Nat := 0x3faf511f
end Sel

section
variable (p : Params)

def fundC : Cmd := .block [
  .require (eq (.env .cdsize) 394) 1,
  .require (eq (shr (.cd 4) 144) (.lit termsTag)) 2,
  .require (eq (.cd 18) (.lit p.origin)) 3,
  .require (eq (.cd 50) (.lit p.target)) 3,
  .require (.cd 82) 4,
  .require (.isz (.cd 114)) 4,
  .require (.isz (.cd 162)) 4,
  .require (shr (.cd 194) 128) 4,
  .require (lt (shr (.cd 194) 128) (.lit (2 ^ 64))) 4,
  .require (.cd 210) 4,
  .require (.cd 274) 4,
  .require (.cd 362) 4,
  .require (eq (.cd 242) (.env .caller)) 5,
  .require (shr (.cd 146) 128) 6,
  .require (eq (.env .value) (shr (.cd 146) 128)) 6,
  .require (lt now (shr (.cd 306) 192)) 7,
  .set 1 (.hashCd 4 390),
  .require (.isz (.sload (v 1))) 8,
  .sstore (v 1) 1,
  .stop]

def settleC : Cmd := .block [
  .require (eq (.env .cdsize) 610) 1,
  .require (eq (shr (.cd 4) 144) (.lit termsTag)) 2,
  .require (eq (shr (.cd 394) 104) (.lit accountTag)) 2,
  .require (eq (.cd 413) (.lit p.program)) 3,
  .require (eq (.cd 445) (.lit p.genesis)) 3,
  .require (eq (shr (.cd 509) 192) (.lit recordTag)) 3,
  .set 1 (.hashCd 4 390),
  .require (eq (.cd 517) (v 1)) 4,
  .require (eq (.sload (v 1)) 1) 8,
  .call true (.lit p.gate) Sel.known (.ofList [.hashCd 394 216]) none [2] 9,
  .require (eq (v 2) 1) 9,
  .sstore (v 1) 2,
  .ite (eq (shr (.cd 549) 248) 1)
    (.block [
      .require (le (shr (.cd 550) 192) (shr (.cd 306) 192)) 7,
      .require (shr (.cd 590) 96) 5,
      .pay (shr (.cd 590) 96) (shr (.cd 146) 128) 10,
      .stop])
    (.block [
      .require (eq (shr (.cd 549) 248) 2) 4,
      .require (lt (shr (.cd 306) 192) (shr (.cd 550) 192)) 7,
      .pay (.cd 242) (shr (.cd 146) 128) 10,
      .stop])]

/-- Unix seconds. A gate for one epoch needs a wall-clock stop in addition
to its slot range. The record-only deployment has no refund window. -/
structure Window where
  grace : UInt64
  stop : UInt64
  positive : 0 < grace.toNat

def refundTimeE (win : Window) : Exp := shr (.cd 306) 192 + .lit win.grace.toNat

/-- No external call until the funded slot has been consumed. The id
commits to the maker, amount and deadline just as in fundC. -/
def refundC (win : Window) : Cmd := .block [
  .require (.isz (.env .value)) 6,
  .require (eq (.env .cdsize) 394) 1,
  .require (eq (shr (.cd 4) 144) (.lit termsTag)) 2,
  .require (lt (refundTimeE win) now) 7,
  .set 1 (.hashCd 4 390),
  .require (eq (.sload (v 1)) 1) 8,
  .sstore (v 1) 2,
  .pay (.cd 242) (shr (.cd 146) 128) 10,
  .stop]

def clockRoutes (win : Window) : List (Nat × Cmd) := [
  (Sel.fund, .seq (.require (lt (refundTimeE win) (.lit win.stop.toNat)) 7) (fundC p)),
  (Sel.settle, .seq (.require (.isz (.env .value)) 6) (settleC p)),
  (Sel.refund, refundC win)]

def clockEscrow (win : Window) : Cmd :=
  .seq (.set 0 (shr (.cd 0) 224)) (dispatch (clockRoutes p win))

def escrow : Cmd := .seq (.set 0 (shr (.cd 0) 224)) (dispatch [(Sel.fund, fundC p), (Sel.settle, settleC p)])
end

/-! ## What a call says -/

section
variable (ctx : CallContext)
/-- The 32 bytes of call data at `o`. -/
def at_ (o : Nat) : Nat := Bytes.toNat (cdRange ctx o 32)
def orderId : Nat := keccakNat (cdRange ctx 4 390)
def maker : Nat := at_ ctx 242
def amount : Nat := at_ ctx 146 / 2 ^ 128
def expiry : Nat := at_ ctx 306 / 2 ^ 192
/-- The hash of the record as the gate is asked for it, and the record's fields. -/
def leaf : Nat := keccakNat (cdRange ctx 394 216)
def recordOf : Nat := at_ ctx 517
def kind : Nat := at_ ctx 549 / 2 ^ 248
def time : Nat := at_ ctx 550 / 2 ^ 192
def payee : Nat := at_ ctx 590 / 2 ^ 96
end

variable {ctx : CallContext} {p : Params}

/-- The payment branch selected by the record, including its time check. -/
def Selected (ctx : CallContext) (to : Nat) : Prop :=
  kind ctx = 1 ∧ time ctx ≤ expiry ctx ∧ to = payee ctx ∧ to ≠ 0 ∨ kind ctx = 2 ∧ expiry ctx < time ctx ∧ to = maker ctx

/-- What a finished call of the escrow did. -/
inductive Outcome (p : Params) (ctx : CallContext) (w : World) : World → Prop where
  /-- The maker sent the order's amount and the order is funded; it was not known. Its terms are ones the Solana program reads. -/
  | funded (w' : World) (new : slot ctx w (orderId ctx) = 0) (sent : ctx.value.toNat = amount ctx) (some_ : amount ctx ≠ 0)
      (own : ctx.caller.toU256.toNat = maker ctx) (here : at_ ctx 18 = p.origin) (there : at_ ctx 50 = p.target)
      (soon : ctx.block.timestamp.toNat < expiry ctx) (lamports : at_ ctx 194 / 2 ^ 128 ≠ 0 ∧ at_ ctx 194 / 2 ^ 128 < 2 ^ 64)
      (fields : at_ ctx 82 ≠ 0 ∧ at_ ctx 114 = 0 ∧ at_ ctx 162 = 0 ∧ at_ ctx 210 ≠ 0 ∧ at_ ctx 274 ≠ 0 ∧ at_ ctx 362 ≠ 0)
      (now_ : slot ctx w' (orderId ctx) = 1) (rest : ∀ k, k < 2 ^ 256 → k ≠ orderId ctx → slot ctx w' k = slot ctx w k) : Outcome p ctx w w'
  /-- A funded order was closed, and from the world in which it was, its amount went once to `to`: the payee of a fill in time, or the maker after an
  expiry; by a record of this order, of the program and the cluster, that the gate knows. -/
  | settled (w0 w1 w' : World) (to : Nat) (was : slot ctx w (orderId ctx) = 1)
      (known : Ran ctx true w w0 p.gate 0 (callInput Sel.known [leaf ctx] []) [1])
      (own : at_ ctx 413 = p.program ∧ at_ ctx 445 = p.genesis ∧ recordOf ctx = orderId ctx)
      (who : Selected ctx to)
      (closed : slot ctx w1 (orderId ctx) = 2) (rest : ∀ k, k < 2 ^ 256 → k ≠ orderId ctx → slot ctx w1 k = slot ctx w k)
      (paid : Ran ctx false w1 w' to (amount ctx) [] []) (written : w1 = write ctx w0 (orderId ctx) 2) : Outcome p ctx w w'

theorem id_lt : orderId ctx < 2 ^ 256 := U256.toNat_lt _

theorem ev_id (σ : St) : (Exp.hashCd 4 390).ev ctx σ = orderId ctx := rfl
theorem ev_leaf (σ : St) : (Exp.hashCd 394 216).ev ctx σ = leaf ctx := rfl
theorem ev_at (n : Nat) (σ : St) (h : n < 2 ^ 256) : (Exp.cd (no_index (OfNat.ofNat n))).ev ctx σ = at_ ctx n := by
  rw [ev_cd, ev_ofNat, Nat.mod_eq_of_lt h]; rfl

macro "sees" h:ident : tactic => `(tactic| (
  simp (disch := decide) only [ev_eq, ev_lt, ev_le, ev_isz, ev_shr, ev_v, ev_sload, ev_ofNat, ev_lit, ev_env, ev_now, ev_at, Env.ev, St.set_v,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, Nat.reduceMod] at $h:ident
  first | (replace $h := bit_ne.mp $h) | skip))
macro "need" h:ident : tactic => `(tactic| (refine wp_req (fun _ => trivial) fun $h => ?_; sees $h))

theorem fund_wp {σ : St} {Q : St → Prop} {Z : List Nat → World → Prop}
    (done_ : ∀ w', ctx.block.timestamp.toNat < expiry ctx → Outcome p ctx σ.w w' → Z [] w') : wp ctx Z True (fundC p) Q σ := by
  simp only [fundC, Cmd.block]
  need h0; need h1; need h2; need h3; need h4; need h5; need h6; need h7; need h8; need h9; need h10; need h11; need h12; need h13; need h14; need h15
  refine wp_set fun i hi => ?_
  rw [ev_id] at hi; subst hi
  need h16
  refine wp_sstore fun k x hk hx => ?_
  have hk' : k = orderId ctx := hk
  have hx' : x = 1 := hx
  subst hk' hx'
  obtain ⟨s1, s2, -, -, -⟩ := p.small
  rw [Nat.mod_eq_of_lt s1] at h2
  rw [Nat.mod_eq_of_lt s2] at h3
  refine done_ _ h15 ?_
  exact .funded _ h16 h14 h13 h12.symm h2 h3 h15 ⟨h7, h8⟩ ⟨h4, h5, h6, h9, h10, h11⟩
    (slot_write_self (by decide)) fun k hk ne => slot_write_ne id_lt hk (Ne.symm ne)

theorem settle_wp {σ : St} {Q : St → Prop} {Z : List Nat → World → Prop} (pure : StaticPure ctx σ.w)
    (done_ : ∀ w', slot ctx σ.w (orderId ctx) = 1 → Outcome p ctx σ.w w' → Z [] w') : wp ctx Z True (settleC p) Q σ := by
  simp only [settleC, Cmd.block]
  need h0; need h1; need h2; need h3; need h4; need h5
  refine wp_set fun i hi => ?_
  rw [ev_id] at hi; subst hi
  need h6; need h7
  refine ⟨trivial, fun w0 outs hl ran => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, outs = [a] := List.length_eq_one_iff.mp hl
  have st := pure _ _ _ _ _ ran
  simp only [St.sets]
  need h8
  obtain rfl : a = 1 := h8
  obtain ⟨-, -, s3, s4, s5⟩ := p.small
  rw [Nat.mod_eq_of_lt s3] at h3
  rw [Nat.mod_eq_of_lt s4] at h4
  have ran' : Ran ctx true σ.w w0 p.gate 0 (callInput Sel.known [leaf ctx] []) [1] := by
    have e : (Exp.lit p.gate).ev ctx (σ.set 1 (orderId ctx)) = p.gate := Nat.mod_eq_of_lt (Nat.lt_trans s5 (by decide))
    rw [e] at ran; exact ran
  refine wp_sstore fun k x hk hx => ?_
  have hk' : k = orderId ctx := hk
  have hx' : x = 2 := hx
  subst hk' hx'
  have c : slot ctx (write ctx w0 (orderId ctx) 2) (orderId ctx) = 2 := slot_write_self (by decide)
  have o : ∀ k, k < 2 ^ 256 → k ≠ orderId ctx → slot ctx (write ctx w0 (orderId ctx) 2) k = slot ctx σ.w k := fun k hk ne =>
    (slot_write_ne id_lt hk (Ne.symm ne)).trans (st k)
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · sees hk
    need t; need q
    refine ⟨trivial, fun w' r => ?_⟩
    simp (disch := decide) only [ev_shr, ev_at] at r
    refine done_ _ h7 ?_
    exact .settled w0 _ w' _ h7 ran' ⟨h3, h4, h6⟩ (.inl ⟨hk, t, rfl, q⟩) c o r rfl
  · need k2; need t
    refine ⟨trivial, fun w' r => ?_⟩
    simp (disch := decide) only [ev_shr, ev_at] at r
    refine done_ _ h7 ?_
    exact .settled w0 _ w' _ h7 ran' ⟨h3, h4, h6⟩ (.inr ⟨k2, t, rfl⟩) c o r rfl

theorem escrow_ok (p : Params) : (escrow p).ok = true := rfl

/-- As for the withdrawal gate (`Gate.Runs`): a fork without state gas, the escrow's bytes, a fresh frame, an account with code. -/
structure Runs (c : Cmd) (ctx : CallContext) (s : Frame.State) : Prop where
  code : c.prog.compile = .ok ctx.code
  stateGas : ctx.block.rules.stateGas = none
  stack : s.machine.stack = []
  memory : ∀ k, mb s.machine.memory k = 0
  deployed : s.world.state.Protected ctx.recipient

/-- **Every finishing call of the escrow's bytes funds a new order with its amount, or closes a funded one and pays its amount once**, on a record the
gate knows: to the payee of a fill in time, or to the maker after an expiry. -/
theorem escrow_outcome {s t : Frame.State} {o : Bytes} (r : Runs (escrow p) ctx s) (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) :
    Outcome p ctx s.world t.world := by
  have g := Cmd.run_sound (Z := fun _ w' => Outcome p ctx s.world w') (Rv := True) (escrow_ok p) r.code rfl r.stack r.memory
    (wp_dispatch trivial _ fun x hx => by
      have pure : StaticPure ctx s.world := .of_code r.stateGas r.deployed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fund_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) (fun _ _ h => h)
      · exact settle_wp (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) pure (fun _ _ h => h))
  rw [h] at g
  obtain ⟨l, -, -, hz⟩ := g
  exact hz

/-- The word of an order goes from 0 to 1 to 2 and stays: `w'` is the world after a call, or the one from which it pays. -/
theorem settled_is_for_good {w w' : World} (h : Outcome p ctx w w') {k : Nat} (hk : k < 2 ^ 256) (was : slot ctx w k = 2) :
    slot ctx w' k = 2 ∨ ∃ w1 to, slot ctx w1 k = 2 ∧ Ran ctx false w1 w' to (amount ctx) [] [] := by
  cases h with
  | funded _ new _ _ _ _ _ _ _ _ _ rest => exact .inl ((rest k hk fun e => by rw [e, new] at was; exact absurd was (by decide)).trans was)
  | settled w0 w1 _ to w1open _ _ _ _ rest paid =>
    exact .inr ⟨w1, to, (rest k hk fun e => by rw [e, w1open] at was; exact absurd was (by decide)).trans was, paid⟩

/-! ## Ethereum deadline -/

variable {win : Window}

def refundTime (win : Window) (ctx : CallContext) := expiry ctx + win.grace.toNat

theorem refundTime_ev (σ : St) : (refundTimeE win).ev ctx σ = refundTime win ctx := by
  have a : at_ ctx 306 < 2 ^ 256 := by
    have h := Bytes.toNat_lt (cdRange ctx 306 32)
    simpa [at_, cdRange_length] using h
  have b := win.grace.toNat_lt
  rw [refundTimeE, ev_add, ev_lit, ev_shr _ _ (by decide), ev_at _ _ (by decide),
    Nat.mod_eq_of_lt (show win.grace.toNat < 2 ^ 256 by omega)]
  have h : at_ ctx 306 / 2 ^ 192 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr a
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add h b) (by decide))

structure Refunded (win : Window) (ctx : CallContext) (w w' : World) : Prop where
  noValue : ctx.value.toNat = 0
  late : refundTime win ctx < ctx.block.timestamp.toNat
  was : slot ctx w (orderId ctx) = 1
  closed : slot ctx (write ctx w (orderId ctx) 2) (orderId ctx) = 2
  rest : ∀ k, k < 2 ^ 256 → k ≠ orderId ctx → slot ctx (write ctx w (orderId ctx) 2) k = slot ctx w k
  paid : Ran ctx false (write ctx w (orderId ctx) 2) w' (maker ctx) (amount ctx) [] []

def ClockOutcome (p : Params) (win : Window) (ctx : CallContext) (w w' : World) : Prop :=
  (Outcome p ctx w w' ∧ (slot ctx w (orderId ctx) = 0 → refundTime win ctx < win.stop.toNat)) ∨
    Refunded win ctx w w'

theorem refund_wp {σ : St} {Q : St → Prop} {Z : List Nat → World → Prop}
    (done_ : ∀ w', Refunded win ctx σ.w w' → Z [] w') :
    wp ctx Z True (refundC win) Q σ := by
  simp only [refundC, Cmd.block]
  need value; need size; need tag
  refine wp_req (fun _ => trivial) fun late => ?_
  rw [ev_lt, refundTime_ev, ev_now] at late
  have late := bit_ne.mp late
  refine wp_set fun i hi => ?_
  rw [ev_id] at hi; subst hi
  need funded
  refine wp_sstore fun k x hk hx => ?_
  have hk' : k = orderId ctx := hk
  have hx' : x = 2 := hx
  subst hk' hx'
  refine ⟨trivial, fun w' paid => ?_⟩
  simp (disch := decide) only [ev_shr, ev_at] at paid
  exact done_ _ ⟨value, late, funded, slot_write_self (by decide),
    fun k hk ne => slot_write_ne id_lt hk (Ne.symm ne), paid⟩

theorem clock_ok (p : Params) (win : Window) : (clockEscrow p win).ok = true := rfl

theorem clock_outcome {s t : Frame.State} {o : Bytes} (r : Runs (clockEscrow p win) ctx s)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) : ClockOutcome p win ctx s.world t.world := by
  have g := Cmd.run_sound (Z := fun _ w' => ClockOutcome p win ctx s.world w') (Rv := True)
    (clock_ok p win) r.code rfl r.stack r.memory (wp_dispatch trivial _ fun x hx => by
      have pure : StaticPure ctx s.world := .of_code r.stateGas r.deployed
      simp only [clockRoutes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · refine wp_req (fun _ => trivial) fun bound => ?_
        have hs := win.stop.toNat_lt
        rw [ev_lt, refundTime_ev, ev_lit, Nat.mod_eq_of_lt (show win.stop.toNat < 2 ^ 256 by omega)] at bound
        exact fund_wp (p := p) (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _)
          (fun _ _ o => Or.inl ⟨o, fun _ => bit_ne.mp bound⟩)
      · need value
        exact settle_wp (p := p) (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) pure
          (fun _ was result => Or.inl ⟨result, fun fresh => absurd (fresh.symm.trans was) (by decide)⟩)
      · exact refund_wp (win := win) (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) (fun _ h => Or.inr h))
  rw [h] at g
  obtain ⟨_, _, _, hz⟩ := g
  exact hz

/-- On a completed refund the payment starts at the very write closing the order. -/
theorem refund_conservation {s t : Frame.State} {o : Bytes} (r : Runs (clockEscrow p win) ctx s)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o t)) (sel : at_ ctx 0 / 2 ^ 224 = Sel.refund) :
    Refunded win ctx s.world t.world := by
  have g := Cmd.run_sound (Z := fun _ w' => Refunded win ctx s.world w') (Rv := True)
    (clock_ok p win) r.code rfl r.stack r.memory
    (by
      refine wp_dispatch_at (ctx := ctx) (n := Sel.refund)
        (σ := St.set ⟨fun _ => 0, s.world⟩ 0 ((shr (.cd 0) 224).ev ctx ⟨fun _ => 0, s.world⟩))
        ?_ (clockRoutes p win) (refundC win)
        (fun x hx => ?_) rfl ?_
      · show (shr (.cd 0) 224).ev ctx _ = Sel.refund
        rw [ev_shr _ _ (by decide), ev_at _ _ (by decide)]
        exact sel
      · simp only [clockRoutes, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> dsimp only <;> decide
      · exact refund_wp (win := win) (σ := St.set ⟨fun _ => 0, s.world⟩ 0 _) (fun _ h => h))
  rw [h] at g
  obtain ⟨_, _, _, hz⟩ := g
  exact hz

theorem no_early_refund {s t : Frame.State} {o : Bytes} (r : Runs (clockEscrow p win) ctx s)
    (sel : at_ ctx 0 / 2 ^ 224 = Sel.refund) (early : ctx.block.timestamp.toNat ≤ refundTime win ctx) :
    Frame.run ⟨0, ctx, s⟩ ≠ .ok (.finished o t) :=
  fun h => Nat.not_lt_of_ge early (refund_conservation r h sel).late

/-- Through the refund deadline, every successful closure is still a settlement by a proved record. -/
theorem closure_by_record {w w' : World} (h : ClockOutcome p win ctx w w')
    (early : ctx.block.timestamp.toNat ≤ refundTime win ctx) : Outcome p ctx w w' :=
  (h.resolve_right fun ref => Nat.not_lt_of_ge early ref.late).1

/-- The record branch is the very same command before and after the Solana
deadline. This is a control-flow fact. A successful gate call and payout,
sufficient gas and a writable frame are still needed for a finished call. -/
theorem settlement_window (p : Params) (win : Window) :
    (clockRoutes p win).lookup Sel.settle =
      some (.seq (.require (.isz (.env .value)) 6) (settleC p)) := rfl

/-- Once the gate and payment succeed, these are precisely the conditions
for the fill branch. Neither the gate stop nor the current time enters them. -/
def fillReady (ctx : CallContext) (w : World) (known : Nat) : Bool :=
  decide (slot ctx w (orderId ctx) = 1 ∧ known = 1 ∧ kind ctx = 1 ∧
    time ctx ≤ expiry ctx ∧ payee ctx ≠ 0)

theorem known_fill_ready {w : World} (funded : slot ctx w (orderId ctx) = 1)
    (filled : kind ctx = 1) (timely : time ctx ≤ expiry ctx) (dest : payee ctx ≠ 0) :
    fillReady ctx w 1 = true ∧ Selected ctx (payee ctx) :=
  ⟨decide_eq_true ⟨funded, rfl, filled, timely, dest⟩, .inl ⟨filled, timely, rfl, dest⟩⟩

#assert_std_axioms settlement_window known_fill_ready

theorem fund_inside_epoch {w w' : World} (h : ClockOutcome p win ctx w w')
    (fresh : slot ctx w (orderId ctx) = 0) : refundTime win ctx < win.stop.toNat := by
  rcases h with ⟨_, ok⟩ | h
  · exact ok fresh
  · have := h.was
    omega

theorem clock_closed {w w' : World} (h : ClockOutcome p win ctx w w') :
    slot ctx w (orderId ctx) ≠ 2 := by
  rcases h with ⟨h, _⟩ | h
  · cases h with
    | funded _ fresh => omega
    | settled _ _ _ _ was => omega
  · have := h.was
    omega

#assert_std_axioms refundTime_ev refund_wp clock_ok clock_outcome refund_conservation no_early_refund
  closure_by_record fund_inside_epoch clock_closed

/-! ## The gate of members -/

/-- One bit a member, in the order listed. -/
def bitOf : List Nat → Nat → Exp
  | [], _ => 0
  | m :: l, i => bor (.bin .shl (eq (.env .caller) (.lit m)) (.lit i)) (bitOf l (i + 1))

/-- How many of the first `n` bits of the word `e` are set. -/
def countE (e : Exp) : Nat → Exp
  | 0 => 0
  | n + 1 => countE e n + band (shr e n) 1

/-- `t` of `members`. The word of a leaf has the bits of those that sent it. -/
def vouch (members : List Nat) (t : Nat) : Cmd := .seq (.set 0 (shr (.cd 0) 224)) (dispatch [
  (Sel.vouch, .block [.set 1 (bitOf members 0), .require (v 1) 5, .sstore (.cd 4) (bor (.sload (.cd 4)) (v 1)), .stop]),
  (Sel.known, .block [.set 1 (.sload (.cd 4)), .ret (.ofList [le (.lit t) (countE (v 1) members.length)])])])

/-- The bits of `caller` among `members`, from bit `i`. -/
def bits (caller : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | m :: l, i => (if caller = m then 2 ^ i else 0) ||| bits caller l (i + 1)

def count (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count x n + x / 2 ^ n % 2

theorem bitOf_ev {σ : St} : ∀ (l : List Nat) (i : Nat), (∀ m ∈ l, m < 2 ^ 256) → i + l.length ≤ 256 →
    (bitOf l i).ev ctx σ = bits ctx.caller.toU256.toNat l i
  | [], _, _, _ => rfl
  | m :: l, i, h, n => by
    simp only [List.length_cons] at n
    have ih := bitOf_ev (σ := σ) l (i + 1) (fun x q => h x (List.mem_cons_of_mem _ q)) (by omega)
    have pw : 2 ^ i < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [bitOf, bits, ev_bor, ih]
    show ((if ctx.caller.toU256.toNat = m % 2 ^ 256 then 1 else 0) <<< (i % 2 ^ 256)) % 2 ^ 256 ||| _ = _
    rw [Nat.mod_eq_of_lt (h m List.mem_cons_self), Nat.mod_eq_of_lt (show i < 2 ^ 256 by omega), Nat.shiftLeft_eq]
    split <;> simp [Nat.mod_eq_of_lt pw]

theorem count_le (x : Nat) : ∀ n, count x n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := count_le x n; simp only [count]; omega

theorem countE_ev {σ : St} (e : Exp) : ∀ n, n ≤ 256 → (countE e n).ev ctx σ = count (e.ev ctx σ) n
  | 0, _ => rfl
  | n + 1, h => by
    have := count_le (e.ev ctx σ) n
    have ih := countE_ev (σ := σ) e n (by omega)
    simp only [countE, count, ev_add, ev_band, ih]
    show (_ + ((e.ev ctx σ) >>> (n % 2 ^ 256) &&& 1 % 2 ^ 256)) % 2 ^ 256 = _
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ 256 by decide), Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)

/-- What a finished call of the members' gate did: it changed nothing and, asked for a leaf, answered whether `t` members have sent it; or a member sent
a leaf, and its bit and no other is set in that leaf's word. -/
def Said (members : List Nat) (t : Nat) (ctx : CallContext) (w : World) (l : List Nat) (w' : World) : Prop :=
  (w' = w ∧ l = [if t ≤ count (slot ctx w (at_ ctx 4)) members.length then 1 else 0]) ∨
    (bits ctx.caller.toU256.toNat members 0 ≠ 0 ∧ slot ctx w' (at_ ctx 4) = slot ctx w (at_ ctx 4) ||| bits ctx.caller.toU256.toNat members 0 ∧
      ∀ k, k < 2 ^ 256 → k ≠ at_ ctx 4 → slot ctx w' k = slot ctx w k)

theorem bits_lt (c : Nat) : ∀ (l : List Nat) (i : Nat), i + l.length ≤ 256 → bits c l i < 2 ^ 256
  | [], _, _ => Nat.pow_pos (by decide)
  | m :: l, i, h => by
    simp only [List.length_cons] at h
    refine Nat.or_lt_two_pow ?_ (bits_lt c l (i + 1) (by omega))
    split
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · decide

/-- **The members' gate says yes to a leaf when `t` members have sent it**, by its bytes. -/
theorem vouch_said {members : List Nat} {t : Nat} (small : ∀ m ∈ members, m < 2 ^ 256) (few : members.length ≤ 256) (ht : t < 2 ^ 256)
    (ok : (vouch members t).ok = true) {s s' : Frame.State} {o : Bytes} (r : Runs (vouch members t) ctx s)
    (h : Frame.run ⟨0, ctx, s⟩ = .ok (.finished o s')) : ∃ l, o = abi l ∧ Said members t ctx s.world l s'.world := by
  have lt4 : at_ ctx 4 < 2 ^ 256 := by have := Bytes.toNat_lt (cdRange ctx 4 32); simpa [at_, cdRange_length] using this
  have g := Cmd.run_sound (Z := Said members t ctx s.world) (Rv := True) ok r.code rfl r.stack r.memory
    (wp_dispatch trivial _ fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only [Cmd.block]
        refine wp_set fun b hb => ?_
        rw [bitOf_ev members 0 small (by omega)] at hb
        subst hb
        need h1
        refine wp_sstore fun k x hk hx => ?_
        have hk' : k = at_ ctx 4 := hk
        have hx' : x = slot ctx s.world (at_ ctx 4) ||| bits ctx.caller.toU256.toNat members 0 := hx
        subst hk' hx'
        exact .inr ⟨h1, slot_write_self (Nat.or_lt_two_pow (slot_lt _ _ _) (bits_lt _ _ _ (by omega))), fun k hk ne => slot_write_ne lt4 hk (Ne.symm ne)⟩
      · simp only [Cmd.block]
        refine wp_set fun b hb => ?_
        have hb' : b = slot ctx s.world (at_ ctx 4) := hb
        subst hb'
        refine .inl ⟨rfl, ?_⟩
        simp only [Args.ofList, Args.ev, ev_le, countE_ev _ _ few, ev_lit, Nat.mod_eq_of_lt ht]
        rfl)
  rw [h] at g
  obtain ⟨l, h1, -, hz⟩ := g
  exact ⟨l, h1, hz⟩

#assert_std_axioms id_lt ev_id ev_leaf ev_at fund_wp settle_wp escrow_ok bitOf_ev count_le countE_ev bits_lt
#assert_std_axioms escrow_outcome settled_is_for_good vouch_said

end Dreggference.Evm.OrderEscrow
