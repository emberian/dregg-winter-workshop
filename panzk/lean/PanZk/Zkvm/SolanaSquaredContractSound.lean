-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContractBook
import PanZk.Zkvm.SolanaSquaredBook.Accounts

/-!
# What a proof of a contract's book says

A contract (`ParetoBountyAccount.Contract`) has a circuit in force, the lamports it has released, a principal and a bounty, and `Terms` for good: its owner's account, its first circuit and the reward for a row. Its commitment is
`held`, and its terms are the book's arguments, `Terms.hash`.

* `contract_moves`: **an accepted run of the emitted book from the commitment of a contract, on the hash of its terms, makes one move of it** (`Step`), or exhibits a hash event among the blocks that the run hashed and those of the
  statement (`statement`). It ends at the commitment of the contract after the move, and states the lamports gained and where the leg is (`Place`). A payment is of an amount that the circuit in force or the first one accepts
  (`Accepts`), and the transaction is between this account and the owner's alone, who signed for exactly this move (`Agreed`). An improvement has Lean's `Ratchets` of the two circuits, by a derivation whose goal names the other account of the transaction; that
  account is the finder, and the prize is what the rows saved earn.
* `Run`, any number of moves from the first circuit: `bounty_is_earned`, the bounty is never more than the prizes for all rows there are; `principal_is_whole` and `principal_comes_out`, where every payment has one size the
  principal is a whole number of them, and the owner's payments take all of it out; `same_updates`, the circuit in force accepts what the first one does and never costs more; `books`, a prize never comes out of the principal; `keeps_floor`, one proof of `VaultAdmits` about
  the first circuit does for all that follow; and `owner_can_pay`, while the principal covers the cap, the owner has a payment whose wires are computed from the counts, whoever put which circuit in force.

A circuit that is put in force need not have wires that anybody can find (`DirectCircuit.locked_ratchets`), so the owner may pay by the first circuit, whose wires can be found if the contract was made with such a one.
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Block64 Hash256 Sponge64 SpongeInjOn CollisionAmong zeroHash256 collisionAmong_or_injOn)
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks SemSponge TraceQueriedSponge HashEvent envStatementBlocks exprHash_inj_on)
open PanZk.ZkLean.HolographicRatchet (envRoot envDepth entries circuitE_bounded gatesE_bounded)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.RatchetFloorEnv (numE wireE gateE gatesE circuitE)
open PanZk.ZkLean.VaultFloor (Bits bitsOf num num_bitsOf VaultAdmits)
open PanZk.ZkLean.VkRefinement (Wire Gate Gates CircuitDesc gatesSat rowsSat CircuitSat)
open PanZk.ZkLean.ParetoRatchetFloor (cost Ratchets Accepts ratchets_iff admits_iff)
open PanZk.ZkLean.ParetoBountyAccount (Contract)

set_option autoImplicit false

/-! ## A circuit is its term -/

theorem bitsE_inj : ∀ {a b : Bits}, bitsE a = bitsE b → a = b
  | .nil, .nil, _ => rfl
  | .b0 a, .b0 b, h => by simp only [bitsE, Expr.app.injEq] at h; rw [bitsE_inj h.2]
  | .b1 a, .b1 b, h => by simp only [bitsE, Expr.app.injEq] at h; rw [bitsE_inj h.2]
  | .nil, .b0 _, h | .nil, .b1 _, h | .b0 _, .nil, h | .b1 _, .nil, h => by simp [bitsE] at h
  | .b0 _, .b1 _, h | .b1 _, .b0 _, h => by simp only [bitsE, Expr.app.injEq, Expr.const.injEq] at h; exact absurd h.1.1 (by decide)

theorem numE_inj {a b : Nat} (h : numE a = numE b) : a = b := by
  simp only [numE, Expr.app.injEq, true_and] at h
  rw [← num_bitsOf a, bitsE_inj h, num_bitsOf]

theorem indexE_inj : ∀ {a b : Nat}, indexE a = indexE b → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => by simp only [indexE, Expr.app.injEq, true_and] at h; rw [indexE_inj h]
  | 0, _ + 1, h | _ + 1, 0, h => by simp [indexE] at h

theorem wireE_inj {a b : Wire} (h : wireE a = wireE b) : a = b := by
  cases a <;> cases b <;> simp only [wireE, Expr.app.injEq, Expr.const.injEq, reduceCtorEq, and_true, true_and] at h <;>
    first | rfl | exact absurd h (by decide) | exact absurd h.1 (by decide) | rw [indexE_inj h] | rw [numE_inj h]

theorem gateE_inj {a b : PanZk.ZkLean.VkRefinement.Gate} (h : gateE a = gateE b) : a = b := by
  cases a <;> cases b <;> simp only [gateE, Expr.app.injEq, Expr.const.injEq, and_true] at h
  · rw [wireE_inj h.1.1.2, wireE_inj h.1.2, wireE_inj h.2]
  · exact absurd h.1.1.1 (by decide)
  · exact absurd h.1.1.1 (by decide)
  · rw [wireE_inj h.1.1.2, wireE_inj h.1.2, wireE_inj h.2]

theorem gatesE_inj : ∀ {a b : Gates}, gatesE a = gatesE b → a = b
  | .nil, .nil, _ => rfl
  | .cons a l, .cons b m, h => by simp only [gatesE, Expr.app.injEq, true_and] at h; rw [gateE_inj h.1, gatesE_inj h.2]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [gatesE] at h

theorem circuitE_inj : ∀ {a b : CircuitDesc}, circuitE a = circuitE b → a = b
  | .mk _ _, .mk _ _, h => by simp only [circuitE, Expr.app.injEq, true_and] at h; rw [numE_inj h.1, gatesE_inj h.2]

/-! ## Contracts -/

/-- What a contract is for good. Contracts with the same terms are told apart by `number`. -/
structure Terms where
  owner : Dg
  first : CircuitDesc
  reward : Word
  number : Word

/-- The commitment of a contract. -/
def heldBlock (s : Contract) : Dg := ⟨w64 s.released, w64 s.principal, w64 s.bounty, 0#64⟩
def held (H : Sponge64) (s : Contract) : Dg := comp H (nm H (circuitE s.circuit)) (heldBlock s)

/-- The terms, block by block: the environment of `Ratchets` is one of them. -/
def Terms.blocks (H : Sponge64) (T : Terms) : List Dg :=
  [T.owner, nm H (circuitE T.first), ⟨T.reward, T.number, (envRoot H).w4, (envRoot H).w5⟩, dg (envRoot H).lo, ⟨w64 envDepth, 0#64, 0#64, 0#64⟩]
def Terms.hash (H : Sponge64) (T : Terms) : Dg := chain (comp H) (T.blocks H)

/-- The amounts of a contract are amounts of the ledger. -/
def Small_ (s : Contract) : Prop := s.released < lim ∧ s.principal < lim ∧ s.bounty < lim

/-- A contract whose released, principal, and bounty amounts are each below `lim` satisfies `Small_`. -/
theorem small_of_lt {s : Contract} (h1 : s.released < lim) (h2 : s.principal < lim) (h3 : s.bounty < lim) :
    Small_ s := ⟨h1, h2, h3⟩

def chainBlocks (H : Sponge64) : Dg → List Dg → List Block64
  | _, [] => []
  | x, y :: l => blk x y :: chainBlocks H (comp H x y) l

/-- The blocks that whoever knows a contract and its terms hashes to compute its commitment, the hash of its terms and the environment's root. -/
def statement (H : Sponge64) (T : Terms) (s : Contract) : List Block64 :=
  exprHashBlocks H .empty (circuitE s.circuit) ++ [blk (nm H (circuitE s.circuit)) (heldBlock s)] ++ exprHashBlocks H .empty (circuitE T.first) ++ chainBlocks H Dg.zero (T.blocks H) ++
    envStatementBlocks H .empty envDepth entries (BitVec.ofNat 64 entries.length)

inductive Move where
  | fund (principal bounty : Nat)
  /-- The owner takes lamports out of the principal. -/
  | pay (amount : Nat)
  /-- The account `finder` puts another circuit in force. -/
  | improve (next : CircuitDesc) (finder : Dg)

/-- What the rows that `next` saves earn. -/
noncomputable def prize (T : Terms) (s : Contract) (next : CircuitDesc) : Nat := min s.bounty (T.reward.toNat * (cost s.circuit - cost next))

/-- **One move of a contract.** -/
inductive Step (T : Terms) (s : Contract) : Move → Contract → Prop
  /-- New principal reserves the entire remaining release count. The circuit need only
  accept the next payment of the stated size. Repetition needs a policy theorem. -/
  | fund (p b : Nat) (whole : p = 0 ∨ s.released + (s.principal + p) < lim ∧ ∃ q, 0 < q ∧ q ∣ s.principal + p ∧ (Accepts s.circuit s.released (s.released + q) ∨ Accepts T.first s.released (s.released + q)))
      (earned : b = 0 ∨ s.bounty + b < lim ∧ s.bounty + b ≤ T.reward.toNat * cost s.circuit) : Step T s (.fund p b) { s with principal := s.principal + p, bounty := s.bounty + b }
  | pay (w : Nat) (some_ : 0 < w) (sat : Accepts s.circuit s.released (s.released + w) ∨ Accepts T.first s.released (s.released + w)) (has : w ≤ s.principal) :
      Step T s (.pay w) { s with released := s.released + w, principal := s.principal - w }
  | improve (next : CircuitDesc) (finder : Dg) (proved : Ratchets (.mk s.circuit next)) : Step T s (.improve next finder) { s with circuit := next, bounty := s.bounty - prize T s next }

/-- The lamports that the account gains. -/
noncomputable def Move.gain (T : Terms) (s : Contract) : Move → Int
  | .fund p b => (p : Int) + (b : Int)
  | .pay w => -(w : Int)
  | .improve next _ => -(prize T s next : Int)

/-- Where the leg is that a proof is for. -/
structure Place where
  tx : Dg
  nonce : Word
  slot : Word
  key : Dg
  inst : Dg

/-- **Who else is in the transaction, and what they signed for**: of a payment the owner, of an improvement its finder. There is no third account and no exit; and the salt, which the other account's signature is on, is of this
account's commitments `before` and `after`, its count and the lamports it gains, so nobody else can choose any of these. -/
def Agreed (H : Sponge64) (P : Place) (before after : Dg) (gain : Word) (other : Dg) : Prop :=
  ∃ vk, Between H P.tx (portSalt H P.key vk before after P.nonce gain) P.key other

def Move.agreed (H : Sponge64) (T : Terms) (P : Place) (before after : Dg) (gain : Word) : Move → Prop
  | .fund _ _ => True
  | .pay _ => Agreed H P before after gain T.owner
  | .improve _ finder => Agreed H P before after gain finder

/-! ## From the words to the contract -/

section Words
variable {H : Sponge64} {Q : Block64 → Prop}

theorem blk_inj {a b c d : Dg} (h : blk a b = blk c d) : a = c ∧ b = d := by
  simp only [blk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨Dg.ext h1 h2 h3 h4, Dg.ext h5 h6 h7 h8⟩

theorem unbroken (nb : ¬ HashEvent H Q) : ¬ Book.Broken (comp H) (asked Q) := by
  rintro (⟨a, b, c, d, q, q', ne, e⟩ | ⟨a, b, q, z⟩)
  · exact nb (.inl ⟨_, _, q, q', fun h => ne (by obtain ⟨rfl, rfl⟩ := blk_inj h; rfl), dg_inj e⟩)
  · exact nb (.inr ⟨_, q, dg_inj z⟩)

theorem inj_on (nb : ¬ HashEvent H Q) : SpongeInjOn H Q := (collisionAmong_or_injOn H Q).resolve_left fun h => nb (.inl h)

theorem circuit_eq (nb : ¬ HashEvent H Q) {d : Dg} {a b : CircuitDesc} (ha : Nm H Q d (circuitE a)) (hb : Nm H Q d (circuitE b)) : a = b :=
  circuitE_inj (exprHash_inj_on (inj_on nb) .empty ha.asked hb.asked (circuitE_bounded a) (circuitE_bounded b) (dg_inj (ha.eq.symm.trans hb.eq)))

theorem gates_eq (nb : ¬ HashEvent H Q) {d : Dg} {a b : Gates} (ha : Nm H Q d (gatesE a)) (hb : Nm H Q d (gatesE b)) : a = b :=
  gatesE_inj (exprHash_inj_on (inj_on nb) .empty ha.asked hb.asked (gatesE_bounded a) (gatesE_bounded b) (dg_inj (ha.eq.symm.trans hb.eq)))

theorem rows_congr {gs : Gates} {w v : Nat → Nat → Nat} {i : Nat} : ∀ {n o : Nat}, (∀ j < n, w j = v j) → rowsSat gs w n i o → rowsSat gs v n i o
  | 0, _, _, h => h
  | n + 1, o, e, ⟨m, h, g⟩ => ⟨m, rows_congr (fun j hj => e j (by omega)) h, by have := e n (by omega); show gatesSat m o (v n) gs; rw [← this]; exact g⟩

theorem rows_cons {gs : Gates} {i m : Nat} {v : Nat → Nat} (h : gatesSat i m v gs) : ∀ {n o : Nat} {w : Nat → Nat → Nat}, rowsSat gs w n m o → ∃ w', rowsSat gs w' (n + 1) i o
  | 0, o, _, e => ⟨fun _ => v, i, rfl, by obtain rfl : m = o := e; exact h⟩
  | n + 1, o, w, ⟨x, hx, g⟩ => by
    obtain ⟨w', h'⟩ := rows_cons h hx
    refine ⟨fun j => if j < n + 1 then w' j else w n, x, rows_congr (fun j hj => by simp [hj]) h', ?_⟩
    show gatesSat x o (if n + 1 < n + 1 then _ else _) gs
    rw [ite_eq_right (Nat.lt_irrefl _)]; exact g

/-- Rows that were evaluated one after another satisfy the circuit of their gates. -/
theorem rows_sat (nb : ¬ HashEvent H Q) {d : Dg} {l : Gates} (hl : Nm H Q d (gatesE l)) {n i o : Nat} (h : Rows H Q d n i o) : ∃ w, rowsSat l w n i o := by
  induction h with
  | done i => exact ⟨fun _ _ => 0, rfl⟩
  | row gs w hash sat _ ih =>
    obtain rfl := gates_eq nb hash hl
    obtain ⟨w', h'⟩ := ih
    exact rows_cons sat h'

/-- A circuit descriptor whose hash and gates are named and whose rows evaluate `i ↦ o` satisfies `PaidBy`. -/
theorem paidBy_of_rows {c d : Dg} {rows : Nat} {gs : Gates} {i o : Word}
    (hne : rows ≠ 0) (hc : Nm H Q c (circuitE (.mk rows gs))) (hl : Nm H Q d (gatesE gs))
    (hr : Rows H Q d rows i.toNat o.toNat) :
    PaidBy H Q c i o :=
  ⟨rows, d, gs, hne, hc, hl, hr⟩

theorem paid_accepts (nb : ¬ HashEvent H Q) {c : Dg} {a : CircuitDesc} (ha : Nm H Q c (circuitE a)) {i o : Word} (h : PaidBy H Q c i o) : Accepts a i.toNat o.toNat := by
  obtain ⟨rows, d, l, _, hc, hl, hr⟩ := h
  obtain rfl := circuit_eq nb ha hc
  exact rows_sat nb hl hr

theorem chain_asked {Q : Block64 → Prop} : ∀ {l : List Dg} {x : Dg}, (∀ b ∈ chainBlocks H x l, Q b) → ChainIn (comp H) (asked Q) x l
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h _ List.mem_cons_self, chain_asked fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem w64_eq {x : Word} {n : Nat} (h : x.toNat = n) : x = w64 n := by
  subst h; simp [w64]

theorem w64_nat {n : Nat} (h : n < lim) : (w64 n).toNat = n := w64_toNat (Nat.lt_trans h (by decide))

set_option maxHeartbeats 2000000 in
/-- **What was checked is a move of the contract.** -/
theorem took_moves {mem : Heap} {cs : List Word} {ret : Word} (t : Took H Q mem cs ret) {T : Terms} {s : Contract} (small : Small_ s) (hQ : ∀ x ∈ statement H T s, Q x) (e₀ : dgAt cs 0 = held H s)
    (e₁ : dgAt cs 4 = T.hash H) (nb : ¬ HashEvent H Q) :
    ∃ (m : Move) (s' : Contract) (P : Place), Step T s m s' ∧ Small_ s' ∧ recAt mem (mem ret).1 = held H s' ∧
      (∀ (j : Nat) (x : Word), (outs (BitVec.ofInt 64 (m.gain T s)) P.tx P.nonce P.slot P.key P.inst)[j]? = some x → spineWord mem (mem ret).2 j = x) ∧
      m.agreed H T P (held H s) (held H s') (BitVec.ofInt 64 (m.gain T s)) := by
  have nb' := unbroken nb
  have q1 : ∀ x ∈ exprHashBlocks H .empty (circuitE s.circuit), Q x := fun x h => hQ x (by simp [statement, h])
  have q2 : asked Q (nm H (circuitE s.circuit)) (heldBlock s) := hQ _ (by simp [statement])
  have q3 : ∀ x ∈ exprHashBlocks H .empty (circuitE T.first), Q x := fun x h => hQ x (by simp [statement, h])
  have q4 : ChainIn (comp H) (asked Q) Dg.zero (T.blocks H) := chain_asked fun x h => hQ x (by simp [statement, h])
  have q5 : ∀ x ∈ envStatementBlocks H .empty envDepth entries (BitVec.ofNat 64 entries.length), Q x := fun x h => hQ x (by simp [statement, h])
  obtain ⟨b0, b1⟩ := block_inj nb' t.pre.2 q2 (t.pre.1.symm.trans e₀)
  have ts := chain_eq nb' t.terms.2 q4 (t.terms.1.symm.trans e₁)
  simp only [Terms.blocks, List.cons.injEq, and_true] at ts
  obtain ⟨b2, b3, b4, b5, b6⟩ := ts
  simp only [heldBlock, Dg.mk.injEq, and_true] at b1
  obtain ⟨r1, r2, r3⟩ := b1
  obtain ⟨l1, l2, l3⟩ := small
  have n1 := w64_nat l1
  have n2 := w64_nat l2
  have n3 := w64_nat l3
  have env : EnvIs H Q (B mem 5) (B mem 4).c (B mem 4).d (B mem 6).a := ⟨b5, by rw [b4], by rw [b4], by rw [b6], q5⟩
  have hc : Nm H Q (B mem 0) (circuitE s.circuit) := ⟨b0, q1⟩
  have hf : Nm H Q (B mem 3) (circuitE T.first) := ⟨b3, q3⟩
  obtain ⟨_, _, _, s4, s5⟩ := t.small
  obtain ⟨c', toP, toB, paid, prize_, d1, d2, d3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := t.moved
  rw [r1] at a2 a5 a7
  rw [r2] at a1 a3 a5
  rw [r3] at a4 a5 a8
  have s4 := lt_lim s4
  have s5 := lt_lim s5
  have l1' : s.released < 4611686018427387904 := by rw [← n1]; exact lt_lim (n1.symm ▸ l1)
  have l2' : s.principal < 4611686018427387904 := by rw [← n2]; exact lt_lim (n2.symm ▸ l2)
  have l3' : s.bounty < 4611686018427387904 := by rw [← n3]; exact lt_lim (n3.symm ▸ l3)
  let P : Place := ⟨B mem 7, (B mem 8).a, (B mem 8).b, B mem 9, B mem 10⟩
  rcases (show (B mem 1).d = 0#64 ∨ (B mem 1).d = 1#64 ∨ (B mem 1).d = 2#64 from by
    have k := t.kind
    have : (B mem 1).d.toNat = 0 ∨ (B mem 1).d.toNat = 1 ∨ (B mem 1).d.toNat = 2 := by omega
    rcases this with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))) with k | k | k
  · -- money that comes in
    rw [k, ite_eq_left rfl] at d1 d2
    rw [k, ite_eq_right (by decide)] at d3
    obtain ⟨g1, g2⟩ := a9 (by rw [k]; decide)
    subst d1 d2 d3 g1 g2
    simp only [BitVec.add_zero, BitVec.sub_zero] at a3 a4 a5 a6
    have x1 : (w64 s.principal + (B mem 8).c).toNat = s.principal + (B mem 8).c.toNat := by rw [BitVec.toNat_add, n2]; omega
    have x2 : (w64 s.bounty + (B mem 8).d).toNat = s.bounty + (B mem 8).d.toNat := by rw [BitVec.toNat_add, n3]; omega
    rw [x1] at a3
    rw [x2] at a4
    obtain ⟨f1, f2⟩ := t.funded k
    have whole : (B mem 8).c.toNat = 0 ∨ s.released + (s.principal + (B mem 8).c.toNat) < lim ∧
        ∃ q, 0 < q ∧ q ∣ s.principal + (B mem 8).c.toNat ∧
        (Accepts s.circuit s.released (s.released + q) ∨ Accepts T.first s.released (s.released + q)) := by
      by_cases z : (B mem 8).c = 0#64
      · exact .inl (by rw [z]; rfl)
      · obtain ⟨q, y, m, e, ql, room, pd⟩ := f1 z
        -- The two summands are bounded separately by openM and the post-state checks.
        rw [r1, r2, BitVec.toNat_add, n1, x1, Nat.mod_eq_of_lt (by omega)] at room
        have ql := lt_lim ql
        have some_ : (B mem 8).c.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
        rw [r2, x1] at e
        rw [r1] at pd
        have x3 : (w64 s.released + q).toNat = s.released + q.toNat := by rw [BitVec.toNat_add, n1]; omega
        refine .inr ⟨room, q.toNat, Nat.pos_of_ne_zero fun h => ?_, ⟨m, by rw [Nat.mul_comm]; exact e.symm⟩, ?_⟩
        · rw [h, Nat.mul_zero] at e; omega
        · split at pd
          · have := paid_accepts nb hc pd; rw [x3, n1] at this; exact .inl this
          · have := paid_accepts nb hf pd; rw [x3, n1] at this; exact .inr this
    have earned : (B mem 8).d.toNat = 0 ∨ s.bounty + (B mem 8).d.toNat < lim ∧
        s.bounty + (B mem 8).d.toNat ≤ T.reward.toNat * cost s.circuit := by
      by_cases z : (B mem 8).d = 0#64
      · exact .inl (by rw [z]; rfl)
      · obtain ⟨a, ha, le⟩ := f2 z
        obtain rfl := circuit_eq nb ha hc
        rw [r3, x2, show (B mem 4).a = T.reward by rw [b4]] at le
        exact .inr ⟨a4, le⟩
    refine ⟨.fund (B mem 8).c.toNat (B mem 8).d.toNat, _, P, .fund _ _ whole earned, ⟨l1, a3, a4⟩, ?_, ?_, trivial⟩
    · rw [a5.1, b0]; unfold held heldBlock; rw [w64_eq x1, w64_eq x2]
    · have : (B mem 8).c + (B mem 8).d = BitVec.ofInt 64 (((B mem 8).c.toNat : Int) + (B mem 8).d.toNat) := by
        rw [BitVec.ofInt_add, ofInt_toNat, ofInt_toNat]
      show ∀ (j : Nat) (x : Word), (outs (BitVec.ofInt 64 (((B mem 8).c.toNat : Int) + (B mem 8).d.toNat)) _ _ _ _ _)[j]? = some x → _
      rw [← this]; exact a6
  · -- a payment
    rw [k, ite_eq_right (by decide)] at d1 d2
    rw [k, ite_eq_left rfl] at d3
    obtain ⟨g1, g2⟩ := a9 (by rw [k]; decide)
    obtain ⟨p1, p2, p4⟩ := a7 k
    obtain ⟨p5, p6⟩ := a10 (by rw [k]; decide)
    subst d1 d2 d3 g1 g2
    simp only [BitVec.add_zero, BitVec.sub_zero, BitVec.zero_sub] at a3 a4 a5 a6
    rw [n2] at a1
    have x1 : (w64 s.released + (B mem 8).c).toNat = s.released + (B mem 8).c.toNat := by rw [BitVec.toNat_add, n1]; omega
    have x2 : (w64 s.principal - (B mem 8).c).toNat = s.principal - (B mem 8).c.toNat := by rw [BitVec.toNat_sub, n2]; omega
    rw [x1] at a2
    rw [x2] at a3
    have pos : 0 < (B mem 8).c.toNat := Nat.pos_of_ne_zero fun h => p1 (BitVec.eq_of_toNat_eq h)
    have acc : Accepts s.circuit s.released (s.released + (B mem 8).c.toNat) ∨ Accepts T.first s.released (s.released + (B mem 8).c.toNat) := by
      split at p4
      · have := paid_accepts nb hc p4; rw [x1, n1] at this; exact .inl this
      · have := paid_accepts nb hf p4; rw [x1, n1] at this; exact .inr this
    have post : recAt mem (mem ret).1 = held H { s with released := s.released + (B mem 8).c.toNat, principal := s.principal - (B mem 8).c.toNat } := by
      rw [a5.1, b0]; unfold held heldBlock; rw [w64_eq x1, w64_eq x2]
    have gn : -(B mem 8).c = BitVec.ofInt 64 (-((B mem 8).c.toNat : Int)) := by rw [BitVec.ofInt_neg, ofInt_toNat]
    simp only [BitVec.add_zero, BitVec.sub_zero, BitVec.zero_sub] at p5
    refine ⟨.pay (B mem 8).c.toNat, _, P, .pay _ pos acc a1, ⟨a2, a3, l3⟩, post, ?_, ?_⟩
    · have := gn
      show ∀ (j : Nat) (x : Word), (outs (BitVec.ofInt 64 (-((B mem 8).c.toNat : Int))) _ _ _ _ _)[j]? = some x → _
      rw [← this]; exact a6
    · show Agreed H P _ _ (BitVec.ofInt 64 (-((B mem 8).c.toNat : Int))) T.owner
      rw [p2, b2, p5, post, e₀, gn] at p6
      exact ⟨_, p6⟩
  · -- an improvement
    rw [k, ite_eq_right (by decide)] at d1 d2 d3
    obtain ⟨a, b, ha, hb, good, worth⟩ := a8 k env
    subst d1 d2 d3
    obtain rfl := circuit_eq nb ha hc
    have good := good.resolve_left nb
    simp only [BitVec.add_zero, BitVec.sub_zero, BitVec.zero_sub] at a2 a3 a4 a5 a6
    have rw_ : (B mem 4).a = T.reward := by rw [b4]
    rw [rw_, n3] at worth
    have worth : prize_.toNat = prize T s b := worth
    have le : prize T s b ≤ s.bounty := Nat.min_le_left _ _
    have x2 : (w64 s.bounty - prize_).toNat = s.bounty - prize T s b := by rw [BitVec.toNat_sub, n3, worth]; omega
    rw [x2] at a4
    obtain ⟨p5, p6⟩ := a10 (by rw [k]; decide)
    simp only [BitVec.add_zero, BitVec.sub_zero, BitVec.zero_sub] at p5
    have post : recAt mem (mem ret).1 = held H { s with circuit := b, bounty := s.bounty - prize T s b } := by
      rw [a5.1, hb.eq]; unfold held heldBlock; rw [w64_eq x2]
    have gn : -prize_ = BitVec.ofInt 64 (-(prize T s b : Int)) := by rw [BitVec.ofInt_neg, ← worth, ofInt_toNat]
    refine ⟨.improve b (B mem 11), _, P, .improve b _ good, ⟨l1, l2, a4⟩, post, ?_, ?_⟩
    · have := gn
      show ∀ (j : Nat) (x : Word), (outs (BitVec.ofInt 64 (-(prize T s b : Int))) _ _ _ _ _)[j]? = some x → _
      rw [← this]; exact a6
    · show Agreed H P _ _ (BitVec.ofInt 64 (-(prize T s b : Int))) (B mem 11)
      rw [p5, post, e₀, gn] at p6
      exact ⟨_, p6⟩

end Words

/-- **An accepted run of the contract's book is a move of the contract that its words commit to**, or two blocks were hashed that show a hash event. The run begins at the region `25` and carries the commitment before
and the hash of the terms, as `state_entry_contract` has them of the public words; it returns the cell of the commitment after and of the outputs. -/
theorem contract_moves {H : Sponge64} {mem : Heap} {rec : SRec} (hsem : BookSem contractBook mem (SemSponge H) rec) (hentry : rec.region = BitVec.ofNat 64 entryId) (hok : rec.status = 0#64)
    {T : Terms} {s : Contract} (small : Small_ s) (before : dgAt rec.carry 0 = held H s) (terms : dgAt rec.carry 4 = T.hash H) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge contractBook mem H x rec) ∧
      (HashEvent H (fun x => x ∈ blocks ∨ x ∈ statement H T s) ∨
        ∃ (m : Move) (s' : Contract) (P : Place), Step T s m s' ∧ Small_ s' ∧ recAt mem (mem rec.ret).1 = held H s' ∧
          (∀ (j : Nat) (x : Word), (outs (BitVec.ofInt 64 (m.gain T s)) P.tx P.nonce P.slot P.key P.inst)[j]? = some x → spineWord mem (mem rec.ret).2 j = x) ∧
          m.agreed H T P (held H s) (held H s') (BitVec.ofInt 64 (m.gain T s))) := by
  obtain ⟨blocks, hq, took⟩ := contract_took hsem hentry hok
  refine ⟨blocks, hq, (Classical.em _).imp id fun nb => ?_⟩
  exact took_moves (took (fun x => x ∈ blocks ∨ x ∈ statement H T s) fun _ h => .inl h) small (fun _ h => .inr h) before terms nb

/-! ## Any number of moves -/

/-- Moves one after another, with what they put in and took out: of the principal and of the bounty. -/
inductive Run (T : Terms) (s₀ : Contract) : List Move → Contract → Prop
  | nil : Run T s₀ [] s₀
  | snoc {ms : List Move} {s s' : Contract} {m : Move} (h : Run T s₀ ms s) (one : Step T s m s') : Run T s₀ (ms ++ [m]) s'

section Runs
variable {T : Terms} {s₀ s : Contract} {ms : List Move}

/-- The release counter has room for every lamport still held for the owner.
The separate bounty must fit its own ledger word. -/
def Capacity (s : Contract) : Prop := s.released + s.principal < lim ∧ s.bounty < lim

theorem Capacity.small (h : Capacity s) : Small_ s := by
  obtain ⟨r, b⟩ := h
  exact ⟨by omega, by omega, b⟩

theorem Run.capacity (h : Run T s₀ ms s) (start : Capacity s₀) : Capacity s := by
  induction h with
  | nil => exact start
  | @snoc _ s _ _ _ one ih =>
    obtain ⟨room, pot⟩ := ih
    cases one with
    | fund p b whole earned =>
      constructor
      · rcases whole with rfl | h
        · exact room
        · exact h.1
      · rcases earned with rfl | h
        · exact pot
        · exact h.1
    | pay w _ _ has =>
      exact ⟨by show s.released + w + (s.principal - w) < lim; omega, pot⟩
    | improve next _ _ => exact ⟨room, Nat.lt_of_le_of_lt (Nat.sub_le _ _) pot⟩

/-- **The circuit in force accepts what the first one does**, and costs no more, whoever improved it and how often. -/
theorem same_updates (h : Run T s₀ ms s) (e : s₀.circuit = T.first) : (∀ i o, Accepts s.circuit i o ↔ Accepts T.first i o) ∧ cost s.circuit ≤ cost T.first := by
  induction h with
  | nil => rw [e]; exact ⟨fun _ _ => Iff.rfl, Nat.le_refl _⟩
  | snoc _ one ih =>
    cases one with
    | fund | pay => exact ih
    | improve next _ proved =>
      obtain ⟨r1, r2, _⟩ := ratchets_iff.1 proved
      exact ⟨fun i o => (r1 i o).symm.trans (ih.1 i o), Nat.le_of_lt (Nat.lt_of_lt_of_le r2 ih.2)⟩

/-- **Every payment is one that the first circuit accepts**, by whichever circuit it was made. -/
theorem pays_as_first (h : Run T s₀ ms s) (e : s₀.circuit = T.first) {w : Nat} {s' : Contract} (st : Step T s (.pay w) s') : Accepts T.first s.released (s.released + w) := by
  cases st with
  | pay _ _ sat _ => exact sat.elim (fun a => ((same_updates h e).1 _ _).1 a) id

def Move.toPrincipal : Move → Nat
  | .fund p _ => p
  | _ => 0
def Move.toBounty : Move → Nat
  | .fund _ b => b
  | _ => 0
def Move.paid : Move → Nat
  | .pay w => w
  | _ => 0
def total (f : Move → Nat) (ms : List Move) : Nat := (ms.map f).foldr (· + ·) 0

theorem total_snoc (f : Move → Nat) (ms : List Move) (m : Move) : total f (ms ++ [m]) = total f ms + f m := by
  induction ms with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.cons_append, List.map_cons, List.foldr_cons] at *; omega

/-- **Prizes come out of the bounty and of nothing else**: the principal is what was put in for it less what the owner took. -/
theorem books (h : Run T s₀ ms s) : s.principal + total Move.paid ms = s₀.principal + total Move.toPrincipal ms ∧ s.released = s₀.released + total Move.paid ms ∧
    s.bounty ≤ s₀.bounty + total Move.toBounty ms := by
  induction h with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | snoc _ one ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [total_snoc]
    cases one with
    | fund p b => simp only [Move.paid, Move.toPrincipal, Move.toBounty]; omega
    | pay w _ _ has => simp only [Move.paid, Move.toPrincipal, Move.toBounty]; omega
    | improve next _ _ => simp only [Move.paid, Move.toPrincipal, Move.toBounty]; omega

/-- **No bounty is there that nobody could earn**: at any time it is no more than the prizes for all rows of the circuit in force. -/
theorem bounty_is_earned (h : Run T s₀ ms s) (e : s₀.bounty ≤ T.reward.toNat * cost s₀.circuit) : s.bounty ≤ T.reward.toNat * cost s.circuit := by
  induction h with
  | nil => exact e
  | @snoc _ s _ _ _ one ih =>
    cases one with
    | fund p b _ earned =>
      rcases earned with rfl | earned
      · exact ih
      · exact earned.2
    | pay => exact ih
    | improve next _ proved =>
      have saved := PanZk.ZkLean.ParetoBountyAccount.rows_saved (reward := T.reward.toNat) (Nat.le_of_lt (ratchets_iff.1 proved).2.1)
      show s.bounty - prize T s next ≤ T.reward.toNat * cost next
      unfold prize
      omega

/-- **Where every payment is of `w` lamports, the principal is a whole number of them** at any time. -/
theorem principal_is_whole {w : Nat} (h : Run T s₀ ms s) (e : s₀.circuit = T.first) (only : ∀ i n, 0 < n → Accepts T.first i (i + n) → n = w) (z : w ∣ s₀.principal) : w ∣ s.principal := by
  induction h with
  | nil => exact z
  | snoc h one ih =>
    have first {i o : Nat} (a : Accepts _ i o ∨ Accepts T.first i o) : Accepts T.first i o := a.elim ((same_updates h e).1 _ _).1 id
    cases one with
    | fund p b whole _ =>
      rcases whole with rfl | ⟨_, q, pos, whole, sat⟩
      · exact ih
      · rw [← only _ q pos (first sat)]; exact whole
    | pay q pos sat has =>
      rw [only _ q pos (first sat)]; exact Nat.dvd_sub ih (Nat.dvd_refl w)
    | improve => exact ih

/-- **So the owner's payments take all of it out**, after any moves by anybody: nothing of what was paid in for the owner stays. -/
theorem principal_comes_out {w : Nat} (h : Run T s₀ ms s) (e : s₀.circuit = T.first) (pos : 0 < w) (only : ∀ i n, 0 < n → Accepts T.first i (i + n) → n = w) (live : ∀ i, Accepts T.first i (i + w))
    (z : w ∣ s₀.principal) : ∃ ms' s', Run T s₀ (ms ++ ms') s' ∧ (∀ m ∈ ms', m = .pay w) ∧ s'.principal = 0 := by
  obtain ⟨n, hn⟩ := principal_is_whole h e only z
  induction n generalizing ms s with
  | zero => exact ⟨[], s, by rw [List.append_nil]; exact h, fun _ m => absurd m List.not_mem_nil, hn⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hn
    obtain ⟨ms', s', r, all, z'⟩ := ih (h.snoc (.pay w pos (.inr (live _)) (by omega))) (by show s.principal - w = _; omega)
    refine ⟨.pay w :: ms', s', by rw [List.append_assoc] at r; exact r, fun m hm => ?_, z'⟩
    exact (List.mem_cons.1 hm).elim id (all m)

/-- The unsigned amounts and the signed public gain of a payment, as in
`entryProg` and `Contract::moved`. Both counter operations compute the Nat results. -/
structure PaymentFits (T : Terms) (s : Contract) (w : Nat) (s' : Contract) : Prop where
  before : Small_ s
  after : Small_ s'
  amount : w < lim
  released : (w64 s.released + w64 w).toNat = s'.released
  principal : (w64 s.principal - w64 w).toNat = s'.principal
  smallGain : Small (BitVec.ofInt 64 ((Move.pay w).gain T s))
  debit : (BitVec.ofInt 64 ((Move.pay w).gain T s)).toInt = -(w : Int)

theorem payment_fits {w : Nat} {s' : Contract} (room : Capacity s) (st : Step T s (.pay w) s') :
    PaymentFits T s w s' := by
  have before := room.small
  obtain ⟨hr, hp, hb⟩ := before
  obtain ⟨bound, _⟩ := room
  cases st with
  | pay w _ _ has =>
    have hw : w < lim := by omega
    have gain := neg_word (n := w64 w) (by rw [w64_nat hw]; exact hw)
    rw [w64_nat hw] at gain
    have eg : BitVec.ofInt 64 ((Move.pay w).gain T s) = 0#64 - w64 w := by
      rw [Move.gain, BitVec.ofInt_neg, ofInt_nat, BitVec.zero_sub]
    refine ⟨⟨hr, hp, hb⟩, ⟨?_, ?_, hb⟩, hw, ?_, ?_, by rw [eg]; exact gain.1, by rw [eg]; exact gain.2⟩
    · show s.released + w < lim; omega
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp
    · show _ = s.released + w
      rw [BitVec.toNat_add, w64_nat hr, w64_nat hw]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (by omega : s.released + w < lim) (by decide))
    · show _ = s.principal - w
      rw [BitVec.toNat_sub, w64_nat hp, w64_nat hw]
      unfold lim at hp; omega

/-- Recover the step at an arbitrary position of the actual run. -/
theorem Run.step_at {xs ys : List Move} {m : Move} (h : Run T s₀ ms s) (at_ : ms = xs ++ m :: ys) :
    ∃ a b, Run T s₀ xs a ∧ Step T a m b := by
  induction h generalizing ys with
  | nil => simp at at_
  | snoc prior one ih =>
    cases e : ys.reverse with
    | nil =>
      have z : ys = [] := by simpa using congrArg List.reverse e
      subst ys
      obtain ⟨rfl, same⟩ := List.append_inj' at_ rfl
      cases List.cons.inj same |>.1
      exact ⟨_, _, prior, one⟩
    | cons last rest =>
      have z : ys = rest.reverse ++ [last] := by simpa using congrArg List.reverse e
      rw [z, ← List.cons_append, ← List.append_assoc] at at_
      exact ih (List.append_inj' at_ rfl).1

private theorem funding_unchanged {w : Nat} {tail : List Move} (all : ∀ m ∈ tail, m = .pay w) :
    total Move.toPrincipal (ms ++ tail) = total Move.toPrincipal ms := by
  have zero : total Move.toPrincipal tail = 0 := by
    induction tail with
    | nil => rfl
    | cons m l ih =>
      have one := all m List.mem_cons_self
      have rest := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
      change Move.toPrincipal m + total Move.toPrincipal l = 0
      rw [one, rest]; rfl
  unfold total at zero ⊢
  rw [List.map_append, List.foldr_append, zero]

/-- Every payment position in the extension has an actual prefix and a step
whose counters and signed debit fit the ledger. No room hypothesis on the
current state or on any future payment is required. -/
theorem principal_comes_out_bounded {w : Nat} (h : Run T s₀ ms s) (start : Capacity s₀)
    (e : s₀.circuit = T.first) (pos : 0 < w) (only : ∀ i n, 0 < n → Accepts T.first i (i + n) → n = w)
    (live : ∀ i, Accepts T.first i (i + w)) (z : w ∣ s₀.principal) :
    ∃ tail last, Run T s₀ (ms ++ tail) last ∧ (∀ m ∈ tail, m = .pay w) ∧ last.principal = 0 ∧
      last.released = s.released + s.principal ∧ Capacity last ∧ ∀ xs ys, tail = xs ++ .pay w :: ys →
        ∃ a b, Run T s₀ (ms ++ xs) a ∧ Step T a (.pay w) b ∧ PaymentFits T a w b := by
  obtain ⟨tail, last, run, all, done⟩ := principal_comes_out h e pos only live z
  obtain ⟨i, r, _⟩ := books h
  obtain ⟨i', r', _⟩ := books run
  rw [funding_unchanged all] at i'
  refine ⟨tail, last, run, all, done, by omega, run.capacity start, ?_⟩
  intro xs ys split
  obtain ⟨a, b, pre, st⟩ := run.step_at (xs := ms ++ xs) (ys := ys) (m := .pay w) (by rw [split, List.append_assoc])
  exact ⟨a, b, pre, st, payment_fits (pre.capacity start) st⟩

/-- **One proof about the first circuit is one about every circuit that is ever in force.** -/
theorem keeps_floor {f : PanZk.ZkLean.VaultFloor.FloorSpec} (h : Run T s₀ ms s) (e : s₀.circuit = T.first) (adm : VaultAdmits (.mk f T.first)) : VaultAdmits (.mk f s.circuit) := by
  rw [admits_iff] at adm ⊢
  have same := (same_updates h e).1
  exact ⟨fun i o a => adm.1 i o ((same i o).1 a), fun i => (adm.2 i).imp fun _ a => (same i _).2 a⟩

/-- No payment goes over the cap. -/
theorem pay_capped {unit count : Nat} (h : Run T s₀ ms s) (e : s₀.circuit = T.first) (adm : VaultAdmits (.mk (.mk unit count) T.first)) {w : Nat} {s' : Contract} (st : Step T s (.pay w) s') :
    w ≤ unit * count := by
  have := (PanZk.ZkLean.VaultFloor.allows_iff.1 ((admits_iff _ _ |>.1 adm).1 _ _ (pays_as_first h e st))).2
  omega

/-- **The owner has a way out that he finds himself**, after any moves by anybody: while the principal covers the cap and the count has room for it, there is a payment by the first circuit whose private wires are
computed from the two counts, each a word. -/
theorem owner_can_pay {unit count : Nat} (_h : Run T s₀ ms s) (adm : VaultAdmits (.mk (.mk unit count) T.first)) (d : PanZk.ZkLean.DirectCircuit.direct T.first = true)
    (has : unit * count ≤ s.principal) (room : s.released + unit * count < 2 ^ 64) :
    ∃ w s', 0 < w ∧ w ≤ unit * count ∧ Step T s (.pay w) s' ∧
      CircuitSat T.first s.released (s.released + w) (PanZk.ZkLean.DirectCircuit.wires T.first s.released (s.released + w)) ∧
      ∀ j k, j < PanZk.ZkLean.DirectCircuit.rowsOf T.first → PanZk.ZkLean.DirectCircuit.wires T.first s.released (s.released + w) j k < 2 ^ 64 := by
  obtain ⟨safe, live⟩ := admits_iff _ _ |>.1 adm
  obtain ⟨w, a⟩ := live s.released
  have cap := (PanZk.ZkLean.VaultFloor.allows_iff.1 (safe _ _ a)).2
  rw [PanZk.ZkLean.VaultFloor.add_eq] at a cap
  have le : w.succ ≤ unit * count := by omega
  exact ⟨w.succ, _, Nat.succ_pos w, le, .pay _ (Nat.succ_pos w) (.inr a) (Nat.le_trans le has), PanZk.ZkLean.DirectCircuit.direct_wires d (by omega) (by omega) a⟩

end Runs

#assert_std_axioms Capacity.small Run.capacity payment_fits Run.step_at principal_comes_out_bounded
#assert_std_axioms small_of_lt paidBy_of_rows took_moves contract_moves same_updates bounty_is_earned principal_is_whole principal_comes_out pays_as_first books keeps_floor pay_capped owner_can_pay

end PanZk.Zkvm.SolanaSquared.Contract
