-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.SolanaSquaredInterop
import PanZk.Bushel.Lair
import PanZk.Pool.NoteLedger

/-!
# A lair's sessions settle on SolanaSquared: in one leg, against shielded notes, or by one member alone

Members of a lair step an object between themselves under their own log (`OrderingDomain.localPeer`), and the ledger sees none of it
until it settles.

* `session_is_one_leg`: the chain of receipts of a session of any length is one `Session` of the class, so a leg whose commitment and
  deltas are the settlement's is what a hosted key proves; the kernel takes that one leg (`session_settles`), and the chain with its
  settlement touches the spine once.
* `latched`: a lair that signs each receipt and the settlement through its `BeltLatch` has signed one payload a sequence number, and
  `rival_settlements`: two settlements signed at one number are the evidence against it.
* `private_settlement`: what an object releases goes into notes of the pool in the same execution (`Pool5CellValuePort`): the two legs
  add up, and the port's nullifiers are not good again. `notes_cover`: the notes made are covered by what the pool's account got.
* `stalled_peer_leaves`: when a cohort stalls, the anchor's payout of one cell (`BoundedPeerExitModel.exitCell`) is a leg and an exit
  that the kernel takes without anybody else's word, and the port keeps at least what the cells not yet paid have.
-/

namespace PanZk.Bushel.SolanaSquaredInterop

open PanZk.Bushel
open PanZk.Bushel.Lair (BeltLatch Anchorcall LairId)
open PanZk.Bushel.Pool5CellBridge
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Action Exec LegStatement VkAccount)

set_option autoImplicit false

variable {B : BushelSpec}

/-! ## One leg for a session -/

theorem journal_of_trace (H : Nat × B.State → Digest50) (p : B.Params) : ∀ (os : List B.Call) (n : Nat) (s s' : B.State)
    (rs : List Receipt), B.trace H .localPeer p n s os = some (rs, s') →
      B.journal H .localPeer p n s os = (rs.map .accepted, (n + rs.length, s'))
  | [], n, s, s', rs, h => by
    simp only [BushelSpec.trace, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | (c, o) :: os, n, s, s', rs, h => by
    obtain ⟨s1, d, rs', hs, ht, rfl⟩ := BushelSpec.trace_cons_inv h
    have e := B.exec_accepted H .localPeer p n s s1 d (c, o) (B.step?_eq_some.1 hs)
    simp only [BushelSpec.journal, e, journal_of_trace H p os (n + 1) s1 s' rs' ht, List.map_cons, List.length_cons, Prod.mk.injEq,
      true_and, and_true]
    omega

theorem moved_receipts {R : Type} : ∀ rs : List Receipt, movedBy (rs.map (JournalEntry.accepted (R := R))) = BushelSpec.receiptDeltas rs
  | [] => rfl
  | r :: rs => by simp only [List.map_cons, movedBy, BushelSpec.receiptDeltas, moved_receipts rs]

/-- **A session of any length is one leg.** A statement with the settlement's nullifier, commitment and deltas is what a key of the
class proves, by the session's own calls. -/
theorem session_is_one_leg (K : Host B) {os : List B.Call} {n : Nat} {s s' : B.State} {rs : List Receipt} {dom : OrderingDomain}
    (h : B.trace K.H .localPeer K.p n s os = some (rs, s')) {st : LegStatement}
    (before : st.before = (BushelSpec.settlement K.H dom n s s' rs).nullifier)
    (after : st.after = (BushelSpec.settlement K.H dom n s s' rs).commitment)
    (deltas : ∀ a, DeltaVec.net st.deltas a = K.sense.sign * DeltaVec.net (BushelSpec.settlement K.H dom n s s' rs).deltas a)
    (calls : K.admits st ⟨.ordered, n, s, os⟩) : K.Says st ⟨.ordered, n, s, os⟩ := by
  have j := journal_of_trace K.H K.p os n s s' rs h
  have last : K.last ⟨.ordered, n, s, os⟩ = s' := by
    rw [Host.last, ← B.journal_state K.H .localPeer K.p os n s, j]
  exact
    { before := before
      after := by rw [after, last]; simp only [Host.count, j]; rfl
      deltas := fun a => by rw [deltas, Host.entries, j, moved_receipts]; rfl
      calls := calls
      unordered := fun m => by cases m }

/-- **The kernel takes the session as one leg**, and the chain with its settlement has touched the spine once: the account goes from the
commitment the session started from to the one it ended at, its nonce moves by one and what the leg left out, and its port by what the session moved. -/
theorem session_settles {P : Type} {be : Backend P} (K : Host B) {os : List B.Call} {n : Nat} {s s' : B.State} {rs : List Receipt}
    {dom : OrderingDomain} (spine : dom ≠ .localPeer) (h : B.trace K.H .localPeer K.p n s os = some (rs, s')) {tx : Digest50} {slot : Nat}
    {l : SolanaSquared.Ledger} {v : VkAccount} {g : SolanaSquared.Leg P} (at_ : SolanaSquared.get g.key l = some (.vk v))
    (proved : be.leg v.vk (v.states tx slot g) g.proof = true)
    (after : g.commitment = (BushelSpec.settlement K.H dom n s s' rs).commitment)
    (deltas : ∀ a, DeltaVec.net g.deltas a = K.sense.sign * DeltaVec.net (BushelSpec.settlement K.H dom n s s' rs).deltas a)
    (pays : SolanaSquared.solvent (v.after g).port = true) (own : SolanaSquared.inKey v.nonce g.skip = true) :
    SolanaSquared.leg be tx slot l g = some (SolanaSquared.put g.key (.vk (v.after g)) l) ∧
      (v.after g).commitment = K.H (n + rs.length, s') ∧ (v.after g).nonce = v.nonce + g.skip + 1 ∧
      (∀ a, SolanaSquared.net (v.after g).port a = SolanaSquared.net v.port a + K.sense.sign * DeltaVec.net (BushelSpec.receiptDeltas rs) a) ∧
      spineTouches (rs ++ [BushelSpec.settlement K.H dom n s s' rs]) = 1 := by
  refine ⟨?_, after, rfl, fun a => ?_, B.session_settles_in_one_touch K.H dom spine K.p os n s s' rs h⟩
  · simp only [SolanaSquared.leg, at_, proved, pays, own, Bool.and_self, ite_true]
  · show SolanaSquared.net (SolanaSquared.adjust v.port (SolanaSquared.ofDeltas g.deltas)) a = _
    rw [SolanaSquared.net_adjust, SolanaSquared.net_ofDeltas, deltas]; rfl

/-! ## What the lair signed -/

section Latches

/-- Sign the payloads, one after another. -/
def signAll (H : Digest50 → Nat → Digest50 → Digest50) (latch : BeltLatch) (l : List Digest50) : BeltLatch :=
  l.foldl (fun k p => (BeltLatch.emit H k p).1) latch

/-- **A session signed through the latch has one payload a number**: after the receipts and the settlement, the latch has moved by their
number, it has signed each of them, and no number twice. -/
theorem latched (H : Digest50 → Nat → Digest50 → Digest50) : ∀ (l : List Digest50) (latch : BeltLatch), latch.HistoryUnique →
    (signAll H latch l).HistoryUnique ∧ (signAll H latch l).nextSeq = latch.nextSeq + l.length ∧
      (signAll H latch l).lairId = latch.lairId ∧
      (∀ e ∈ latch.history, e ∈ (signAll H latch l).history) ∧
      ∀ i (h : i < l.length), (latch.nextSeq + i, l[i]) ∈ (signAll H latch l).history
  | [], latch, u => ⟨u, rfl, rfl, fun _ h => h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | p :: l, latch, u => by
    obtain ⟨u', n, id_, kept, each⟩ := latched H l (BeltLatch.emit H latch p).1 (BeltLatch.emit_preserves_historyUnique H latch p u).1
    have next : (BeltLatch.emit H latch p).1.nextSeq = latch.nextSeq + 1 := rfl
    refine ⟨u', ?_, id_, fun e h => kept e (List.mem_cons_of_mem _ h), fun i h => ?_⟩
    · show (signAll H _ l).nextSeq = _
      rw [n, next, List.length_cons]; omega
    · cases i with
      | zero => exact kept _ List.mem_cons_self
      | succ i =>
        have := each i (by simpa using h)
        rw [next, show latch.nextSeq + 1 + i = latch.nextSeq + (i + 1) by omega] at this
        exact this

/-- Whoever holds two settlements with different payloads signed at one number of one lair holds the evidence against it, and no
history of a latch has both. -/
theorem rival_settlements {latch : BeltLatch} (u : latch.HistoryUnique) {seq : Nat} {p q : Digest50} (ne : p ≠ q) :
    (∃ e : BeltLatch.EquivocationEvidence, e.lairId = latch.lairId ∧ e.seq = seq ∧ e.payload₁ = p ∧ e.payload₂ = q) ∧
      ¬ ((seq, p) ∈ latch.history ∧ (seq, q) ∈ latch.history) := by
  refine ⟨⟨⟨latch.lairId, seq, p, q, ne⟩, rfl, rfl, rfl, rfl⟩, fun ⟨hp, hq⟩ => ne ?_⟩
  have once : ∀ l : List (Nat × Digest50), (l.map Prod.fst).Nodup → (seq, p) ∈ l → (seq, q) ∈ l → p = q := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x l ih =>
      intro nd a b
      simp only [List.map_cons, List.nodup_cons] at nd
      rcases List.mem_cons.1 a with rfl | a <;> rcases List.mem_cons.1 b with b | b
      · exact (Prod.mk.inj b).2.symm
      · exact absurd (List.mem_map.2 ⟨_, b, rfl⟩) nd.1
      · rw [← b] at nd; exact absurd (List.mem_map.2 ⟨_, a, rfl⟩) nd.1
      · exact ih nd.2 a b
  exact once _ u.2 hp hq

end Latches

/-! ## Into shielded notes -/

section Notes

/-- The calls a lair makes of the anchor for a port: the notes it spends and the notes it makes. -/
def portCalls (wide : List (BitVec 64) → Digest50) (port : Pool5CellValuePort) : List Anchorcall :=
  [.readRoots (wide port.poolRoot), .burnNullifiers (port.inNullifiers.map wide), .emitCommits (port.notesOut.map fun n => wide n.commitment)]

/-- **A session settles privately.** The object's leg moves what the port says the object releases, out of its account, and the pool's
leg moves into the pool's account what the port's notes grew by. The two add up, so an execution of the two alone is balanced, and what the
ledger shows of it is two commitments and the amounts between two accounts, not whose notes. The nullifiers of the port are none that were
spent, and a port with any of them is not valid again. -/
theorem private_settlement {P : Type} {bridge : AssetBridge} {HBus : Sponge64} {depth : Nat} {roots spent made : List (List (BitVec 64))}
    {wits : List Pool5NoteSpendWitness} {salt : Hash256} {port : Pool5CellValuePort} (valid : port.Valid bridge HBus depth roots spent made wits salt)
    {poolDeltas : DeltaVec} (enc : EncodesPoolPortFlow bridge port poolDeltas) {home pool : SolanaSquared.Leg P}
    (out : ∀ a, DeltaVec.net home.deltas a = -DeltaVec.net port.cellDeltas a)
    (into : ∀ a, DeltaVec.net pool.deltas a = -DeltaVec.net poolDeltas a) {tx : Digest50} {ev : SolanaSquared.Evidence P} :
    (∀ a, SolanaSquared.net (SolanaSquared.flow ⟨tx, [], ev, [home, pool], [], 0⟩ []) a = 0) ∧
      (∀ nf ∈ port.inNullifiers, nf ∉ spent) ∧
      ∀ (roots' made' : List (List (BitVec 64))) (wits' : List Pool5NoteSpendWitness) (salt' : Hash256) (again : Pool5CellValuePort) (nf : List (BitVec 64)),
        nf ∈ port.inNullifiers → nf ∈ again.inNullifiers →
          ¬ again.Valid bridge HBus depth roots' (port.inNullifiers ++ spent) made' wits' salt' := by
  have fresh : ∀ {roots spent made : List (List (BitVec 64))} {wits : List Pool5NoteSpendWitness} {salt : Hash256} {q : Pool5CellValuePort},
      q.Valid bridge HBus depth roots spent made wits salt → ∀ nf ∈ q.inNullifiers, nf ∉ spent := by
    intro roots spent made wits salt q ok nf m
    obtain ⟨_, _, _, _, _, len, _, each, _⟩ := ok
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have hz : i < (wits.zip q.inNullifiers).length := by rw [List.length_zip]; omega
    have := each _ (List.getElem_mem hz)
    rw [List.getElem_zip] at this
    exact this.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun a => ?_, fresh valid, fun roots' made' wits' salt' again nf m m' ok => fresh ok nf m' (List.mem_append_left _ m)⟩
  have b := (pool5_port_balanced_iff_conserves bridge port poolDeltas enc).2 valid.1.1 a
  rw [DeltaVec.net_append] at b
  simp only [SolanaSquared.flow, List.flatMap_cons, List.flatMap_nil, SolanaSquared.net_append, SolanaSquared.net_ofDeltas, SolanaSquared.amounts,
    List.map_nil, SolanaSquared.net, out a, into a]
  split <;> omega

/-- Settlement from the finite receiver checks, including replay protection
for every nullifier, with the same ledger sign convention on both legs. -/
theorem checked_private_settlement {P : Type} {bridge : AssetBridge} {HBus : Sponge64} {depth : Nat} {roots spent made : List (List (BitVec 64))}
    {wits : List Pool5NoteSpendWitness} {salt : Hash256} {port : Pool5CellValuePort}
    {registered : List AssetId} {path : Nat → List PanZk.Pool.PoolSpend.QuadStep}
    (valid : port.checkPort bridge registered HBus depth roots spent made wits path salt = true)
    {poolDeltas : DeltaVec} (enc : checkPoolFlow bridge registered port poolDeltas = true) {home pool : SolanaSquared.Leg P}
    (out : ∀ a, DeltaVec.net home.deltas a = -DeltaVec.net port.cellDeltas a)
    (into : ∀ a, DeltaVec.net pool.deltas a = -DeltaVec.net poolDeltas a) {tx : Digest50} {ev : SolanaSquared.Evidence P} :
    (∀ a, SolanaSquared.net (SolanaSquared.flow ⟨tx, [], ev, [home, pool], [], 0⟩ []) a = 0) ∧
      (∀ nf ∈ port.inNullifiers, nf ∉ spent) ∧
      ∀ (roots' made' : List (List (BitVec 64))) (wits' : List Pool5NoteSpendWitness) (salt' : Hash256) (again : Pool5CellValuePort) (nf : List (BitVec 64)),
        nf ∈ port.inNullifiers → nf ∈ again.inNullifiers →
          ¬ again.Valid bridge HBus depth roots' (port.inNullifiers ++ spent) made' wits' salt' :=
  private_settlement (Pool5CellValuePort.checkPort_sound valid) (checked_pool_flow enc) out into

open PanZk.Pool.NoteLedger in
/-- **The notes a session is paid in are covered**, by the account of the notes itself (`NoteLedger`): after a leg of it that takes in what
the lair's leg let out, the value of the unspent notes has grown by no more than that, or something the leg hashed is broken. -/
theorem notes_cover {P : Type} {d : Nat} {scope : List Word} {Q : Asked} {L L' : Notes} {t : Act d scope} (good : Good Q d scope L)
    (hashed : t.Hashed Q) (even : t.Even) (act : L.act t = some L') {bridge : AssetBridge} {home : SolanaSquared.Leg P}
    (takes : ∀ a, t.moved (bridge.toPool5 a) = -DeltaVec.net home.deltas a) :
    (Good Q d scope L' ∧ ∀ a, (L'.live (bridge.toPool5 a) : Int) ≤ L.live (bridge.toPool5 a) - DeltaVec.net home.deltas a) ∨
      ∃ x ∈ t.ins, Break Q d L.made x := by
  refine (act_ok good hashed act).imp_left fun ⟨g, v⟩ => ⟨g, fun a => ?_⟩
  have := v (bridge.toPool5 a)
  have := even (bridge.toPool5 a)
  have := takes a
  omega

end Notes

/-! ## Out alone -/

section Exits

variable {Opening : Type}

/-- **One member leaves a stalled cohort with its cell.** The anchor paid the cell out: past the window after the last checkpoint all had
signed was shown, to whom acts for the cell's owner, on the opening of its leaf. Let the port have what the escrow has not paid yet. Then the
kernel takes the execution that has the account's one leg, with that delta, and one exit of the same amount, or none for an empty
cell; the port falls by the amount; and it has what the escrow has not paid after it, for whoever leaves next. The proof of the leg is the
anchor's check, and nothing in it is signed by the others. -/
theorem stalled_peer_leaves {P : Type} {cfg : Config} {be : Backend P} (M : BoundedPeerExitModel Opening) {now cell : Nat}
    {a a' : BoundedPeerAnchor} {c : AuthCtx} {o : Opening} {ds : DeltaVec} (paid : M.exitCell now a c cell o = some (a', ds))
    {s : L2State} {k tx com : Digest50} {v : VkAccount} {prf : P} {ev : SolanaSquared.Evidence P} (some_ : (M.valueOf o) ≠ 0#64)
    (at_ : SolanaSquared.get k s.accounts = some (.vk v)) (names : cfg.names tx = some [k]) (fresh : s.done.contains tx = false)
    (proved : be.leg v.vk (v.states tx s.slot ⟨k, com, ds, prf, 0⟩) prf = true)
    (port : v.port = [(M.asset, (M.escrow - a.paid : Int))])
    (vault : SolanaSquared.solvent (SolanaSquared.adjust s.vault (SolanaSquared.neg (SolanaSquared.amounts (cfg.paid [(M.asset, (M.valueOf o).toNat)])))) = true) :
    ∃ s' w, SolanaSquared.apply cfg be s (.exec ⟨tx, [], ev, [⟨k, com, ds, prf, 0⟩], [(M.asset, (M.valueOf o).toNat)], 0⟩) = some s' ∧
      SolanaSquared.get k s'.accounts = some (.vk w) ∧ w.port = [(M.asset, (M.escrow - a'.paid : Int))] ∧ w.commitment = com := by
  have exact_ := (boundedPeerExit_signed_delta_exact M paid).1
  obtain ⟨pays, same, shape⟩ : a.paid + (M.valueOf o).toNat ≤ M.escrow ∧ a'.paid = a.paid + (M.valueOf o).toNat ∧
      ds = [⟨M.asset, -(M.valueOf o)⟩] := by
    unfold BoundedPeerExitModel.exitCell at paid
    split at paid
    · split at paid
      · rename_i h
        cases paid
        exact ⟨h.2.2.2.2.2.2.2, rfl, by simp [canonicalExitDeltas, some_]⟩
      · cases paid
    · cases paid
  subst shape
  simp only [DeltaVec.net, ite_true, Int.add_zero] at exact_
  have after : (v.after ⟨k, com, [⟨M.asset, -(M.valueOf o)⟩], prf, 0⟩).port = [(M.asset, (M.escrow - a'.paid : Int))] := by
    simp only [VkAccount.after, SolanaSquared.ofDeltas, List.map_cons, List.map_nil, SolanaSquared.adjust, List.foldl_cons, List.foldl_nil, port,
      SolanaSquared.bump, ite_true, exact_, same]
    congr 2; push_cast; omega
  refine ⟨_, _, SolanaSquared.exec_accepts (e := ⟨tx, [], ev, [⟨k, com, _, prf, 0⟩], [(M.asset, (M.valueOf o).toNat)], 0⟩) (l := SolanaSquared.put k (.vk (v.after ⟨k, com, [⟨M.asset, -(M.valueOf o)⟩], prf, 0⟩)) s.accounts)
    ?_ fresh (.inl rfl) List.nodup_nil (fun _ h => by cases h) ?_ ?_ vault (.inl rfl), ?_, after, rfl⟩
  · simp [Exec.does, Exec.touches, names]
  · simp only [SolanaSquared.legAll, SolanaSquared.leg, SolanaSquared.putAll, List.foldl_nil, at_, proved, after, Bool.true_and]
    have : SolanaSquared.solvent [(M.asset, (M.escrow - a'.paid : Int))] = true := by
      simp only [SolanaSquared.solvent, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]; omega
    simp only [this, SolanaSquared.inKey_zero, Bool.and_self, ite_true]
  · intro b
    simp only [SolanaSquared.flow, SolanaSquared.wrote, List.flatMap_nil, List.flatMap_cons, SolanaSquared.net_append, SolanaSquared.net_ofDeltas,
      SolanaSquared.amounts, List.map_cons, List.map_nil, SolanaSquared.net, DeltaVec.net, exact_]
    split <;> split <;> omega
  · exact by simp only [SolanaSquared.get_put, ite_true]

end Exits

#assert_std_axioms session_is_one_leg session_settles latched rival_settlements private_settlement notes_cover stalled_peer_leaves

end PanZk.Bushel.SolanaSquaredInterop
