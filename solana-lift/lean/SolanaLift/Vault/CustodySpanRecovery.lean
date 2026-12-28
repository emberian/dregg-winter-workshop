-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyKept
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaRecords
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaShards
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointReceiver

/-!
# Custody recovery from the child and the records computation

Start with the kept ledger and a checked opening of the child. Use the
same heap for the settlement, the account updates and the sponge. The
payload for the copy is decoded from this heap. Neither a final ledger
nor a witness list of net writes is an input to the theorem.

This requires the records extension's calls, checked terminal header,
padding and digest comparison. The live entry still needs to perform
those checks. The caller must authenticate the public words of that run,
the predecessor, schedules, data and account identities. The retained
exit bodies are supplied separately.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open PanZk.Zkvm.MlDsaBook (arrBytes spongeC)
open PanZk.WitnessedCall.Quorum (padWith)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {p n witness dest : Word}

/-- The opening at the start comes from the ledger already used by
the ledger refinement. -/
theorem initial_header {s : L2State} {pre : Dg} (ks : Book.Kept H Q s) (start : rootOf H s = pre) :
    Keep.Header H Q pre (mapRoot H (accLeaf H s.accounts)) (mapRoot H (setLeaf H s.done))
      (mapRoot H (setLeaf H s.registry)) ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩ := by
  refine ⟨ks.root.1, ?_, ?_⟩
  · simpa only [header, Book.commit, nar_wide] using ks.root.2
  · rw [← start]
    simp only [rootOf, headerRoot, header, Book.commit, nar_wide]

/-- Zero writes preserve the tree, even as other blocks of the ledger change. -/
def afterLoop (mem : Heap) (n dest : Word) (a : Dg) :=
  if n = 0#64 then a else recAt mem dest

theorem checked_updates {a : Dg}
    (loop : n ≠ 0#64 → Keep.runC H Q mem (p + 8#64) n
      (Keep.initCarry a (p + 8#64 + w64 (12 * n.toNat)) witness) dest) :
    Keep.Updated H Q mem p n a (afterLoop mem n dest a) := by
  unfold Keep.Updated afterLoop
  split
  · rfl
  · rename_i nz
    exact ⟨witness, dest, loop nz, rfl⟩

theorem heap_bytes {a b : Dg} {z : Keep.Payload}
    (even : p.toNat % 2 = 0) (updates : Keep.Updated H Q mem p n a b)
    (read : Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some z) :
    arrBytes mem p (128 + 193 * n.toNat) =
      Keep.keptBytes z.done z.registry z.counts z.sums z.entries := by
  obtain ⟨es, _, _, puts, bytes⟩ := updates.run.stream even n.isLt
  rw [bytes, Keep.decode_keptBytes _ _ _ _ _ puts.six] at read
  cases read
  exact bytes

/-- A zero-write span still copies all four blocks. -/
#tooth no_writes : ∀ (mem : Heap) (p : Word), p.toNat % 2 = 0 →
    Keep.decodeKept (arrBytes mem p 128) = some ⟨recAt mem p, recAt mem (p + 2#64),
      recAt mem (p + 4#64), recAt mem (p + 6#64), []⟩ := by
  intro mem p even
  have bytes := Keep.stream_bytes (mem := mem) (es := []) even (by trivial) (by rfl)
  change arrBytes mem p 128 = _ at bytes
  rw [bytes, Keep.decode_keptBytes _ _ _ _ _ (by simp)]

/-- Compare the public words against the receiver's opening and check
the packets for that same cut. Feed the actual public suffix and the
unsplit records section to the shard reader. -/
def receiveSpan (K : Hash) (c : Context) (s : Settled) (ws : List Word) (child : Dg)
    (ps : List Part) (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) : Option Table :=
  if Caller.checkRange s c.opening ws child ps (fun j => (bs.map Packet.row)[j - c.opening.first.toNat]?) &&
      checkPackets K c s child ps bs then
    Keep.Shards.receiveSection (dgAt (ws.drop 32) 0) s c.opening before slots chunk
  else none

private theorem digest_words (d : Dg) : dgAt d.words 0 = d := rfl

/-- Insert a separately reconstructed opening into the receiver. The
comparison and the history walk must use the very same packet rows. -/
theorem receive_of_checks {K : Hash} {c : Context} {s : Settled} {ws : List Word} {child : Dg}
    {ps : List Part} {bs : List Packet} {before after : Table} {slots : List Keep.Shards.Slot}
    {chunk : List UInt8}
    (range : Caller.checkRange s c.opening ws child ps
      (fun j => (bs.map Packet.row)[j - c.opening.first.toNat]?) = true)
    (packets : checkPackets K c s child ps bs = true)
    (copy : Keep.Shards.receiveSection (Keep.keccakDg (jointBytes s c.opening))
      s c.opening before slots chunk = some after) :
    receiveSpan K c s ws child ps bs before slots chunk = some after := by
  have frame := Caller.checkFrame_iff.mpr (Caller.checkRange_iff.mp range).1
  unfold receiveSpan
  rw [range, packets, (Caller.split_frame frame).2, digest_words]
  exact copy

private theorem section128 (digest : Dg) (s : Settled) (x : Opening) (t : Table)
    (raw : List UInt8) (size : raw.length = 128) :
    Keep.Shards.receiveSection digest s x t [] raw = receiveRecords digest s x t raw [] := by
  -- Keep the byte arithmetic independent of evaluation of the two hashes.
  have split (write : List UInt8 → List Nat → Option Table) :
      (let n := (raw.length - 128) / 197
       let start := 128 + 193 * n
       if raw.length = 128 + 197 * n then
         (Keep.Shards.readHints [] n (raw.drop start)).bind fun hints => write (raw.take start) hints
       else none) = write raw [] := by
    have fits : raw.length ≤ 128 := by omega
    simp only [size, Nat.sub_self, Nat.zero_div, Nat.mul_zero, Nat.add_zero,
      List.drop_eq_nil_of_le fits, List.take_of_length_le fits]
    rfl
  exact split (receiveRecords digest s x t)

/-- The receiver can install a zero-write section with no shard hints.
It replaces all four blocks while preserving every account cell. -/
#tooth empty_section : ∀ (s : Settled) (x : Opening) (t : Table) (d r c m : Dg),
    let y := { x with kept := Keep.kept d r c m [] }
    Keep.Shards.receiveSection (Keep.keccakDg (jointBytes s y)) s y t [] (Keep.keptBytes d r c m []) =
      some ⟨t.records, d, r, c, m⟩ := by
  intro s x t d r c m y
  have size : (Keep.keptBytes d r c m []).length = 128 := Keep.keptBytes_length _ _ _ _ [] (by simp)
  have eq : Keep.keccakDg (Keep.keptBytes d r c m []) = y.kept := rfl
  rw [section128 _ _ _ _ _ size, receiveRecords, ite_eq_left rfl, Keep.receive, ite_eq_left eq,
    Keep.decode_keptBytes _ _ _ _ [] (by simp)]
  rfl

theorem received {K : Hash} {c : Context} {s u : Settled} {x : Opening} {child : Dg}
    {ps : List Part} {bs : List Packet} {before after : Table} {slots : List Keep.Shards.Slot}
    {chunk : List UInt8}
    (accepted : receiveSpan K c u (Caller.frame s x) child ps bs before slots chunk = some after) :
    Caller.checkFrame u c.opening (Caller.frame s x) = true ∧
    checkPackets K c u child ps bs = true ∧
    Keep.Shards.receiveSection (Keep.keccakDg (jointBytes s x)) u c.opening before slots chunk = some after := by
  unfold receiveSpan at accepted
  split at accepted
  · rename_i good
    obtain ⟨range, packets⟩ := Bool.and_eq_true_iff.mp good
    rw [(Caller.split_frame (Caller.accepts_own_frame s x)).2, digest_words] at accepted
    exact ⟨Caller.checkFrame_iff.mpr (Caller.checkRange_iff.mp range).1, packets, accepted⟩
  · contradiction

#tooth rejects_short_frame : ∀ K c u (s : Settled) child ps bs before slots chunk,
    receiveSpan K c u s.words child ps bs before slots chunk = none := by
  intro K c u s child ps bs before slots chunk
  simp [receiveSpan, Caller.checkRange, Caller.rejects_v3]

#tooth rejects_missing_packet : ∀ K c u ws child ps bs before slots chunk,
    List.length bs ≠ List.length ps →
    receiveSpan K c u ws child ps bs before slots chunk = none := by
  intro K c u ws child ps bs before slots chunk ne
  simp [receiveSpan, missing_packet K c u child ps bs ne]

/-- Replaying each archived tape gives a traversal starting at the
preceding root. An execution of the concatenation alone is insufficient. -/
theorem linked_of_tapes {inst pre : Dg} {ps : List Part}
    (runs : ∀ i (hi : i < ps.length), ∃ (size : Word) (k : Nat) (c : Cx),
      c.op = 0#64 ∧ c.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks c) ∧
      ChainIn H Q Dg.zero (topBlocks H c) ∧ chain H (topBlocks H c) = lastRoot pre (ps.take i) ∧
      Tape H Q size.toNat k c ps[i].left ps[i].post) :
    Linked H Q inst pre ps := by
  induction ps generalizing pre with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨_, k, c, idle, key, low, high, root, tape⟩ := runs 0 (Nat.succ_pos _)
    refine ⟨⟨k, c, idle, key, low, high, root, (Closing.tape_sound tape).1⟩, ih ?_⟩
    intro i hi
    simpa only [List.take_succ_cons, lastRoot, List.getElem_cons_succ] using
      runs (i + 1) (Nat.succ_lt_succ hi)

/-- Direct claimless child. Compare the actual ordered flows and action
count with the child. Obtain the endpoint and nonempty range from the
packets, and open the same thirteen output words for recovery. -/
theorem along_of_tapes {P : Permutation} {C : SRec → Prop}
    {fixed pre vault : Dg} {ret : Word} (r : SpanRun H Q P C mem fixed pre vault ret)
    {K : Hash} {c : Context} {bs : List Packet} {ps : List Part} {By : Dg → Prop}
    (packets : checkPackets K c r.s r.inst ps bs = true)
    (runs : ∀ i (hi : i < ps.length), ∃ (size : Word) (k : Nat) (cx : Cx),
      cx.op = 0#64 ∧ cx.inst = r.inst ∧ ChainIn H Q Dg.zero (accBlocks cx) ∧
      ChainIn H Q Dg.zero (topBlocks H cx) ∧ chain H (topBlocks H cx) = lastRoot pre (ps.take i) ∧
      Tape H Q size.toNat k cx ps[i].left ps[i].post)
    (claims : (total ps).claims = []) (actions : (total ps).acts = r.acts.toNat)
    (deposits : (total ps).deposits = r.ds) (exits : (total ps).exits = r.es) :
    Closing.ClosedAlong H Q By r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps := by
  obtain ⟨_, _, _, post, _⟩ := joined packets
  rw [r.spre] at post
  simp only [checkPackets, rangeOK, Bool.and_eq_true] at packets
  have ne := (check_iff.mp packets.1.2.2).1
  refine ⟨total ps, [], ⟨List.length_pos_iff.mp ne, linked_of_tapes runs, post.symm, rfl,
    actions.symm ▸ r.acts.isLt⟩, ⟨?_, ?_⟩, claims.symm, by simp, by trivial, ?_⟩
  · rw [deposits]; exact r.hd
  · rw [exits]; exact r.he
  · rw [r.childOuts_eq]
    simp [Ac.words, Ac.after, zeroAc, actions, deposits, exits, w64, chain, Closing.kept, chainFrom]

/-- Use the same checked opening for the traversal, account pages and
exit proofs. Take the header and update fields of the records run directly.
For a replay, initial_header and checked_updates construct them from the
ledger and loop. Keep both possible Keccak clashes and the book exception. -/
theorem recover_from_runs {P : Permutation} {C : SRec → Prop}
    {fixed pre vault : Dg} {ret : Word} {cfg : Config} {E : Type} [Nonempty E]
    {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    {r : SpanRun H Q P C mem fixed pre vault ret}
    {K : Hash} {c : Context} {bs : List Packet} {s : L2State} {ps : List Part}
    (bc : BookCfg H Q cfg) (ks : Book.Kept H Q s) (start : rootOf H s = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[s.inbox + j]? = some (spanDepositOf H r.rs[j]))
    (along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps)
    (even : p.toNat % 2 = 0)
    {a b' d₀ r₀ c₀ m₀ : Dg}
    (first : Keep.Header H Q r.s.pre a d₀ r₀ c₀ m₀)
    (last : Keep.Header H Q r.s.post b' (recAt mem p) (recAt mem (p + 2#64))
      (recAt mem (p + 4#64)) (recAt mem (p + 6#64)))
    (updates : Keep.Updated H Q mem p n a b')
    {blocks out hashRet : Word} (hash : spongeC mem p blocks (Keep.carry out) hashRet)
    (size : (128 + 193 * n.toNat) / 136 + 1 = blocks.toNat)
    (padding : arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * n.toNat)))
    {x : Opening} (bound : x.kept = Keep.dgOfBytes (arrBytes mem (out + w64 (11 * (blocks.toNat - 1))) 32))
    {before after : Table} (has : before.Has H Q s) (cells : Keep.Cells before.records)
    {slots : List Keep.Shards.Slot} {chunk : List UInt8} {u : Settled}
    {ws : List Word} (publicEq : ws = Caller.frame r.s x)
    (accepted : receiveSpan K c u ws r.inst ps bs before slots chunk = some after)
    {b : List UInt8} (outbox : b = (r.es.map exitLeaf).flatMap Clean.Outbox.body)
    (room : Clean.outboxLen + b.length ≤ 10240) :
    ∃ z : Keep.Payload, Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some z ∧
      z.entries.length = n.toNat ∧ Records H Q r.s x z.entries z.done z.registry z.counts z.sums ∧
      Keep.Rising (z.entries.map (Keep.Entry.rank H)) ∧
      arrBytes mem p (128 + 193 * n.toNat) = Keep.keptBytes z.done z.registry z.counts z.sums z.entries ∧
      ∃ (staged : List UInt8) (hints : List Nat),
      chunk.take (128 + 193 * ((chunk.length - 128) / 197)) = staged ∧
      chunk = staged ++ chunk.drop staged.length ∧
      staged.length = 128 + 193 * hints.length ∧
      Keep.Shards.readHints slots hints.length (chunk.drop staged.length) = some hints ∧
      (∀ i ∈ hints, Keep.Shards.located slots i) ∧
      receiveRecords (Keep.keccakDg (jointBytes r.s x)) u c.opening before staged hints = some after ∧
      (Broken H Q ∨ Keep.Clash (jointBytes u c.opening) (jointBytes r.s x) ∨
        Keep.Clash (chunk.take (128 + 193 * ((chunk.length - 128) / 197)))
          (arrBytes mem p (128 + 193 * n.toNat)) ∨
        (u = r.s ∧ c.opening = x ∧ hints.length = n.toNat ∧ staged = arrBytes mem p (128 + 193 * n.toNat) ∧
          chunk.length = 128 + 197 * n.toNat ∧ a = mapRoot H (accLeaf H s.accounts) ∧
          c.opening.installed = r.inst ∧ c.opening.consumed.toNat = s.inbox ∧
          c.opening.raw.toNat + 1 < 2^64 ∧ bs.length = ps.length ∧
          bs.map Packet.row = rows vault c.opening.first.toNat pre s.inbox ps ∧
          c.opening.past.toNat = c.opening.first.toNat + bs.length ∧
          c.opening.trailOut = trailOver K c.opening.trailIn (bs.map (digest K)) ∧
          c.opening.linkOut = linkChain K c.opening.linkIn s.inbox r.ds ∧
          after.records.length = before.records.length + Keep.additions z.entries ∧
          Paths vault u (r.es.map exitLeaf) b ∧ Keep.Cells after.records ∧
          ∃ (as : List (List (Action E))) (t : L2State),
            as.length = bs.length ∧ applyAll cfg (Closing.insideBackend H Q ev Says r.inst) s as.flatten = some t ∧
            rootOf H t = u.post ∧ u.consumedTo.toNat = t.inbox ∧
            as.flatten.flatMap exitsOf = r.es.map (fun x => x.pays H) ∧
            Keep.Net H s t z.entries ∧ Pages H Q u.post t after)) := by
  rw [publicEq] at accepted
  obtain ⟨z, read, count⟩ := decoded even updates
  have bytes := heap_bytes even updates read
  have proved := records_of_runs (s := r.s) (x := x) even first last updates hash size padding bound read
  obtain ⟨frame, packets, sectionOK⟩ := received accepted
  obtain ⟨staged, hints, chunked, len, indices, fits, copy⟩ := Keep.Shards.receiveSection_spec sectionOK
  have length := congrArg List.length chunked
  rw [List.length_append, (Keep.Shards.readHints_located indices).1, len] at length
  have cut : chunk.take (128 + 193 * ((chunk.length - 128) / 197)) = staged := by
    have number : (chunk.length - 128) / 197 = hints.length := by omega
    rw [number, ← len, chunked, List.take_left]
  refine ⟨z, read, count, proved, proved.rising, bytes, staged, hints, cut, chunked, len, indices, fits, copy, ?_⟩
  by_cases broken : Broken H Q
  · exact .inl broken
  have root := (root_is broken ks.root first.1 first.2.1
    (start.trans (r.spre.symm.trans first.2.2))).1
  rcases (Caller.compared frame).2 with ⟨eu, ex⟩ | clash
  · subst u x
    have h := explain broken bc r (Closing.Runs.fold ⟨ps, along⟩) ks start queue
    obtain ⟨key, consumed, _, body, _⟩ := of_history h along packets
    have raw := (joined packets).1
    have width : bs.length = ps.length := by
      simpa only [List.length_map, rows_length] using congrArg List.length body
    have written := records_of_runs (s := r.s) (x := c.opening) even first last updates hash size padding bound read
    rcases recovery h along packets ks start written has cells copy outbox room with bad | jc | kc | success
    · exact .inl bad
    · exact .inr (.inl jc)
    · refine .inr (.inr (.inl ?_))
      rw [cut, bytes]
      exact kc
    · obtain ⟨_, _, past, trail, link, rest⟩ := success
      by_cases same : staged = arrBytes mem p (128 + 193 * n.toNat)
      · have six : ∀ e ∈ z.entries, e.record.length = 6 := by
          obtain ⟨_, _, _, _, _, _, _, _, _, puts, _⟩ := proved.1
          exact puts.six
        rw [same, bytes, Keep.keptBytes_length _ _ _ _ _ six, count] at len
        have number : hints.length = n.toNat := by omega
        have retained := Explains.retained h ks start written has cells copy
        have kept := ((retained.resolve_left broken).resolve_left (fun jc => jc.1 rfl)).resolve_left
          (fun kc => kc.1 (same.trans bytes))
        exact .inr (.inr (.inr ⟨rfl, rfl, number, same, by omega, root, key, consumed, raw, width, body,
          past, trail, link, kept.2.2.2.1, rest⟩))
      · have eq : Keep.keccakDg staged = c.opening.kept := by
          by_cases fail : Keep.keccakDg staged = c.opening.kept
          · exact fail
          simp [receiveRecords, Keep.receive, fail] at copy
        refine .inr (.inr (.inl ?_))
        rw [cut, bytes]
        exact ⟨fun e => same (e.trans bytes.symm), eq.trans proved.2⟩
  · exact .inr (.inl ⟨Ne.symm clash.1, clash.2.symm⟩)

/-- Replay gives both state openings, including the terminal account
tree. Compare the loop result and all four heap blocks against that
particular terminal state. This check is independent of the hash check
on the bytes passed to the table writer. -/
theorem replay {P : Permutation} {C : SRec → Prop}
    {fixed pre vault : Dg} {ret : Word} {cfg : Config} {E : Type} [Nonempty E]
    {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    {r : SpanRun H Q P C mem fixed pre vault ret}
    {K : Hash} {c : Context} {bs : List Packet} {s : L2State} {ps : List Part}
    (bc : BookCfg H Q cfg) (ks : Book.Kept H Q s) (start : rootOf H s = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[s.inbox + j]? = some (spanDepositOf H r.rs[j]))
    (along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps)
    (even : p.toNat % 2 = 0)
    (loop : n ≠ 0#64 → Keep.runC H Q mem (p + 8#64) n
      (Keep.initCarry (mapRoot H (accLeaf H s.accounts)) (p + 8#64 + w64 (12 * n.toNat)) witness) dest)
    {blocks out hashRet : Word} (hash : spongeC mem p blocks (Keep.carry out) hashRet)
    (size : (128 + 193 * n.toNat) / 136 + 1 = blocks.toNat)
    (padding : arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * n.toNat)))
    (bound : c.opening.kept = Keep.dgOfBytes (arrBytes mem (out + w64 (11 * (blocks.toNat - 1))) 32))
    {before after : Table} (has : before.Has H Q s) (cells : Keep.Cells before.records)
    {slots : List Keep.Shards.Slot} {chunk : List UInt8}
    (accepted : receiveSpan K c r.s (Caller.frame r.s c.opening) r.inst ps bs before slots chunk = some after)
    {b : List UInt8} (outbox : b = (r.es.map exitLeaf).flatMap Clean.Outbox.body)
    (room : Clean.outboxLen + b.length ≤ 10240) :
    Broken H Q ∨ ∃ (as : List (List (Action E))) (t : L2State),
      Passes H cfg (Closing.insideBackend H Q ev Says r.inst) s ps as t ∧ as.length = bs.length ∧
      applyAll cfg (Closing.insideBackend H Q ev Says r.inst) s as.flatten = some t ∧
      Book.Kept H Q t ∧ rootOf H t = r.s.post ∧ r.s.consumedTo.toNat = t.inbox ∧
      ([mapRoot H (accLeaf H t.accounts), mapRoot H (setLeaf H t.done), mapRoot H (setLeaf H t.registry),
        ⟨w64 t.fees, w64 t.inbox, 0#64, 0#64⟩, ⟨vaultW t.vault, w64 t.slot, w64 t.bondPool, 0#64⟩] ≠
       [afterLoop mem n dest (mapRoot H (accLeaf H s.accounts)), recAt mem p, recAt mem (p + 2#64),
        recAt mem (p + 4#64), recAt mem (p + 6#64)] ∨
       Keep.Clash (chunk.take (128 + 193 * ((chunk.length - 128) / 197)))
         (arrBytes mem p (128 + 193 * n.toNat)) ∨
       (Paths vault r.s (r.es.map exitLeaf) b ∧ after.Has H Q t ∧
        ∃ z : Keep.Payload, Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some z ∧
          z.entries.length = n.toNat ∧ Keep.Net H s t z.entries)) := by
  by_cases broken : Broken H Q
  · exact .inl broken
  obtain ⟨_, packets, _⟩ := received accepted
  have history := explain broken bc r (Closing.Runs.fold ⟨ps, along⟩) ks start queue
  obtain ⟨_, _, _, _, _, _, _, as, t, pass, len, run, kt, post, inbox, _⟩ := of_history history along packets
  refine .inr ⟨as, t, pass, len, run, kt, post, inbox, ?_⟩
  refine (Classical.em _).elim (fun matched => .inr ?_) (fun mismatch => .inl mismatch)
  simp only [List.cons.injEq, and_true] at matched
  obtain ⟨account, done, registry, counts, sums⟩ := matched
  have first := initial_header ks (start.trans r.spre.symm)
  have last := initial_header kt post
  rw [account, done, registry, counts, sums] at last
  have updates := checked_updates loop
  obtain ⟨es, d, reg, cnt, sums', count, shown, bytes, _⟩ :=
    Keep.shown_of_runs even first last updates hash size padding
  have six : ∀ e ∈ es, e.record.length = 6 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, puts, _⟩ := shown
    exact puts.six
  let z : Keep.Payload := ⟨d, reg, cnt, sums', es⟩
  have read : Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some z := by
    rw [bytes, Keep.decode_keptBytes _ _ _ _ _ six]
  have proved := records_of_runs (s := r.s) (x := c.opening) even first last updates hash size padding bound read
  obtain ⟨_, _, _, _, _, _, staged, hints, _, _, _, _, _, copy, result⟩ :=
    recover_from_runs bc ks start queue along even first last updates hash size padding bound
      has cells rfl accepted outbox room
  rcases result with bad | jc | kc | success
  · exact (broken bad).elim
  · exact (jc.1 rfl).elim
  · exact .inl kc
  obtain ⟨_, _, _, same, _, _, _, _, _, _, _, _, _, _, _, paths, _⟩ := success
  have exactBytes : staged = Keep.keptBytes z.done z.registry z.counts z.sums z.entries := same.trans bytes
  rcases settled_has proved ks (start.trans r.spre.symm) kt post has cells copy with bad | jc | kc | ok
  · exact (broken bad).elim
  · exact (jc.1 rfl).elim
  · exact (kc.1 exactBytes).elim
  · exact .inr ⟨paths, ok.2.2.2.2, z, read, count,
      shown.net broken ks.within ks.root (start.trans r.spre.symm) kt.good kt.within kt.root post⟩

#assert_std_axioms initial_header checked_updates heap_bytes no_writes received rejects_short_frame
  rejects_missing_packet receive_of_checks empty_section linked_of_tapes along_of_tapes recover_from_runs replay

end SolanaLift.Vault.Settle.CustodyHeader
