-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyJointRecovery

/-!
# Recover a checked custody span from its public return and staged section

The caller supplies the actual entry run and acceptance of its return by
the independent reader. Neither the digest nor the records, the installed
opening, the final ledger or the shard indices are separate premises.

The entry still needs authenticated execution and the reader still needs
authenticated input sources. The per-header traversal is evidence about
the archived partition, which a concatenated child alone cannot select.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open SolanaLift.Ran (keccak)

set_option autoImplicit false

/-- The reader computes an opening. For every such result the exact
records, header traversal, pages and exit paths refer to the same run.
Supply either the closed partition or the per-header tapes and
aggregate comparisons of a direct claimless child. Both hash
exceptions name inputs determined by these computations. -/
theorem checked_settlement {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel}
    {mem : Heap} {fixed pre vault : Dg} {ret : Word}
    (run : Caller.Run H Q P (Caller.book fixed) sp mem fixed pre vault ret)
    {cfg : Config} {E : Type} [Nonempty E] {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {s : L2State}
    (bc : BookCfg H Q cfg) (ks : Book.Kept H Q s) (start : rootOf H s = pre)
    (queue : ∀ j (hj : j < run.span.rs.length),
      cfg.deposits[s.inbox + j]? = some (spanDepositOf H run.span.rs[j]))
    {ps : List Part} {bs : List Packet}
    (archive : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) run.span.inst)
      run.span.inst pre run.span.s.post (spanChildOuts mem run.span.base run.span.key) ps ∨
      ((∀ i (hi : i < ps.length), ∃ (size : Word) (k : Nat) (cx : Cx),
        cx.op = 0#64 ∧ cx.inst = run.span.inst ∧ ChainIn H Q Dg.zero (accBlocks cx) ∧
        ChainIn H Q Dg.zero (topBlocks H cx) ∧ chain H (topBlocks H cx) = lastRoot pre (ps.take i) ∧
        Tape H Q size.toNat k cx ps[i].left ps[i].post) ∧
        (total ps).claims = [] ∧ (total ps).acts = run.span.acts.toNat ∧
        (total ps).deposits = run.span.ds ∧ (total ps).exits = run.span.es))
    {before after : Table} (has : before.Has H Q s) (cells : Keep.Cells before.records)
    {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
    {keys : Keys} {read : Parents} {u : Settled} {child : Dg}
    {slots : List Keep.Shards.Slot} {chunk : List UInt8}
    (ok : receiveChecked prior installed keys read u child ps bs before slots chunk
      (Caller.publicWords mem pre vault ret) = some after)
    {b : List UInt8} (outbox : b = (run.span.es.map exitLeaf).flatMap Clean.Outbox.body)
    (room : Clean.outboxLen + b.length ≤ 10240) :
    (∃ body x, Keep.decodeKept (sectionBytes chunk) = some body ∧
      rebuild prior installed keys read u child ps bs body = some x) ∧
    ∀ body x, Keep.decodeKept (sectionBytes chunk) = some body →
      rebuild prior installed keys read u child ps bs body = some x →
      (∀ packet ∈ bs, ∃ inputs os, read packet = some inputs ∧
        observations read x packet = some os ∧ CheckedLegs x packet inputs os) ∧
      (Broken H Q ∨ Keep.Clash (jointBytes run.span.s run.x) (jointBytes u x) ∨
        Keep.Clash (sectionBytes chunk) (Caller.payloadBytes mem) ∨
        (Caller.Matched run u x child ∧ sectionBytes chunk = Caller.payloadBytes mem ∧
          body.entries.length = (mem (mem 9#64).1).2.toNat ∧
          Keep.Rising (body.entries.map (Keep.Entry.rank H)) ∧
          chunk.length = 128 + 197 * body.entries.length ∧
          (∃ hints, Keep.Shards.readHints slots body.entries.length
            (chunk.drop (sectionBytes chunk).length) = some hints ∧
            hints.length = body.entries.length ∧ ∀ i ∈ hints, Keep.Shards.located slots i) ∧
          x.consumed.toNat = s.inbox ∧ x.raw.toNat + 1 < 2^64 ∧ bs.length = ps.length ∧
          bs.map Packet.row = rows vault x.first.toNat pre s.inbox ps ∧
          x.past.toNat = x.first.toNat + bs.length ∧
          x.trailOut = trailOver keccak x.trailIn (bs.map (digest keccak)) ∧
          x.linkOut = linkChain keccak x.linkIn s.inbox run.span.ds ∧
          after.records.length = before.records.length + Keep.additions body.entries ∧
          Paths vault u (run.span.es.map exitLeaf) b ∧ Keep.Cells after.records ∧
          ∃ (as : List (List (Action E))) (t : L2State),
            Passes H cfg (Closing.insideBackend H Q ev Says run.span.inst) s ps as t ∧
            as.length = bs.length ∧
            applyAll cfg (Closing.insideBackend H Q ev Says run.span.inst) s as.flatten = some t ∧
            rootOf H t = u.post ∧ u.consumedTo.toNat = t.inbox ∧
            as.flatten.flatMap exitsOf = run.span.es.map (fun e => e.pays H) ∧
            Book.Kept H Q t ∧ Keep.Net H s t body.entries ∧ after.Has H Q t ∧ Pages H Q u.post t after)) := by
  obtain ⟨⟨_, w, z, y, _, _, decoded, built, copy, legs⟩, matched⟩ := checked run ok
  refine ⟨⟨z, y, decoded, built⟩, ?_⟩
  intro body x readBody rebuiltBody
  have bodyEq := Option.some.inj (readBody.symm.trans decoded)
  subst z
  have openingEq := Option.some.inj (rebuiltBody.symm.trans built)
  subst y
  refine ⟨legs, ?_⟩
  rcases matched body x readBody rebuiltBody with bad | jc | matchOK
  · exact .inl bad
  · exact .inr (.inl jc)
  rw [matchOK.verified] at copy
  obtain ⟨_, _, _, _, _, _, packets, _⟩ := rebuilt rebuiltBody
  rw [← matchOK.statement, matchOK.verified] at packets
  have along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) run.span.inst)
      run.span.inst pre run.span.s.post (spanChildOuts mem run.span.base run.span.key) ps := by
    rcases archive with closed | ⟨tapes, claims, actions, deposits, exits⟩
    · exact closed
    · exact along_of_tapes run.span packets tapes claims actions deposits exits
  obtain ⟨_, even, _, _, _, _, _, _, _, first, last, updates, hash, size, padding, bound⟩ := run.records
  rw [← pairAt_bytes] at bound
  obtain ⟨payload, heapRead, count, records, order, bytes, staged, hints, cut, _, _, indices, fits, copied, result⟩ :=
    recover_from_runs bc ks start queue along even first last updates hash size padding bound
      has cells run.public_eq copy outbox room
  rcases result with bad | jc | kc | success
  · exact .inl bad
  · exact .inr (.inl ⟨Ne.symm jc.1, jc.2.symm⟩)
  · exact .inr (.inr (.inl kc))
  obtain ⟨_, _, number, same, length, _, _, rest⟩ := success
  have eq : sectionBytes chunk = Caller.payloadBytes mem := cut.trans same
  have both : Keep.decodeKept (Caller.payloadBytes mem) = some body := eq ▸ readBody
  have unique := Option.some.inj (heapRead.symm.trans both)
  subst payload
  by_cases bad : Broken H Q
  · exact .inl bad
  obtain ⟨consumed, raw, width, rowsEq, past, trail, link, growth, paths, valid, _⟩ := rest
  have history := explain bad bc run.span (Closing.Runs.fold ⟨ps, along⟩) ks start queue
  obtain ⟨_, _, _, _, _, _, _, as, t, pass, len, runAll, kt, post, inbox, paid⟩ := of_history history along packets
  have root := start.trans run.span.spre.symm
  have sameFrame : jointBytes u x = jointBytes run.span.s run.x := by
    rw [matchOK.statement, matchOK.opening]
  have retained := settled_has records ks root kt post has cells copied
  have installedTable := ((retained.resolve_left bad).resolve_left (fun h => h.1 sameFrame)).resolve_left
    (fun h => h.1 (same.trans bytes))
  have held := installedTable.2.2.2.2
  have net := records.1.net bad ks.within ks.root root kt.good kt.within kt.root post
  rw [matchOK.statement] at post inbox
  refine .inr (.inr (.inr ⟨matchOK, eq, count, order, by rw [count, length],
    ⟨hints, ?_, number.trans count.symm, fits⟩, consumed, raw, width, rowsEq, past, trail, link,
    growth, paths, valid, as, t, pass, len, runAll, post, inbox, paid, kt, net, held, pages bad kt post held⟩))
  change sectionBytes chunk = staged at cut
  rw [cut, ← (number.trans count.symm)]
  exact indices

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (arrBytes spongeC)
open PanZk.WitnessedCall.Quorum (padWith)

/-- Producer side. Replay the opened parts from the prior state, then
compare the five terminal blocks to the update loop and record heap.
On a match the joint program binds the net writes of that replay to
the same public frame the independent reader compares. -/
theorem replay_joint {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop}
    {mem : Heap} {fixed pre vault : Dg} {ret : Word} {x : Opening}
    (r : SpanRun H Q P C mem fixed pre vault ret)
    {cfg : Config} {E : Type} [Nonempty E] {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {s : L2State} {ps : List Part}
    (bc : BookCfg H Q cfg) (ks : Book.Kept H Q s) (start : rootOf H s = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[s.inbox + j]? = some (spanDepositOf H r.rs[j]))
    (along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps)
    {p n witness endPtr blocks out hashRet : Word} (even : p.toNat % 2 = 0)
    (loop : n ≠ 0#64 → Keep.runC H Q mem (p + 8#64) n
      (Keep.initCarry (mapRoot H (accLeaf H s.accounts)) (p + 8#64 + w64 (12 * n.toNat)) witness) endPtr)
    (hash : spongeC mem p blocks (Keep.carry out) hashRet)
    (size : (128 + 193 * n.toNat) / 136 + 1 = blocks.toNat)
    (padding : arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * n.toNat)))
    (bound : x.kept = pairAt mem (out + w64 (11 * (blocks.toNat - 1))))
    {book : SemBook} {K : BookContracts book} (at23 : K 23 = spongeC)
    {sp : SpongeRel} {V : Nat → Word} {g : W .mask} {i : Nat} {es : ESt}
    {q dest : W .u64} {statement fields : List (W .u64)}
    (hq : q.id < i) (hd : dest.id < i) (hs : Below statement i) (hx : Below fields i)
    (sv : MlDsaBook.vs V statement = r.s.words) (xv : MlDsaBook.vs V fields = x.words) :
    Broken H Q ∨ ∃ (as : List (List (Action E))) (t : L2State),
      Passes H cfg (Closing.insideBackend H Q ev Says r.inst) s ps as t ∧ as.length = ps.length ∧
      applyAll cfg (Closing.insideBackend H Q ev Says r.inst) s as.flatten = some t ∧
      Book.Kept H Q t ∧ rootOf H t = r.s.post ∧ r.s.consumedTo.toNat = t.inbox ∧
      ([mapRoot H (accLeaf H t.accounts), mapRoot H (setLeaf H t.done), mapRoot H (setLeaf H t.registry),
        ⟨w64 t.fees, w64 t.inbox, 0#64, 0#64⟩, ⟨vaultW t.vault, w64 t.slot, w64 t.bondPool, 0#64⟩] ≠
       [afterLoop mem n endPtr (mapRoot H (accLeaf H s.accounts)), recAt mem p, recAt mem (p + 2#64),
        recAt mem (p + 4#64), recAt mem (p + 6#64)] ∨
       SemBWP mem sp (ContractCallOk K mem) V g true i es (jointM q dest statement fields)
         (fun j i' _ => i ≤ i' ∧ j.Lt i' ∧ shape x = true ∧
           r.s.words ++ (j.v V).words = Caller.frame r.s x ∧
           x.kept = Keep.keccakDg (arrBytes mem p (128 + 193 * n.toNat)) ∧
           ∃ z : Keep.Payload, Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some z ∧
             z.entries.length = n.toNat ∧ Keep.Net H s t z.entries)) := by
  by_cases broken : Broken H Q
  · exact .inl broken
  have history := explain broken bc r (Closing.Runs.fold ⟨ps, along⟩) ks start queue
  obtain ⟨_, _, _, _, as, t, pass, len, run, kt, post, _, inbox, _⟩ := history.2 ps along
  refine .inr ⟨as, t, pass, len, run, kt, post, inbox, ?_⟩
  refine (Classical.em _).elim (fun matched => .inr ?_) (fun mismatch => .inl mismatch)
  simp only [List.cons.injEq, and_true] at matched
  obtain ⟨account, done, registry, counts, sums⟩ := matched
  have root := start.trans r.spre.symm
  have first := initial_header ks root
  have last := initial_header kt post
  rw [account, done, registry, counts, sums] at last
  have updates := checked_updates loop
  refine (from_runs (r := r) (x := x) at23 even first last updates hash size padding bound
    hq hd hs hx sv xv).weaken ?_
  intro j _ _ _ ⟨le, valid, good, frame, z, decoded, count, records, _⟩
  refine ⟨le, valid, good, frame, ?_, z, decoded, count,
    records.1.net broken ks.within ks.root root kt.good kt.within kt.root post⟩
  rw [heap_bytes even updates decoded]
  exact records.2

#assert_std_axioms checked_settlement replay_joint

end SolanaLift.Vault.Settle.CustodyHeader.Inner
