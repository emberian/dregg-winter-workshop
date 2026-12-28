-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BankedSpendChecks
import PanZk.Zkvm.SolanaSquaredMaspLegReceiver
import PanZk.Zkvm.SolanaSquaredPool5FlowClearEpoch

/-! # D12 spend tables at the MASP and private clearing books

The input is an arbitrary function of the first commitment. No assumption
of commitment soundness is needed for the alternatives. The conclusions
about the selected table require the same child proof, statement and
input root throughout. Both books keep their original failure statements.
-/

namespace PanZk.Zkvm.SolanaSquared

open PanZk.Zkvm.BankedSpendReceiver (TableWords Opens plan inputRoot Canopy OpeningCount FixedFault readTrace)
open Dsig.Spine.BinPcsVerify (Bytes)

namespace MaspLeg

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentMachine (Child IsProof nameOf readBy)
open PanZk.Zkvm.TransparentHidingSound (HidingVerified)
open PanZk.Zkvm.BankedSpendReceiver (register registered_of_register)
open PanZk.Pool.NoteLedger (total)
open PanZk.Pool.PoolBanked (pool5SpendBanked pool5SpendBanked_sat)

set_option autoImplicit false

def FixedAccounting (mem : Heap) (vk : Dg) (D : List Word)
    (c : TransparentHiding.Circuit) (child : Child) (input : Bytes → TableWords) : Prop :=
  (observedTerms mem ≠ registeredTerms vk D ∧
    (observedTerms mem).commit compression = (registeredTerms vk D).commit compression) ∨
  (readBy mem (mem 9#64).1.toNat ≠ D ∧
    nameOf 12 (readBy mem (mem 9#64).1.toNat) = nameOf 12 D) ∨
  ∃ S : TransparentRun.Streams, IsProof child S ∧
    HidingVerified c plan ((publicWords mem ++ binding (keccakPerm 12) mem).map BitVec.toNat) S ∧
    Canopy c S ∧ OpeningCount c S ∧
    let t := input (inputRoot c S)
    ((Opens c S t ∧ (pool5SpendBanked 12).Sat (publicWords mem) (readTrace t) ∧
      ∃ o leg, Accounted (d := 12) (keccakPerm 12) mem o leg ∧
        (∀ a, (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] =
          changeOf (keccakPerm 12) mem a) ∧
        (mem 16#64).1.toNat + 3 < 4 ^ initialDepth) ∨ FixedFault c S (publicWords mem) t)

theorem fixed_accounting {mem : Heap} {r : SRec} {vk : Dg} {D : List Word}
    {c : TransparentHiding.Circuit} {child : Child}
    (run : BookSem book mem (realSponge 12 0x1f) r) (id : r.region = 9#64) (ok : r.status = 0#64)
    (pin : dgAt r.carry 4 = (registeredTerms vk D).commit compression)
    (checked : register D c = some child) (input : Bytes → TableWords) :
    Published mem 0 0 [] r.ret ∧
      ((∃ w o leg, (pool5SpendBanked 12).Sat (publicWords mem) w ∧
        Accounted (d := 12) (keccakPerm 12) mem o leg ∧
        (∀ a, (total a [o.out₀, o.out₁, o.out₂] : Int) - PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁] =
          changeOf (keccakPerm 12) mem a) ∧
        (mem 16#64).1.toNat + 3 < 4 ^ initialDepth) ∨ ReceiverException mem vk D c child) ∧
      FixedAccounting mem vk D c child input := by
  obtain ⟨pub, result⟩ := registered_accounting run id ok pin checked
  refine ⟨pub, result, ?_⟩
  have v := (machine_entry_sound machine_compression run id ok).2
  by_cases eq : observedTerms mem = registeredTerms vk D
  · have name : recAt mem 14#64 = dgAt (nameOf 12 D) 0 := congrArg MaspTerms.pool5Desc eq
    have disabled : recAt mem 30#64 = d12Only := congrArg MaspTerms.wideDesc eq
    have room := (v.d12 disabled).2
    have reg := registered_of_register checked
    rcases small_child run id ok (by omega) name reg.desc reg.pub reg.ctx reg.hc reg.wf reg.sh with
      collision | ⟨S, proof, hv⟩
    · exact .inr (.inl collision)
    obtain ⟨len, _, repeated⟩ := v.public_layout
    obtain ⟨paths, counts, result⟩ := reg.fixed hv len repeated (input (inputRoot c S))
    refine .inr (.inr ⟨S, proof, hv, paths, counts, ?_⟩)
    rcases result with ⟨op, sat⟩ | bad
    · obtain ⟨_, o, leg, h, _, _⟩ := banked_entry run id ok sat
      exact .inl ⟨op, sat, o, leg, h, h.balance, room⟩
    · exact .inr bad
  · exact .inl ⟨eq, v.termsCommit.trans pin⟩

#assert_std_axioms fixed_accounting

end MaspLeg

namespace Pool5FlowClear
open PanZk.Zkvm.SemBookWP (Heap SpongeRel)

open PanZk.Zkvm.SemVmState PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.TransparentMachine (Child IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingSound (HidingVerified)
open PanZk.Zkvm.BankedSpendReceiver (Registered)
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.ShieldedFlowCompact (fromWire)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.GlobalNullifiers.Located (Edit)
open PanZk.Pool.SwapClear (Each)

set_option autoImplicit false

variable {mem : Heap} {P : Permutation} {H : Comp} {Q : Book.Asked} {f : Frame}
  {D : List Word} {dom : UInt8} {c : TransparentHiding.Circuit} {child : Child}

def FixedOrder (mem : Heap) (P : Permutation) (f : Frame) (D : List Word)
    (c : TransparentHiding.Circuit) (child : Child) (input : Bytes → TableWords) (r : SRec) : Prop :=
  let pub := receiptPub mem P f r
  let actual := fun S => IsProof child S ∧ HidingVerified c plan
    ((pub ++ receiptCtx P f r).map BitVec.toNat) S
  DescriptorClash mem D r ∨ ((∃ S, actual S) ∧ ∀ S, actual S →
    Canopy c S ∧ OpeningCount c S ∧
    let t := input (inputRoot c S)
    ((Opens c S t ∧ (PoolBanked.pool5SpendBanked 12).Sat pub (readTrace t) ∧
      Spent 12 (f.scope P).words f.terms.venue.words f.slot.toNat (readSpend mem r)
        (dgAt r.carry 14).words) ∨ FixedFault c S pub t))

set_option maxRecDepth 2000 in
theorem fixed_backed {b : Before} {args pre digest post : Dg} {rs : List SRec} {edits : List (Edit D50)}
    {l : Ladder} {idx : Nat} {paid : Option Nat} {r : Result} {epoch : ShieldedFlowAggregate.Epoch} {seq : Nat}
    {s pk : FlowCoeffs} {e : ShieldedFlowAggregate.Evidence} {old : List Waits}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (reg : Registered D c child) (runs : ∀ rec ∈ rs, BookSem spendBook mem (realSponge 12 dom) rec)
    (prior : b.pending = table f.market old)
    (ok : bankedReplay H P mem f b D args pre rs edits l idx paid epoch seq s pk e = some (digest, post, r))
    (input : Bytes → TableWords) :
    let ys := ({e with epoch} : ShieldedFlowAggregate.Evidence).submitted f.market l
    f.terms.commit H = args ∧ beforeView mem P f b = pre ∧ digest = Book.chain H (rs.flatMap (fields mem)) ∧
    ((∃ rec ∈ rs, OrderFailure mem P f D c child rec) ∨
      ShieldedFlowAggregate.Failure f.market l epoch.matrix s pk ys {e with epoch} ∨
      Clearance f.market l epoch.matrix s pk ys e.mask (rs.map (readSpend mem))
        12 (f.scope P).words f.slot.toNat old (b.reserve.1.toNat, b.reserve.2.toNat) r) ∧
    ∀ rec ∈ rs, FixedOrder mem P f D c child input rec := by
  obtain ⟨terms, before, hash, cover⟩ := banked_backed hs hp reg runs prior ok
  refine ⟨terms, before, hash, cover, ?_⟩
  intro rec h
  dsimp only [bankedReplay] at ok
  obtain ⟨⟨pins, _⟩, ok⟩ := guards_passed ok
  obtain ⟨_, _, _, _, statements, _⟩ := replayState_sound hs hp runs ok
  have same := statements rec h
  have pin := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pins rec h)).1
  rcases receipt_verified hs hp (runs rec h) same pin reg.desc reg.hc reg.wf reg.sh reg.len with
    coll | proof
  · exact .inl coll
  refine .inr ⟨proof, ?_⟩
  intro S actual
  have size := receipt_size mem P f rec
  obtain ⟨paths, counts, result⟩ := reg.fixed actual.2 size.1 size.2 (input (inputRoot c S))
  refine ⟨paths, counts, ?_⟩
  rcases result with ⟨op, sat⟩ | bad
  · exact .inl ⟨op, sat, receipt_spent same ⟨_, PoolBanked.pool5SpendBanked_sat 12 _ _ sat⟩⟩
  · exact .inr bad

set_option maxRecDepth 2000 in
theorem fixed_stage {H : Comp} {P : Permutation} {Q : Book.Asked} {mem : Heap} {dom : UInt8}
    {f : Frame} {b : Before} {D : List Word} {c : TransparentHiding.Circuit} {child : TransparentMachine.Child}
    {args pre digest post tx installed : Dg} {rs : List SRec} {edits : List (Edit D50)}
    {l : Ladder} {idx : Nat} {paid : Option Nat} {r : Result} {k : ShieldedFlowAggregate.Epoch}
    {number seq : Nat} {s pk : FlowCoeffs} {e : ShieldedFlowAggregate.Evidence}
    {S : Nat → Word} {nonce asset : Word} {old : List Waits}
    (hs : IsComp H Q (realSponge 12 dom)) (hp : IsPerm P (realSponge 12 dom))
    (runs : ∀ rec ∈ rs, BookSem spendBook mem (realSponge 12 dom) rec)
    (prior : b.pending = table f.market old)
    (ok : stage H P mem f b D c args pre rs edits l idx paid k installed number seq s pk e S tx nonce asset =
      some (child, digest, post, r)) (input : Bytes → TableWords) :
    let ys := ({e with epoch := k} : ShieldedFlowAggregate.Evidence).submitted f.market l
    k.number = number ∧ k.first ≤ seq ∧ seq < k.first + k.slots ∧
    dgS S (nameWords + (outsAt + 17)) = epochRef k ∧ installed = epochRef k ∧ installed ≠ Dg.zero ∧
    asset = f.terms.asset ∧ beforeView mem P f b = pre ∧ digest = Book.chain H (rs.flatMap (fields mem)) ∧
    Closing.Gains S pre post (f.terms.commit H) (BitVec.ofInt 64 r.movement.d0) (BitVec.ofInt 64 r.movement.d1) ∧
    Closing.Where S tx f.account f.inst nonce f.slot ∧
    (S (nameWords + (outsAt + 1))).toInt = r.movement.d0 ∧
    (S (nameWords + (outsAt + 2))).toInt = r.movement.d1 ∧
    ((∃ rec ∈ rs, OrderFailure mem P f D c child rec) ∨
      ShieldedFlowAggregate.Failure f.market l k.matrix s pk ys {e with epoch := k} ∨
      Clearance f.market l k.matrix s pk ys e.mask (rs.map (readSpend mem))
        12 (f.scope P).words f.slot.toNat old (b.reserve.1.toNat, b.reserve.2.toNat) r) ∧
    ∀ rec ∈ rs, FixedOrder mem P f D c child input rec := by
  unfold stage at ok
  obtain ⟨now, ok⟩ := guards_passed ok
  obtain ⟨n, lo, hi, _, _, nz, ref⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp now).2
  obtain ⟨cand, registered, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out, replay, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨stated, ok⟩ := guards_passed ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  have reg := BankedSpendReceiver.registered_of_register registered
  obtain ⟨_, before, digestEq, cover, each⟩ := fixed_backed hs hp reg runs prior replay input
  dsimp only [bankedReplay] at replay
  obtain ⟨_, state⟩ := guards_passed replay
  obtain ⟨a, gains, location, key, _, money, goods, _⟩ := closing_words hs hp runs state stated
  exact ⟨n, lo, hi, key.trans ref, ref, nz, a, before, digestEq, gains, location, money, goods, cover, each⟩

#assert_std_axioms fixed_backed fixed_stage

end Pool5FlowClear
end PanZk.Zkvm.SolanaSquared
