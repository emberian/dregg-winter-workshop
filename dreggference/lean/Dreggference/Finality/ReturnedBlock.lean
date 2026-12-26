-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.EthereumChain
import Dreggference.Finality.Scalar
import Solana.MarketAccount

/-!
# What a beacon update returns to the execution-header walker

`chain_heads::Step::check` starts with an enrolled committee root, without the full
Fulu bootstrap. Its persisted `Light` has no execution hash. The value it passes to
`Ethereum::prepare_follow` belongs to this update, including when learning a committee
from an older header. Each body and the attested state use their own slot's fork.
Only the signing domain uses the slot before the signature.

The input here is the decoded step, the network's configured forks and a trusted
committee for the held period. The quorum and all five inputs to `Scalar.observed64`
are computed from the step. As in `EthereumChain`, honest signing and the canonical
chain's SSZ layout are explicit assumptions. No wall clock is inferred.
-/

namespace Dreggference.Finality.ReturnedBlock
open Ssz EthereumChain
open Solana.MarketAccount (decodeEvmHeader evmKeccak evmBig EvmAncestry evmTopNumber)

set_option autoImplicit false

inductive Layout where
  | fulu
  | gloas
  deriving DecidableEq

def Layout.execution : Layout → Nat
  | .fulu => Ssz.execution * 32 + 12
  | .gloas => 2856

def Layout.finality : Layout → Nat
  | .fulu => Ssz.finality
  | .gloas => 735

def Layout.next : Layout → Nat
  | .fulu => nextCommittee
  | .gloas => 2946

/-- The three fields of `chain_heads::Beacon`. No payload is required in Gloas. -/
structure Opening where
  header : Header
  hash : Word
  path : List Word

def Opening.holds (o : Opening) (l : Layout) :=
  branch sha o.hash o.path l.execution o.header.body

def fulu (h : LightHeader) : Opening :=
  ⟨h.beacon, h.execution.blockHash, h.execution.blockPath sha ++ h.path⟩

/-- The full Fulu payload reader constructs exactly the branch used by the node. -/
theorem fulu_holds {h : LightHeader} (ok : h.checked sha) : (fulu h).holds .fulu = true :=
  compose (by decide) (by decide) (block_branch sha h.execution) ok

/-- A full-header step projects to the update's execution block regardless of advancement. -/
theorem fulu_returned {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {s t : State} {h : LightHeader} {u : Update} {c : Committee} (g : Good b s h)
    (st : Step agg n s u c t) :
    (b.final u.finalized.beacon ∧ (fulu u.finalized).holds .fulu = true ∧
      t.slot = max s.slot u.finSlot) ∨ Clash (stepSeen hon u c) := by
  rcases step_header_final hon g st with ⟨_, fin⟩ | col
  · refine .inl ⟨fin, fulu_holds st.finalized, ?_⟩
    rw [st.result]
    unfold EthereumChain.apply
    split <;> simp only <;> omega
  · exact .inr col

/-- A valid execution path cannot also validate at the other fork's index. -/
theorem layout_tooth (o : Opening) (a b : Layout) (ok : o.holds a = true)
    (changed : a ≠ b) : o.holds b ≠ true := by
  intro bad
  have len := ((branch_iff ..).mp ok).2.2.1.symm.trans ((branch_iff ..).mp bad).2.2.1
  have distinct : (Layout.execution .fulu).log2 ≠ (Layout.execution .gloas).log2 := by decide
  cases a <;> cases b
  · exact changed rfl
  · exact distinct len
  · exact distinct len.symm
  · exact changed rfl

structure Light where
  slot : UInt64
  committee : Word
  next : Option Word

structure Packet where
  keys : Committee
  att : Opening
  fin : Opening
  finality : List Word
  next : Option (Word × List Word)
  bits : Quorum.Bitmap
  signature : Bytes
  signedAt : UInt64

/-- Layout and signing domain are obtained from the enrolled configuration.
`forkSlot` names the start of the signing fork selected for this update. -/
structure Config where
  net : Network
  layout : UInt64 → Layout
  window : UInt64
  forkSlot : UInt64

def Packet.same (u : Packet) (s : Light) : Prop :=
  period u.signedAt.toNat = period s.slot.toNat

instance (u : Packet) (s : Light) : Decidable (u.same s) := by unfold Packet.same; infer_instance

def signerRoot (s : Light) (u : Packet) : Option Word :=
  if u.same s then some s.committee
  else if period u.signedAt.toNat = period s.slot.toNat + 1 then s.next else none

/-- Within a period an older or equal slot must supply a previously unknown next committee.
An already known next committee must agree with the supplied one. -/
def relevant (s : Light) (u : Packet) : Bool :=
  if u.same s then
    (decide (s.slot < u.fin.header.slot) || (s.next.isNone && u.next.isSome)) &&
    (match s.next, u.next with
     | some r, some (q, _) => r == q
     | _, _ => true)
  else true

def nextCheck (cfg : Config) (u : Packet) : Bool :=
  match u.next with
  | none => true
  | some (q, path) => branch sha q path (cfg.layout u.att.header.slot).next u.att.header.state

def aggregate (cfg : Config) (u : Packet) : Bool :=
  Dsig.Bls12381.blsVerify
    (sha (u.att.header.root sha) (cfg.net.domainFor u.signedAt.toNat)).toList
    (participants u.keys u.bits) u.signature

def bit (ok : Bool) : UInt8 := if ok then 1 else 0

def decision (cfg : Config) (s : Light) (u : Packet) : UInt8 :=
  let first := s.slot / 8192 * 8192
  let stage := if u.same s then bit u.next.isSome else 2
  let l := cfg.layout u.att.header.slot
  Scalar.observed64 cfg.window cfg.forkSlot first u.signedAt (if u.same s then first else s.slot)
    stage u.signedAt u.att.header.slot u.fin.header.slot (UInt64.ofNat (Quorum.count u.bits))
    1 (bit (u.fin.holds (cfg.layout u.fin.header.slot) &&
      branch sha (u.fin.header.root sha) u.finality l.finality u.att.header.state))
    (bit (u.att.holds l)) (bit (aggregate cfg u)) (bit (nextCheck cfg u))

def after (s : Light) (u : Packet) : Light :=
  let next := u.next.map Prod.fst
  if u.same s then
    ⟨if s.slot < u.fin.header.slot then u.fin.header.slot else s.slot, s.committee, s.next.or next⟩
  else ⟨u.fin.header.slot, u.keys.root sha, next⟩

def check (cfg : Config) (s : Light) (u : Packet) : Option (Light × Word) :=
  if signerRoot s u = some (u.keys.root sha) ∧ relevant s u = true ∧ decision cfg s u = 0 then
    some (after s u, u.fin.hash)
  else none

/-- The canonical chain supplies its own independently opened branches for each layout. -/
structure World (cfg : Config) extends BeaconCore where
  execution : Header → Word
  executionPath : Header → List Word
  finalityOpens : ∀ {h}, canonical h →
    final (finalOf h) ∧ branch sha ((finalOf h).root sha) (finalityPath h)
      (cfg.layout h.slot).finality h.state = true
  nextOpens : ∀ {h}, canonical h →
    branch sha ((committee (period h.slot.toNat + 1)).root sha) (nextPath h)
      (cfg.layout h.slot).next h.state = true
  executionOpens : ∀ {h}, final h →
    branch sha (execution h) (executionPath h) (cfg.layout h.slot).execution h.body = true

variable {cfg : Config} {b : World cfg} {s t : Light} {u : Packet} {returned : Word}

def Agrees (b : World cfg) (s : Light) : Prop :=
  s.committee = (b.committee (period s.slot.toNat)).root sha ∧
  ∀ q, s.next = some q → q = (b.committee (period s.slot.toNat + 1)).root sha

theorem enrolled (b : World cfg) (slot : UInt64) :
    Agrees b ⟨slot, (b.committee (period slot.toNat)).root sha, none⟩ :=
  ⟨rfl, fun _ h => by cases h⟩

/-- The checked output determines the *signing* committee, even on a rotation. -/
theorem signer_correct (agree : Agrees b s) (key : signerRoot s u = some (u.keys.root sha)) :
    u.keys.root sha = (b.committee (period u.signedAt.toNat)).root sha ∧
      (u.same s ∨ period u.signedAt.toNat = period s.slot.toNat + 1) := by
  unfold signerRoot at key
  split at key
  · next e =>
    refine ⟨?_, .inl e⟩
    rw [show period u.signedAt.toNat = _ from e, ← agree.1]
    exact (Option.some.inj key).symm
  · split at key
    · next _ e => exact ⟨by rw [e]; exact agree.2 _ key, .inr e⟩
    · cases key

private theorem bit_one (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> decide

theorem decision_facts (ok : decision cfg s u = 0) :
    period u.fin.header.slot.toNat = period u.signedAt.toNat ∧
    period u.att.header.slot.toNat = period u.signedAt.toNat ∧
    Quorum.quorum u.bits = true ∧
    u.fin.holds (cfg.layout u.fin.header.slot) = true ∧
    branch sha (u.fin.header.root sha) u.finality (cfg.layout u.att.header.slot).finality
      u.att.header.state = true ∧
    u.att.holds (cfg.layout u.att.header.slot) = true ∧
    aggregate cfg u = true ∧ nextCheck cfg u = true := by
  unfold decision at ok
  obtain ⟨ad, _, fin, att, sig, shape⟩ := (Scalar.observed64_eq_zero_iff ..).mp ok
  obtain ⟨_, _, ⟨_, ps, pa, pf⟩, quorum, _⟩ := ad
  have count : (UInt64.ofNat (Quorum.count u.bits)).toNat = Quorum.count u.bits := by
    apply UInt64.toNat_ofNat_of_lt'
    show Quorum.count u.bits < 2 ^ 64
    have := Quorum.count_bound u.bits
    omega
  rw [count, Scalar.quorum_range] at quorum
  exact ⟨pf.trans ps.symm, pa.trans ps.symm, (Quorum.quorum_iff _).2 quorum.1,
    (Bool.and_eq_true ..).mp ((bit_one _).mp fin) |>.1,
    (Bool.and_eq_true ..).mp ((bit_one _).mp fin) |>.2, (bit_one _).mp att,
    (bit_one _).mp sig, (bit_one _).mp shape⟩

/-- The older committee update cannot replace the store's slot or return a hash of its
choosing. It must actually install a first next committee. -/
theorem older_step (ok : check cfg s u = some (t, returned))
    (old : u.fin.header.slot.toNat < s.slot.toNat) :
    t.slot = s.slot ∧ t.committee = s.committee ∧ s.next = none ∧
    (∃ q path, u.next = some (q, path) ∧ t.next = some q) ∧ returned = u.fin.hash := by
  unfold check at ok
  split at ok
  · next accepted =>
    obtain ⟨key, useful, decided⟩ := accepted
    have same : u.same s := by
      by_cases bad : u.same s
      · exact bad
      have per := (decision_facts decided).1
      have le := period_mono (Nat.le_of_lt old)
      simp only [signerRoot, bad, ↓reduceIte] at key
      split at key
      · omega
      · cases key
    have notLater : ¬ s.slot < u.fin.header.slot := by rw [UInt64.lt_iff_toNat_lt]; omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    cases hn : s.next <;> cases hu : u.next <;>
      simp [relevant, same, hn, hu, notLater] at useful
    rename_i pair
    exact ⟨by simp [after, same, notLater], by simp [after, same], rfl,
      ⟨pair.1, pair.2, rfl, by simp [after, same, hn, hu]⟩, rfl⟩
  · cases ok

/-- Which blocks enter the two finality proofs, including the execution hash compared
against the independently opened body and the next committee if present. -/
def seen (hon : SignatureTrust bls cfg.net b.toBeaconCore) (u : Packet) : List Bytes :=
  let l := cfg.layout u.att.header.slot
  let k := (cfg.layout u.fin.header.slot).execution
  signatureBlocks hon u.att.header u.signedAt.toNat u.keys ++
    finalityBlocks b.toBeaconCore u.att.header u.fin.header u.finality l.finality ++
    (branchBlocks u.fin.hash k u.fin.path ++
      branchBlocks (b.execution u.fin.header) k (b.executionPath u.fin.header)) ++
    match u.next with
    | none => []
    | some (q, p) =>
        branchBlocks q l.next p ++
        branchBlocks ((b.committee (period u.att.header.slot.toNat + 1)).root sha)
          l.next (b.nextPath u.att.header)

private theorem next_correct (hon : SignatureTrust bls cfg.net b.toBeaconCore)
    (canon : b.canonical u.att.header) (ok : nextCheck cfg u = true)
    (apart : ¬ Clash (seen hon u)) :
    ∀ q, u.next.map Prod.fst = some q →
      q = (b.committee (period u.att.header.slot.toNat + 1)).root sha := by
  intro q hq
  obtain ⟨⟨r, path⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 hq
  rw [nextCheck, hr] at ok
  exact (sha_branch_binds ok (b.nextOpens canon)).resolve_right fun col =>
    apart (col.mono fun x hx => by simp only [seen, hr]; exact List.mem_append_right _ hx)

private theorem after_correct (agree : Agrees b s)
    (key : signerRoot s u = some (u.keys.root sha))
    (pf : period u.fin.header.slot.toNat = period u.signedAt.toNat)
    (pa : period u.att.header.slot.toNat = period u.signedAt.toNat)
    (nxt : ∀ q, u.next.map Prod.fst = some q →
      q = (b.committee (period u.att.header.slot.toNat + 1)).root sha) :
    Agrees b (after s u) ∧ (after s u).slot.toNat = max s.slot.toNat u.fin.header.slot.toNat := by
  obtain ⟨root, window⟩ := signer_correct agree key
  have slot : (after s u).slot.toNat = max s.slot.toNat u.fin.header.slot.toNat := by
    unfold after
    split
    · split
      · next later =>
        exact (Nat.max_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp later))).symm
      · next held =>
        rw [UInt64.lt_iff_toNat_lt] at held
        exact (Nat.max_eq_left (Nat.le_of_not_lt held)).symm
    · next notSame =>
      have rotation := window.resolve_left notSame
      have lt : s.slot.toNat < u.fin.header.slot.toNat := by
        apply Nat.lt_of_not_le
        intro back
        have := period_mono back
        omega
      exact (Nat.max_eq_right (Nat.le_of_lt lt)).symm
  have per : period (after s u).slot.toNat = period u.signedAt.toNat := by
    rw [slot]
    rcases Nat.le_total s.slot.toNat u.fin.header.slot.toNat with r | l
    · rw [Nat.max_eq_right r, pf]
    · rw [Nat.max_eq_left l]
      have := period_mono l
      unfold Packet.same at window
      omega
  refine ⟨⟨?_, ?_⟩, slot⟩
  · rw [per]
    unfold after
    split
    · next same => rw [show period u.signedAt.toNat = _ from same]; exact agree.1
    · exact root
  · intro q hq
    rw [per, ← pa]
    unfold after at hq
    split at hq
    · next same =>
      cases hs : s.next with
      | none =>
        rw [hs] at hq
        exact nxt q hq
      | some p =>
        rw [hs] at hq
        have eq : p = q := Option.some.inj hq
        rw [← eq, pa, show period u.signedAt.toNat = _ from same]
        exact agree.2 _ hs
    · exact nxt q hq

/-- A successful node step returns the canonical execution hash of *this* finalized
header. The persisted slot is the maximum of two slots and the committee invariant
is restored for another step. A collision alternative names only inputs used here. -/
theorem check_sound (hon : SignatureTrust bls cfg.net b.toBeaconCore) (agree : Agrees b s)
    (ok : check cfg s u = some (t, returned)) :
    (b.final u.fin.header ∧ returned = b.execution u.fin.header ∧ Agrees b t ∧
      t.slot.toNat = max s.slot.toNat u.fin.header.slot.toNat) ∨ Clash (seen hon u) := by
  by_cases col : Clash (seen hon u)
  · exact .inr col
  unfold check at ok
  split at ok
  · next accepted =>
    obtain ⟨key, _, decided⟩ := accepted
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    obtain ⟨pf, pa, quorum, body, path, _, sig, shape⟩ := decision_facts decided
    have canon := (signed_canonical hon (att := u.att.header) (sig := u.signature)
      (signer_correct agree key).1 quorum sig).resolve_right fun cl =>
        col (cl.mono fun x hx => by simp [seen, hx])
    have fin := (individual_finality (b := b.toBeaconCore) (att := u.att.header)
      path (b.finalityOpens canon)).resolve_right fun cl =>
        col (cl.mono fun x hx => by simp [seen, hx])
    have block := (sha_branch_binds body (b.executionOpens fin)).resolve_right fun cl =>
      col (cl.mono fun x hx => by
        simp only [seen]
        exact List.mem_append_left _ (List.mem_append_right _ hx))
    exact .inl ⟨fin, block, after_correct agree key pf pa (next_correct hon canon shape col)⟩
  · cases ok

/-! ## The optional execution-header walk of a beacon action -/

/-- One `Blocks::parse_chain` entry. Hashes and state roots use big-endian integers,
as in `Solana.MarketAccount`. -/
structure Entry where
  number : Nat
  hash : Nat
  state : Nat

abbrev Existing := Nat → Option (Nat × Nat)

/-- Empty input is the no-headers path. Each accepted nonempty suffix checks Keccak,
the same RLP bytes, consecutive numbers and compatibility with already stored blocks.
The decoder checks the 4096-byte bound and the two u64 fields. -/
def walk (existing : Existing) (pin : Nat) (child : Option Nat) : List Bytes → Option (List Entry)
  | [] => some []
  | raw :: rest =>
    (decodeEvmHeader raw).bind fun h =>
      if evmKeccak raw = pin ∧ (child = none ∨ child = some (h.number + 1)) ∧
          (existing h.number = none ∨ existing h.number = some (pin, h.stateRoot)) then
        (walk existing h.parent (some h.number) rest).map fun tail =>
          ⟨h.number, pin, h.stateRoot⟩ :: tail
      else none

variable {existing : Existing} {pin : Nat} {child : Option Nat} {headers : List Bytes}
  {entries : List Entry}

theorem walk_sound (ok : walk existing pin child headers = some entries) :
    entries.length = headers.length ∧
    ∀ e ∈ entries, (existing e.number = none ∨ existing e.number = some (e.hash, e.state)) ∧
      ∃ pre raw rest h top, headers = pre ++ raw :: rest ∧
        evmKeccak raw = e.hash ∧ decodeEvmHeader raw = some h ∧
        h.number = e.number ∧ h.stateRoot = e.state ∧
        evmTopNumber (pre ++ [raw]) = some top ∧ (child = none ∨ child = some (top + 1)) ∧
        EvmAncestry pin (pre ++ [raw]) e.number e.state := by
  induction headers generalizing pin child entries with
  | nil =>
    cases Option.some.inj ok
    exact ⟨rfl, fun _ mem => by cases mem⟩
  | cons raw rest ih =>
    obtain ⟨h, dec, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · next checked =>
      obtain ⟨hash, adjacent, consistent⟩ := checked
      obtain ⟨tail, walked, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, sound⟩ := ih walked
      refine ⟨by simp [len], ?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨consistent, [], raw, rest, h, h.number, rfl, hash, dec, rfl, rfl,
          by simp [evmTopNumber, dec], adjacent, .here hash dec rfl rfl⟩
      · obtain ⟨prior, pre, last, suffix, g, below, eq, a, d, n, r, top, adj, ancestry⟩ := sound e mem
        have edge := Option.some.inj (adj.resolve_left (by simp))
        exact ⟨prior, raw :: pre, last, suffix, g, h.number, congrArg (List.cons raw) eq, a, d, n, r,
          by simp [evmTopNumber, dec], adjacent, .parent hash dec ancestry top edge⟩
    · cases ok

/-- Changing the first execution header to one with a different hash invalidates
the entire walk, even if the replacement decodes and has the correct height. -/
theorem wrong_head {raw : Bytes} (changed : evmKeccak raw ≠ pin) :
    walk existing pin child (raw :: headers) = none := by
  rw [walk]
  cases decodeEvmHeader raw <;> simp [changed]

def prepare (cfg : Config) (s : Light) (u : Packet) (existing : Existing) (headers : List Bytes) :
    Option (Light × List Entry) :=
  if headers.length ≤ 256 then
    (check cfg s u).bind fun result =>
      (walk existing (evmBig result.2.toList) none headers).map fun entries => (result.1, entries)
  else none

/-- Every staged execution state root has an authenticated prefix from the update's
canonical execution block. There are exactly as many entries as supplied headers,
including the empty case, where only the committee store can advance. -/
theorem prepare_sound (hon : SignatureTrust bls cfg.net b.toBeaconCore) (agree : Agrees b s)
    (ok : prepare cfg s u existing headers = some (t, entries)) :
    (b.final u.fin.header ∧ Agrees b t ∧ t.slot.toNat = max s.slot.toNat u.fin.header.slot.toNat ∧
      entries.length = headers.length ∧ entries.length ≤ 256 ∧
      ∀ e ∈ entries, ∃ pre raw rest h, headers = pre ++ raw :: rest ∧
        evmKeccak raw = e.hash ∧ decodeEvmHeader raw = some h ∧
        h.number = e.number ∧ h.stateRoot = e.state ∧
        EvmAncestry (evmBig (b.execution u.fin.header).toList) (pre ++ [raw]) e.number e.state) ∨
      Clash (seen hon u) := by
  unfold prepare at ok
  split at ok
  · next limit =>
    obtain ⟨⟨out, head⟩, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨es, walked, eq⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rcases check_sound hon agree checked with ⟨fin, binding, good, slot⟩ | col
    · obtain ⟨len, all⟩ := walk_sound walked
      refine .inl ⟨fin, good, slot, len, len.symm ▸ limit, ?_⟩
      intro e mem
      obtain ⟨_, pre, raw, rest, h, _, eq, hash, dec, n, r, _, _, path⟩ := all e mem
      exact ⟨pre, raw, rest, h, eq, hash, dec, n, r, by rw [← binding]; exact path⟩
    · exact .inr col
  · cases ok

#assert_std_axioms fulu_holds fulu_returned layout_tooth enrolled signer_correct decision_facts
  older_step next_correct after_correct check_sound walk_sound wrong_head prepare_sound

end Dreggference.Finality.ReturnedBlock
