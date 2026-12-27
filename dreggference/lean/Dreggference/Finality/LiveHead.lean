-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.HeadBytes
import Dreggference.Finality.Program

/-!
Replay a trace of the native checkpoint writer, which is removed (see `HeadBytes`). Each publication records two complete
212-byte ETH_HEAD account data images, before and after the transaction.
Reconstruction starts at genesis, carries the *previous output* to the next
record, and requires the adapter to read the resulting execution pin.
The trace alone is not authentication. Use fixtureAgainst with an independent
anchor and opened tips. Address, ownership and SVM execution remain external.
-/
namespace Dreggference.Finality.LiveHead
open HeadBytes
set_option autoImplicit false

/-- Exactly the published payload. No synthetic committee or votes. -/
structure Tip where
  beacon : Nat
  slot : Nat
  block : Nat
  deriving DecidableEq, Repr

def Tip.install (t : Tip) (a : Head) : Head :=
  { a with beacon := t.beacon, slot := t.slot, block := t.block }

def payload (v : Vote) : Tip := ⟨v.beacon, v.finalized, v.block⟩

theorem payload_install (v : Vote) (a : Head) : (payload v).install a = a.install v := rfl

/-- Exact trace relation. In particular the repeated prior of a later
transaction must agree with the previous post-image at all 212 bytes. -/
inductive Path (w : Nat) : Bool → Head → List Tip → Bytes → Head → Prop where
  | nil {f a} : Path w f a [] [] a
  | cons {f a t ts rest z}
      (prior : Fits a) (next : Fits (t.install a))
      (later : a.slot < t.slot) (cutoff : t.slot < a.observed)
      (window : a.observed ≤ a.slot + w)
      (tail : Path w true (t.install a) ts rest z) :
      Path w f a (t :: ts) (encode f a ++ (encode true (t.install a) ++ rest)) z

/-- A slot-only necessary condition for publication. The full vote ordering
and period checks belong to the finality verifier. -/
def replay (w : Nat) (f : Bool) (a : Head) (ts : List Tip) (raw : Bytes) : Option Head :=
  match ts with
  | [] => if raw = [] then some a else none
  | t :: rest =>
    let b := t.install a
    let post := (raw.drop 212).take 212
    if decode (raw.take 212) = some (f,a) ∧
       decode post = some (true,b) ∧ readAdapter post = some (scope a,t.block) ∧
       a.slot < t.slot ∧ t.slot < a.observed ∧ a.observed ≤ a.slot + w then
      replay w true b rest (raw.drop 424)
    else none

private theorem split_frame (raw : Bytes) :
    raw = raw.take 212 ++ ((raw.drop 212).take 212 ++ raw.drop 424) := by
  rw [show raw.drop 424 = (raw.drop 212).drop 212 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]

private theorem take_head (f : Bool) (a : Head) (rest : Bytes) :
    (encode f a ++ rest).take 212 = encode f a := by
  rw [← encode_length f a, List.take_left]

private theorem drop_head (f : Bool) (a : Head) (rest : Bytes) :
    (encode f a ++ rest).drop 212 = rest := by
  rw [← encode_length f a, List.drop_left]

theorem replay_exact {w : Nat} {f : Bool} {a z : Head} {ts : List Tip} {raw : Bytes} :
    replay w f a ts raw = some z ↔ Path w f a ts raw z := by
  induction ts generalizing f a raw with
  | nil =>
    constructor
    · intro ok
      simp [replay] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .nil
    · intro p
      cases p
      simp [replay]
  | cons t ts ih =>
    constructor
    · rw [replay]
      intro ok
      dsimp only at ok
      split at ok
      · next guards =>
        obtain ⟨prior,post,_,later,cutoff,window⟩ := guards
        obtain ⟨pa,eq⟩ := decode_exact.mp prior
        obtain ⟨pb,eq'⟩ := decode_exact.mp post
        rw [split_frame raw,eq,eq']
        exact .cons pa pb later cutoff window (ih.mp ok)
      · contradiction
    · intro p
      cases p with
      | cons prior next later cutoff window tail =>
        rw [replay]
        simp only [show ∀ xs : Bytes, xs.drop 424 = (xs.drop 212).drop 212 by
                     intro xs; rw [List.drop_drop], drop_head, take_head]
        rw [ite_eq_left ⟨decode_encode f prior,decode_encode true next,readAdapter_encode true next,
          later,cutoff,window⟩]
        exact ih.mpr tail

theorem Path.conserved {w : Nat} {f : Bool} {a z : Head} {ts : List Tip} {raw : Bytes}
    (p : Path w f a ts raw z) :
    z.lane = a.lane ∧ z.observed = a.observed ∧ a.slot ≤ z.slot ∧
    raw.length = 424 * ts.length := by
  induction p with
  | nil => simp
  | @cons f a t ts rest z prior next later cutoff window tail ih =>
    obtain ⟨lane,seen,progress,size⟩ := ih
    refine ⟨lane,seen,Nat.le_trans (Nat.le_of_lt later) progress,?_⟩
    simp only [List.length_append,encode_length,size,List.length_cons,Nat.mul_succ]
    omega

/-- Splice the next real certificate into a replay. The recorded post-state
is exactly the checked writer's output, with exact adapter readback. -/
theorem replay_vote {w : Nat} {f : Bool} {a z : Head} {ts : List Tip} {raw : Bytes} {v : Vote}
    (ok : replay w f a (payload v :: ts) raw = some z) :
    raw.take 212 = encode f a ∧
    commit (raw.take 212) (be 32 v.block) (some v) = some ((raw.drop 212).take 212) ∧
    readAdapter ((raw.drop 212).take 212) = some (scope a,v.block) ∧
    replay w true (a.install v) ts (raw.drop 424) = some z := by
  cases replay_exact.mp ok with
  | cons prior next _ _ _ tail =>
    simp only [show ∀ xs : Bytes, xs.drop 424 = (xs.drop 212).drop 212 by
                 intro xs; rw [List.drop_drop], drop_head, take_head]
    exact ⟨trivial,commit_exact.mpr ⟨f,a,v,decode_encode f prior,rfl,next,rfl,rfl⟩,
      readAdapter_encode true next,replay_exact.mpr tail⟩

/-- Each published tip must come from a certificate valid against precisely
the preceding head. Different publications may use different committees.
It stands for the light-client verification of each publication against
its predecessor; Program.publish_sound gives one such step from
Program.Linked, whose `Faithful` bits the native receiver discharges.
The written trace alone cannot supply it. -/
def Certified (auth : Authority) (a : Head) : List Tip → Prop
  | [] => True
  | t :: ts => Step auth a (t.install a) ∧ Certified auth (t.install a) ts

theorem Path.extend {w : Nat} {auth : Authority} {f : Bool} {b a z : Head} {ts : List Tip}
    {raw : Bytes} (p : Path w f a ts raw z) (cert : Certified auth a ts)
    (prefixChain : Chain auth b a) : Chain auth b z := by
  induction p with
  | nil => exact prefixChain
  | cons _ _ _ _ _ _ ih =>
    rw [Certified] at cert
    exact ih cert.2 (.snoc prefixChain cert.1)

theorem Path.last {w : Nat} {f : Bool} {a z : Head} {ts : List Tip} {raw : Bytes}
    (p : Path w f a ts raw z) (nonempty : ts ≠ []) :
    Fits z ∧ raw.drop (raw.length - 212) = encode true z := by
  induction p with
  | nil => contradiction
  | @cons f a t ts rest z prior next later cutoff window tail ih =>
    cases ts with
    | nil =>
      cases tail
      exact ⟨next, by simp [encode_length]⟩
    | cons u us =>
      obtain ⟨fit,eq⟩ := ih (by simp)
      have len := tail.conserved.2.2.2
      simp only [List.length_cons,Nat.mul_succ] at len
      refine ⟨fit,?_⟩
      rw [List.length_append,List.length_append,encode_length,encode_length,
        show 212 + (212 + rest.length) - 212 = 212 + (212 + (rest.length - 212)) by omega,
        ← List.drop_drop, drop_head, ← List.drop_drop, drop_head, eq]

/-- Authenticated replay gives the adapter a pin at the actual final bytes,
with the same lane and time bound as the independently held anchor. -/
theorem replay_authenticated {w : Nat} {auth : Authority} {f : Bool} {a z : Head}
    {ts : List Tip} {raw : Bytes} (ok : replay w f a ts raw = some z)
    (nonempty : ts ≠ []) (cert : Certified auth a ts) :
    Chain auth a z ∧ z.lane = a.lane ∧ z.observed = a.observed ∧
    readAdapter (raw.drop (raw.length - 212)) = some (scope a,z.block) := by
  have p := replay_exact.mp ok
  obtain ⟨fit,eq⟩ := p.last nonempty
  obtain ⟨lane,seen,_⟩ := p.conserved
  refine ⟨p.extend cert (.refl a),lane,seen,?_⟩
  rw [eq,readAdapter_encode true fit]
  simp [scope,layout,lane]

/-- Derive the replay payloads from admissions, advancing the bootstrap
anchor after each publication. The byte trace supplies no certificate. -/
def certify (p : Fulu.Profile) (a : Head) : List Program.Input → Option (List Tip)
  | [] => some []
  | i :: rest => do
    let v ← Program.admit p a i
    let ts ← certify p (a.install v) rest
    return payload v :: ts

theorem certified_of_admissions {p : Fulu.Profile} {a : Head} {xs : List Program.Input}
    {ts : List Tip} (ok : certify p a xs = some ts) : Certified (Fulu.authority p) a ts := by
  induction xs generalizing a ts with
  | nil =>
    simp only [certify, Option.some.injEq] at ok
    subst ts
    exact True.intro
  | cons i rest ih =>
    simp only [certify, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨v, adm, tail, more, rfl⟩ := ok
    rw [Certified, payload_install]
    exact ⟨(Program.admit_sound adm).2, ih more⟩

/-- Require a nonempty publication trace and replay exactly the tips
obtained by the light client against the same anchor. -/
def replayChecked (p : Fulu.Profile) (f : Bool) (a : Head) (xs : List Program.Input)
    (raw : Bytes) : Option Head :=
  match certify p a xs with
  | some (t :: ts) => replay p.clock.window f a (t :: ts) raw
  | _ => none

theorem checked_chain {p : Fulu.Profile} {f : Bool} {a z : Head} {xs : List Program.Input}
    {raw : Bytes} (ok : replayChecked p f a xs raw = some z) :
    Chain (Fulu.authority p) a z ∧ z.lane = a.lane ∧ z.observed = a.observed ∧
    readAdapter (raw.drop (raw.length - 212)) = some (scope a,z.block) := by
  unfold replayChecked at ok
  split at ok
  · next t ts cert => exact replay_authenticated ok (by simp) (certified_of_admissions cert)
  · contradiction

#assert_std_axioms certified_of_admissions checked_chain

private def load (path : System.FilePath) : IO Bytes := do
  let data ← IO.FS.readBinFile path
  unless data.size > 0 && data.size % 424 == 0 do
    throw <| IO.userError s!"{path} expected complete prior/post pairs, got {data.size} bytes"
  return data.data.toList

private def check (w : Nat) (path : System.FilePath) (raw : Bytes) (initial : Head)
    (expected : List Tip) : IO Unit := do
  unless initial.block == 0 && expected.length * 424 == raw.length do
    throw <| IO.userError s!"{path} expected pending genesis and {expected.length} publications"
  let some z := replay w false initial expected raw
    | throw <| IO.userError s!"{path} ETH_HEAD replay or adapter mismatch"
  IO.println s!"{path} {expected.length} linked ETH_HEAD publications, slot {initial.slot} → {z.slot}, cutoff {z.observed}"

def fixtureAgainst (w : Nat) (path : System.FilePath) (initial : Head) (expected : List Tip) :
    IO Unit := do
  check w path (← load path) initial expected

/-- Structural check only, deriving the mutable payloads from the trace. -/
private def inspect (path : System.FilePath) (raw : Bytes) : IO (Head × List Tip) := do
  let some (false, initial) := decode (raw.take 212)
    | throw <| IO.userError s!"{path} missing pending genesis"
  let mut data := raw
  let mut tips := #[]
  for i in [:raw.length / 424] do
    let some (true,b) := decode ((data.drop 212).take 212)
      | throw <| IO.userError s!"{path} invalid post-image {i}"
    tips := tips.push (Tip.mk b.beacon b.slot b.block)
    data := data.drop 424
  return (initial,tips.toList)

def fixture (w : Nat) (path : System.FilePath) : IO Unit := do
  let raw ← load path
  let (initial, tips) ← inspect path raw
  check w path raw initial tips

private def repeated (n : Nat) (b : UInt8) := readBE (List.replicate n b)

/-- SDK test mainnet_attested_execution_is_not_a_finalized_checkpoint.
The bootstrap and observed cutoff match historical_mainnet(). -/
def mainnetAnchor : Head :=
  ⟨packLane ⟨repeated 32 8,1,repeated 20 9,repeated 32 10⟩
      0x4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95,
   0x173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44,
   15867904,0,15879380⟩

/-- SDK test second_update_must_open_the_published_beacon_root. The local
committee's beacon roots are taken from its trace. The two block targets,
slots, policy and independent cutoff are fixed by the test. -/
def succession (path : System.FilePath) : IO Unit := do
  let raw ← load path
  let (initial, [x,y]) ← inspect path raw
    | throw <| IO.userError s!"{path} expected two local updates"
  let lane := packLane ⟨repeated 32 1,31337,repeated 20 2,repeated 32 3⟩ (repeated 32 0x53)
  check 16384 path raw ⟨lane,initial.beacon,15867904,0,15867984⟩
    [⟨x.beacon,15867936,repeated 32 4⟩,⟨y.beacon,15867968,repeated 32 7⟩]

end Dreggference.Finality.LiveHead
