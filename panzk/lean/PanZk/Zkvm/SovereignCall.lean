-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.Run
import PanZk.Zkvm.SovereignReflex

/-!
# The receipts of an agent's calls

An agent names the service, request and reveal by digest and reserves money for one `Ask`. The current Rust receiver uses
`readOrigin` below. The application service authenticates both direction roots of its own session and the context. WitnessedCall checks
what they open to. The keeper receives one payment per offer, even if the service signs multiple sessions.

The earlier seat protocol remains a separate model for comparison. Of the 387 bytes that the
seats sign (`PqTlsn.Spec.Wire`), 32 are the session's `context`, which the prover fixes in its hello, before the session's keys are made. For an agent's call they are `askContext`: the Keccak-256 of the agent's account, the
number, the request's digest and the account of the keeper. The service sees nothing of it.

`reads` is what a receiver makes of what a keeper shows (`hand`): the number and the keeper in the clear, and the session, which the notary's keys, the certificates and the terms of the call are checked on outside this
file (`notary`). The current receiver rejects that wire format.

* `reads_hand`: a session made for a call, a number and a keeper is read as that.
* `a_session_is_of_one_call`: a session's signed statement is of one agent, one number, one request and one keeper, whatever is shown with it, or two different contexts are here with one Keccak-256.
* `a_session_pays_once`: so a session pays one keeper once.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign

open PanZk.Bushel.PqSmartWallet (Bytes le le_length le_inj)
open PanZk.Bushel.GuardedWallet (num num_lt)
open PqTlsn.Spec.Keccak (keccak256Sponge)
open PqTlsn.Spec
open PanZk.Bushel

set_option autoImplicit false

/-- The eight bytes of a word, and the fifty of a key. -/
def w (n : Nat) : Bytes := le 8 n
def key (k : BitVec 400) : Bytes := le 50 k.toNat

def askDomain : Bytes := Wire.ascii "solana-squared.agent-call/v1"

/-- What the context of a session for an agent's call is the hash of. -/
def askPreimage (me : Key) (ask : Ask) (request : Digest) (keeper : Key) : Bytes :=
  askDomain ++ (key me ++ (w ask.episode ++ (w ask.place ++ (key request ++ key keeper))))

/-- **The context of the session** in which `keeper` makes the call `request` that the agent at `me` has asked for under the number `ask`. -/
def askContext (me : Key) (ask : Ask) (request : Digest) (keeper : Key) : Bytes := keccak256Sponge (askPreimage me ask request keeper)

/-- A notarized session as a receiver has checked it: the call that it is of, by the digest of its terms; the statement that the seats signed; and the answer in words. -/
structure Session where
  request : Digest
  statement : Bytes
  words : List Nat

/-- What a keeper shows: the number, its own account, and the session. -/
def hand (ask : Ask) (keeper : Key) (session : Bytes) : Bytes := w ask.episode ++ (w ask.place ++ (key keeper ++ session))

/-- What the agent at `me` is told by it. -/
def reads (notary : Bytes → Option Session) (me : Key) (r : Bytes) : Option Answer :=
  if r.length < 66 then none
  else (notary (r.drop 66)).bind fun x => (Wire.parse x.statement).bind fun st =>
    let ask : Ask := ⟨num (r.take 8), num ((r.drop 8).take 8)⟩
    let keeper : Key := BitVec.ofNat 400 (num ((r.drop 16).take 50))
    if st.core.context = askContext me ask x.request keeper then some ⟨x.request, ask, keeper, x.words⟩ else none

theorem reads_some {notary : Bytes → Option Session} {me : Key} {r : Bytes} {a : Answer} (h : reads notary me r = some a) :
    ∃ x st, notary (r.drop 66) = some x ∧ Wire.parse x.statement = some st ∧ st.core.context = askContext me a.ask a.request a.keeper ∧ a.request = x.request ∧ a.words = x.words ∧
      a.ask.episode < 256 ^ 8 ∧ a.ask.place < 256 ^ 8 := by
  unfold reads at h
  split at h
  · cases h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨st, hs, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    have word : ∀ b : Bytes, num (b.take 8) < 256 ^ 8 := fun b => Nat.lt_of_lt_of_le (num_lt _) (Nat.pow_le_pow_right (by decide) (List.length_take_le ..))
    exact ⟨x, st, hx, hs, ok, rfl, rfl, word _, word _⟩
  · cases h

theorem num_le : ∀ k n, n < 256 ^ k → num (le k n) = n
  | 0, n, h => by simp at h; simp [le, num, h]
  | k + 1, n, h => by
    have ih := num_le k (n / 256) (by rw [Nat.pow_succ] at h; omega)
    have b : (UInt8.ofNat (n % 256)).toNat = n % 256 := by simp
    simp only [le, num, ih, b]; omega

theorem key_lt (k : BitVec 400) : k.toNat < 256 ^ 50 := Nat.lt_of_lt_of_eq k.isLt (Nat.pow_mul 2 8 50)

/-- **A session that was made for a call is read as that**: with its context, whoever shows it with its number and its keeper has the agent read the answer. -/
theorem reads_hand {notary : Bytes → Option Session} {me keeper : Key} {ask : Ask} {session : Bytes} {x : Session} {st : Wire.Statement} (hx : notary session = some x)
    (hs : Wire.parse x.statement = some st) (made : st.core.context = askContext me ask x.request keeper) (e : ask.episode < 256 ^ 8) (p : ask.place < 256 ^ 8) :
    reads notary me (hand ask keeper session) = some ⟨x.request, ask, keeper, x.words⟩ := by
  have l1 : (w ask.episode).length = 8 := le_length ..
  have l2 : (w ask.place).length = 8 := le_length ..
  have l3 : (key keeper).length = 50 := le_length ..
  have long : ¬ (hand ask keeper session).length < 66 := by simp only [hand, List.length_append, l1, l2, l3]; omega
  have d8 : (hand ask keeper session).drop 8 = w ask.place ++ (key keeper ++ session) := List.drop_left' l1
  have d16 : (hand ask keeper session).drop 16 = key keeper ++ session := by
    rw [show 16 = 8 + 8 from rfl, ← List.drop_drop, d8, List.drop_left' l2]
  have d66 : (hand ask keeper session).drop 66 = session := by
    rw [show 66 = 16 + 50 from rfl, ← List.drop_drop, d16, List.drop_left' l3]
  have n1 : num ((hand ask keeper session).take 8) = ask.episode := by rw [show (hand ask keeper session).take 8 = w ask.episode from List.take_left' l1]; exact num_le _ _ e
  have n2 : num (((hand ask keeper session).drop 8).take 8) = ask.place := by rw [d8, List.take_left' l2]; exact num_le _ _ p
  have n3 : BitVec.ofNat 400 (num (((hand ask keeper session).drop 16).take 50)) = keeper := by
    rw [d16, List.take_left' l3, show key keeper = le 50 keeper.toNat from rfl, num_le _ _ (key_lt keeper)]
    simp
  unfold reads
  rw [ite_eq_right long, d66, hx, Option.bind_some, hs, Option.bind_some, n1, n2, n3]
  exact ite_eq_left made

theorem key_inj {a b : BitVec 400} (h : key a = key b) : a = b :=
  BitVec.eq_of_toNat_eq (le_inj 50 _ _ (key_lt a) (key_lt b) h)

/-- No two calls have one preimage. -/
theorem askPreimage_inj {me me' : Key} {ask ask' : Ask} {q q' : Digest} {k k' : Key} (e : ask.episode < 256 ^ 8) (p : ask.place < 256 ^ 8) (e' : ask'.episode < 256 ^ 8) (p' : ask'.place < 256 ^ 8)
    (h : askPreimage me ask q k = askPreimage me' ask' q' k') : me = me' ∧ ask = ask' ∧ q = q' ∧ k = k' := by
  have len : ∀ x y, (le 50 x).length = (le 50 y).length := fun x y => by rw [le_length, le_length]
  have wlen : ∀ x y, (le 8 x).length = (le 8 y).length := fun x y => by rw [le_length, le_length]
  obtain ⟨h1, h⟩ := List.append_inj (List.append_cancel_left h) (len _ _)
  obtain ⟨h2, h⟩ := List.append_inj h (wlen _ _)
  obtain ⟨h3, h⟩ := List.append_inj h (wlen _ _)
  obtain ⟨h4, h5⟩ := List.append_inj h (len _ _)
  have ep := le_inj 8 _ _ e e' h2
  have pl := le_inj 8 _ _ p p' h3
  refine ⟨key_inj h1, ?_, key_inj h4, key_inj h5⟩
  cases ask; cases ask'; simp_all

/-- **A session is of one call.** Two receivers, for any two agents, who read one signed statement, with whatever number and keeper it was shown to each, read the same agent, number, request and keeper; or the two contexts'
preimages are different and have one Keccak-256. -/
theorem a_session_is_of_one_call {notary notary' : Bytes → Option Session} {me me' : Key} {r r' : Bytes} {a a' : Answer} {x x' : Session} (h : reads notary me r = some a) (h' : reads notary' me' r' = some a')
    (hx : notary (r.drop 66) = some x) (hx' : notary' (r'.drop 66) = some x') (same : x.statement = x'.statement) :
    (me = me' ∧ a.ask = a'.ask ∧ a.request = a'.request ∧ a.keeper = a'.keeper) ∨
      GuardedWallet.Broken keccak256Sponge [askPreimage me a.ask a.request a.keeper, askPreimage me' a'.ask a'.request a'.keeper] := by
  obtain ⟨y, st, hy, hs, c, _, _, e, p⟩ := reads_some h
  obtain ⟨y', st', hy', hs', c', _, _, e', p'⟩ := reads_some h'
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain rfl := Option.some.inj (hx'.symm.trans hy')
  rw [same] at hs
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  by_cases eq : askPreimage me a.ask a.request a.keeper = askPreimage me' a'.ask a'.request a'.keeper
  · exact .inl (askPreimage_inj e p e' p' eq)
  · exact .inr ⟨_, by simp, _, by simp, eq, c.symm.trans c'⟩

/-- **A session pays once.** After a keeper was paid for one, nothing that anybody makes of its signed statement pays again, in any later state, or Keccak-256 collides on the two contexts. -/
theorem a_session_pays_once {M : Type} {H : Host M} {T : Terms} {s t u : Agent M} {i j : Nat} {k l : Key} {notary : Bytes → Option Session} {me : Key} {r r' : Bytes} {a a' : Answer} {x x' : Session}
    (host : H.answers = reads notary me) (g : Good T s) (hr : reads notary me r = some a) (hr' : reads notary me r' = some a') (hx : notary (r.drop 66) = some x) (hx' : notary (r'.drop 66) = some x')
    (same : x.statement = x'.statement) (first : step H T i s (.fulfil k r) = some t) (run : Run H T t u) :
    step H T j u (.fulfil l r') = none ∨ GuardedWallet.Broken keccak256Sponge [askPreimage me a.ask a.request a.keeper, askPreimage me a'.ask a'.request a'.keeper] :=
  (a_session_is_of_one_call hr hr' hx hx' same).imp (fun one => a_call_is_paid_once g (by rw [host]; exact hr) (by rw [host]; exact hr') one.2.1.symm first run) id

/-! ## Origin authentication

The parser recovers the call terms, context, signed roots, signature, proof and
reveal from the bytes after the offer number and keeper. The request digest
identifies the origin key, template layout and JSON path. Both validators
consume exactly the same roots and request. Signature verification is a host
operation. The proof verifier checks the registered WitnessedCall program.
These are parameters here, with no claim that a TLS traffic secret alone
authenticates a server or that the signature is checked by the VM. -/

structure OriginReceipt where
  request : Digest
  context : Bytes
  reqRoot : BitVec 256
  respRoot : BitVec 256
  signature : Bytes
  proof : Bytes
  words : List Nat

structure OriginChecks where
  parse : Bytes → Option OriginReceipt
  signed : Digest → Bytes → BitVec 256 → BitVec 256 → Bytes → Bool
  proved : Digest → BitVec 256 → BitVec 256 → List Nat → Bytes → Bool

def readOrigin (v : OriginChecks) (me : Key) (r : Bytes) : Option Answer :=
  if r.length < 66 then none
  else (v.parse (r.drop 66)).bind fun x =>
    let ask : Ask := ⟨num (r.take 8), num ((r.drop 8).take 8)⟩
    let keeper : Key := BitVec.ofNat 400 (num ((r.drop 16).take 50))
    if x.context = askContext me ask x.request keeper ∧
      v.signed x.request x.context x.reqRoot x.respRoot x.signature = true ∧
      v.proved x.request x.reqRoot x.respRoot x.words x.proof = true
    then some ⟨x.request, ask, keeper, x.words⟩ else none

theorem readOrigin_some {v : OriginChecks} {me : Key} {r : Bytes} {a : Answer} (h : readOrigin v me r = some a) :
    ∃ x, v.parse (r.drop 66) = some x ∧ x.context = askContext me a.ask a.request a.keeper ∧
      v.signed a.request x.context x.reqRoot x.respRoot x.signature = true ∧
      v.proved a.request x.reqRoot x.respRoot a.words x.proof = true ∧
      a.ask.episode < 256 ^ 8 ∧ a.ask.place < 256 ^ 8 := by
  unfold readOrigin at h
  split at h
  · cases h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    have word : ∀ b : Bytes, num (b.take 8) < 256 ^ 8 := fun b =>
      Nat.lt_of_lt_of_le (num_lt _) (Nat.pow_le_pow_right (by decide) (List.length_take_le ..))
    exact ⟨x, hx, ok.1, ok.2.1, ok.2.2, word _, word _⟩
  · cases h

/-- Even a second valid proof and signature for this context cannot
collect a second payment, unless the two context preimages collide. -/
theorem origin_pays_once {M : Type} {H : Host M} {T : Terms} {s t u : Agent M} {i j : Nat} {k l : Key}
    {v : OriginChecks} {me : Key} {r r' : Bytes} {a a' : Answer} {x x' : OriginReceipt}
    (host : H.answers = readOrigin v me) (g : Good T s) (hr : readOrigin v me r = some a)
    (hr' : readOrigin v me r' = some a') (hx : v.parse (r.drop 66) = some x)
    (hx' : v.parse (r'.drop 66) = some x') (same : x.context = x'.context)
    (first : step H T i s (.fulfil k r) = some t) (run : Run H T t u) :
    step H T j u (.fulfil l r') = none ∨
      GuardedWallet.Broken keccak256Sponge [askPreimage me a.ask a.request a.keeper, askPreimage me a'.ask a'.request a'.keeper] := by
  obtain ⟨y, hy, c, _, _, e, p⟩ := readOrigin_some hr
  obtain ⟨y', hy', c', _, _, e', p'⟩ := readOrigin_some hr'
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  obtain rfl := Option.some.inj (hx'.symm.trans hy')
  by_cases eq : askPreimage me a.ask a.request a.keeper = askPreimage me a'.ask a'.request a'.keeper
  · have one := askPreimage_inj e p e' p' eq
    exact .inl (a_call_is_paid_once g (by rw [host]; exact hr) (by rw [host]; exact hr') one.2.1.symm first run)
  · exact .inr ⟨_, by simp, _, by simp, eq, c.symm.trans (same.trans c')⟩

#assert_std_axioms readOrigin_some origin_pays_once

namespace Kat

-- The first eight bytes of a context.
#guard num ((askContext me ⟨3, 1⟩ request keeper).take 8) == 16222958179319428218

/-- A statement that seats could sign, with this context. -/
def signed (context : Bytes) : Bytes :=
  let z := List.replicate 32 0
  Wire.encode (.shared ⟨⟨z, context, 1_765_000_000, 0x11ec, 0x1303, z, z, z, z, z, z, z⟩, 1, 0, 1, 1, 1, z, .relayed z⟩)
/-- A notary whose sessions are the statement and the answer's one word. -/
def seats (b : Bytes) : Option Session := some ⟨request, b.dropLast, [(b.getLast?.getD 0).toNat]⟩
def session (ask : Ask) (answer : UInt8) : Bytes := signed (askContext me ask request keeper) ++ [answer]

#guard reads seats me (hand ⟨3, 1⟩ keeper (session ⟨3, 1⟩ 5)) == some ⟨request, ⟨3, 1⟩, keeper, [5]⟩
-- The same session under another number, for another keeper, or shown to another agent.
#guard reads seats me (hand ⟨3, 2⟩ keeper (session ⟨3, 1⟩ 5)) == none
#guard reads seats me (hand ⟨3, 1⟩ bob (session ⟨3, 1⟩ 5)) == none
#guard reads seats bob (hand ⟨3, 1⟩ keeper (session ⟨3, 1⟩ 5)) == none

end Kat

#assert_std_axioms reads_some reads_hand askPreimage_inj a_session_is_of_one_call a_session_pays_once

end PanZk.Zkvm.SolanaSquared.Sovereign
