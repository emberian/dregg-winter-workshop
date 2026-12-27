import PanZk.WitnessedCall.Statement
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.Run` — a sealed run: witnessed calls in sequence

A *run* is what an agent did through its notarized boundary: witnessed calls `c₀ … cₙ₋₁`, each
with the relation of `Statement.lean` (`Holds`), in an order the notary's seats signed, with the
text an answer gave carried into later requests. A *call record* (`CallRecord`) is one entry: the
public instance of the call and the opening of its statement's `context`. The same record is the
receipt of an authorized tool call (`PanZk.ToolCall`, which defines what `auth` hashes).

## What chains calls

pqtlsn's statement signs a 32-byte `context` that the prover fixes in its hello, before key
generation. A call at position `index` of run `run` uses

    context = Keccak-256("witnessed-call/context/v1" ‖ run (32) ‖ index (8, LE) ‖ prev (32) ‖ auth (32))

where `prev` is the Keccak-256 of the previous call's signed statement (32 zero bytes at index 0)
and `auth` is the digest of what authorizes the call (32 zero bytes when the call needs none). A
statement of a relayed release signs its response commitment, so `prev` names the previous
exchange whole. A session cannot start before the statement its context names exists: the order is
the order in which the seats signed.

`chain_pins`: a statement sits at one position of one run and fixes every statement and
authorization before it, or the two chains show two different byte strings among the ones they
hash with one Keccak-256 (`Collision` names where). So a run cannot be reordered, have a call
taken out of its middle or its front, or reuse a call of another run.

What the chain does not give: that the run ended where the transcript ends (`chainedFrom_take`:
every prefix of a chain is a chain), or that no second chain grew from the same prefix. Both need
a party that keeps the run's head: the seat (it signs nothing about a run today), or a ledger.

## What carries text

A reveal `committedText arr each c` of call `s` and a hole committed to the same `c` in call `d`
(`CarryOk`). `carried_text`: for any witnesses of the two calls, the value in `d`'s hole is the
text of `s`'s answer, or the two openings of `c` (each a 32-byte salt and an escaped text) are two
different byte strings with one value commitment. The commitment is `valueCommit salt (esc text)` on both sides; a reveal of the form
`committed path c` commits a serialization (`ser v`, with the quotes of a string) and fills no
hole.

## The relation

`Transcript.SealedBy P t ws`: the chain, `Holds P` of every call under its witness, every carry.
`Transcript.Sealed` is its existential. The record's `auth` is opened by whoever defines it; this
file fixes only its place and length. -/

namespace PanZk.WitnessedCall.Run

open PanZk.WitnessedCall

set_option autoImplicit false

/-! ## 1. Bytes -/

theorem byteRange_ofU8 (b : List UInt8) : ByteRange (ofU8 b) := by
  intro x hx
  simp only [ofU8, List.mem_map] at hx
  obtain ⟨u, _, rfl⟩ := hx
  exact UInt8.toNat_lt u

theorem byteRange_append {a b : Bytes} (ha : ByteRange a) (hb : ByteRange b) : ByteRange (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem byteRange_ascii (s : String) : ByteRange (ascii s) := byteRange_ofU8 s.toUTF8.toList

theorem ofU8_inj : ∀ {a b : List UInt8}, ofU8 a = ofU8 b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ofU8] at h
  | _ :: _, [], h => by simp [ofU8] at h
  | x :: a, y :: b, h => by
    simp only [ofU8, List.map_cons, List.cons.injEq] at h
    rw [UInt8.toNat.inj h.1, ofU8_inj (a := a) (b := b) h.2]

theorem toU8_inj : ∀ {a b : Bytes}, ByteRange a → ByteRange b → toU8 a = toU8 b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [toU8] at h
  | _ :: _, [], _, _, h => by simp [toU8] at h
  | x :: a, y :: b, ha, hb, h => by
    simp only [toU8, List.map_cons, List.cons.injEq] at h
    have hx : x < 256 := ha x List.mem_cons_self
    have hy : y < 256 := hb y List.mem_cons_self
    have hxy : x = y := by
      have e := congrArg UInt8.toNat h.1
      rwa [PqTlsn.Spec.Wire.toNat_ofNat_small x hx, PqTlsn.Spec.Wire.toNat_ofNat_small y hy] at e
    rw [hxy, toU8_inj (a := a) (b := b) (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) h.2]

theorem toU8_append (a b : Bytes) : toU8 (a ++ b) = toU8 a ++ toU8 b := by simp [toU8]

theorem toU8_length (a : Bytes) : (toU8 a).length = a.length := by simp [toU8]

theorem byteRange_escByte (b : Nat) (hb : b < 256) : ByteRange (escByte b) := by
  by_cases hs : b < 93
  · have key : ∀ c < 93, ∀ y ∈ escByte c, y < 256 := by decide
    exact key b hs
  · have he : escByte b = [b] := by
      unfold escByte
      simp only [show b ≠ 34 by omega, show b ≠ 92 by omega, show b ≠ 8 by omega, show b ≠ 9 by omega,
        show b ≠ 10 by omega, show b ≠ 12 by omega, show b ≠ 13 by omega, show ¬ b < 32 by omega, ite_false]
    rw [he]
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact hb

/-- Escaping keeps bytes bytes. -/
theorem byteRange_esc (s : Bytes) (h : ByteRange s) : ByteRange (esc s) := by
  intro y hy
  simp only [esc, List.mem_flatMap] at hy
  obtain ⟨b, hb, hy⟩ := hy
  exact byteRange_escByte b (h b hb) y hy

private theorem leBytes_len (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

private theorem leBytes_range (k n : Nat) : ByteRange (leBytes k n) := by
  induction k generalizing n with
  | zero => intro x hx; simp [leBytes] at hx
  | succ k ih =>
    intro x hx
    simp only [leBytes, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ x hx

private theorem leNat_leBytes' (k n : Nat) : leNat (leBytes k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [leBytes, leNat, Nat.mod_one]
  | succ k ih =>
    simp only [leBytes, leNat, List.foldr_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

private theorem leBytes8_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : leBytes 8 a = leBytes 8 b) :
    a = b := by
  have e := congrArg leNat h
  rw [leNat_leBytes', leNat_leBytes'] at e
  have h8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rw [h8, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact e

/-! ## 2. Names and contexts -/

/-- Keccak-256 as pqtlsn's statements and digests hash (`PqTlsn.Spec.Keccak.keccak256Sponge`), on
bytes. -/
def keccak (b : Bytes) : Bytes := ofU8 (PqTlsn.Spec.Keccak.keccak256Sponge (toU8 b))

/-- A call's name: the Keccak-256 of the bytes its notary signed (`PqTlsn.Spec.Wire.digest` of the
statement they encode). -/
def callDigest (statement : Bytes) : Bytes := keccak statement

/-- The domain of a run's contexts. -/
def contextDomain : Bytes := ascii "witnessed-call/context/v1"

/-- Thirty-two zero bytes: `prev` of a run's first call, `auth` of a call that needs none. -/
def zero32 : Bytes := List.replicate 32 0

/-- What a call's context hashes: the domain, the run's identifier (32 bytes), the call's position
(8 bytes, little-endian), the previous call's name (32 bytes) and the authorization digest (32
bytes). -/
def contextPreimage (run : Bytes) (index : Nat) (prev auth : Bytes) : Bytes :=
  contextDomain ++ (run ++ (leBytes 8 index ++ (prev ++ auth)))

/-- **The context of the call at `index` of run `run`**, after the call named `prev`, authorized
by what `auth` digests. -/
def context (run : Bytes) (index : Nat) (prev auth : Bytes) : Bytes :=
  keccak (contextPreimage run index prev auth)

/-- The context a signed statement carries (its bytes 50 to 82), when the bytes are a statement
(`PqTlsn.Spec.Wire.parse`). -/
def statementContext (statement : Bytes) : Option Bytes :=
  (PqTlsn.Spec.Wire.parse (toU8 statement)).map fun s => ofU8 s.core.context

/-! ## 3. Call records and the chain -/

/-- **A call record**: the public instance of a witnessed call and the authorization digest its
context opens to. The run, the position and the previous call's name are those of the record's
place in its run. -/
structure CallRecord where
  inst : CallInstance
  /-- The digest of what authorizes the call (32 bytes; `zero32` when it needs none). -/
  auth : Bytes

/-- What the chain fixes of a record: the signed statement and the authorization digest. The
template, the form and the reveals are claims about that statement's session, established call by
call (`Holds`). -/
def CallRecord.key (c : CallRecord) : Bytes × Bytes := (c.inst.statement, c.auth)

/-- The record `c` stands at position `index` of run `run` after the call named `prev`: its
statement's context is the run's context for that place. -/
def Linked (run : Bytes) (index : Nat) (prev : Bytes) (c : CallRecord) : Prop :=
  ByteRange c.inst.statement ∧ ByteRange c.auth ∧ c.auth.length = 32 ∧
    statementContext c.inst.statement = some (context run index prev c.auth)

/-- The records `cs` stand at positions `index, index + 1, …` of run `run`, the first after the
call named `prev`, each after the one before it. -/
def ChainedFrom (run : Bytes) : Nat → Bytes → List CallRecord → Prop
  | _, _, [] => True
  | i, prev, c :: rest => Linked run i prev c ∧ ChainedFrom run (i + 1) (callDigest c.inst.statement) rest

/-- The name the call at position `j` follows: `prev` at position 0, the name of the call before
it otherwise. -/
def prevAt (prev : Bytes) (cs : List CallRecord) : Nat → Bytes
  | 0 => prev
  | j + 1 => (cs[j]?.map fun c => callDigest c.inst.statement).getD []

theorem chainedFrom_get {run : Bytes} : ∀ {cs : List CallRecord} {i : Nat} {prev : Bytes},
    ChainedFrom run i prev cs → ∀ (j : Nat) (c : CallRecord), cs[j]? = some c →
      Linked run (i + j) (prevAt prev cs j) c
  | [], _, _, _, j, c, hc => by simp at hc
  | c0 :: rest, i, prev, h, 0, c, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact h.1
  | c0 :: rest, i, prev, h, j + 1, c, hc => by
    simp only [List.getElem?_cons_succ] at hc
    have ih := chainedFrom_get h.2 j c hc
    have hp : prevAt prev (c0 :: rest) (j + 1) = prevAt (callDigest c0.inst.statement) rest j := by
      cases j with
      | zero => simp [prevAt]
      | succ j => simp [prevAt]
    rw [hp, show i + (j + 1) = i + 1 + j by omega]
    exact ih

/-- **A prefix of a chain is a chain.** The chain alone does not say a run ended where a
transcript of it ends. -/
theorem chainedFrom_take {run : Bytes} : ∀ {cs : List CallRecord} {i : Nat} {prev : Bytes} (n : Nat),
    ChainedFrom run i prev cs → ChainedFrom run i prev (cs.take n)
  | [], _, _, n, _ => by simp [ChainedFrom]
  | _ :: _, _, _, 0, _ => by simp [ChainedFrom]
  | c :: rest, i, prev, n + 1, h => by
    rw [List.take_succ_cons]
    exact ⟨h.1, chainedFrom_take n h.2⟩

/-! ## 4. A statement fixes its place and everything before it -/

/-- A byte string the chain of `cs` in run `run` hashes: a call's signed statement (hashed for
its name) or a call's context preimage. -/
def Hashed (run : Bytes) (cs : List CallRecord) (x : Bytes) : Prop :=
  ∃ j c, cs[j]? = some c ∧
    (x = c.inst.statement ∨ x = contextPreimage run j (prevAt zero32 cs j) c.auth)

/-- Two different byte strings, one hashed by each chain, with one Keccak-256. -/
def Collision (run : Bytes) (cs : List CallRecord) (run' : Bytes) (cs' : List CallRecord) : Prop :=
  ∃ x y, Hashed run cs x ∧ Hashed run' cs' y ∧ toU8 x ≠ toU8 y ∧
    PqTlsn.Spec.Keccak.keccak256Sponge (toU8 x) = PqTlsn.Spec.Keccak.keccak256Sponge (toU8 y)

private theorem keccak_inj {run run' : Bytes} {cs cs' : List CallRecord}
    (hno : ¬ Collision run cs run' cs') {x y : Bytes} (hx : Hashed run cs x) (hy : Hashed run' cs' y)
    (hbx : ByteRange x) (hby : ByteRange y) (h : keccak x = keccak y) : x = y := by
  apply toU8_inj hbx hby
  apply Classical.byContradiction
  intro hne
  exact hno ⟨x, y, hx, hy, hne, ofU8_inj h⟩

private theorem byteRange_zero32 : ByteRange zero32 := by
  intro x hx
  simp only [zero32, List.mem_replicate] at hx
  omega

private theorem byteRange_prevAt (prev : Bytes) (hp : ByteRange prev) (cs : List CallRecord) (j : Nat) :
    ByteRange (prevAt prev cs j) := by
  cases j with
  | zero => exact hp
  | succ j =>
    cases h : cs[j]? with
    | none => intro x hx; simp [prevAt, h] at hx
    | some c =>
      simp only [prevAt, h, Option.map_some, Option.getD_some]
      exact byteRange_ofU8 _

private theorem byteRange_preimage {run prev auth : Bytes} (index : Nat) (hr : ByteRange run)
    (hp : ByteRange prev) (ha : ByteRange auth) : ByteRange (contextPreimage run index prev auth) :=
  byteRange_append (byteRange_ascii _)
    (byteRange_append hr (byteRange_append (leBytes_range 8 index) (byteRange_append hp ha)))

private theorem take_succ_key {cs : List CallRecord} {j : Nat} {c : CallRecord} (hc : cs[j]? = some c) :
    (cs.take (j + 1)).map CallRecord.key = (cs.take j).map CallRecord.key ++ [c.key] := by
  rw [List.take_add_one, hc]
  simp

/-- Two records with one statement, each in a chain from position 0: the same position, the same
run, the same previous name and the same authorization digest, when the chains hash no two
different strings to one value. -/
private theorem link_eq {run run' : Bytes} {cs cs' : List CallRecord}
    (hr : run.length = 32) (hrb : ByteRange run) (hr' : run'.length = 32) (hrb' : ByteRange run')
    (hn : cs.length < 2 ^ 64) (hn' : cs'.length < 2 ^ 64)
    (h : ChainedFrom run 0 zero32 cs) (h' : ChainedFrom run' 0 zero32 cs')
    (hno : ¬ Collision run cs run' cs') {j j' : Nat} {c c' : CallRecord}
    (hc : cs[j]? = some c) (hc' : cs'[j']? = some c') (hst : c.inst.statement = c'.inst.statement) :
    j = j' ∧ run = run' ∧ prevAt zero32 cs j = prevAt zero32 cs' j' ∧ c.auth = c'.auth := by
  have hl := chainedFrom_get h j c hc
  have hl' := chainedFrom_get h' j' c' hc'
  rw [Nat.zero_add] at hl hl'
  obtain ⟨_, hab, hal, hctx⟩ := hl
  obtain ⟨_, hab', hal', hctx'⟩ := hl'
  rw [hst, hctx'] at hctx
  have hk : keccak (contextPreimage run j (prevAt zero32 cs j) c.auth) =
      keccak (contextPreimage run' j' (prevAt zero32 cs' j') c'.auth) := (Option.some.inj hctx).symm
  have hjlt : j < cs.length := (List.getElem?_eq_some_iff.mp hc).1
  have hjlt' : j' < cs'.length := (List.getElem?_eq_some_iff.mp hc').1
  have hpre := keccak_inj hno ⟨j, c, hc, Or.inr rfl⟩ ⟨j', c', hc', Or.inr rfl⟩
    (byteRange_preimage j hrb (byteRange_prevAt _ byteRange_zero32 cs j) hab)
    (byteRange_preimage j' hrb' (byteRange_prevAt _ byteRange_zero32 cs' j') hab') hk
  unfold contextPreimage at hpre
  have h1 := List.append_cancel_left hpre
  obtain ⟨hrun, h2⟩ := List.append_inj h1 (hr.trans hr'.symm)
  obtain ⟨hidx, h3⟩ := List.append_inj h2 (by rw [leBytes_len, leBytes_len])
  obtain ⟨hprev, hauth⟩ := List.append_inj' h3 (hal.trans hal'.symm)
  exact ⟨leBytes8_inj (by omega) (by omega) hidx, hrun, hprev, hauth⟩

private theorem pins_of_no_collision {run run' : Bytes} {cs cs' : List CallRecord}
    (hr : run.length = 32) (hrb : ByteRange run) (hr' : run'.length = 32) (hrb' : ByteRange run')
    (hn : cs.length < 2 ^ 64) (hn' : cs'.length < 2 ^ 64)
    (h : ChainedFrom run 0 zero32 cs) (h' : ChainedFrom run' 0 zero32 cs')
    (hno : ¬ Collision run cs run' cs') :
    ∀ (j j' : Nat) (c c' : CallRecord), cs[j]? = some c → cs'[j']? = some c' →
      c.inst.statement = c'.inst.statement →
      j = j' ∧ run = run' ∧
        (cs.take (j + 1)).map CallRecord.key = (cs'.take (j' + 1)).map CallRecord.key := by
  intro j
  induction j with
  | zero =>
    intro j' c c' hc hc' hst
    obtain ⟨hjj, hrun, _, hauth⟩ := link_eq hr hrb hr' hrb' hn hn' h h' hno hc hc' hst
    subst hjj
    refine ⟨rfl, hrun, ?_⟩
    rw [take_succ_key hc, take_succ_key hc']
    simp [CallRecord.key, hst, hauth]
  | succ j ih =>
    intro j' c c' hc hc' hst
    obtain ⟨hjj, hrun, hprev, hauth⟩ := link_eq hr hrb hr' hrb' hn hn' h h' hno hc hc' hst
    subst hjj
    have hjlt : j + 1 < cs.length := (List.getElem?_eq_some_iff.mp hc).1
    have hjlt' : j + 1 < cs'.length := (List.getElem?_eq_some_iff.mp hc').1
    have hc0 : cs[j]? = some (cs[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hc0' : cs'[j]? = some (cs'[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [prevAt, hc0, hc0', Option.map_some, Option.getD_some] at hprev
    have hb0 := (chainedFrom_get h j _ hc0).1
    have hb0' := (chainedFrom_get h' j _ hc0').1
    have hst0 := keccak_inj hno ⟨j, _, hc0, Or.inl rfl⟩ ⟨j, _, hc0', Or.inl rfl⟩ hb0 hb0' hprev
    obtain ⟨_, _, htake⟩ := ih j _ _ hc0 hc0' hst0
    refine ⟨rfl, hrun, ?_⟩
    rw [take_succ_key hc, take_succ_key hc', htake]
    simp [CallRecord.key, hst, hauth]

/-! ## 5. Carried text -/

/-- One carry of a run: the text reveal `reveal` of call `src` commits is the value of hole `hole`
of the later call `dst`. -/
structure Carry where
  src : Nat
  reveal : Nat
  dst : Nat
  hole : Nat

/-- The carry `k` is written in the records: call `src`, earlier than `dst`, has at `reveal` a
`committedText` reveal whose commitment is the one hole `hole` of call `dst`'s template is
committed to. -/
def CarryOk (cs : List CallRecord) (k : Carry) : Prop :=
  k.src < k.dst ∧ ∃ (s d : CallRecord) (arr each : List PathSeg) (c : Bytes),
    cs[k.src]? = some s ∧ cs[k.dst]? = some d ∧
    s.inst.reveals[k.reveal]? = some (.committedText arr each c) ∧
    Piece.hole k.hole ∈ d.inst.template.body.skel ∧ d.inst.template.holes k.hole = .committed c

/-- **A committed answer is the value of the hole committed to it.** For witnesses of two calls,
the first with a `committedText` reveal to `c` and the second with a hole committed to `c`: the
text of the first call's answer (the strings `each` leads to in the elements of the array at
`arr` of its response document, concatenated) is the second call's hole value, or the two
committed messages (each salt, 32 bytes, followed by the escaped text) are different byte strings
with one value commitment. -/
theorem carried_text (P : Primitives) (s d : CallInstance) (ws wd : CallWitness)
    (hs : Holds P s ws) (hd : Holds P d wd) (reveal hole : Nat) (arr each : List PathSeg) (c : Bytes)
    (hr : s.reveals[reveal]? = some (.committedText arr each c))
    (hh : Piece.hole hole ∈ d.template.body.skel) (hv : d.template.holes hole = .committed c) :
    ∃ plain resp doc xs,
      appStream P true ws.sats 0 ws.responseRecords = some plain ∧ readResponse plain = some resp ∧
      responseView s.form resp.body = some doc ∧ doc.at? arr = some (.arr xs) ∧
      (wd.holeValues hole = xs.textAt each ∨
        (toU8 (ws.revealSalts reveal ++ esc (xs.textAt each)) ≠
            toU8 (wd.holeSalts hole ++ esc (wd.holeValues hole)) ∧
          P.valueCommit (ws.revealSalts reveal) (esc (xs.textAt each)) =
            P.valueCommit (wd.holeSalts hole) (esc (wd.holeValues hole)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, plain, resp, doc, hplain, hresp, _, hview, hrev⟩ := hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hholes, _⟩ := hd
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hr
  have hk := hrev reveal hlt
  rw [List.get_eq_getElem, hget] at hk
  obtain ⟨xs, hxs, _, hbx, hsl, hc⟩ := hk
  have hd' := hholes hole hh
  rw [hv] at hd'
  obtain ⟨_, hby, hsl', hc'⟩ := hd'
  refine ⟨plain, resp, doc, xs, hplain, hresp, hview, hxs, ?_⟩
  by_cases he : wd.holeValues hole = xs.textAt each
  · exact Or.inl he
  · refine Or.inr ⟨fun h => he ?_, hc.trans hc'.symm⟩
    rw [toU8_append, toU8_append] at h
    obtain ⟨_, ht⟩ := List.append_inj h (by rw [toU8_length, toU8_length, hsl, hsl'])
    exact (esc_injective (toU8_inj (byteRange_esc _ hbx) (byteRange_esc _ hby) ht)).symm

/-! ## 6. The transcript -/

/-- **A transcript**: the run's identifier (32 bytes, chosen before the first call), its call
records in order, and the carries between them. -/
structure Transcript where
  id : Bytes
  calls : List CallRecord
  carries : List Carry

/-- The transcript's calls are chained from position 0 of its run. -/
def Transcript.Chained (t : Transcript) : Prop :=
  t.id.length = 32 ∧ ByteRange t.id ∧ t.calls.length < 2 ^ 64 ∧ ChainedFrom t.id 0 zero32 t.calls

/-- **The sealed-run relation, with its witnesses.** The calls are chained, call `j` satisfies the
witnessed-call relation under `ws[j]`, and every carry is written in the records. -/
def Transcript.SealedBy (P : Primitives) (t : Transcript) (ws : List CallWitness) : Prop :=
  t.Chained ∧ ws.length = t.calls.length ∧
    (∀ (j : Nat) (c : CallRecord) (w : CallWitness), t.calls[j]? = some c → ws[j]? = some w → Holds P c.inst w) ∧
    ∀ k ∈ t.carries, CarryOk t.calls k

/-- A transcript is sealed when some witnesses seal it. -/
def Transcript.Sealed (P : Primitives) (t : Transcript) : Prop := ∃ ws, t.SealedBy P ws

/-- **A statement sits at one place of one run and fixes what came before it.** For two chained
transcripts and a statement that both hold, at `j` in one and `j'` in the other: the positions
are equal, the runs are one run, and the statements and authorization digests of the calls up to
that position are the same in both; or the two chains hash two different byte strings (a
statement or a context preimage of each, `Hashed`) to one Keccak-256. With `t = t'`: no statement
stands at two positions of a run. -/
theorem chain_pins (t t' : Transcript) (h : t.Chained) (h' : t'.Chained) (j j' : Nat) (c c' : CallRecord)
    (hc : t.calls[j]? = some c) (hc' : t'.calls[j']? = some c')
    (hst : c.inst.statement = c'.inst.statement) :
    (j = j' ∧ t.id = t'.id ∧
        (t.calls.take (j + 1)).map CallRecord.key = (t'.calls.take (j' + 1)).map CallRecord.key) ∨
      Collision t.id t.calls t'.id t'.calls := by
  by_cases hno : Collision t.id t.calls t'.id t'.calls
  · exact Or.inr hno
  · exact Or.inl (pins_of_no_collision h.1 h.2.1 h'.1 h'.2.1 h.2.2.1 h'.2.2.1 h.2.2.2 h'.2.2.2 hno j j' c c' hc hc' hst)

/-- **The head fixes the run.** Two chained transcripts whose last calls have one statement are
the same run with the same statements and authorization digests in the same order, or their
chains hash two different byte strings to one Keccak-256. -/
theorem head_pins (t t' : Transcript) (h : t.Chained) (h' : t'.Chained) (c c' : CallRecord)
    (hl : t.calls.getLast? = some c) (hl' : t'.calls.getLast? = some c')
    (hst : c.inst.statement = c'.inst.statement) :
    (t.id = t'.id ∧ t.calls.map CallRecord.key = t'.calls.map CallRecord.key) ∨
      Collision t.id t.calls t'.id t'.calls := by
  rw [List.getLast?_eq_getElem?] at hl hl'
  have hlt := (List.getElem?_eq_some_iff.mp hl).1
  have hlt' := (List.getElem?_eq_some_iff.mp hl').1
  rcases chain_pins t t' h h' _ _ c c' hl hl' hst with ⟨_, hid, htake⟩ | hcol
  · refine Or.inl ⟨hid, ?_⟩
    rw [show t.calls.length - 1 + 1 = t.calls.length by omega,
      show t'.calls.length - 1 + 1 = t'.calls.length by omega, List.take_length, List.take_length] at htake
    exact htake
  · exact Or.inr hcol

/-- **Every carry of a sealed run carries the answer.** For a transcript sealed by `ws` and a
carry of it: the witnesses of its two calls exist, and the destination's hole value is the text of
the source's answer, or the two committed messages are different byte strings with one value
commitment (`carried_text`). -/
theorem sealed_carry (P : Primitives) (t : Transcript) (ws : List CallWitness) (h : t.SealedBy P ws)
    (k : Carry) (hk : k ∈ t.carries) :
    ∃ (s d : CallRecord) (w v : CallWitness) (arr each : List PathSeg) (xs : JList) (doc : JVal),
      t.calls[k.src]? = some s ∧ t.calls[k.dst]? = some d ∧ ws[k.src]? = some w ∧ ws[k.dst]? = some v ∧
      doc.at? arr = some (.arr xs) ∧
      (v.holeValues k.hole = xs.textAt each ∨
        (toU8 (w.revealSalts k.reveal ++ esc (xs.textAt each)) ≠
            toU8 (v.holeSalts k.hole ++ esc (v.holeValues k.hole)) ∧
          P.valueCommit (w.revealSalts k.reveal) (esc (xs.textAt each)) =
            P.valueCommit (v.holeSalts k.hole) (esc (v.holeValues k.hole)))) := by
  obtain ⟨_, hlen, hholds, hcar⟩ := h
  obtain ⟨_, s, d, arr, each, c, hs, hd, hr, hh, hv⟩ := hcar k hk
  have hsl := (List.getElem?_eq_some_iff.mp hs).1
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hw : ws[k.src]? = some (ws[k.src]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hv' : ws[k.dst]? = some (ws[k.dst]'(by omega)) := List.getElem?_eq_getElem (by omega)
  obtain ⟨_, _, doc, xs, _, _, _, hxs, hor⟩ :=
    carried_text P s.inst d.inst _ _ (hholds _ s _ hs hw) (hholds _ d _ hd hv') k.reveal k.hole arr each c hr hh hv
  exact ⟨s, d, _, _, arr, each, xs, doc, hs, hd, hw, hv', hxs, hor⟩

/-- Executable check for `Linked`. -/
def checkLinked (run : Bytes) (index : Nat) (prev : Bytes) (c : CallRecord) : Bool :=
  c.inst.statement.all (fun b => decide (b < 256)) &&
  c.auth.all (fun b => decide (b < 256)) &&
  decide (c.auth.length = 32) &&
  decide (statementContext c.inst.statement = some (context run index prev c.auth))

theorem checkLinked_ok {run : Bytes} {index : Nat} {prev : Bytes} {c : CallRecord}
    (h : checkLinked run index prev c = true) : Linked run index prev c := by
  simp only [checkLinked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun b hb => h.1.1.1 b hb, fun b hb => h.1.1.2 b hb, h.1.2, h.2⟩

/-- Executable check for `ChainedFrom`. -/
def checkChainedFrom (run : Bytes) : Nat → Bytes → List CallRecord → Bool
  | _, _, [] => true
  | i, prev, c :: rest =>
    checkLinked run i prev c && checkChainedFrom run (i + 1) (callDigest c.inst.statement) rest

theorem checkChainedFrom_ok {run : Bytes} :
    ∀ {i : Nat} {prev : Bytes} {cs : List CallRecord},
      checkChainedFrom run i prev cs = true → ChainedFrom run i prev cs
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => by
    simp only [checkChainedFrom, Bool.and_eq_true] at h
    exact ⟨checkLinked_ok h.1, checkChainedFrom_ok h.2⟩

theorem chainedFrom_get_of_check {run : Bytes} {cs : List CallRecord} {i : Nat} {prev : Bytes}
    (h : checkChainedFrom run i prev cs = true) (j : Nat) (c : CallRecord) (hc : cs[j]? = some c) :
    Linked run (i + j) (prevAt prev cs j) c :=
  chainedFrom_get (checkChainedFrom_ok h) j c hc

/-- Executable check for `CarryOk`. -/
def checkCarryOk (cs : List CallRecord) (k : Carry) : Bool :=
  decide (k.src < k.dst) &&
  match cs[k.src]?, cs[k.dst]? with
  | some s, some d =>
    match s.inst.reveals[k.reveal]?, d.inst.template.holes k.hole with
    | some (.committedText _ _ c), .committed c' =>
      decide (Piece.hole k.hole ∈ d.inst.template.body.skel) && decide (c = c')
    | _, _ => false
  | _, _ => false

theorem checkCarryOk_ok {cs : List CallRecord} {k : Carry} (h : checkCarryOk cs k = true) :
    CarryOk cs k := by
  unfold checkCarryOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hm⟩ := h
  cases hs : cs[k.src]? with
  | none => simp [hs] at hm
  | some s =>
    cases hd : cs[k.dst]? with
    | none => simp [hs, hd] at hm
    | some d =>
      rw [hs, hd] at hm
      dsimp only at hm
      cases hr : s.inst.reveals[k.reveal]? with
      | none => simp [hr] at hm
      | some rev =>
        cases rev with
        | shown _ _ | committed _ _ | shownFirst _ _ _ => simp [hr] at hm
        | committedText arr each c =>
          rw [hr] at hm
          cases hv : d.inst.template.holes k.hole with
          | shown _ | hidden => simp [hv] at hm
          | committed c' =>
            rw [hv] at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨hmem, rfl⟩ := hm
            exact ⟨hlt, s, d, arr, each, c, hs, hd, hr, hmem, hv⟩

/-- Establish `Transcript.SealedBy` from executable chain/carry checks and per-call `Holds` witnesses. -/
theorem Transcript.sealedBy_of_checks {P : Primitives} {t : Transcript} {ws : List CallWitness}
    (hidLen : t.id.length = 32) (hidRange : t.id.all (fun b => decide (b < 256)) = true)
    (hlen : t.calls.length < 2 ^ 64)
    (hchain : checkChainedFrom t.id 0 zero32 t.calls = true)
    (hwlen : ws.length = t.calls.length)
    (hholds : ∀ (j : Nat) (c : CallRecord) (w : CallWitness),
      t.calls[j]? = some c → ws[j]? = some w → Holds P c.inst w)
    (hcarries : t.carries.all (checkCarryOk t.calls) = true) :
    t.SealedBy P ws :=
  ⟨⟨hidLen, fun b hb => of_decide_eq_true (List.all_eq_true.mp hidRange b hb), hlen,
    checkChainedFrom_ok hchain⟩,
   hwlen, hholds, fun k hk => checkCarryOk_ok (List.all_eq_true.mp hcarries k hk)⟩

theorem sealed_carry_of_checks (P : Primitives) (t : Transcript) (ws : List CallWitness)
    (hidLen : t.id.length = 32) (hidRange : t.id.all (fun b => decide (b < 256)) = true)
    (hlen : t.calls.length < 2 ^ 64)
    (hchain : checkChainedFrom t.id 0 zero32 t.calls = true)
    (hwlen : ws.length = t.calls.length)
    (hholds : ∀ (j : Nat) (c : CallRecord) (w : CallWitness),
      t.calls[j]? = some c → ws[j]? = some w → Holds P c.inst w)
    (hcarries : t.carries.all (checkCarryOk t.calls) = true)
    (k : Carry) (hk : k ∈ t.carries) :
    ∃ (s d : CallRecord) (w v : CallWitness) (arr each : List PathSeg) (xs : JList) (doc : JVal),
      t.calls[k.src]? = some s ∧ t.calls[k.dst]? = some d ∧ ws[k.src]? = some w ∧ ws[k.dst]? = some v ∧
      doc.at? arr = some (.arr xs) ∧
      (v.holeValues k.hole = xs.textAt each ∨
        (toU8 (w.revealSalts k.reveal ++ esc (xs.textAt each)) ≠
            toU8 (v.holeSalts k.hole ++ esc (v.holeValues k.hole)) ∧
          P.valueCommit (w.revealSalts k.reveal) (esc (xs.textAt each)) =
            P.valueCommit (v.holeSalts k.hole) (esc (v.holeValues k.hole)))) :=
  sealed_carry P t ws
    (Transcript.sealedBy_of_checks hidLen hidRange hlen hchain hwlen hholds hcarries) k hk

end PanZk.WitnessedCall.Run

#assert_std_axioms PanZk.WitnessedCall.Run.chain_pins PanZk.WitnessedCall.Run.head_pins
  PanZk.WitnessedCall.Run.carried_text PanZk.WitnessedCall.Run.sealed_carry
  PanZk.WitnessedCall.Run.chainedFrom_take
  PanZk.WitnessedCall.Run.checkLinked_ok PanZk.WitnessedCall.Run.checkChainedFrom_ok
  PanZk.WitnessedCall.Run.chainedFrom_get_of_check PanZk.WitnessedCall.Run.checkCarryOk_ok
  PanZk.WitnessedCall.Run.Transcript.sealedBy_of_checks PanZk.WitnessedCall.Run.sealed_carry_of_checks
