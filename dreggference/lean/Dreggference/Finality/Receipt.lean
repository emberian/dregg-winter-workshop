-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Trie
import Dreggference.Finality.Funded

/-!
Osaka execution evidence, corresponding to solana_fill/evidence.rs.
The receiver supplies an authenticated 92-byte checkpoint and compares
the entire order against its independently funded reservation. A trie gap
at a strictly later time is distinct from a failure to load a trie path.
-/
namespace Dreggference.Finality.Receipt
open History (Raw)
open Osaka (big integer keccak)
open Trie (word hash items blob nodes lookup receiptKey)
open Funded (part num textBytes)
set_option autoImplicit false

structure Block where
  header : History.Header
  state : Nat
  receipts : Nat

def block (raw : Raw) : Option Block := do
  let h ← Osaka.fields raw
  let state ← Osaka.fieldAt raw 3
  let receipts ← Osaka.fieldAt raw 5
  guard (state.length == 32 && receipts.length == 32)
  return ⟨h, big state, big receipts⟩

theorem block_fields {raw : Raw} {b : Block} (ok : block raw = some b) :
    Osaka.fields raw = some b.header ∧ raw.length ≤ 4096 ∧
    (∃ xs, xs.length = 21 ∧ Osaka.encode xs = raw ∧ Osaka.project xs = some b.header) ∧
    ∃ state receipts, Osaka.fieldAt raw 3 = some state ∧ Osaka.fieldAt raw 5 = some receipts ∧
      state.length = 32 ∧ receipts.length = 32 ∧
      big state = b.state ∧ big receipts = b.receipts := by
  obtain ⟨h,hh,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,hs,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨p,hp,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,g,r⟩ := Option.bind_eq_some_iff.mp r
  simp [guard] at g
  cases r
  exact ⟨hh,(Osaka.canonical hh).1,(Osaka.canonical hh).2,s,p,hs,hp,by grind,by grind,rfl,rfl⟩

structure Bundle where
  tag : Raw
  order : Raw
  header : Raw
  account : List Raw
  scope : List Raw
  tail : List Raw

def unpack (raw : Raw) : Option Bundle := do
  guard (raw.length ≤ 65535)
  let tag :: order :: h :: a :: s :: rest ← items 11 raw | none
  return ⟨← blob tag, ← blob order, ← blob h, ← nodes 65 a, ← nodes 65 s, rest⟩

def vaultAccount (code value : Raw) : Option Nat := do
  let [_, _, root, deployed] ← items 4 value | none
  let storage ← blob root
  guard (storage.length == 32 && (← blob deployed) == code)
  return big storage

def storageWord (encoded : Raw) : Option Nat := do
  let x ← blob encoded
  guard (x.length ≤ 32 ∧ x.head? ≠ some 0)
  return big x

structure Context where
  bundle : Bundle
  block : Block
  vault : Raw
  terms : Raw
  storage : Nat

/-- A concrete witness linking both successful state reads to the same
    pinned header and the code of the same vault. -/
def Anchored (pin raw : Raw) (c : Context) : Prop :=
  pin.length = 92 ∧ unpack raw = some c.bundle ∧
  Osaka.fieldAt raw 2 = some c.bundle.header ∧
  keccak c.bundle.header = big (pin.take 32) ∧
  block c.bundle.header = some c.block ∧
  c.vault = part pin 40 20 ∧ part c.bundle.order 96 28 = part pin 32 28 ∧
  Funded.order c.bundle.order = some c.terms ∧ num c.terms 144 32 = 0 ∧
  ∃ a s, lookup c.block.state (hash c.vault) c.bundle.account = some (some a) ∧
    vaultAccount (pin.drop 60) a = some c.storage ∧
    lookup c.storage (hash (word 2)) c.bundle.scope = some (some s) ∧
    storageWord s = some (num c.terms 32 32)

private def capture {α : Type} (x : Option α) : Option { v // x = some v } :=
  match x with
  | some v => some ⟨v,rfl⟩
  | none => none

def authenticate (pin raw : Raw) : Option { c // Anchored pin raw c } := do
  if hp : pin.length = 92 then
    let ⟨b,hb⟩ ← capture (unpack raw)
    let ⟨h,hh⟩ ← capture (block b.header)
    let ⟨t,ht⟩ ← capture (Funded.order b.order)
    let vault := part pin 40 20
    if live : Osaka.fieldAt raw 2 = some b.header ∧ keccak b.header = big (pin.take 32) ∧
        part b.order 96 28 = part pin 32 28 ∧ num t 144 32 = 0 then
      match ha : lookup h.state (hash vault) b.account with
      | some (some a) =>
        match hv : vaultAccount (pin.drop 60) a with
        | some r =>
          match hs : lookup r (hash (word 2)) b.scope with
          | some (some s) =>
            if hw : storageWord s = some (num t 32 32) then
              return ⟨⟨b,h,vault,t,r⟩, hp, hb, live.1, live.2.1, hh,
                rfl, live.2.2.1, ht, live.2.2.2, a,s,ha,hv,hs,hw⟩
            else none
          | _ => none
        | _ => none
      | _ => none
    else none
  else none

def decodeLogs (value : Raw) (count : Nat) : Option (List Raw) := do
  let 2 :: payload := value | none
  let [status, _, bloom, logs] ← items 4 payload | none
  guard ((← blob status) == [1] && (← blob bloom).length == 256)
  let result ← items count logs
  guard (result.length == count)
  return result

def logs (root index : Nat) (proof : List Raw) (count : Nat) : Option (List Raw) := do
  let some value ← lookup root (receiptKey index) proof | none
  decodeLogs value count

structure Events where
  insertLog : Raw
  fillLog : Raw
  publishLog : Raw
  stamp : Nat
  frontier : Raw

def Included (root index count : Nat) (xs : List Raw) : Prop :=
  ∃ proof value, Trie.Path (.root root) (Trie.nibbles (receiptKey index)) proof (some value) ∧
    decodeLogs value count = some xs

theorem logs_sound {root index count : Nat} {p xs : List Raw}
    (ok : logs root index p count = some xs) : Included root index count xs := by
  obtain ⟨_ | value, found, rest⟩ := Option.bind_eq_some_iff.mp ok
  · contradiction
  · exact ⟨p,value,(Trie.lookup_exact.mp found).2,rest⟩

def Parent (a b : Block) : Prop :=
  ∃ raw, block raw = some a ∧ keccak raw = b.header.parent ∧
    a.header.stamp < b.header.stamp ∧ a.header.height + 1 = b.header.height

/-- The fill and publication are either three ordered logs of one transaction,
    two ordered transactions of one block, or in strictly adjacent blocks. -/
def Proven (b : Block) (e : Events) : Prop :=
  (e.stamp = b.header.stamp ∧
    ∃ i, Included b.receipts i 3 [e.insertLog, e.fillLog, e.publishLog]) ∨
  ∃ a i j, e.stamp = a.header.stamp ∧ ((a = b ∧ i < j) ∨ Parent a b) ∧
    Included a.receipts i 2 [e.insertLog, e.fillLog] ∧
    Included b.receipts j 1 [e.publishLog]

def separate (a b : Block) (i j : Nat) (p q : List Raw) (frontier : Raw)
    (order : (a = b ∧ i < j) ∨ Parent a b) : Option { e // Proven b e } := do
  let ⟨[inserted,filled],ha⟩ ← capture (logs a.receipts i p 2) | none
  let ⟨[published],hb⟩ ← capture (logs b.receipts j q 1) | none
  return ⟨⟨inserted,filled,published,a.header.stamp,frontier⟩,
          Or.inr ⟨a,i,j,rfl,order,logs_sound ha,logs_sound hb⟩⟩

def parent (child : Block) (raw : Raw) : Option { h // Parent h child } := do
  let ⟨h,hh⟩ ← capture (block raw)
  if ok : keccak raw = child.header.parent ∧ h.header.stamp < child.header.stamp ∧
      h.header.height + 1 = child.header.height then
    return ⟨h,raw,hh,ok⟩
  else none

def ordered (c : Context) : Option { e // Proven c.block e } := do
  let h := c.block
  match c.bundle.tail with
  | [i,p,path] =>
    if c.bundle.tag == textBytes "DRGFEV05" then
      let index ← integer (← blob i)
      let ⟨[a,b,d],ok⟩ ← capture (logs h.receipts index (← nodes 19 p) 3) | none
      return ⟨⟨a,b,d,h.header.stamp,← blob path⟩,Or.inl ⟨rfl,index,logs_sound ok⟩⟩
    guard (c.bundle.tag == textBytes "DRGFEV01")
    let branch ← blob i
    separate h h 0 1 [branch,← blob p] [branch,← blob path] [] (.inl ⟨rfl,by decide⟩)
  | [branch,a,b,path] =>
    guard (c.bundle.tag == textBytes "DRGFEV02")
    let f ← blob path
    guard (!f.isEmpty)
    let root ← blob branch
    separate h h 0 1 [root,← blob a] [root,← blob b] f (.inl ⟨rfl,by decide⟩)
  | [i,p,j,q,path] =>
    guard (c.bundle.tag == textBytes "DRGFEV03")
    let a ← integer (← blob i)
    let b ← integer (← blob j)
    if lt : a < b then
      separate h h a b (← nodes 19 p) (← nodes 19 q) (← blob path) (.inl ⟨rfl,lt⟩)
    else none
  | [prev,i,p,j,q,path] =>
    guard (c.bundle.tag == textBytes "DRGFEV04")
    let a ← parent h (← blob prev)
    separate a.val h (← integer (← blob i)) (← integer (← blob j))
      (← nodes 19 p) (← nodes 19 q) (← blob path) (.inr a.property)
  | _ => none

def event (vault raw : Raw) (name : String) (n : Nat) : Option (List Raw × Raw) := do
  let [addr,topics,data] ← items 3 raw | none
  guard ((← blob addr) == vault)
  let t ← nodes n topics
  guard (t.length == n && t.all (fun x => x.length == 32) &&
         t.head? == some (Trie.hash (textBytes name)))
  return (t, ← blob data)

def quad (children : Raw) : Raw := hash (textBytes "DRGQN5K" ++ children)

/-- Each base-four digit consumes exactly that many left siblings.
The remaining children are empty subtrees of the same depth. -/
def publish : Nat → Nat → Raw → Raw → Raw → Option Raw
  | 0, i, current, _, path => if i = 0 ∧ path = [] then some current else none
  | n+1, i, current, zero, path => do
    let pos := i % 4
    let (left, rest) := path.splitAt (pos * 32)
    guard (left.length == pos * 32)
    let next := quad (left ++ current ++ (List.replicate (3-pos) zero).flatten)
    publish n (i / 4) next (quad (List.replicate 4 zero).flatten) rest

structure VerifiedFill where
  legacy : Raw
  observation : Funded.Observation
  root : Nat
  index : Nat
  count : Nat
  frontier : Raw
  checkpoint : Nat
  deriving DecidableEq

def record (v : VerifiedFill) : Raw :=
  if v.index = 0 then Funded.firstRecord v.observation ++ v.frontier else
  textBytes "DRGXC102" ++
  HeadBytes.be 32 v.observation.spine ++ HeadBytes.be 16 v.observation.delivered ++
  HeadBytes.be 4 v.index ++ List.replicate 12 0 ++
  word (Funded.leaf v.observation) ++ v.frontier

def insertName := "NoteInserted(uint32,bytes32)"
def publishName := "RootCommitted(uint64,bytes32,uint64)"

def Delivered (c : Context) (e : Events) (v : VerifiedFill) : Prop :=
  v.checkpoint = keccak c.bundle.header ∧ v.legacy.take 596 = c.bundle.order ∧
  Funded.legacy v.legacy = some v.observation ∧
  v.observation.stamp = e.stamp ∧ v.index < 2^32 ∧ v.count = v.index + 1 ∧
  v.frontier = e.frontier ∧
  ∃ ti idx cm tf payload tp count root,
    event c.vault e.insertLog insertName 3 = some ([ti,idx,cm],[]) ∧
    big idx = v.index ∧ big cm = v.observation.commitment ∧
    event c.vault e.fillLog Funded.event 4 = some (tf,payload) ∧
    v.legacy = c.bundle.order ++ tf.flatten ++ payload ∧
    event c.vault e.publishLog publishName 3 =
        some ([tp,count,root],word (max c.block.header.stamp 1)) ∧
    big count = v.count ∧ big root = v.root ∧
    publish 16 v.index cm (word 0) v.frontier = some root

def delivery (c : Context) (e : Events) : Option { v // Delivered c e v } := do
  let ⟨([ti,idx,cm],[]),hi⟩ ← capture (event c.vault e.insertLog insertName 3) | none
  let ⟨(tf,payload),hf⟩ ← capture (event c.vault e.fillLog Funded.event 4)
  let legacy := c.bundle.order ++ tf.flatten ++ payload
  let ⟨obs,ho⟩ ← capture (Funded.legacy legacy)
  let ⟨([tp,count,root],stamp),hp⟩ ← capture (event c.vault e.publishLog publishName 3) | none
  let i := big idx
  if ok : legacy.take 596 = c.bundle.order ∧ obs.stamp = e.stamp ∧
      i < 2^32 ∧ big cm = obs.commitment ∧ big count = i + 1 ∧
      stamp = word (max c.block.header.stamp 1) ∧
      publish 16 i cm (word 0) e.frontier = some root then
    return ⟨⟨legacy,obs,big root,i,i+1,e.frontier,keccak c.bundle.header⟩,
            rfl,ok.1,ho,ok.2.1,ok.2.2.1,rfl,rfl,ti,idx,cm,tf,payload,tp,count,root,
            hi,rfl,ok.2.2.2.1,hf,rfl,by rw [← ok.2.2.2.2.2.1]; exact hp,
            ok.2.2.2.2.1,rfl,ok.2.2.2.2.2.2⟩
  else none

def verify (pin raw : Raw) : Option VerifiedFill := do
  let c ← authenticate pin raw
  let e ← ordered c.val
  return (← delivery c.val e.val).val

theorem verify_sound {pin raw : Raw} {v : VerifiedFill} (ok : verify pin raw = some v) :
    v.checkpoint = big (pin.take 32) ∧ ∃ c e, Anchored pin raw c ∧
    Proven c.block e ∧ Delivered c e v := by
  obtain ⟨c, _, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e, _, last⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨w, _, done⟩ := Option.bind_eq_some_iff.mp last
  change some w.val = some v at done
  cases done
  exact ⟨w.property.1.trans c.property.2.2.2.1,c.val,e.val,c.property,e.property,w.property⟩

structure VerifiedEmpty where
  order : Raw
  intent : Nat
  stamp : Nat
  checkpoint : Nat
  deriving DecidableEq

def gapKey (terms : Raw) := Trie.hash (Trie.hash (word (Funded.fillKey terms) ++ word 103))

def Absent (c : Context) : Prop :=
  c.bundle.tag = textBytes "DRGNAE01" ∧
  num c.terms 288 8 < c.block.header.stamp ∧
  ∃ path p, c.bundle.tail = [path] ∧ nodes 65 path = some p ∧
    lookup c.storage (gapKey c.terms) p = some none

def absence (c : Context) : Option { _u : Unit // Absent c } := do
  let [path] := c.bundle.tail | none
  let ⟨p,hp⟩ ← capture (nodes 65 path)
  if ok : c.bundle.tag = textBytes "DRGNAE01" ∧
      num c.terms 288 8 < c.block.header.stamp ∧ c.bundle.tail = [path] ∧
      lookup c.storage (gapKey c.terms) p = some none then
    return ⟨(), ok.1,ok.2.1,path,p,ok.2.2.1,hp,ok.2.2.2⟩
  else none

def verifyEmpty (pin raw : Raw) : Option VerifiedEmpty := do
  let c ← authenticate pin raw
  let _ ← absence c.val
  return ⟨c.val.bundle.order, Funded.intent c.val.terms,
          c.val.block.header.stamp, big (pin.take 32)⟩

theorem verifyEmpty_sound {pin raw : Raw} {v : VerifiedEmpty}
    (ok : verifyEmpty pin raw = some v) :
    v.checkpoint = big (pin.take 32) ∧ ∃ c, Anchored pin raw c ∧ Absent c ∧
      v.order = c.bundle.order ∧ v.intent = Funded.intent c.terms ∧
      v.stamp = c.block.header.stamp ∧ num c.terms 288 8 < v.stamp := by
  obtain ⟨c, _, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a, _, done⟩ := Option.bind_eq_some_iff.mp more
  change some (VerifiedEmpty.mk _ _ _ _) = some v at done
  cases done
  exact ⟨rfl,c.val,c.property,a.property,rfl,rfl,rfl,a.property.2.1⟩

/-- Rejecting an occupied slot needs hash binding only between nodes
    actually used for the two openings of this one slot. -/
theorem gap_excludes_membership {c : Context} (gap : Absent c) :
    ∃ path, lookup c.storage (gapKey c.terms) path = some none ∧
      ∀ other value, Trie.Binds other path →
        lookup c.storage (gapKey c.terms) other ≠ some (some value) := by
  obtain ⟨_,_,_,p,_,_,hp⟩ := gap
  exact ⟨p,hp,fun _ _ bind present => Trie.membership_excludes_absence present hp bind⟩

def frontierBytes : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (i % 4) * 32 + frontierBytes n (i/4)

theorem frontier_exact {n i : Nat} {cm z path root : Raw}
    (ok : publish n i cm z path = some root) : path.length = frontierBytes n i := by
  induction n generalizing i cm z path with
  | zero =>
    simp only [publish] at ok
    split at ok
    · next h => simp [h.2, frontierBytes]
    · contradiction
  | succ n ih =>
    simp only [publish, List.splitAt_eq] at ok
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    have smaller := ih rest
    simp [guard] at h
    simp only [List.length_drop] at smaller
    rw [frontierBytes]; omega

theorem settlement_fields {pin raw : Raw} {v : VerifiedFill} (ok : verify pin raw = some v) :
    v.checkpoint = big (pin.take 32) ∧ Funded.legacy v.legacy = some v.observation ∧
    v.index < 2^32 ∧ v.count = v.index + 1 ∧
    v.frontier.length = frontierBytes 16 v.index ∧
    ∃ h s, Osaka.fieldAt raw 2 = some h ∧ keccak h = v.checkpoint ∧ block h = some s ∧
      v.observation.stamp ≤ s.header.stamp := by
  obtain ⟨pinOk,c,e,anchored,proven,delivered⟩ := verify_sound ok
  obtain ⟨checkpoint,_,legacy,stamp,idx,count,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pub⟩ := delivered
  refine ⟨pinOk,legacy,idx,count,frontier_exact pub,c.bundle.header,c.block,
    anchored.2.2.1,checkpoint.symm,anchored.2.2.2.2.1,?_⟩
  rw [stamp]
  rcases proven with ⟨eq,_⟩ | ⟨a,_,_,eq,order,_⟩
  · exact Nat.le_of_eq eq
  · rw [eq]
    rcases order with ⟨rfl,_⟩ | ⟨_,_,_,lt,_⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt lt

theorem terms_sound {x : Raw} {v : Funded.Observation} (ok : Funded.legacy x = some v) :
    Funded.order (x.take 596) = some v.terms ∧ v.stamp ≤ Funded.num v.terms 288 8 ∧
    Funded.num v.terms 176 16 ≤ v.delivered := by
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,h,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,g,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,_,r⟩ := Option.bind_eq_some_iff.mp r
  simp [guard] at g
  cases r
  exact ⟨h,by grind,by grind⟩

theorem first_record {pin raw : Raw} {v : VerifiedFill}
    (ok : verify pin raw = some v) (first : v.index = 0) :
    v.frontier = [] ∧ record v = Funded.firstRecord v.observation := by
  obtain ⟨_,_,_,_,size,_⟩ := settlement_fields ok
  rw [first] at size
  have empty : v.frontier = [] := List.length_eq_zero_iff.mp (by simpa [frontierBytes] using size)
  exact ⟨empty,by simp [record,first,empty]⟩

/-- The same accepted block bytes fix the storage root because the
    code-pinned vault account itself is opened against that state. -/
theorem anchored_match {pin left right : Raw} {a b : Context}
    (ha : Anchored pin left a) (hb : Anchored pin right b)
    (order : a.bundle.order = b.bundle.order)
    (hdr : keccak a.bundle.header = keccak b.bundle.header →
      a.bundle.header = b.bundle.header)
    (bind : Trie.Binds a.bundle.account b.bundle.account) :
    a.block = b.block ∧ a.terms = b.terms ∧ a.storage = b.storage := by
  obtain ⟨_,_,_,ka,pa,va,_,ta,_,x,_,ax,vx,_⟩ := ha
  obtain ⟨_,_,_,kb,pb,vb,_,tb,_,y,_,ay,vy,_⟩ := hb
  rw [hdr (ka.trans kb.symm)] at pa
  rw [order] at ta
  have blockEq := Option.some.inj (pa.symm.trans pb)
  rw [blockEq,va] at ax
  rw [vb] at ay
  have accountEq := Option.some.inj (Trie.lookup_unique ax ay bind)
  rw [accountEq] at vx
  exact ⟨blockEq,Option.some.inj (ta.symm.trans tb),Option.some.inj (vx.symm.trans vy)⟩

/-- A timing-only argument excludes a same-block fill and gap. For a
    parent-block fill the deadline can fall between the two blocks.
    Then a contract-level guarantee that the marker persists through
    publication must supply membership. This verifier does not execute
    bytecode or infer the write from an event alone. -/
theorem conflict_boundary {pin paid empty : Raw} {v : VerifiedFill} {g : VerifiedEmpty}
    (yes : verify pin paid = some v) (no : verifyEmpty pin empty = some g)
    (same : v.legacy.take 596 = g.order)
    (bind : ∀ a b, Anchored pin paid a → Anchored pin empty b →
      (keccak a.bundle.header = keccak b.bundle.header → a.bundle.header = b.bundle.header) ∧
      Trie.Binds a.bundle.account b.bundle.account) :
    ∃ c e earlier absentPath,
      Anchored pin paid c ∧ Proven c.block e ∧ Delivered c e v ∧
      Parent earlier c.block ∧ v.observation.stamp = earlier.header.stamp ∧
      v.observation.stamp ≤ num c.terms 288 8 ∧ num c.terms 288 8 < g.stamp ∧
      g.stamp = c.block.header.stamp ∧
      (∃ d path, Anchored pin empty d ∧ d.bundle.tail = [path] ∧ nodes 65 path = some absentPath) ∧
      lookup c.storage (gapKey c.terms) absentPath = some none ∧
      ∀ p value, Trie.Binds p absentPath →
        lookup c.storage (gapKey c.terms) p ≠ some (some value) := by
  obtain ⟨_,c,e,hc,proven,delivered⟩ := verify_sound yes
  obtain ⟨_,d,hd,gap,order,_,stamp,late⟩ := verifyEmpty_sound no
  obtain ⟨header,accounts⟩ := bind c d hc hd
  have eq := delivered.2.1.symm.trans (same.trans order)
  obtain ⟨blocks,terms,stores⟩ := anchored_match hc hd eq header accounts
  obtain ⟨parsed,onTime,_⟩ := terms_sound delivered.2.2.1
  rw [delivered.2.1] at parsed
  have obs := Option.some.inj (parsed.symm.trans hc.2.2.2.2.2.2.2.1)
  rw [obs] at onTime
  rw [← terms] at late
  rw [← blocks] at stamp
  have distinct : e.stamp ≠ c.block.header.stamp := by
    rw [← delivered.2.2.2.1, ← stamp]
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt onTime late)
  have earlier : ∃ a, Parent a c.block ∧ v.observation.stamp = a.header.stamp := by
    rcases proven with ⟨eq,_⟩ | ⟨a,_,_,ha,order,_⟩
    · exact False.elim (distinct eq)
    · rcases order with ⟨eq,_⟩ | h
      · rw [eq] at ha
        exact False.elim (distinct ha)
      · exact ⟨a,h,delivered.2.2.2.1.trans ha⟩
  obtain ⟨a,ha,time⟩ := earlier
  obtain ⟨_,_,rawPath,p,tail,opened,path⟩ := gap
  rw [← stores,← terms] at path
  exact ⟨c,e,a,p,hc,proven,delivered,ha,time,onTime,late,stamp,
    ⟨d,rawPath,hd,tail,opened⟩,path,
    fun _ _ bound occupied => Trie.membership_excludes_absence occupied path bound⟩

/-- The vault assumption is needed only for a fill crossing expiry.
    An opening of its persistent marker at the publication state rules
    out an authenticated gap, assuming path-specific hash binding.
    Both decisions here must use exactly the same checkpoint. -/
theorem no_conflict {pin paid empty : Raw} {v : VerifiedFill} {g : VerifiedEmpty}
    (yes : verify pin paid = some v) (no : verifyEmpty pin empty = some g)
    (same : v.legacy.take 596 = g.order)
    (bind : ∀ a b, Anchored pin paid a → Anchored pin empty b →
      (keccak a.bundle.header = keccak b.bundle.header → a.bundle.header = b.bundle.header) ∧
      Trie.Binds a.bundle.account b.bundle.account)
    (markerPath : Context → List Raw)
    (pathBind : ∀ c d rawPath p, Anchored pin paid c → Anchored pin empty d →
      d.bundle.tail = [rawPath] → nodes 65 rawPath = some p → Trie.Binds (markerPath c) p)
    (marker : ∀ c e earlier, Anchored pin paid c → Proven c.block e → Delivered c e v →
      Parent earlier c.block → v.observation.stamp = earlier.header.stamp →
      v.observation.stamp ≤ num c.terms 288 8 → num c.terms 288 8 < c.block.header.stamp →
      ∃ value, lookup c.storage (gapKey c.terms) (markerPath c) = some (some value)) :
    False := by
  obtain ⟨c,e,a,p,hc,pr,d,hp,eq,t,late,gtime,⟨b,w,hb,tail,opened⟩,_,excludes⟩ :=
    conflict_boundary yes no same bind
  rw [gtime] at late
  obtain ⟨x,occupied⟩ := marker c e a hc pr d hp eq t late
  exact excludes (markerPath c) x (pathBind c b w p hc hb tail opened) occupied

private def get (path : System.FilePath) : IO Raw := do
  return (← IO.FS.readBinFile path).data.toList

def fixture (dir : System.FilePath) : IO Unit := do
  let pin ← get (dir / "pin.bin")
  let some v := verify pin (← get (dir / "fill.bin"))
    | throw (IO.userError "receipt failure")
  let emptyPin ← get (dir / "empty-pin.bin")
  let some g := verifyEmpty emptyPin (← get (dir / "empty.bin"))
    | throw (IO.userError "gap failure")
  unless v.observation.delivered == 100 && v.index == 0 && v.count == 1 &&
      v.legacy.take 596 == g.order && v.observation.intent == g.intent &&
      v.checkpoint != g.checkpoint && g.stamp == v.observation.expiry + 1 &&
      pin.drop 32 == emptyPin.drop 32 do throw (IO.userError "fixture mismatch")
  IO.println s!"Osaka paid {v.observation.delivered} at {v.observation.stamp}, separate empty {g.stamp}"
  let mut indexed : Option (Nat × Raw) := none
  for kind in ["five", "v3", "v4", "high", "v5", "large"] do
    let localPin ← get (dir / (kind ++ "-pin.bin"))
    let some x := verify localPin (← get (dir / (kind ++ "-fill.bin")))
      | throw (IO.userError s!"{kind}: receipt verification failed")
    unless pin.drop 32 == localPin.drop 32 && v.legacy == x.legacy &&
        x.frontier.length == frontierBytes 16 x.index && x.count == x.index+1 do
      throw (IO.userError s!"{kind}: reservation, deployment or frontier mismatch")
    if x.index == 5 then
      if let some prior := indexed then
        unless prior == (x.root,record x) do throw (IO.userError "different leaf-five record")
      indexed := some (x.root,record x)
    IO.println s!"{kind}: note {x.index}, count {x.count}, {x.frontier.length} B frontier"
  let some largeGap := verifyEmpty (← get (dir / "large-empty-pin.bin"))
      (← get (dir / "large-empty.bin")) | throw (IO.userError "large gap failure")
  unless largeGap.intent == g.intent do throw (IO.userError "wrong large intent")

end Dreggference.Finality.Receipt

#assert_std_axioms
  Dreggference.Finality.Receipt.block_fields
  Dreggference.Finality.Receipt.verify_sound
  Dreggference.Finality.Receipt.verifyEmpty_sound
  Dreggference.Finality.Receipt.settlement_fields
  Dreggference.Finality.Receipt.first_record
  Dreggference.Finality.Receipt.conflict_boundary
  Dreggference.Finality.Receipt.no_conflict
