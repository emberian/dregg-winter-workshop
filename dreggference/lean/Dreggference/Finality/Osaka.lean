-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.History
import Dsig.Emit.MlDsa.Spec
import Lean.Data.Json

/-!
Canonical execution-header reader for the historical evidence cursor.
Only the fields used by the cursor are interpreted. A complete fill or
absence still needs the ordinary adapter checks (transaction, receipt,
trie, reservation, code, scope and domain). The RLP length-of-length
limit of two and the 4096-byte header bound match evidence.rs and
evidence/history.rs. No alternative serialized header is hashed.
-/
namespace Dreggference.Finality.Osaka
open Dreggference.Finality.History
set_option autoImplicit false

def big (xs : Raw) : Nat := xs.foldl (fun a b => 256 * a + b.toNat) 0

open Dsig.Emit.MlDsa in
/-- Ethereum domain 0x01 at rate 136, with all 24 Keccak-f rounds.
    Reuse the permutation, lane codec and chunking from the ML-DSA spec. -/
def keccak (msg : Raw) : Nat :=
  let fill := 135 - msg.length % 136
  let suffix : Raw := if fill = 0 then [0x81] else [1] ++ List.replicate (fill-1) 0 ++ [128]
  let blocks := chunks 136 (msg ++ suffix)
  let final := blocks.foldl (fun st b => keccakF (xorBytes st b)) zeroState
  big ((List.range 32).map (stateByte final))

/-- Scalar integer extraction excludes leading zero bytes and permits zero
    encoded as the empty byte string. -/
def integer (raw : Raw) : Option Nat :=
  if raw.length ≤ 8 ∧ raw.head? ≠ some 0 then some (big raw) else none

structure Item where
  list : Bool
  body : Raw
  rest : Raw

def splitItem (list : Bool) (n : Nat) (tail : Raw) : Option Item := do
  let (body, rest) := tail.splitAt n
  guard (body.length == n)
  guard (list || n != 1 || (body.headD 0).toNat ≥ 128)
  return ⟨list, body, rest⟩

/-- Parse one outer header or one RLP field without recursing into child
    lists. The surrounding schema decides where lists are legal. -/
def take : Raw → Option Item
  | [] => none
  | tag :: tail => do
    let n := tag.toNat
    if n < 128 then return ⟨false, [tag], tail⟩
    let list := n ≥ 192
    let len := if list then n - 192 else n - 128
    if len < 56 then return ← splitItem list len tail
    let width := len - 55
    guard (width ≤ 2)
    let (bytes, rest) := tail.splitAt width
    guard (bytes.length == width)
    let actual ← integer bytes
    guard (56 ≤ actual)
    splitItem list actual rest

def listBody (raw : Raw) : Option Raw := do
  let item ← take raw
  guard (item.list && item.rest.isEmpty)
  return item.body

private def byteFields : Nat → Raw → Option (List Raw)
  | 0, raw => if raw.isEmpty then some [] else none
  | n+1, raw => do
    let item ← take raw
    guard (!item.list)
    return item.body :: (← byteFields n item.rest)

private def frame (base : Nat) (body : Raw) : Raw :=
  let n := body.length
  if n < 56 then UInt8.ofNat (base+n) :: body
  else if n < 256 then UInt8.ofNat (base+56) :: UInt8.ofNat n :: body
  else UInt8.ofNat (base+57) :: UInt8.ofNat (n/256) :: UInt8.ofNat n :: body

private def bytes (body : Raw) : Raw :=
  if body.length = 1 ∧ (body.headD 0).toNat < 128 then body else frame 128 body

def encode (xs : List Raw) : Raw := frame 192 (xs.flatMap bytes)

def project (xs : List Raw) : Option Header := do
  let parent ← xs[0]?
  guard (parent.length == 32)
  let number ← integer (← xs[8]?)
  let stamp ← integer (← xs[11]?)
  return ⟨big parent, number, stamp⟩

/-- A bounded read and exact reserialization check. The equal bytes
    witness can be inspected without trusting any properties of `take`. -/
def fields (raw : Raw) : Option Header :=
  if raw.length ≤ 4096 then
    (listBody raw).bind fun body => (byteFields 21 body).bind fun xs =>
      if xs.length = 21 ∧ encode xs = raw then project xs else none
  else none

def reader : Reader := ⟨keccak, fields⟩

theorem canonical {raw : Raw} {h : Header} (ok : fields raw = some h) :
    raw.length ≤ 4096 ∧ ∃ xs : List Raw,
      xs.length = 21 ∧ encode xs = raw ∧ project xs = some h := by
  unfold fields at ok
  split at ok
  · next size =>
    obtain ⟨body, _, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs, _, result⟩ := Option.bind_eq_some_iff.mp tail
    split at result
    · next accepted => exact ⟨size, xs, accepted.1, accepted.2, result⟩
    · contradiction
  · contradiction

theorem integer_exact {raw : Raw} {n : Nat} :
    integer raw = some n ↔ raw.length ≤ 8 ∧ raw.head? ≠ some 0 ∧ big raw = n := by
  simp [integer, and_assoc]

theorem project_exact {xs : List Raw} {h : Header} :
    project xs = some h ↔ ∃ p n t,
      xs[0]? = some p ∧ p.length = 32 ∧
      xs[8]? = some n ∧ integer n = some h.height ∧
      xs[11]? = some t ∧ integer t = some h.stamp ∧ big p = h.parent := by
  cases h
  simp [project, Option.bind_eq_some_iff, guard]
  grind

/-- Exact raw list boundaries are part of the body sent to Keccak. -/
private def splitPage : Nat → Raw → Option Page
  | 0, xs => if xs.isEmpty then some [] else none
  | fuel+1, xs => do
    if xs.isEmpty then return []
    let item ← take xs
    guard item.list
    -- Short list tags end at 247. Higher tags count the extra length bytes.
    let tag := (xs.headD 0).toNat
    let header := xs.take (1 + (tag - 247) + item.body.length)
    guard (header.length ≤ 4096)
    return header :: (← splitPage fuel item.rest)

def rawPage (xs : Raw) : Option Page :=
  (splitPage 64 xs).bind fun parts =>
    if parts.flatten = xs then some parts else none

theorem rawPage_bytes {xs : Raw} {parts : Page} (ok : rawPage xs = some parts) :
    parts.flatten = xs := by
  unfold rawPage at ok
  obtain ⟨p, _, test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · cases test; assumption
  · contradiction

/-- Reading only the outer fields matches execution_header in the cursor.
    Explicitly skip uninterpreted fields including nested lists. -/
private def nthBytes : Nat → Raw → Option Raw
  | 0, xs => do
    let item ← take xs
    if item.list then none else some item.body
  | i+1, xs => do
    let item ← take xs
    nthBytes i item.rest

def fieldAt (bundle : Raw) (index : Nat) : Option Raw := do
  guard (bundle.length ≤ 65535)
  nthBytes index (← listBody bundle)

def historical (scope : Scope) (head : Head) (pages : List Raw) (bundle : Raw) :
    Option Header := do
  let target ← fieldAt bundle 2
  let decoded ← pages.mapM rawPage
  verify reader scope head decoded target

/-- Relate raw archive packets and a real evidence bundle to the streaming
    semantics. Every accepted target has a canonical byte representation. -/
theorem historical_sound {scope : Scope} {head : Head} {pages : List Raw}
    {bundle : Raw} {h : Header} (ok : historical scope head pages bundle = some h) :
    ∃ target decoded tip xs,
      fieldAt bundle 2 = some target ∧ pages.mapM rawPage = some decoded ∧
      History.Chain reader head.block decoded.flatten tip target h ∧
      1 ≤ decoded.flatten.length ∧ decoded.flatten.length ≤ 64 ∧
      xs.length = 21 ∧ encode xs = target ∧ project xs = some h := by
  unfold historical at ok
  obtain ⟨target, ht, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨decoded, hd, checked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, lower, upper, tip, chain⟩ := verify_exact.mp checked
  have parsed : fields target = some h := by
    obtain ⟨c, _, last⟩ := Option.bind_eq_some_iff.mp checked
    unfold checkTarget at last
    split at last
    · contradiction
    · exact (read_exact.mp last).1.2.2
  obtain ⟨_, xs, size, canonicalBytes, projection⟩ := canonical parsed
  exact ⟨target, decoded, tip, xs, ht, hd, chain, lower, upper, size, canonicalBytes, projection⟩

private def get (file : System.FilePath) : IO Raw := do
  return (← IO.FS.readBinFile file).data.toList

/-- Replay the Rust cursor's actual v4 fixture. The fill is a direct
    parent of publication. The other files check the shared execution
    header extraction against independent 92-byte checkpoint fixtures.
    This reads no consensus vote or trie proof. -/
def fixture (dir : System.FilePath) : IO Unit := do
  if keccak [] != 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470 then
    throw (IO.userError "Keccak domain mismatch")
  for (evidence, anchor) in [("v4-fill","v4-pin"), ("v3-fill","v3-pin"), ("v5-fill","v5-pin"),
                             ("empty","empty-pin"), ("fill","pin")] do
    let bundle ← get (dir / (evidence ++ ".bin"))
    let pin ← get (dir / (anchor ++ ".bin"))
    let some child := fieldAt bundle 2 | throw (IO.userError "missing publication header")
    let some tip := fields child | throw (IO.userError "invalid publication header")
    if pin.length != 92 || keccak child != big (pin.take 32) then
      throw (IO.userError s!"{evidence}: checkpoint mismatch")
    IO.println s!"{evidence}: checked {child.length} bytes, height {tip.height}, time {tip.stamp}"
    if evidence == "v4-fill" then
      let some parent := fieldAt bundle 5 | throw (IO.userError "missing parent header")
      let scope : Scope := ⟨0, big ((pin.drop 32).take 8), big ((pin.drop 40).take 20), big (pin.drop 60)⟩
      let head : Head := ⟨0, 0, 0, big (pin.take 32), 0⟩
      let some page := rawPage child | throw (IO.userError "invalid raw page")
      let some older := verify reader scope head [page] parent
        | throw (IO.userError "unexpected historical parent")
      let some both := rawPage (child ++ parent) | throw (IO.userError "page framing failed")
      let some c := advance reader (start scope head) both | throw (IO.userError "walk failed")
      if c.height + 2 != tip.height || c.links != 2 || c.pin != older.parent then
        throw (IO.userError "cursor projection mismatch")
      IO.println s!"v4 parent: checked {parent.length} bytes, height {older.height}, time {older.stamp}"

-- The workshop browser capture is a JSON array of Base64 entries. This
-- decoder only transports the fixture. It never selects a trusted root.
private def digit (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 65)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 97 + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48 + 52)
  else if c = '+' then some 62
  else if c = '/' then some 63
  else none

private def base64 (acc : Raw) : List Char → Option Raw
  | [] => some acc.reverse
  | a :: b :: c :: d :: rest => do
    let high := 64 * (← digit a) + (← digit b)
    let acc := UInt8.ofNat (high / 16) :: acc
    if c = '=' then
      guard (d == '=' && rest.isEmpty && high % 16 == 0)
      return acc.reverse
    let middle := 64 * (high % 16) + (← digit c)
    let acc := UInt8.ofNat (middle / 4) :: acc
    if d = '=' then
      guard (rest.isEmpty && middle % 4 == 0)
      return acc.reverse
    let low := 64 * (middle % 4) + (← digit d)
    base64 (UInt8.ofNat low :: acc) rest
  | _ => none

private def entry (table : Array Lean.Json) (i : Nat) : IO Raw := do
  let some (.str s) := table[i]? | throw (IO.userError s!"missing Osaka entry {i}")
  let some raw := base64 [] s.toList | throw (IO.userError s!"invalid Base64 at {i}")
  return raw

/-- Replay the archived browser demonstration from its original local pin.
    Walk the shared 48 links once, check the gap's header at 26, then
    resume for the remaining 16 links to the paid publication at 10.
    The local pin in this fixture does not establish beacon finality. -/
def webFixture (file : System.FilePath) : IO Unit := do
  let .ok (.arr table) := Lean.Json.parse (← IO.FS.readFile file)
    | throw (IO.userError "expected an Osaka capture array")
  let pin ← entry table 0
  let paid ← entry table 1
  let gap ← entry table 2
  if pin.length != 100 || paid.length != 596 || gap.length != 596 then
    throw (IO.userError "invalid local pin or order length")
  let scope : Scope := ⟨big ((paid.drop 156).take 32), big ((pin.drop 32).take 8),
    big ((pin.drop 40).take 20), big ((pin.drop 60).take 32)⟩
  let head : Head := ⟨0, 0, 0, big (pin.take 32), 0⟩
  let mut cursor := start scope head
  let mut total := 0
  for (target, key, order) in [(26, 4, gap), (10, 3, paid)] do
    let heights := (List.range' (target+1) (74 - cursor.links - target)).reverse
    let headers ← heights.mapM (entry table)
    let raw := headers.flatten
    let some page := rawPage raw | throw (IO.userError "bad historical packet")
    if page != headers then throw (IO.userError "RLP boundaries disagree")
    if target = 26 then
      let some h := fields (headers.headD []) | throw (IO.userError "missing tip")
      if h.height != 74 || h.stamp != big (pin.drop 92) then
        throw (IO.userError "wrong execution tip metadata")
    let some next := advance reader cursor page | throw (IO.userError "broken history path")
    cursor := next
    total := total + raw.length
    let bundle ← entry table key
    if fieldAt bundle 1 != some order || big ((order.drop 156).take 32) != scope.spine ||
        big ((order.drop 96).take 8) != scope.chain || big ((order.drop 104).take 20) != scope.vault then
      throw (IO.userError "receipt order or scope mismatch")
    let some header := fieldAt bundle 2 | throw (IO.userError "missing evidence header")
    let some result := checkTarget reader cursor header
      | throw (IO.userError "wrong historical target")
    if result.height != target || cursor.links + target != 74 then
      throw (IO.userError "wrong target height")
    IO.println s!"Osaka 74 -> {target}: {cursor.links} links, {total} header bytes, target time {result.stamp}"

/-- Every consumed header, including the bundle's target and every
    intermediate child, has the exact 21-field canonical representation. -/
theorem chain_bytes {pin : Nat} {xs : Page} {tip t : Header} {target raw : Raw}
    (path : History.Chain reader pin xs tip target t) (used : raw ∈ xs ++ [target]) :
    raw.length ≤ 4096 ∧ ∃ fs v,
      fs.length = 21 ∧ encode fs = raw ∧ project fs = some v := by
  induction path with
  | here a =>
    simp at used
    subst raw
    obtain ⟨size, fs, count, enc, parsed⟩ := canonical a.2.2
    exact ⟨size, fs, _, count, enc, parsed⟩
  | parent a _ _ _ ih =>
    rcases List.mem_cons.mp used with eq | mem
    · subst raw
      obtain ⟨size, fs, count, enc, parsed⟩ := canonical a.2.2
      exact ⟨size, fs, _, count, enc, parsed⟩
    · exact ih mem

theorem archive_bytes {src : List Raw} {decoded : List Page}
    (ok : src.mapM rawPage = some decoded) : decoded.flatten.flatten = src.flatten := by
  induction src generalizing decoded with
  | nil => simp at ok; subst decoded; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨p, head, h₁⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest, tail, h₂⟩ := Option.bind_eq_some_iff.mp h₁
    change some (p :: rest) = some decoded at h₂
    cases h₂
    simp only [List.flatten_cons, List.flatten_append, rawPage_bytes head, ih tail]

/-- Reframing the archive is harmless. If successful raw reads from the
    same admitted head agree on target height, both the whole concatenated
    ancestry and the target bytes must agree under scoped hash binding. -/
theorem historical_unique {scope : Scope} {head : Head} {p q : List Raw} {a b : Raw}
    {h g : Header} (left : historical scope head p a = some h)
    (right : historical scope head q b = some g)
    (height : h.height = g.height)
    (bind : ∀ x y s t, fieldAt a 2 = some x → fieldAt b 2 = some y →
      p.mapM rawPage = some s → q.mapM rawPage = some t →
      Binds reader (s.flatten ++ [x]) (t.flatten ++ [y])) :
    p.flatten = q.flatten ∧ fieldAt a 2 = fieldAt b 2 ∧ h = g := by
  unfold historical at left right
  obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨s, hs, ok⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨t, ht, yes⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨flat, eq, result⟩ := unique_target ok yes height (bind _ _ _ _ hx hy hs ht)
  rw [← archive_bytes hs, ← archive_bytes ht, flat, hx, hy, eq]
  exact ⟨rfl, rfl, result⟩

end Dreggference.Finality.Osaka
