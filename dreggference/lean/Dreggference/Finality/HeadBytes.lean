-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dreggference.Finality.Core
import Dreggference.Finality.History

/-!
The account data of an Ethereum checkpoint, in bytes, and what a writer of it may change.
The writer that this is of was a program built into a private Solana validator
(`dreggference-eth-checkpoint`, removed with revision bcd571a69). The 212 bytes are still the first
part of the head that `dreggference-fill-adapter` keeps (`src/light.rs`), which has the network's
bytes after them and advances by its own instruction 12. No theorem is about that instruction:
`commit_exact` and `write_slices` say what the removed writer did. The caller must authenticate the
program, account address and privileges, and check the certificate.
The final tag is independent of the execution block's value.
-/
namespace Dreggference.Finality.HeadBytes
open Dreggference.Tactics
set_option autoImplicit false

abbrev Bytes := List UInt8

def be (width x : Nat) : Bytes := (leBytes x width).reverse

def readBE (xs : Bytes) : Nat := decodeLeBytes xs.reverse

theorem be_length (n x : Nat) : (be n x).length = n := by
  simp [be, leBytes_length]

theorem read_be {n x : Nat} (h : x < 256 ^ n) : readBE (be n x) = x := by
  simpa [be, readBE] using decodeLeBytes_leBytes n x h

private theorem le_roundtrip (xs : Bytes) :
    leBytes (decodeLeBytes xs) xs.length = xs := by
  induction xs with
  | nil => simp [leBytes]
  | cons b xs ih =>
    rw [List.length_cons, leBytes_succ, decodeLeBytes]
    have hb : b.toNat < 256 := b.toNat_lt
    have first : UInt8.ofNat (b.toNat + 256 * decodeLeBytes xs) = b := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      omega
    have rest : (b.toNat + 256 * decodeLeBytes xs) / 256 = decodeLeBytes xs := by omega
    rw [first, rest, ih]

private theorem le_bound (xs : Bytes) : decodeLeBytes xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons, Nat.pow_succ', decodeLeBytes]
    have : b.toNat < 256 := b.toNat_lt
    omega

theorem be_read {xs : Bytes} {n : Nat} (h : xs.length = n) :
    be n (readBE xs) = xs := by
  subst n
  simpa [be, readBE] using congrArg List.reverse (le_roundtrip xs.reverse)

theorem read_bound {xs : Bytes} {n : Nat} (h : xs.length = n) :
    readBE xs < 256 ^ n := by
  simpa [readBE, h] using le_bound xs.reverse

def tag (done : Bool) : Bytes :=
  if done then "DRGXCP02".toUTF8.data.toList else "DRGXIN02".toUTF8.data.toList

theorem tag_length (f : Bool) : (tag f).length = 8 := by
  cases f <;> decide

theorem distinct_tags : tag false ≠ tag true := by decide

/-- Witness of the canonical 212-byte layout. Lengths are checked
separately so this remains an ordinary executable split on a list. -/
structure Fields where
  kind : Bytes
  scope : Bytes
  block : Bytes
  laneTail : Bytes
  beacon : Bytes
  slot : Bytes
  genesis : Bytes
  observed : Bytes

def Fields.valid (v : Fields) : Prop :=
  v.kind.length = 8 ∧ v.scope.length = 32 ∧ v.block.length = 32 ∧
  v.laneTail.length = 60 ∧ v.beacon.length = 32 ∧ v.slot.length = 8 ∧
  v.genesis.length = 32 ∧ v.observed.length = 8

def Fields.bytes (v : Fields) : Bytes :=
  v.kind ++ (v.scope ++ (v.block ++ (v.laneTail ++ (v.beacon ++ (v.slot ++
    (v.genesis ++ v.observed))))))

def fields (b : Bytes) : Fields :=
  ⟨b.take 8, (b.drop 8).take 32, (b.drop 40).take 32, (b.drop 72).take 60,
   (b.drop 132).take 32, (b.drop 164).take 8, (b.drop 172).take 32, b.drop 204⟩

theorem fields_valid {b : Bytes} (h : b.length = 212) : (fields b).valid := by
  simp [Fields.valid, fields, h]

theorem Fields.size {v : Fields} (h : v.valid) : v.bytes.length = 212 := by
  rcases h with ⟨k,s,b,t,r,n,g,o⟩
  simp [Fields.bytes,k,s,b,t,r,n,g,o]

private theorem take_eq {x : Bytes} {n : Nat} (h : x.length = n) (y : Bytes) :
    (x ++ y).take n = x := by rw [← h, List.take_left]

private theorem drop_more {x : Bytes} {n : Nat} (h : x.length = n) (y : Bytes) :
    ((x ++ y).drop n) = y := by rw [← h, List.drop_left]

theorem fields_bytes (b : Bytes) : (fields b).bytes = b := by
  simp only [fields, Fields.bytes]
  rw [show b.drop 204 = (b.drop 172).drop 32 by rw [List.drop_drop],
      List.take_append_drop, show b.drop 172 = (b.drop 164).drop 8 by rw [List.drop_drop],
      List.take_append_drop, show b.drop 164 = (b.drop 132).drop 32 by rw [List.drop_drop],
      List.take_append_drop, show b.drop 132 = (b.drop 72).drop 60 by rw [List.drop_drop],
      List.take_append_drop, show b.drop 72 = (b.drop 40).drop 32 by rw [List.drop_drop],
      List.take_append_drop, show b.drop 40 = (b.drop 8).drop 32 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]

theorem Fields.unpack {v : Fields} (h : v.valid) : fields v.bytes = v := by
  rcases h with ⟨k,s,b,t,r,n,g,o⟩
  simp (disch := simp_all) only [fields, Fields.bytes, List.drop_append, k,s,b,t,r,n,g, List.drop_zero,List.drop_eq_nil_of_le, List.nil_append,
    Nat.reduceSub, take_eq k,take_eq s,take_eq b,take_eq t,take_eq r,take_eq n,take_eq g]

/-- Immutable policy as one 124-byte big-endian integer:
spine scope (32), big-endian chain ID (8), vault (20), code hash (32),
genesis validators root (32). The observed slot bound is also retained,
at offset 204, since the native program never writes it. -/
def laneBytes (v : Fields) := v.scope ++ (v.laneTail ++ v.genesis)

def Fits (h : Head) : Prop :=
  h.lane < 256^124 ∧ h.beacon < 256^32 ∧ h.slot < 256^8 ∧
  h.block < 256^32 ∧ h.observed < 256^8

def layout (f : Bool) (h : Head) : Fields :=
  let lane := be 124 h.lane
  ⟨tag f, lane.take 32, be 32 h.block, (lane.drop 32).take 60,
   be 32 h.beacon, be 8 h.slot, lane.drop 92, be 8 h.observed⟩

def encode (finalized : Bool) (h : Head) := (layout finalized h).bytes

def Fields.head (v : Fields) : Head :=
  ⟨readBE (laneBytes v), readBE v.beacon, readBE v.slot, readBE v.block, readBE v.observed⟩

def parseTag (xs : Bytes) : Option Bool :=
  if xs = tag false then some false else if xs = tag true then some true else none

def decode (b : Bytes) : Option (Bool × Head) :=
  if b.length = 212 then
    let v := fields b
    (parseTag v.kind).map (fun f => (f, v.head))
  else none

theorem layout_valid (f : Bool) (h : Head) : (layout f h).valid := by
  simp [Fields.valid, layout, tag_length, be_length]

theorem encode_length (f : Bool) (h : Head) : (encode f h).length = 212 :=
  Fields.size (layout_valid f h)

theorem fields_encode (f : Bool) (h : Head) : fields (encode f h) = layout f h :=
  Fields.unpack (layout_valid f h)

theorem layout_lane (f : Bool) (h : Head) : laneBytes (layout f h) = be 124 h.lane := by
  simp only [layout, laneBytes]
  rw [show (be 124 h.lane).drop 92 = ((be 124 h.lane).drop 32).drop 60 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]

theorem Fields.head_fits {v : Fields} (ok : v.valid) : Fits v.head := by
  rcases ok with ⟨_,s,b,t,r,n,g,o⟩
  exact ⟨read_bound (by simp [laneBytes,s,t,g]),read_bound r,read_bound n,
    read_bound b, read_bound o⟩

theorem layout_head (f : Bool) {h : Head} (ok : Fits h) : (layout f h).head = h := by
  rcases ok with ⟨l,r,n,b,o⟩
  unfold Fields.head
  rw [layout_lane, read_be l]
  simp only [layout, read_be r, read_be n, read_be b, read_be o]

theorem Fields.repack {v : Fields} {f : Bool} (ok : v.valid) (tagged : v.kind = tag f) :
    layout f v.head = v := by
  rcases ok with ⟨_,s,b,t,r,n,g,o⟩
  have laneLength : (laneBytes v).length = 124 := by simp [laneBytes,s,t,g]
  simp only [layout, Fields.head, be_read laneLength, be_read r, be_read n, be_read b, be_read o, ← tagged]
  unfold laneBytes
  rw [show (v.scope ++ (v.laneTail ++ v.genesis)).drop 92 =
        ((v.scope ++ (v.laneTail ++ v.genesis)).drop 32).drop 60 by rw [List.drop_drop],
      take_eq s, drop_more s, take_eq t, drop_more t]

theorem parseTag_exact {xs : Bytes} {f : Bool} : parseTag xs = some f ↔ xs = tag f := by
  cases f <;> unfold parseTag <;> split <;> simp_all [distinct_tags]

theorem decode_encode (f : Bool) {h : Head} (ok : Fits h) :
    decode (encode f h) = some (f,h) := by
  have ht : parseTag (layout f h).kind = some f := parseTag_exact.mpr rfl
  simp only [decode, encode_length, ↓reduceIte, fields_encode, layout_head f ok, ht, Option.map_some]

theorem decode_exact {b : Bytes} {f : Bool} {h : Head} :
    decode b = some (f,h) ↔ Fits h ∧ b = encode f h := by
  constructor
  · unfold decode
    split
    · next size =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq]
      rintro ⟨k, htag, rfl, rfl⟩
      have hv := fields_valid size
      exact ⟨Fields.head_fits hv, by rw [encode, Fields.repack hv (parseTag_exact.mp htag), fields_bytes]⟩
    · simp
  · rintro ⟨ok,rfl⟩
    exact decode_encode f ok

/-- The exact four writes made by advance, valid only after the native
length/tag, finalization evidence and caller-selected expected block checks.
Every other field is copied byte-for-byte from the same account. -/
def applyVote (b : Bytes) (v : Vote) : Bytes :=
  { fields b with
    kind := tag true, block := be 32 v.block
    beacon := be 32 v.beacon, slot := be 8 v.finalized }.bytes

theorem applyVote_encode (f : Bool) (h : Head) (v : Vote) :
    applyVote (encode f h) v = encode true (h.install v) := by
  rw [applyVote, fields_encode]
  rfl

/-- The direct-tip adapter data projection, before observation-specific checks.
The history cursor path has a different owner and a separate format. -/
def adapter (b : Bytes) : Option (Bytes × Bytes) :=
  if b.length = 212 ∧ b.take 8 = tag true then
    some ((b.drop 8).take 32, (b.drop 40).take 92)
  else none

def projection (h : Head) : Bytes × Bytes :=
  let lane := be 124 h.lane
  (lane.take 32, be 32 h.block ++ (lane.drop 32).take 60)

theorem Fields.pin {v : Fields} (ok : v.valid) :
    (v.bytes.drop 40).take 92 = v.block ++ v.laneTail := by
  rcases ok with ⟨k,s,b,t,_,_,_,_⟩
  rw [show v.bytes.drop 40 = (v.bytes.drop 8).drop 32 by rw [List.drop_drop],
      Fields.bytes, drop_more k, drop_more s, ← List.append_assoc v.block v.laneTail,
      take_eq (show (v.block ++ v.laneTail).length = 92 by simp [b,t])]

theorem adapter_encode (f : Bool) (h : Head) :
    adapter (encode f h) = if f then some (projection h) else none := by
  have tagEq : (encode f h).take 8 = tag f := congrArg Fields.kind (fields_encode f h)
  have scopeEq : ((encode f h).drop 8).take 32 = (layout f h).scope :=
    congrArg Fields.scope (fields_encode f h)
  have pinEq : ((encode f h).drop 40).take 92 = (layout f h).block ++ (layout f h).laneTail :=
    Fields.pin (layout_valid f h)
  cases f <;> simp [adapter, encode_length, tagEq, scopeEq, pinEq, projection, layout, distinct_tags]

theorem adapter_exact {b scopeBytes pin : Bytes} :
    adapter b = some (scopeBytes, pin) ↔
    ∃ h, Fits h ∧ b = encode true h ∧ projection h = (scopeBytes,pin) := by
  constructor
  · intro ok
    have guard : b.length = 212 ∧ b.take 8 = tag true := by
      unfold adapter at ok
      split at ok
      · assumption
      · contradiction
    have dec : decode b = some (true,(fields b).head) := by
      have ht : parseTag (fields b).kind = some true := parseTag_exact.mpr guard.2
      simp [decode, guard.1, ht]
    obtain ⟨fit, eq⟩ := decode_exact.mp dec
    refine ⟨_,fit,eq,?_⟩
    rw [eq, adapter_encode] at ok
    simpa using ok
  · rintro ⟨h,_,rfl,hp⟩
    simp [adapter_encode,hp]

theorem genesis_pending (lane beacon slot observed : Nat) :
    let h := Head.mk lane beacon slot 0 observed
    adapter (encode false h) = none ∧ (fields (encode false h)).block = List.replicate 32 0 := by
  intro h
  rw [adapter_encode, fields_encode]
  exact ⟨rfl, show be 32 0 = List.replicate 32 0 by decide +kernel⟩

/-- All and only the native writer's mutable slices receive the specified
values. In particular, 172..212 (genesis and observation bound) survives
both direct and rotating updates. Equality is of raw byte strings. -/
theorem write_slices {b : Bytes} (size : b.length = 212) (v : Vote) :
    let next := applyVote b v
    next.length = 212 ∧
    next.take 8 = tag true ∧
    (next.drop 8).take 32 = (b.drop 8).take 32 ∧
    (next.drop 40).take 32 = be 32 v.block ∧
    (next.drop 72).take 60 = (b.drop 72).take 60 ∧
    (next.drop 132).take 32 = be 32 v.beacon ∧
    (next.drop 164).take 8 = be 8 v.finalized ∧
    next.drop 172 = b.drop 172 := by
  let out := { fields b with
    kind := tag true, block := be 32 v.block
    beacon := be 32 v.beacon, slot := be 8 v.finalized }
  have valid : out.valid := by
    simp [out, Fields.valid, fields, size, tag_length, be_length]
  have eq : fields (applyVote b v) = out := Fields.unpack valid
  intro next
  refine ⟨Fields.size valid, congrArg Fields.kind eq, congrArg Fields.scope eq,
    congrArg Fields.block eq, congrArg Fields.laneTail eq,
    congrArg Fields.beacon eq, congrArg Fields.slot eq, ?_⟩
  have suffix (raw : Bytes) : raw.drop 172 = (fields raw).genesis ++ (fields raw).observed := by
    simp only [fields]
    rw [show raw.drop 204 = (raw.drop 172).drop 32 by rw [List.drop_drop],List.take_append_drop]
  rw [suffix next, suffix b, show fields next = out from eq]

/-- Only an already checked leaf may reach this boundary. The exact full-width
expected block must agree before any write. Reject oversized abstract Nats
instead of silently truncating them onto the wire. -/
def commit (raw expected : Bytes) (accepted : Option Vote) : Option Bytes :=
  match decode raw, accepted with
  | some _, some v =>
    if v.beacon < 256^32 ∧ v.block < 256^32 ∧ v.finalized < 256^8 ∧ expected = be 32 v.block then
      some (applyVote raw v)
    else none
  | _, _ => none

theorem commit_exact {raw expected next : Bytes} {accepted : Option Vote} :
    commit raw expected accepted = some next ↔
    ∃ f h v, decode raw = some (f,h) ∧ accepted = some v ∧
      Fits (h.install v) ∧ expected = be 32 v.block ∧ next = encode true (h.install v) := by
  unfold commit
  constructor
  · intro ok
    cases d : decode raw with
    | none => simp [d] at ok
    | some x =>
      obtain ⟨f,h⟩ := x
      cases accepted with
      | none => simp [d] at ok
      | some v =>
        obtain ⟨fit, eq⟩ := decode_exact.mp d
        simp only [d] at ok
        split at ok
        · next guards =>
          obtain ⟨r,b,n,k⟩ := guards
          refine ⟨f,h,v,rfl,rfl,⟨fit.1,r,n,b,fit.2.2.2.2⟩,k,?_⟩
          rw [eq, applyVote_encode] at ok
          exact (Option.some.inj ok).symm
        · contradiction
  · rintro ⟨f,h,v,d,rfl,fit,k,rfl⟩
    simp only [d]
    rw [ite_eq_left ⟨fit.2.1,fit.2.2.2.1,fit.2.2.1,k⟩,(decode_exact.mp d).2,applyVote_encode]

/-- The 60-byte tail inside the direct adapter's Checkpoint. -/
def target (s : History.Scope) : Bytes := be 8 s.chain ++ (be 20 s.vault ++ be 32 s.code)

def packLane (s : History.Scope) (genesis : Nat) : Nat :=
  readBE (be 32 s.spine ++ (target s ++ be 32 genesis))

def scope (h : Head) : History.Scope :=
  let v := layout true h
  ⟨readBE v.scope, readBE (v.laneTail.take 8),
   readBE ((v.laneTail.drop 8).take 20), readBE (v.laneTail.drop 28)⟩

def genesisRoot (h : Head) := readBE (layout true h).genesis

def ScopeFits (s : History.Scope) : Prop :=
  s.spine < 256^32 ∧ s.chain < 256^8 ∧ s.vault < 256^20 ∧ s.code < 256^32

theorem target_length (s : History.Scope) : (target s).length = 60 := by
  simp [target,be_length]

theorem packLane_bound (s : History.Scope) (g : Nat) : packLane s g < 256^124 :=
  read_bound (by simp [target_length,be_length])

theorem packLane_bytes (s : History.Scope) (g : Nat) :
    be 124 (packLane s g) = be 32 s.spine ++ (target s ++ be 32 g) :=
  be_read (by simp [target_length,be_length])

theorem lane_parts (f : Bool) {h : Head} {s : History.Scope} {g : Nat}
    (eq : h.lane = packLane s g) :
    (layout f h).scope = be 32 s.spine ∧ (layout f h).laneTail = target s ∧
    (layout f h).genesis = be 32 g := by
  simp only [layout, eq, packLane_bytes]
  rw [show (be 32 s.spine ++ (target s ++ be 32 g)).drop 92 =
        ((be 32 s.spine ++ (target s ++ be 32 g)).drop 32).drop 60 by rw [List.drop_drop],
      take_eq (be_length 32 s.spine), drop_more (be_length 32 s.spine),
      take_eq (target_length s), drop_more (target_length s)]
  exact ⟨rfl,rfl,rfl⟩

theorem scope_roundtrip {h : Head} {s : History.Scope} {g : Nat}
    (eq : h.lane = packLane s g) (ok : ScopeFits s) (bound : g < 256^32) :
    scope h = s ∧ genesisRoot h = g := by
  obtain ⟨sp,ch,va,co⟩ := ok
  obtain ⟨x,y,z⟩ := lane_parts true eq
  simp only [scope,genesisRoot,x,y,z,read_be sp,read_be bound,target]
  rw [show (be 8 s.chain ++ (be 20 s.vault ++ be 32 s.code)).drop 28 =
        ((be 8 s.chain ++ (be 20 s.vault ++ be 32 s.code)).drop 8).drop 20 by rw [List.drop_drop],
      take_eq (be_length 8 s.chain), drop_more (be_length 8 s.chain),
      take_eq (be_length 20 s.vault), drop_more (be_length 20 s.vault),
      read_be ch, read_be va, read_be co]
  exact ⟨rfl,trivial⟩

/-- The width of every decoded field is determined by the checkpoint layout.
This says nothing about recovering arbitrary naturals supplied to `packLane`. -/
theorem scope_fits (h : Head) : ScopeFits (scope h) ∧ genesisRoot h < 256^32 := by
  obtain ⟨_, sp, _, tail, _, _, g, _⟩ := layout_valid true h
  refine ⟨⟨read_bound sp, ?_, ?_, ?_⟩, read_bound g⟩
  · exact read_bound (xs := (layout true h).laneTail.take 8) (by simp [tail])
  · exact read_bound (xs := ((layout true h).laneTail.drop 8).take 20) (by simp [tail])
  · exact read_bound (xs := (layout true h).laneTail.drop 28) (by simp [tail])

/-- Re-enrolling a decoded scope and genesis root preserves all five fields. -/
theorem repacked_scope {old new : Head}
    (eq : new.lane = packLane (scope old) (genesisRoot old)) :
    scope new = scope old ∧ genesisRoot new = genesisRoot old :=
  scope_roundtrip eq (scope_fits old).1 (scope_fits old).2

/-- Rust genesis starts zero-initialized. Pending and finalized heads can
have exactly the same payload but only the latter projects to a tip. -/
def genesis (s : History.Scope) (g beacon slot observed : Nat) : Bytes :=
  encode false ⟨packLane s g,beacon,slot,0,observed⟩

theorem genesis_bytes (s : History.Scope) (g beacon slot observed : Nat) :
    genesis s g beacon slot observed =
      tag false ++ (be 32 s.spine ++ (List.replicate 32 0 ++ (target s ++
        (be 32 beacon ++ (be 8 slot ++ (be 32 g ++ be 8 observed)))))) := by
  let h : Head := ⟨packLane s g,beacon,slot,0,observed⟩
  obtain ⟨x,y,z⟩ := lane_parts false (show h.lane = packLane s g by rfl)
  change (layout false h).bytes = _
  rw [Fields.bytes, x,y,z,show (layout false h).block = List.replicate 32 0 from
    show be 32 0 = List.replicate 32 0 by decide +kernel]
  rfl

/-- Adapter's Checkpoint::decode over the 92-byte pin and the separate
scope. This path makes no claims about any history cursor. -/
def readAdapter (b : Bytes) : Option (History.Scope × Nat) := do
  let (spine,pin) ← adapter b
  if pin.length ≠ 92 then return ← none
  return (⟨readBE spine, readBE ((pin.drop 32).take 8),
           readBE ((pin.drop 40).take 20), readBE (pin.drop 60)⟩,
          readBE (pin.take 32))

theorem readAdapter_encode (f : Bool) {h : Head} (fit : Fits h) :
    readAdapter (encode f h) = if f then some (scope h,h.block) else none := by
  cases f with
  | false => simp [readAdapter,adapter_encode]
  | true =>
    have len : (projection h).2.length = 92 := by simp [projection,be_length]
    let tail := (layout true h).laneTail
    have pin : (projection h).2 = be 32 h.block ++ tail := rfl
    have chain : (be 32 h.block ++ tail).drop 40 = tail.drop 8 := by
      rw [show (be 32 h.block ++ tail).drop 40 = ((be 32 h.block ++ tail).drop 32).drop 8 by
        rw [List.drop_drop], drop_more (be_length 32 h.block)]
    have code : (be 32 h.block ++ tail).drop 60 = tail.drop 28 := by
      rw [show (be 32 h.block ++ tail).drop 60 = ((be 32 h.block ++ tail).drop 32).drop 28 by
        rw [List.drop_drop], drop_more (be_length 32 h.block)]
    simp [readAdapter, adapter_encode, len]
    rw [pin,chain,code,drop_more (be_length 32 h.block),
        take_eq (be_length 32 h.block),read_be fit.2.2.2.1]
    exact ⟨rfl,rfl⟩

theorem readAdapter_exact {b : Bytes} {s : History.Scope} {k : Nat} :
    readAdapter b = some (s,k) ↔ ∃ h, Fits h ∧ b = encode true h ∧ s = scope h ∧ k = h.block := by
  constructor
  · intro ok
    cases e : adapter b with
    | none => simp [readAdapter, e] at ok
    | some pin =>
      obtain ⟨spine,pin⟩ := pin
      obtain ⟨h,fit,rfl,_⟩ := adapter_exact.mp e
      rw [readAdapter_encode true fit] at ok
      exact ⟨h,fit,rfl,by simpa using (congrArg Prod.fst (Option.some.inj ok)).symm,
        by simpa using (congrArg Prod.snd (Option.some.inj ok)).symm⟩
  · rintro ⟨h,fit,rfl,rfl,rfl⟩
    exact readAdapter_encode true fit

end Dreggference.Finality.HeadBytes
