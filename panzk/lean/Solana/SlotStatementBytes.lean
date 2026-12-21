-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotReceiveBytes
import Solana.SlotReceipt
import Dsig.Tactics.StdAxioms

/-!
# Prefix-freedom of `held`, suffix injectivity of `input`, and the `SLOTSTM1` statement wire form

`Solana.SlotReceiveBytes` proves that `shared` (the compiled reader of a receipt's shared fields)
reads `r` if and only if the bytes are `SlotReceipt.encode r` for an `r` that fits (`shared_iff`,
`shared_injective`). Two pieces of the compiled FFI boundary (`receiveBytes` / `dww_slot_receive`,
linked by `panzk-zkvm` `solana_slot`) remained outside those theorems:

1. **Prefix-freedom of `held` and unconditional suffix injectivity (`held_prefixFree`,
   `input_append_iff`, `input_prefix_injective`).** Because `held` reads only within the prefix it
   consumes, running `input` on `pfx ++ s` for any valid held prefix `pfx` (`Reader.at held pfx 0 =
   .ok (h0, pfx.size)`, what `Held::lean_prefix` produces) always stops `held` at `pfx.size` with
   `h0` and reads `s` whole as `shared`. Two receipts' shared byte slices `s1, s2` accepted under
   the same held prefix with the same decoded `SlotReceipt` therefore satisfy `s1 = s2` without
   assuming equal prefix offsets in advance.
   That `Held::lean_prefix` writes such a prefix is a hypothesis here, not a theorem.
2. **The `SLOTSTM1` statement encoding and its reader (`statementInput`, `statementInput_iff`,
   `statementInput_encode`, `statement_encode_injective`, `encode_ne_refuse`,
   `receiveBytes_decode_iff`).** `statementInput` mirrors Rust's `Statement::decode`
   (`panzk-zkvm/src/solana_slot.rs`): the `"SLOTSTM1"` magic, the `1` tag byte, every fixed-width
   and length-prefixed field of `StatementWire`, strict `0`/`1` inclusion bits, and zero trailing
   bytes. Every `Statement` whose wire fields fit the format widths (`StatementWire.Fits`) writes
   via `Solana.SlotReceipt.encode` to bytes that `statementInput` reads back uniquely to
   `st.wire`, never collides with `refuse why`, and composes with `receiveBytes` end to end.
-/

namespace Solana.SlotReceipt

set_option autoImplicit false

open PanZk.Passkey (beNat beBytes)

/-! ## Prefix-freedom of `Reader` and `held` -/

/-- `a`'s bytes are a prefix of `b`'s bytes. -/
def BytePrefix (a b : ByteArray) : Prop :=
  ∃ tail : Bytes, b.data.toList = a.data.toList ++ tail

theorem append_data_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

theorem append_size (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  rw [size_eq, size_eq, size_eq, append_data_toList, List.length_append]

theorem bytePrefix_append (a s : ByteArray) : BytePrefix a (a ++ s) :=
  ⟨s.data.toList, append_data_toList a s⟩

theorem bytePrefix_size {a b : ByteArray} (h : BytePrefix a b) : a.size ≤ b.size := by
  obtain ⟨tail, ht⟩ := h
  rw [size_eq a, size_eq b, ht, List.length_append]
  omega

theorem bytePrefix_extract {a b : ByteArray} (h : BytePrefix a b) {o e : Nat} (he : e ≤ a.size) :
    (b.extract o e).toList = (a.extract o e).toList := by
  obtain ⟨tail, ht⟩ := h
  rw [toList_eq, toList_eq, extract_list, extract_list, ht]
  have hal : a.data.toList.length = a.size := (size_eq a).symm
  by_cases ho : o ≤ a.size
  · rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have hz : e - o = 0 := by omega
    simp [hz]

/-- A reader that never inspects `b.size` except to check `o + n ≤ b.size` returns the same value
and end offset on any extension `b2` of `b1`. -/
def PrefixFree {α : Type} (f : Reader α) : Prop :=
  ∀ (b1 b2 : ByteArray), BytePrefix b1 b2 → ∀ (o : Nat), o ≤ b1.size → ∀ (a : α) (e : Nat),
    Reader.at f b1 o = .ok (a, e) → e ≤ b1.size ∧ Reader.at f b2 o = .ok (a, e)

theorem prefixFree_pure {α : Type} (x : α) : PrefixFree (pure x) := by
  intro b1 b2 _ o ho a e h
  obtain ⟨rfl, rfl⟩ := (at_pure x a b1 o e).1 h
  exact ⟨ho, (at_pure x x b2 o o).2 ⟨rfl, rfl⟩⟩

theorem prefixFree_throw {α : Type} (why : String) : PrefixFree (throw why : Reader α) := by
  intro b1 _ _ o _ a e h
  exact absurd h (not_at_throw why a b1 o e)

theorem prefixFree_ite {α : Type} (c : Bool) {t f : Reader α}
    (ht : PrefixFree t) (hf : PrefixFree f) : PrefixFree (if c then t else f) := by
  cases c
  · exact hf
  · exact ht

theorem prefixFree_bind {α β : Type} {f : Reader α} {g : α → Reader β}
    (hf : PrefixFree f) (hg : ∀ x, PrefixFree (g x)) : PrefixFree (f >>= g) := by
  intro b1 b2 hp o ho c e h
  obtain ⟨x, m, h1, h2⟩ := (at_bind f g b1 o c e).1 h
  obtain ⟨hm, h1'⟩ := hf b1 b2 hp o ho x m h1
  obtain ⟨he, h2'⟩ := hg x b1 b2 hp m hm c e h2
  exact ⟨he, (at_bind f g b2 o c e).2 ⟨x, m, h1', h2'⟩⟩

theorem prefixFree_bytes (n : Nat) : PrefixFree (bytes n) := by
  intro b1 b2 hp o _ a e h
  rw [bytes_run] at h ⊢
  split at h
  · next hle =>
    cases h
    have hle2 : o + n ≤ b2.size := Nat.le_trans hle (bytePrefix_size hp)
    rw [ite_eq_left hle2, bytePrefix_extract hp hle]
    exact ⟨hle, rfl⟩
  · cases h

theorem prefixFree_le (n : Nat) : PrefixFree (le n) :=
  prefixFree_bind (prefixFree_bytes n) fun _ => prefixFree_pure _

theorem prefixFree_forIn {α : Type} {f : Reader α} (hf : PrefixFree f) :
    ∀ (idx : List Nat) (acc : Array α),
      PrefixFree (forIn idx acc fun _ out => do return ForInStep.yield (out.push (← f)))
  | [], acc => by
    intro b1 b2 hp o ho a e h
    rw [List.forIn_nil] at h ⊢
    exact prefixFree_pure acc b1 b2 hp o ho a e h
  | _ :: idx, acc => by
    intro b1 b2 hp o ho a e h
    rw [List.forIn_cons] at h ⊢
    simp only [bind_assoc, pure_bind] at h ⊢
    exact (prefixFree_bind hf fun x => prefixFree_forIn hf idx (acc.push x)) b1 b2 hp o ho a e h

theorem prefixFree_many {α : Type} (n : Nat) {f : Reader α} (hf : PrefixFree f) :
    PrefixFree (many n f) := by
  intro b1 b2 hp o ho a e h
  simp only [many, Std.Legacy.Range.forIn_eq_forIn_range'] at h ⊢
  exact (prefixFree_bind (prefixFree_forIn hf _ #[]) fun out => prefixFree_pure out.toList)
    b1 b2 hp o ho a e h

theorem held_row_prefixFree : PrefixFree (do
    let vote ← bytes 32
    let node ← bytes 32
    let stake ← le 8
    let key ← bytes 48
    return (⟨PanZk.Passkey.beNat vote, PanZk.Passkey.beNat node, stake, key, (← le 1) == 1⟩ : StakeRow)) :=
  prefixFree_bind (prefixFree_bytes 32) fun _ =>
  prefixFree_bind (prefixFree_bytes 32) fun _ =>
  prefixFree_bind (prefixFree_le 8) fun _ =>
  prefixFree_bind (prefixFree_bytes 48) fun _ =>
  prefixFree_bind (prefixFree_le 1) fun _ =>
  prefixFree_pure _

/-- **`held` is prefix-free**: once a valid held prefix `pfx` is read, appending arbitrary shared
receipt bytes `s` never changes the `Held` value or the offset where `shared` begins. -/
theorem held_prefixFree : PrefixFree held := by
  unfold held
  refine prefixFree_bind (prefixFree_bytes 8) fun tag => ?_
  refine prefixFree_ite (tag == "SLOTRCV1".toUTF8.toList) ?_ ?_
  · refine prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 4) fun n =>
      prefixFree_bind (prefixFree_many n held_row_prefixFree) fun _ =>
      prefixFree_bind (prefixFree_bytes 32) fun _ =>
      prefixFree_bind (prefixFree_bytes 32) fun _ =>
      prefixFree_pure _
  · exact prefixFree_bind (prefixFree_throw _) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 8) fun _ =>
      prefixFree_bind (prefixFree_le 4) fun n =>
      prefixFree_bind (prefixFree_many n held_row_prefixFree) fun _ =>
      prefixFree_bind (prefixFree_bytes 32) fun _ =>
      prefixFree_bind (prefixFree_bytes 32) fun _ =>
      prefixFree_pure _

/-- **`input` on `pfx ++ s`**: for any held prefix `pfx` that `held` reads completely to `h0`,
`input` accepts `pfx ++ s` with `(h, r)` if and only if `h = h0` and `shared` reads `s` completely
to `r`. -/
theorem input_append_iff {pfx s : ByteArray} {h0 h : Held} {r : SlotReceipt} {e : Nat}
    (hpfx : Reader.at held pfx 0 = .ok (h0, pfx.size)) :
    Reader.at input (pfx ++ s) 0 = .ok ((h, r), e) ↔
      h = h0 ∧ Reader.at shared s 0 = .ok (r, s.size) ∧ e = (pfx ++ s).size := by
  have hp : Reader.at held (pfx ++ s) 0 = .ok (h0, pfx.size) :=
    (held_prefixFree pfx (pfx ++ s) (bytePrefix_append pfx s) 0 (Nat.zero_le _) h0 pfx.size hpfx).2
  rw [input_iff, shared_iff]
  constructor
  · rintro ⟨m, hm, rfits, hat, hsize, rfl⟩
    rw [hp] at hm
    cases hm
    rw [append_size] at hsize
    have hslen : s.size = r.encode.length := by omega
    have hdata : s.data.toList = r.encode := by
      have ex := hat.2
      rw [extract_list, append_data_toList, Nat.add_sub_cancel_left,
        List.drop_left' (size_eq pfx).symm,
        List.take_of_length_le (by rw [← size_eq s, hslen]; exact Nat.le_refl _)] at ex
      exact ex
    refine ⟨rfl, ⟨rfits, ⟨by omega, ?_⟩, by omega⟩, rfl⟩
    rw [Nat.zero_add, ← hslen, extract_all, hdata]
  · rintro ⟨rfl, ⟨rfits, hat, hs⟩, rfl⟩
    rw [Nat.zero_add] at hs
    have hdata : s.data.toList = r.encode := by
      have ex := hat.2
      rw [Nat.zero_add, ← hs, extract_all] at ex
      exact ex
    refine ⟨pfx.size, hp, rfits, ⟨?_, ?_⟩, ?_, rfl⟩
    · rw [append_size, hs]; exact Nat.le_refl _
    · rw [extract_list, append_data_toList, Nat.add_sub_cancel_left,
        List.drop_left' (size_eq pfx).symm, hdata, List.take_length]
    · rw [append_size, hs]

/-- **Unconditional suffix injectivity of `input`.** Under any valid held prefix `pfx` (as
`solana_slot::lean_receive` constructs from `Held::lean_prefix`), two shared-field byte slices
`s1` and `s2` that `input` decodes to the same `SlotReceipt` `r` are byte-for-byte identical, and
both decode the held state to `h0`. -/
theorem input_prefix_injective {pfx s1 s2 : ByteArray} {h0 h1 h2 : Held} {r : SlotReceipt} {e1 e2 : Nat}
    (hpfx : Reader.at held pfx 0 = .ok (h0, pfx.size))
    (x1 : Reader.at input (pfx ++ s1) 0 = .ok ((h1, r), e1))
    (x2 : Reader.at input (pfx ++ s2) 0 = .ok ((h2, r), e2)) :
    h1 = h0 ∧ h2 = h0 ∧ s1 = s2 := by
  obtain ⟨eh1, hs1, _⟩ := (input_append_iff hpfx).1 x1
  obtain ⟨eh2, hs2, _⟩ := (input_append_iff hpfx).1 x2
  exact ⟨eh1, eh2, shared_injective hs1 hs2⟩

/-! ## The `SLOTSTM1` statement wire format (`encode` and Rust's `Statement::decode`) -/

/-- The wire fields of `Statement` that `Solana.SlotReceipt.encode` writes and Rust's
`solana_slot::Statement::decode` reads (`poh` is checked inside `receive` and not serialized). -/
structure StatementWire where
  target : Votor.Target
  payload : Bytes
  keys : List Bytes
  bits : List Bool
  signature : Bytes
  signatures : Nat
  pubIo : List (BitVec 64)
  items : List (Bytes × Bytes × Bytes)
  deriving DecidableEq, Repr

/-- Project a `Statement` to the fields serialized on the `SLOTSTM1` wire. -/
def Statement.wire (st : Statement) : StatementWire :=
  ⟨st.target, st.payload, st.keys, st.bits, st.signature, st.signatures, st.pubIo, st.items⟩

def word64Bytes (w : BitVec 64) : Bytes := leBytes 8 w.toNat

def itemBytes (x : Bytes × Bytes × Bytes) : Bytes :=
  x.2.1 ++ (x.2.2 ++ (leBytes 4 x.1.length ++ x.1))

def statementTag : Bytes := "SLOTSTM1".toUTF8.toList ++ [1]

def targetBytes (t : Votor.Target) : Bytes :=
  leBytes 8 t.network ++ (leBytes 8 t.version ++ (leBytes 8 t.slot ++
    (beBytes 32 t.block ++ (beBytes 32 t.bank ++ (beBytes 32 t.last ++ leBytes 8 t.nanos)))))

def statementRestBytes (w : StatementWire) : Bytes :=
  (leBytes 4 w.payload.length ++ w.payload) ++
    ((leBytes 4 w.keys.length ++ w.keys.flatMap id) ++
    ((leBytes 4 w.bits.length ++ w.bits.flatMap flagBytes) ++
    (w.signature ++ (leBytes 8 w.signatures ++
    ((leBytes 4 w.pubIo.length ++ w.pubIo.flatMap word64Bytes) ++
    (leBytes 4 w.items.length ++ w.items.flatMap itemBytes))))))

def statementBodyBytes (w : StatementWire) : Bytes :=
  targetBytes w.target ++ statementRestBytes w

def statementBytes (w : StatementWire) : Bytes :=
  statementTag ++ statementBodyBytes w

def TargetFits (t : Votor.Target) : Prop :=
  t.network < 256 ^ 8 ∧ t.version < 256 ^ 8 ∧ t.slot < 256 ^ 8 ∧
    t.block < 256 ^ 32 ∧ t.bank < 256 ^ 32 ∧ t.last < 256 ^ 32 ∧ t.nanos < 256 ^ 8

def ItemFits (x : Bytes × Bytes × Bytes) : Prop :=
  x.2.1.length = 32 ∧ x.2.2.length = 64 ∧ x.1.length < 256 ^ 4

/-- Width bounds under which every field of `StatementWire` fits its `SLOTSTM1` integer or
fixed-byte slot without truncation. -/
structure StatementWire.Fits (w : StatementWire) : Prop where
  target : TargetFits w.target
  payload : w.payload.length < 256 ^ 4
  keyCount : w.keys.length < 256 ^ 4
  keys : ∀ k ∈ w.keys, k.length = 48
  bitCount : w.bits.length < 256 ^ 4
  signature : w.signature.length = 96
  signatures : w.signatures < 256 ^ 8
  pubIoCount : w.pubIo.length < 256 ^ 4
  itemCount : w.items.length < 256 ^ 4
  items : ∀ i ∈ w.items, ItemFits i

/-! ### `Solana.SlotReceipt.encode` equals `statementBytes` -/

private theorem forIn_id_yield {α σ : Type} (xs : List α) (init : σ) (f : σ → α → σ) :
    (forIn (m := Id) xs init fun x s => ForInStep.yield (f s x)) = xs.foldl f init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons]; exact ih (f init x)

private theorem foldl_push_toList (l : Bytes) (o : Array UInt8) :
    (l.foldl Array.push o).toList = o.toList ++ l := by
  induction l generalizing o with
  | nil => simp
  | cons _ _ ih => simp only [List.foldl_cons, ih, Array.toList_push, List.append_assoc, List.singleton_append]

private theorem foldl_put_toList {α : Type} (f : α → Bytes) (xs : List α) (o : Array UInt8) :
    (xs.foldl (fun acc x => (f x).foldl Array.push acc) o).toList = o.toList ++ xs.flatMap f := by
  induction xs generalizing o with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, foldl_push_toList, List.append_assoc]

private theorem foldl_puts_toList (xs : List Bytes) (o : Array UInt8) :
    (xs.foldl (List.foldl Array.push) o).toList = o.toList ++ xs.flatMap id :=
  foldl_put_toList id xs o

private theorem foldl_flag_toList (bs : List Bool) (o : Array UInt8) :
    (bs.foldl (fun acc b => acc.push (if b then 1 else 0)) o).toList = o.toList ++ bs.flatMap flagBytes := by
  induction bs generalizing o with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, Array.toList_push, List.flatMap_cons, flagBytes, List.append_assoc]

private theorem foldl_item_toList (xs : List (Bytes × Bytes × Bytes)) (o : Array UInt8) :
    (xs.foldl (fun acc x =>
      List.foldl Array.push
        (List.foldl Array.push
          (List.foldl Array.push (List.foldl Array.push acc x.2.1) x.2.2)
          (leBytes 4 x.1.length))
        x.1) o).toList = o.toList ++ xs.flatMap itemBytes := by
  induction xs generalizing o with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m, k, g⟩ := x
    simp only [List.foldl_cons, List.flatMap_cons, ih, foldl_push_toList, itemBytes, List.append_assoc]

/-- The imperative writer `Solana.SlotReceipt.encode` produces `statementBytes st.wire`. -/
theorem encode_data_toList (st : Statement) :
    (Solana.SlotReceipt.encode st).data.toList = statementBytes st.wire := by
  unfold Solana.SlotReceipt.encode statementBytes statementTag statementBodyBytes
    targetBytes statementRestBytes Statement.wire
  simp only [Id.run, bind, pure, forIn_id_yield]
  rw [foldl_item_toList, foldl_push_toList,
    foldl_put_toList (fun w : BitVec 64 => leBytes 8 w.toNat),
    foldl_push_toList, foldl_push_toList, foldl_push_toList,
    foldl_flag_toList, foldl_push_toList, foldl_puts_toList, foldl_puts_toList]
  rw [show word64Bytes = fun w : BitVec 64 => leBytes 8 w.toNat from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, id, Array.toList_push, List.append_assoc, List.append_nil]

/-- `encode st` and `refuse why` never collide: byte `8` is `1` on an encoded statement and `0` on
every refusal. -/
theorem encode_ne_refuse (st : Statement) (why : String) :
    Solana.SlotReceipt.encode st ≠ refuse why := by
  intro h
  have hd : (Solana.SlotReceipt.encode st).data.toList = (refuse why).data.toList := by rw [h]
  rw [encode_data_toList] at hd
  have hr : (refuse why).data.toList =
      "SLOTSTM1".toUTF8.toList ++ (0 :: why.toUTF8.data.toList) := by
    unfold refuse
    rw [append_data_toList, ByteArray.push, Array.toList_push, ← toList_eq]
    simp [List.append_assoc]
  rw [hr] at hd
  unfold statementBytes statementTag at hd
  rw [List.append_assoc] at hd
  have tail := (List.append_inj hd rfl).2
  cases tail

/-! ### Compositional `Reads` combinators (`Reads.pair`, `Reads.iso`) and the `SLOTSTM1` reader -/

def rpair {α β : Type} (f : Reader α) (g : Reader β) : Reader (α × β) :=
  f >>= fun a => g >>= fun b => pure (a, b)

def riso {α β : Type} (f : Reader α) (to : α → β) : Reader β :=
  f >>= fun a => pure (to a)

theorem Reads.pair {α β : Type} {f : Reader α} {ea : α → Bytes} {fa : α → Prop}
    {g : Reader β} {eb : β → Bytes} {fb : β → Prop}
    (hf : Reads f ea fa) (hg : Reads g eb fb) :
    Reads (rpair f g) (fun p => ea p.1 ++ eb p.2) (fun p => fa p.1 ∧ fb p.2) := by
  intro b o ho p e
  obtain ⟨x, y⟩ := p
  simp only [rpair, at_bind, at_pure, hf b o ho, at_append, List.length_append]
  constructor
  · rintro ⟨x', m1, ⟨fx, ax, rfl⟩, y', m2, hy, heq, rfl⟩
    obtain ⟨fy, ay, rfl⟩ := (hg b _ ax.1 y' m2).1 hy
    cases heq
    exact ⟨⟨fx, fy⟩, ⟨ax, ay⟩, by omega⟩
  · rintro ⟨⟨fx, fy⟩, ⟨ax, ay⟩, rfl⟩
    exact ⟨x, _, ⟨fx, ax, rfl⟩, y, _,
      (hg b _ ax.1 y _).2 ⟨fy, ay, rfl⟩, rfl, by omega⟩

theorem Reads.iso {α β : Type} {f : Reader α} {ea : α → Bytes} {fa : α → Prop}
    (hf : Reads f ea fa) (to : α → β) (back : β → α)
    (h1 : ∀ y, to (back y) = y) (h2 : ∀ x, back (to x) = x) :
    Reads (riso f to) (fun y => ea (back y)) (fun y => fa (back y)) :=
  hf.map back
    (fun a hfa => ⟨by rw [h2]; exact hfa, by rw [h2]⟩)
    (fun y hfy => ⟨hfy, h1 y⟩)

def be32Reader : Reader Nat :=
  riso (bytes 32) beNat

theorem be32_reads : Reads be32Reader (beBytes 32) (· < 256 ^ 32) :=
  (bytes_reads 32).map (beBytes 32)
    (fun l hl => ⟨hl ▸ beNat_lt l, by show beBytes 32 (beNat l) = l; rw [← hl]; exact beNat_bytes l⟩)
    (fun n hn => ⟨beBytes_len 32 n, beBytes_nat 32 n hn⟩)

def word64Reader : Reader (BitVec 64) :=
  riso (le 8) (BitVec.ofNat 64)

theorem word64_reads : Reads word64Reader word64Bytes (fun _ => True) := by
  unfold word64Reader word64Bytes riso
  refine (le_reads 8).map (fun w : BitVec 64 => w.toNat)
    (fun n hn => ⟨trivial, by
      have : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hn)]
      rw [this]⟩)
    (fun w _ => ⟨by simpa using w.isLt, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]⟩)

def lenBytes4 : Reader Bytes :=
  le 4 >>= fun n => bytes n

theorem lenBytes4_reads : Reads lenBytes4 (fun m => leBytes 4 m.length ++ m)
    (fun m => m.length < 256 ^ 4) := by
  intro b o ho m e
  simp only [lenBytes4, at_bind, le_reads 4 b o ho, at_append, List.length_append]
  constructor
  · rintro ⟨n, _, ⟨hn, a, rfl⟩, h⟩
    obtain ⟨rfl, a', rfl⟩ := (bytes_reads n b _ a.1 m e).1 h
    exact ⟨hn, ⟨a, a'⟩, by simp only [id]; omega⟩
  · rintro ⟨hn, ⟨a, a'⟩, rfl⟩
    exact ⟨_, _, ⟨hn, a, rfl⟩, (bytes_reads _ b _ a.1 m _).2 ⟨rfl, a', by simp only [id]; omega⟩⟩

theorem countedMany_reads {α : Type} {f : Reader α} {enc : α → Bytes} {fits : α → Prop}
    (hf : Reads f enc fits) :
    Reads (le 4 >>= fun n => many n f)
      (fun l => leBytes 4 l.length ++ l.flatMap enc)
      (fun l => l.length < 256 ^ 4 ∧ ∀ x ∈ l, fits x) := by
  intro b o ho l e
  simp only [at_bind, le_reads 4 b o ho, at_append, List.length_append]
  constructor
  · rintro ⟨n, _, ⟨hn, a, rfl⟩, h⟩
    obtain ⟨⟨rfl, hfits⟩, a', rfl⟩ := (many_reads hf n b _ a.1 l e).1 h
    dsimp only at a' ⊢
    exact ⟨⟨hn, hfits⟩, ⟨a, a'⟩, by omega⟩
  · rintro ⟨⟨hn, hfits⟩, ⟨a, a'⟩, rfl⟩
    exact ⟨l.length, _, ⟨hn, a, rfl⟩,
      (many_reads hf l.length b _ a.1 l _).2 ⟨⟨rfl, hfits⟩, a', by dsimp only; omega⟩⟩

def itemReader : Reader (Bytes × Bytes × Bytes) :=
  riso (rpair (bytes 32) (rpair (bytes 64) lenBytes4))
    (fun p => (p.2.2, p.1, p.2.1))

theorem item_reads : Reads itemReader itemBytes ItemFits :=
  Reads.iso (Reads.pair (bytes_reads 32) (Reads.pair (bytes_reads 64) lenBytes4_reads))
    (fun p => (p.2.2, p.1, p.2.1))
    (fun x => (x.2.1, x.2.2, x.1))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => rfl)

abbrev RawTarget := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def targetReader : Reader Votor.Target :=
  riso
    (rpair (le 8) (rpair (le 8) (rpair (le 8)
      (rpair be32Reader (rpair be32Reader (rpair be32Reader (le 8)))))))
    (fun (p : RawTarget) =>
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩)

theorem target_reads : Reads targetReader targetBytes TargetFits :=
  Reads.iso
    (Reads.pair (le_reads 8) (Reads.pair (le_reads 8) (Reads.pair (le_reads 8)
      (Reads.pair be32_reads (Reads.pair be32_reads (Reads.pair be32_reads (le_reads 8)))))))
    (fun (p : RawTarget) =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩ : Votor.Target))
    (fun (t : Votor.Target) =>
      (t.network, t.version, t.slot, t.block, t.bank, t.last, t.nanos))
    (fun ⟨_, _, _, _, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _, _, _, _⟩ => rfl)

abbrev RawStatement :=
  Votor.Target × Bytes × List Bytes × List Bool × Bytes × Nat × List (BitVec 64) ×
    List (Bytes × Bytes × Bytes)

def statementBody : Reader StatementWire :=
  riso
    (rpair targetReader
      (rpair lenBytes4
        (rpair (le 4 >>= fun n => many n (bytes 48))
          (rpair (le 4 >>= fun n => many n flag)
            (rpair (bytes 96)
              (rpair (le 8)
                (rpair (le 4 >>= fun n => many n word64Reader)
                  (le 4 >>= fun n => many n itemReader))))))))
    (fun (p : RawStatement) =>
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩)

theorem statementBody_reads : Reads statementBody statementBodyBytes StatementWire.Fits := by
  have raw := Reads.iso
    (Reads.pair target_reads
      (Reads.pair lenBytes4_reads
        (Reads.pair (countedMany_reads (bytes_reads 48))
          (Reads.pair (countedMany_reads flag_reads)
            (Reads.pair (bytes_reads 96)
              (Reads.pair (le_reads 8)
                (Reads.pair (countedMany_reads word64_reads)
                  (countedMany_reads item_reads))))))))
    (fun (p : RawStatement) =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩ : StatementWire))
    (fun (w : StatementWire) =>
      (w.target, w.payload, w.keys, w.bits, w.signature, w.signatures, w.pubIo, w.items))
    (fun ⟨_, _, _, _, _, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _, _, _, _, _⟩ => rfl)
  intro b o ho w e
  refine (raw b o ho w e).trans ?_
  constructor
  · rintro ⟨⟨ft, fpay, ⟨fkc, fks⟩, ⟨fbc, _⟩, fsig, fnsig, ⟨fpc, _⟩, ⟨fic, fis⟩⟩, hat, he⟩
    exact ⟨⟨ft, fpay, fkc, fks, fbc, fsig, fnsig, fpc, fic, fis⟩, hat, he⟩
  · rintro ⟨f, hat, he⟩
    exact ⟨⟨f.target, f.payload, ⟨f.keyCount, f.keys⟩, ⟨f.bitCount, fun _ _ => trivial⟩,
      f.signature, f.signatures, ⟨f.pubIoCount, fun _ _ => trivial⟩, ⟨f.itemCount, f.items⟩⟩, hat, he⟩

/-- Lean mirror of Rust's `solana_slot::Statement::decode`: reads `"SLOTSTM1"`, byte `1`, the
statement fields, and rejects trailing bytes. It accepts the byte strings `Statement::decode`
accepts. The Rust reads the network and the version and drops them, so its `Statement` holds every
field of `StatementWire` but `target.network` and `target.version`; it holds a digest as its 32
bytes where `Votor.Target` holds their big-endian number, and an item as signer, signature,
message. -/
def statementInput : Reader StatementWire := do
  let tag ← bytes statementTag.length
  unless tag == statementTag do throw "not an accepted SLOTSTM1 statement"
  let w ← statementBody
  let b ← read
  unless (← get) == b.size do throw "statement: bytes after its last signature"
  return w

/-- **`statementInput` accepts `b` with `w` if and only if `w` fits and `b`'s bytes are
`statementBytes w`.** -/
theorem statementInput_iff (b : ByteArray) (w : StatementWire) (e : Nat) :
    Reader.at statementInput b 0 = .ok (w, e) ↔
      w.Fits ∧ b.data.toList = statementBytes w ∧ e = b.size := by
  have last (w : StatementWire) (m : Nat) (c : StatementWire) :
      Reader.at (do
        let b ← read
        unless (← get) == b.size do throw "statement: bytes after its last signature"
        return w) b m = .ok (c, e) ↔ m = b.size ∧ w = c ∧ m = e := by
    show Reader.at (if (m == b.size) = true then pure w
      else (do throw "statement: bytes after its last signature"; return w)) b m = _ ↔ _
    by_cases k : m = b.size
    · rw [ite_eq_left (by simpa using k), at_pure]; simp [k]
    · rw [ite_eq_right (by simpa using k)]
      exact ⟨fun x => (by cases x), fun x => absurd x.1 k⟩
  unfold statementInput
  simp only [at_bind _ _ b 0 w e, bytes_reads _ b 0 (Nat.zero_le _)]
  constructor
  · rintro ⟨tag, m, ⟨_, htat, rfl⟩, hrest⟩
    by_cases htag : tag = statementTag
    · subst htag
      simp only [beq_self_eq_true, ↓reduceIte, at_bind,
        statementBody_reads b _ htat.1, last] at hrest
      obtain ⟨w', e', ⟨hfits, hbody, rfl⟩, hbsz, rfl, rfl⟩ := hrest
      have hall : At b 0 (statementBytes w') := at_append.2 ⟨htat, by simpa [id] using hbody⟩
      have hex := hall.2
      have hlen : (statementBytes w').length = b.size := by
        simp only [statementBytes, List.length_append, id] at hbsz ⊢
        omega
      rw [Nat.zero_add, hlen, extract_all] at hex
      exact ⟨hfits, hex, hbsz⟩
    · have hf : (tag == statementTag) = false := beq_eq_false_iff_ne.2 htag
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, ht, _⟩ := (at_bind _ _ _ _ _ _).1 hrest
      exact absurd ht (not_at_throw _ _ _ _ _)
  · rintro ⟨hfits, hdata, rfl⟩
    have hsz : b.size = statementTag.length + (statementBodyBytes w).length := by
      rw [size_eq, hdata, statementBytes, List.length_append]
    have hall : At b 0 (statementTag ++ statementBodyBytes w) := by
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [Nat.zero_add, show (statementTag ++ statementBodyBytes w).length = b.size by
        rw [List.length_append, hsz], extract_all, hdata, statementBytes]
    obtain ⟨htat, hbody⟩ := at_append.1 hall
    refine ⟨statementTag, statementTag.length, ⟨rfl, htat, by simp⟩, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (at_bind _ _ _ _ _ _).2 ⟨w, b.size,
      (statementBody_reads b _ (by omega) w _).2 ⟨hfits, by simpa using hbody, hsz⟩, (last w _ w).2 ⟨rfl, rfl, rfl⟩⟩

/-- **Round-trip of `Solana.SlotReceipt.encode`.** Every statement whose wire fields fit the
`SLOTSTM1` widths is read back uniquely to `st.wire` by `statementInput`. -/
theorem statementInput_encode {st : Statement} (h : st.wire.Fits) :
    Reader.at statementInput (Solana.SlotReceipt.encode st) 0 =
      .ok (st.wire, (Solana.SlotReceipt.encode st).size) :=
  (statementInput_iff _ _ _).2 ⟨h, encode_data_toList st, rfl⟩

/-- `statementInput` rejects every refusal produced by `refuse`. -/
theorem statementInput_refuse (why : String) (w : StatementWire) (e : Nat) :
    ¬ Reader.at statementInput (refuse why) 0 = .ok (w, e) := by
  intro h
  obtain ⟨_, hdata, _⟩ := (statementInput_iff _ _ _).1 h
  have hr : (refuse why).data.toList =
      "SLOTSTM1".toUTF8.toList ++ (0 :: why.toUTF8.data.toList) := by
    unfold refuse
    rw [append_data_toList, ByteArray.push, Array.toList_push, ← toList_eq]
    simp [List.append_assoc]
  rw [hr, statementBytes, statementTag, List.append_assoc] at hdata
  have tail := (List.append_inj hdata rfl).2
  cases tail

/-- **Injectivity of `Solana.SlotReceipt.encode` on wire statements.** Two valid statements that
encode to the same `SLOTSTM1` bytes carry identical wire fields (`target`, `payload`, `keys`,
`bits`, `signature`, `signatures`, `pubIo`, `items`). -/
theorem statement_encode_injective {st1 st2 : Statement}
    (f1 : st1.wire.Fits) (f2 : st2.wire.Fits)
    (heq : Solana.SlotReceipt.encode st1 = Solana.SlotReceipt.encode st2) :
    st1.wire = st2.wire := by
  have r1 := statementInput_encode f1
  have r2 := statementInput_encode f2
  rw [heq] at r1
  have h := r1.symm.trans r2
  injection h with hpair
  exact (Prod.mk.inj hpair).1

/-! ### Every statement `receiveBytes` emits fits `SLOTSTM1` -/

private theorem keyTable_length : ∀ (vs : List Votor.Voter) (bits : List Bool),
    (Consensus.keyTable vs bits).length = vs.length
  | [], _ => rfl
  | _ :: vs, [] => by simp [Consensus.keyTable, keyTable_length vs []]
  | _ :: vs, _ :: bs => by simp [Consensus.keyTable, keyTable_length vs bs]

private theorem signed_items_length (s : Signed) (h : s.keys.length = s.sigs.length) :
    s.items.length = s.sigs.length := by
  simp [Signed.items, h]

private theorem flatMap_items_length : ∀ (ss : List Signed),
    (∀ s ∈ ss, s.keys.length = s.sigs.length) →
    (ss.flatMap Signed.items).length = ((ss.map (·.sigs)).map List.length).sum
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      signed_items_length s (h s List.mem_cons_self),
      flatMap_items_length ss (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem read_items_eq_signatures :
    ∀ (read : List (PanZk.Solana.Poh.Entry × List Signed)),
      (∀ p ∈ read, p.1.transactions = p.2.map (·.sigs) ∧ ∀ s ∈ p.2, s.keys.length = s.sigs.length) →
      ((read.flatMap (·.2)).flatMap Signed.items).length =
        PanZk.Solana.Poh.signatureCount (read.map (·.1))
  | [], _ => rfl
  | (e, ss) :: rest, h => by
    obtain ⟨htx, hkl⟩ := h (e, ss) List.mem_cons_self
    have ih := read_items_eq_signatures rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.map_cons,
      PanZk.Solana.Poh.signatureCount, List.sum_cons] at ih ⊢
    rw [htx, flatMap_items_length ss hkl, ih]

private theorem shortVec_snd_gt (t : Bytes) (i : Nat) : i < (shortVec t i).2 := by
  dsimp only [shortVec]
  split
  · omega
  · split <;> omega

private theorem parse_msg_le {t : Bytes} {s : Signed} (h : parse t = some s) :
    s.msg.length ≤ t.length := by
  simp only [parse, Option.map_eq_some_iff] at h
  obtain ⟨⟨msg, n, ko, so⟩, hl, rfl⟩ := h
  unfold layout at hl
  split at hl <;>
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, rfl, _⟩ := hl
    simp

private theorem opening_bounds {slot version : Nat} {blk : Bytes} {w : AlpenglowBlock.Witness}
    {o : AlpenglowBlock.Opening} (ho : AlpenglowBlock.opens slot version blk w = some o) :
    o.bank.length ≤ 32 ∧ o.last.length ≤ 32 ∧ o.producerNs < 256 ^ 8 := by
  dsimp only [AlpenglowBlock.opens] at ho
  split at ho
  · split at ho
    · dsimp only [AlpenglowBlock.fields] at ho
      split at ho
      · cases ho
        refine ⟨List.length_take_le 32 _, List.length_take_le 32 _, ?_⟩
        exact Nat.lt_of_lt_of_le (leNat_lt _)
          (Nat.pow_le_pow_right (by decide) (List.length_take_le 8 _))
      · cases ho
    · cases ho
  · cases ho

/-- Every `Statement` returned by `receive h r = some st` on an input `r.Fits` with
`h.schedule.network < 256 ^ 8` and `st.signatures < 256 ^ 4` satisfies `st.wire.Fits`. -/
theorem receive_wire_fits {h : Held} {r : SlotReceipt} {st : Statement}
    (hnet : h.schedule.network < 256 ^ 8) (rfits : r.Fits)
    (ok : receive h r = some st) (hsigs : st.signatures < 256 ^ 4) :
    st.wire.Fits := by
  rw [receive] at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨opened, hopen, t, ht, payload, hpay, read, hread, hif⟩ := ok
  split at hif
  · rename_i cond
    cases hif
    obtain ⟨_, _, hlt64, _, hall⟩ := cond
    have topen : opened = t := by
      obtain ⟨_, _, _, hv⟩ := Votor.receive_exact.mp ht
      exact (Votor.verify_exact.mp hv).2.2.2.2
    subst topen
    have hwf := (Votor.receive_exact.mp ht).1
    simp only [Votor.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [AlpenglowBlock.target, Option.map_eq_some_iff] at hopen
    obtain ⟨o, ho, rfl⟩ := hopen
    obtain ⟨hbank_len, hlast_len, hnanos⟩ := opening_bounds ho
    have hpay_len : payload.length < 256 ^ 4 := by
      simp only [Votor.Vote.payload] at hpay
      split at hpay
      · cases hpay
        simp only [List.length_cons, List.length_append, List.length_reverse, PanZk.Solana.leBytes_length]
        decide
      · cases hpay
    have hrlen : (Votor.ranks h.schedule).length ≤ 2000 := by
      rw [Votor.ranks, List.length_mergeSort]; exact hwf.1.2.2.2.1
    have hread_props : ∀ p ∈ read,
        (p.1.transactions = p.2.map (·.sigs) ∧ ∀ s ∈ p.2, s.keys.length = s.sigs.length) ∧
        ∀ s ∈ p.2, s.msg.length < 256 ^ 4 := by
      intro p hp
      obtain ⟨er, her, hep⟩ := mapM_mem hread p hp
      have ef := rfits.entries er her
      simp only [EntryRec.read, Option.map_eq_some_iff] at hep
      obtain ⟨ss, hss, he⟩ := hep
      cases p with
      | mk p1 p2 =>
        cases he
        refine ⟨⟨rfl, fun s hs => ?_⟩, fun s hs => ?_⟩
        · obtain ⟨tx, _, hpt⟩ := mapM_mem hss s hs
          exact (parse_signed hpt).2
        · obtain ⟨tx, htx, hpt⟩ := mapM_mem hss s hs
          exact Nat.lt_of_le_of_lt (parse_msg_le hpt)
            (Nat.lt_trans (ef.2.2.2 tx htx) (by decide : 256 ^ 2 < 256 ^ 4))
    have hitems_eq : ((read.flatMap (·.2)).flatMap Signed.items).length =
        PanZk.Solana.Poh.signatureCount (read.map (·.1)) :=
      read_items_eq_signatures read (fun p hp => (hread_props p hp).1)
    refine
      { target := ⟨hnet,
          Nat.lt_trans hwf.1.2.1 (by decide : 65536 < 256 ^ 8),
          rfits.slot,
          rfits.block,
          Nat.lt_of_lt_of_le (beNat_lt o.bank) (Nat.pow_le_pow_right (by decide) hbank_len),
          Nat.lt_of_lt_of_le (beNat_lt o.last) (Nat.pow_le_pow_right (by decide) hlast_len),
          hnanos⟩
        payload := hpay_len
        keyCount := by
          simp only [Statement.wire, List.length_map]
          exact Nat.lt_of_le_of_lt hrlen (by decide)
        keys := by
          intro k hk
          simp only [Statement.wire, List.mem_map] at hk
          obtain ⟨v, _, rfl⟩ := hk
          exact beBytes_len 48 v.key
        bitCount := by
          simp only [Statement.wire, List.length_map, keyTable_length]
          exact Nat.lt_of_le_of_lt hrlen (by decide)
        signature := beBytes_len 96 r.cert.notar.signature
        signatures := by simpa [Statement.wire, show (2 : Nat) ^ 64 = 256 ^ 8 by decide] using hlt64
        pubIoCount := by
          have : (pubWords (h.parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat (PanZk.Solana.Poh.signatureCount (read.map (·.1)))) ++
              beBytes 32 (beNat o.last)) (beBytes 32 (beNat o.bank))).length = 26 := by
            simp [pubWords, words]
          simp only [Statement.wire, this]
          decide
        itemCount := by
          simp only [Statement.wire] at hsigs ⊢
          rw [hitems_eq]
          exact hsigs
        items := by
          intro item hitem
          simp only [Statement.wire] at hitem
          have hlen := List.all_eq_true.1 hall item hitem
          simp only [Bool.and_eq_true, beq_iff_eq] at hlen
          obtain ⟨sg, hsg, hmem⟩ := List.mem_flatMap.1 hitem
          obtain ⟨p, hp, hsgp⟩ := List.mem_flatMap.1 hsg
          simp only [Signed.items, List.mem_map] at hmem
          obtain ⟨⟨k, g⟩, _, rfl⟩ := hmem
          exact ⟨hlen.1, hlen.2, (hread_props p hp).2 sg hsgp⟩ }
  · cases hif

/-- Every transaction `parse` accepts has length at least `64 * nsig`, so a block's signature count
never exceeds `shared.size / 64`. -/
private theorem parse_sigs_bytes {t : Bytes} {s : Signed} (h : parse t = some s) :
    64 * s.sigs.length ≤ t.length := by
  simp only [parse, Option.map_eq_some_iff] at h
  obtain ⟨⟨msg, n, ko, so⟩, hl, rfl⟩ := h
  simp only [List.length_map, List.length_range]
  dsimp only [layout] at hl
  split at hl
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, _, rfl, _, _⟩ := hl
    omega
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨⟨_, _, _, hqlen⟩, _, rfl, _, _⟩ := hl
    have hp0 := shortVec_snd_gt t 0
    let m := (shortVec t 0).2 + 64 * (shortVec t 0).1
    let hdr := if t.getD m 0 = 128 then m + 1 else m
    have hm : m ≤ hdr := by dsimp only [hdr]; split <;> omega
    have hqh : hdr + 3 < (shortVec t (hdr + 3)).2 := shortVec_snd_gt t (hdr + 3)
    have hqt : (shortVec t (hdr + 3)).2 ≤ t.length := by
      change (shortVec t (hdr + 3)).2 + _ ≤ t.length at hqlen
      omega
    omega

private theorem txs_sigs_bytes : ∀ (txs : List Bytes) (ss : List Signed),
    txs.mapM parse = some ss →
    64 * ((ss.map (·.sigs)).map List.length).sum ≤ (txs.flatMap txBytes).length
  | [], ss, h => by simp at h; subst h; simp
  | tx :: txs, ss, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨s, hs, rest, hrest, rfl⟩ := h
    have h1 := parse_sigs_bytes hs
    have h2 := txs_sigs_bytes txs rest hrest
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, txBytes, leBytes_len]
    omega

private theorem entries_sigs_bytes :
    ∀ (es : List EntryRec) (read : List (PanZk.Solana.Poh.Entry × List Signed)),
      es.mapM EntryRec.read = some read →
      64 * PanZk.Solana.Poh.signatureCount (read.map (·.1)) ≤ (es.flatMap entryBytes).length
  | [], read, h => by simp at h; subst h; simp [PanZk.Solana.Poh.signatureCount]
  | e :: es, read, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨p, hp, rest, hrest, rfl⟩ := h
    simp only [EntryRec.read, Option.map_eq_some_iff] at hp
    obtain ⟨ss, hss, rfl⟩ := hp
    have h1 := txs_sigs_bytes e.txs ss hss
    have h2 := entries_sigs_bytes es rest hrest
    simp only [List.map_cons, PanZk.Solana.Poh.signatureCount, List.sum_cons,
      List.flatMap_cons, List.length_append, entryBytes, leBytes_len] at h2 ⊢
    omega

private theorem held_network_lt {b : ByteArray} {h : Held} {e : Nat}
    (x : Reader.at held b 0 = .ok (h, e)) : h.schedule.network < 256 ^ 8 := by
  unfold held at x
  obtain ⟨tag, m1, htag, x⟩ := (at_bind _ _ _ _ _ _).1 x
  obtain ⟨_, htat, hm1⟩ := (bytes_reads 8 b 0 (Nat.zero_le _) tag m1).1 htag
  have h1 : m1 ≤ b.size := hm1 ▸ htat.1
  by_cases hok : tag == "SLOTRCV1".toUTF8.toList
  · simp only [hok, ↓reduceIte] at x
    obtain ⟨net, m2, hnet, x⟩ := (at_bind _ _ _ _ _ _).1 x
    have hn : net < 256 ^ 8 := ((le_reads 8 b m1 h1 net m2).1 hnet).1
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨_, _, _, x⟩ := (at_bind _ _ _ _ _ _).1 x
    obtain ⟨heq, _⟩ := (at_pure _ _ _ _ _).1 x
    rw [← heq]
    exact hn
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at x
    obtain ⟨_, _, ht, _⟩ := (at_bind _ _ _ _ _ _).1 x
    exact absurd ht (not_at_throw _ _ _ _ _)

/-- **End-to-end FFI equivalence for `dww_slot_receive` (`receiveBytes`).** Under any valid held
prefix `pfx` (`Reader.at held pfx 0 = .ok (h0, pfx.size)`) and any shared-fields slice `s` of
fewer than `64 * 2^32` bytes (`256 GiB`), decoding `receiveBytes (pfx ++ s)` with `statementInput`
succeeds with `w` if and only if `shared` decodes `s` to a receipt `r` and `receive h0 r` accepts
with a statement whose wire projection is `w`. -/
theorem receiveBytes_decode_iff {pfx s : ByteArray} {h0 : Held} {w : StatementWire}
    (hpfx : Reader.at held pfx 0 = .ok (h0, pfx.size))
    (hsize : s.size < 64 * 256 ^ 4) :
    Reader.at statementInput (receiveBytes (pfx ++ s)) 0 = .ok (w, (receiveBytes (pfx ++ s)).size) ↔
      ∃ r st, Reader.at shared s 0 = .ok (r, s.size) ∧ receive h0 r = some st ∧ st.wire = w := by
  constructor
  · intro hdec
    unfold receiveBytes at hdec
    cases hin : ((input.run 0).run).run (pfx ++ s) with
    | error err =>
      rw [hin] at hdec
      exact absurd hdec (statementInput_refuse _ _ _)
    | ok pair =>
      obtain ⟨⟨h, r⟩, e⟩ := pair
      have hin' : Reader.at input (pfx ++ s) 0 = .ok ((h, r), e) := hin
      obtain ⟨rfl, hsh, _⟩ := (input_append_iff hpfx).1 hin'
      rw [hin] at hdec
      dsimp only at hdec
      cases hrec : receive h r with
      | none =>
        rw [hrec] at hdec
        exact absurd hdec (statementInput_refuse _ _ _)
      | some st =>
        rw [hrec] at hdec
        have hnet := held_network_lt hpfx
        have rfits := shared_fits hsh
        have hsigs : st.signatures < 256 ^ 4 := by
          obtain ⟨read, _, _, _, hread, hpoh, _, _, _, hsc, _⟩ := receive_some hrec
          have hsb := entries_sigs_bytes r.entries read hread
          rw [← hpoh, ← hsc] at hsb
          have henc := shared_bytes hsh
          rw [extract_all] at henc
          have hlen : (r.entries.flatMap entryBytes).length ≤ s.size := by
            rw [size_eq, henc]
            unfold SlotReceipt.encode
            simp only [List.length_append]
            omega
          omega
        have st_fits := receive_wire_fits hnet rfits hrec hsigs
        have hback := statementInput_encode st_fits
        have hdec' : Reader.at statementInput (Solana.SlotReceipt.encode st) 0 =
            .ok (w, (Solana.SlotReceipt.encode st).size) := hdec
        have heq := hback.symm.trans hdec'
        injection heq with hpair
        exact ⟨r, st, hsh, hrec, (Prod.mk.inj hpair).1⟩
  · rintro ⟨r, st, hsh, hrec, rfl⟩
    have hin : Reader.at input (pfx ++ s) 0 = .ok ((h0, r), (pfx ++ s).size) :=
      (input_append_iff hpfx).2 ⟨rfl, hsh, rfl⟩
    rw [receiveBytes_input hin, hrec]
    have hnet := held_network_lt hpfx
    have rfits := shared_fits hsh
    have hsigs : st.signatures < 256 ^ 4 := by
      obtain ⟨read, _, _, _, hread, hpoh, _, _, _, hsc, _⟩ := receive_some hrec
      have hsb := entries_sigs_bytes r.entries read hread
      rw [← hpoh, ← hsc] at hsb
      have henc := shared_bytes hsh
      rw [extract_all] at henc
      have hlen : (r.entries.flatMap entryBytes).length ≤ s.size := by
        rw [size_eq, henc]
        unfold SlotReceipt.encode
        simp only [List.length_append]
        omega
      omega
    exact statementInput_encode (receive_wire_fits hnet rfits hrec hsigs)

/-! ## Values the theorems speak of -/

section Example

/-- Two keys, two inclusion bits, two public words, two signatures (one of an empty message). -/
def demoStatement : Statement where
  target := ⟨1, 2, 3, 2 ^ 255 + 5, 7, 2 ^ 200, 9⟩
  payload := [1, 2, 3]
  keys := [List.replicate 48 4, List.replicate 48 5]
  bits := [true, false]
  signature := List.replicate 96 6
  signatures := 2
  pubIo := [7, 2 ^ 63]
  items := [([8, 9], List.replicate 32 10, List.replicate 64 11), ([], List.replicate 32 12, List.replicate 64 13)]
  poh := []

theorem demoStatement_fits : demoStatement.wire.Fits where
  target := by unfold TargetFits; decide
  payload := by decide
  keyCount := by decide
  keys := by decide
  bitCount := by decide
  signature := by decide
  signatures := by decide
  pubIoCount := by decide
  itemCount := by decide
  items := by unfold ItemFits; decide

/-- What `statementInput` returns on `b`. -/
def seenStatement (b : Bytes) : Option StatementWire :=
  match Reader.at statementInput b.toByteArray 0 with
  | .ok (w, _) => some w
  | .error _ => none

-- `held` reads `demoHeld` to its end: the hypothesis on `pfx` holds of it.
#guard match Reader.at held demoHeld.toByteArray 0 with
  | .ok (_, e) => e == demoHeld.length
  | .error _ => false
#guard seenStatement (statementBytes demoStatement.wire) = some demoStatement.wire
#guard seenStatement (statementBytes demoStatement.wire ++ [0]) = none
#guard seenStatement (statementBytes demoStatement.wire).dropLast = none
-- the first inclusion bit: after the tag, the target, the payload, the keys and the bit count
#guard (statementBytes demoStatement.wire).getD (9 + 128 + 7 + 100 + 4) 0 = 1 ∧
  seenStatement ((statementBytes demoStatement.wire).set (9 + 128 + 7 + 100 + 4) 2) = none

end Example

#assert_std_axioms held_prefixFree input_append_iff input_prefix_injective encode_data_toList
  encode_ne_refuse statementInput_iff statementInput_encode statementInput_refuse
  statement_encode_injective receive_wire_fits receiveBytes_decode_iff demoStatement_fits

end Solana.SlotReceipt
