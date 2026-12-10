
/-! # `Dsig.Emit.Dcbor` — Verified Deterministic CBOR (`RFC 8949 §4.2` Core Profile)

Constructive Deterministic CBOR encoder/decoder (`uint`, `nint`, `bytes`, `text`,
`array`, `map`) with full round-trip, canonicity, injectivity, and prefix-freeness theorems:
- `decode_encode`: every well-formed `Cbor` value decodes uniquely from its encoding,
- `encode_decode`: every accepted byte slice is the exact canonical encoding of a well-formed value,
- `decode_injective` & `enc_injective`: bijective wire representation on well-formed values,
- `enc_prefix_free`: concatenated encodings self-delimit uniquely without length framing.
-/
namespace Dsig.Emit.Dcbor

set_option autoImplicit false

inductive Cbor where
  | uint  (n : Nat)
  | nint  (n : Nat)                 -- denotes `-1 - n`
  | bytes (b : List UInt8)
  | text  (b : List UInt8)          -- UTF-8 bytes; the profile predicate lives in `WF`
  | array (xs : List Cbor)
  | map   (kvs : List (Cbor × Cbor))

/-- `k` big-endian bytes of `n`. -/
def be : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: be k n

def fromBE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + fromBE bs

/-- Shortest-form head for major type `maj < 8` and argument `n < 2^64`. -/
def head (maj n : Nat) : List UInt8 :=
  if n < 24 then [UInt8.ofNat (maj * 32 + n)]
  else if n < 256 then UInt8.ofNat (maj * 32 + 24) :: be 1 n
  else if n < 65536 then UInt8.ofNat (maj * 32 + 25) :: be 2 n
  else if n < 4294967296 then UInt8.ofNat (maj * 32 + 26) :: be 4 n
  else UInt8.ofNat (maj * 32 + 27) :: be 8 n

mutual
def enc : Cbor → List UInt8
  | .uint n => head 0 n
  | .nint n => head 1 n
  | .bytes b => head 2 b.length ++ b
  | .text b => head 3 b.length ++ b
  | .array xs => head 4 xs.length ++ encL xs
  | .map kvs => head 5 kvs.length ++ encM kvs
def encL : List Cbor → List UInt8
  | [] => []
  | x :: xs => enc x ++ encL xs
def encM : List (Cbor × Cbor) → List UInt8
  | [] => []
  | (k, v) :: r => enc k ++ (enc v ++ encM r)
end

/-- RFC 8949 §4.2.1: bytewise lexicographic order (a proper prefix sorts first). -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x.toNat < y.toNat || (x.toNat == y.toNat && bytesLt xs ys)

def after (prev : Option (List UInt8)) (k : List UInt8) : Bool :=
  match prev with
  | none => true
  | some p => bytesLt p k

/-- Insert a `(k, v)` entry into a map sorted strictly by `bytesLt (enc k)`. -/
def insertMapEntry (k v : Cbor) : List (Cbor × Cbor) → List (Cbor × Cbor)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if bytesLt (enc k) (enc k') then (k, v) :: (k', v') :: rest
    else if enc k == enc k' then (k, v) :: rest
    else (k', v') :: insertMapEntry k v rest

/-- Build a canonically key-ordered CBOR map per RFC 8949 §4.2.1. -/
def mkCanonicalMap : List (Cbor × Cbor) → Cbor
  | kvs => .map (kvs.foldr (fun (k, v) acc => insertMapEntry k v acc) [])

/-- `(r.take k).length < k` says `r` is shorter than `k` without walking all of `r`; the decoder
asks it once per head, so asking `r.length` made decoding quadratic in the input. -/
theorem take_length_lt_iff {α : Type} (r : List α) (k : Nat) : (r.take k).length < k ↔ r.length < k := by
  simp only [List.length_take]; omega

/-- `k`-byte argument, rejected when it would have fit a shorter head (`< lo`). -/
def arg (k lo : Nat) (r : List UInt8) : Option (Nat × List UInt8) :=
  if (r.take k).length < k then none
  else if fromBE (r.take k) < lo then none
  else some (fromBE (r.take k), r.drop k)

def decHead : List UInt8 → Option (Nat × Nat × List UInt8)
  | [] => none
  | b :: r =>
    let maj := b.toNat / 32
    let ai := b.toNat % 32
    if ai < 24 then some (maj, ai, r)
    else if ai = 24 then (arg 1 24 r).map fun (n, r') => (maj, n, r')
    else if ai = 25 then (arg 2 256 r).map fun (n, r') => (maj, n, r')
    else if ai = 26 then (arg 4 65536 r).map fun (n, r') => (maj, n, r')
    else if ai = 27 then (arg 8 4294967296 r).map fun (n, r') => (maj, n, r')
    else none

abbrev Dec := List UInt8 → Option (Cbor × List UInt8)

def decL (d : Dec) : Nat → List UInt8 → Option (List Cbor × List UInt8)
  | 0, r => some ([], r)
  | c + 1, r =>
    match d r with
    | none => none
    | some (x, r1) =>
      match decL d c r1 with
      | none => none
      | some (xs, r2) => some (x :: xs, r2)

def decM (d : Dec) : Nat → Option (List UInt8) → List UInt8 → Option (List (Cbor × Cbor) × List UInt8)
  | 0, _, r => some ([], r)
  | c + 1, prev, r =>
    match d r with
    | none => none
    | some (k, r1) =>
      if after prev (enc k) then
        match d r1 with
        | none => none
        | some (v, r2) =>
          match decM d c (some (enc k)) r2 with
          | none => none
          | some (kvs, r3) => some ((k, v) :: kvs, r3)
      else none

/-- RFC 3629 UTF-8 byte sequence validator (pure Lean so it reduces in the kernel for `WF`/`decide`).
    Rejects overlong encodings, UTF-16 surrogates (`U+D800..U+DFFF`), codepoints above `U+10FFFF`,
    and truncated or stray continuation bytes, matching Rust `core::str::from_utf8`. -/
def isValidUtf8 : List UInt8 → Bool
  | [] => true
  | b0 :: r =>
    let n0 := b0.toNat
    if n0 ≤ 0x7F then isValidUtf8 r
    else if 0xC2 ≤ n0 && n0 ≤ 0xDF then
      match r with
      | b1 :: r' => (0x80 ≤ b1.toNat && b1.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else if n0 == 0xE0 then
      match r with
      | b1 :: b2 :: r' =>
        (0xA0 ≤ b1.toNat && b1.toNat ≤ 0xBF) &&
        (0x80 ≤ b2.toNat && b2.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else if (0xE1 ≤ n0 && n0 ≤ 0xEC) || (0xEE ≤ n0 && n0 ≤ 0xEF) then
      match r with
      | b1 :: b2 :: r' =>
        (0x80 ≤ b1.toNat && b1.toNat ≤ 0xBF) &&
        (0x80 ≤ b2.toNat && b2.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else if n0 == 0xED then
      match r with
      | b1 :: b2 :: r' =>
        (0x80 ≤ b1.toNat && b1.toNat ≤ 0x9F) &&
        (0x80 ≤ b2.toNat && b2.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else if n0 == 0xF0 then
      match r with
      | b1 :: b2 :: b3 :: r' =>
        (0x90 ≤ b1.toNat && b1.toNat ≤ 0xBF) &&
        (0x80 ≤ b2.toNat && b2.toNat ≤ 0xBF) &&
        (0x80 ≤ b3.toNat && b3.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else if 0xF1 ≤ n0 && n0 ≤ 0xF3 then
      match r with
      | b1 :: b2 :: b3 :: r' =>
        (0x80 ≤ b1.toNat && b1.toNat ≤ 0xBF) &&
        (0x80 ≤ b2.toNat && b2.toNat ≤ 0xBF) &&
        (0x80 ≤ b3.toNat && b3.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else if n0 == 0xF4 then
      match r with
      | b1 :: b2 :: b3 :: r' =>
        (0x80 ≤ b1.toNat && b1.toNat ≤ 0x8F) &&
        (0x80 ≤ b2.toNat && b2.toNat ≤ 0xBF) &&
        (0x80 ≤ b3.toNat && b3.toNat ≤ 0xBF) && isValidUtf8 r'
      | _ => false
    else false

/-- Fuel bounds nesting depth only; `decode` supplies the input length. -/
def dec : Nat → Dec
  | 0, _ => none
  | f + 1, bs =>
    match decHead bs with
    | none => none
    | some (maj, n, r) =>
      if maj = 0 then some (.uint n, r)
      else if maj = 1 then some (.nint n, r)
      else if maj = 2 then (if (r.take n).length < n then none else some (.bytes (r.take n), r.drop n))
      else if maj = 3 then
        (if (r.take n).length < n then none
         else if isValidUtf8 (r.take n) then some (.text (r.take n), r.drop n)
         else none)
      else if maj = 4 then (decL (dec f) n r).map fun (xs, r') => (.array xs, r')
      else if maj = 5 then (decM (dec f) n none r).map fun (kvs, r') => (.map kvs, r')
      else none

def decode (bs : List UInt8) : Option Cbor :=
  match dec bs.length bs with
  | some (v, []) => some v
  | _ => none

/-! ## Well-Formedness (`WF`) = Exact Image of the Canonical Decoder -/

mutual
def WF : Cbor → Bool
  | .uint n | .nint n => n < 2 ^ 64
  | .bytes b => b.length < 2 ^ 64
  | .text b => b.length < 2 ^ 64 && isValidUtf8 b
  | .array xs => xs.length < 2 ^ 64 && WFL xs
  | .map kvs => kvs.length < 2 ^ 64 && WFM none kvs
def WFL : List Cbor → Bool
  | [] => true
  | x :: xs => WF x && WFL xs
def WFM : Option (List UInt8) → List (Cbor × Cbor) → Bool
  | _, [] => true
  | prev, (k, v) :: r => after prev (enc k) && WF k && WF v && WFM (some (enc k)) r
end

mutual
def depth : Cbor → Nat
  | .uint _ | .nint _ | .bytes _ | .text _ => 1
  | .array xs => depthL xs + 1
  | .map kvs => depthM kvs + 1
def depthL : List Cbor → Nat
  | [] => 0
  | x :: xs => max (depth x) (depthL xs)
def depthM : List (Cbor × Cbor) → Nat
  | [] => 0
  | (k, v) :: r => max (max (depth k) (depth v)) (depthM r)
end

-- RFC 8949 Appendix A vectors:
#guard enc (.uint 0) == [0x00] && enc (.uint 23) == [0x17] && enc (.uint 24) == [0x18, 0x18]
#guard enc (.uint 1000000) == [0x1a, 0x00, 0x0f, 0x42, 0x40]
#guard enc (.uint 18446744073709551615) == [0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
#guard enc (.nint 999) == [0x39, 0x03, 0xe7]
#guard enc (.array [.uint 1, .array [.uint 2, .uint 3]]) == [0x82, 0x01, 0x82, 0x02, 0x03]
#guard enc (.map [(.text [0x61], .uint 1), (.text [0x62], .array [.uint 2, .uint 3])])
        == [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x82, 0x02, 0x03]

#guard (decode [0x61, 0xff]).isNone
#guard match decode [0x62, 0xc3, 0xa9] with | some (.text [0xc3, 0xa9]) => true | _ => false
#guard (decode [0x63, 0xed, 0xa0, 0x80]).isNone
#guard (decode [0x62, 0xc0, 0xaf]).isNone
#guard match decode [0x41, 0xff] with | some (.bytes [0xff]) => true | _ => false

/-- `theorem` (`falsifier_dcbor_rejects_noncanonical_encodings`):
    Non-minimal integer heads, unsorted map keys, duplicate map keys, indefinite-length items,
    profile-excluded major type 7, and trailing garbage bytes are all rejected by `decode`. -/
theorem falsifier_dcbor_rejects_noncanonical_encodings :
    (decode [0x18, 0x17]).isNone = true ∧
    (decode [0x19, 0x00, 0xff]).isNone = true ∧
    (decode [0xa2, 0x61, 0x62, 0x01, 0x61, 0x61, 0x02]).isNone = true ∧
    (decode [0xa2, 0x61, 0x61, 0x01, 0x61, 0x61, 0x02]).isNone = true ∧
    (decode [0x9f, 0x01, 0xff]).isNone = true ∧
    (decode [0xf6]).isNone = true ∧
    (decode [0x01, 0x00]).isNone = true := by
  decide

/-! ## Byte-Level & Shortest-Head Lemmas -/

theorem be_length : ∀ k n, (be k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [be, be_length k n]

theorem fromBE_lt : ∀ l : List UInt8, fromBE l < 256 ^ l.length
  | [] => by simp [fromBE]
  | b :: bs => by
    have h := fromBE_lt bs
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [fromBE, List.length_cons, Nat.pow_succ]
    have : b.toNat * 256 ^ bs.length ≤ 255 * 256 ^ bs.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem mod_pow_succ' (n k : Nat) :
    n % 256 ^ (k + 1) = n % 256 ^ k + 256 ^ k * (n / 256 ^ k % 256) := by
  have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  generalize 256 ^ k = p at hp
  have e1 : p * (n / p) + n % p = n := Nat.div_add_mod n p
  have e2 : 256 * (n / p / 256) + n / p % 256 = n / p := Nat.div_add_mod _ 256
  have hr : n % p < p := Nat.mod_lt _ hp
  have hs : p * (n / p % 256) ≤ p * 255 := Nat.mul_le_mul_left _ (by omega)
  have hlt : n % p + p * (n / p % 256) < p * 256 := by omega
  have e3 : n = (n % p + p * (n / p % 256)) + (n / p / 256) * (p * 256) := by
    have : p * (n / p) = p * (n / p % 256) + (n / p / 256) * (p * 256) := by
      rw [Nat.mul_comm (n / p / 256), Nat.mul_assoc, ← Nat.mul_add, Nat.add_comm, e2]
    omega
  have e4 : n % (p * 256) = (n % p + p * (n / p % 256) + (n / p / 256) * (p * 256)) % (p * 256) :=
    congrArg (· % (p * 256)) e3
  rw [e4, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem fromBE_be : ∀ k n, fromBE (be k n) = n % 256 ^ k
  | 0, n => by simp [be, fromBE, Nat.mod_one]
  | k + 1, n => by
    have hb : (UInt8.ofNat (n / 256 ^ k % 256)).toNat = n / 256 ^ k % 256 := by
      rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
    simp only [be, fromBE, be_length, fromBE_be k n, hb]
    rw [mod_pow_succ', Nat.mul_comm, Nat.add_comm]

theorem be_mod : ∀ k n, be k (n % 256 ^ k) = be k n := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    simp only [be]
    have h1 : n % 256 ^ (k + 1) / 256 ^ k % 256 = n / 256 ^ k % 256 := by
      rw [mod_pow_succ']
      have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp)]
      simp
    have h2 : be k (n % 256 ^ (k + 1)) = be k n := by
      rw [← ih (n % 256 ^ (k + 1)), ← ih n]
      congr 1
      rw [Nat.pow_succ]
      exact Nat.mod_mul_right_mod _ _ _
    rw [h1, h2]

theorem be_fromBE : ∀ l : List UInt8, be l.length (fromBE l) = l
  | [] => rfl
  | b :: bs => by
    have hlt := fromBE_lt bs
    have hp : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    simp only [List.length_cons, be, fromBE]
    have h1 : (b.toNat * 256 ^ bs.length + fromBE bs) / 256 ^ bs.length = b.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt]; simp
    have h2 : be bs.length (b.toNat * 256 ^ bs.length + fromBE bs) = bs := by
      rw [← be_mod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, be_fromBE bs]
    rw [h1, h2, Nat.mod_eq_of_lt b.toNat_lt, UInt8.ofNat_toNat]

theorem arg_be (k lo n : Nat) (r : List UInt8) (hlo : lo ≤ n) (hn : n < 256 ^ k) :
    arg k lo (be k n ++ r) = some (n, r) := by
  have hl := be_length k n
  simp only [arg, take_length_lt_iff, List.length_append, hl]
  rw [ite_eq_right (by omega), List.take_left' hl, List.drop_left' hl, fromBE_be, Nat.mod_eq_of_lt hn,
    ite_eq_right (by omega)]

theorem arg_inv (k lo n : Nat) (r r' : List UInt8) (h : arg k lo r = some (n, r')) :
    r = be k n ++ r' ∧ lo ≤ n ∧ n < 256 ^ k := by
  simp only [arg] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen : (r.take k).length = k := by have := List.length_take_le k r; omega
      refine ⟨?_, by omega, ?_⟩
      · have := be_fromBE (r.take k)
        rw [hlen] at this
        rw [this, List.take_append_drop]
      · have := fromBE_lt (r.take k); rwa [hlen] at this

theorem head_pos (maj n : Nat) : 1 ≤ (head maj n).length := by
  unfold head
  split
  · simp
  split
  · simp
  split
  · simp
  split <;> simp

theorem decHead_cons (maj ai : Nat) (hm : maj < 8) (ha : ai < 32) (r : List UInt8) :
    decHead (UInt8.ofNat (maj * 32 + ai) :: r) =
      (if ai < 24 then some (maj, ai, r)
      else if ai = 24 then (arg 1 24 r).map fun (n, r') => (maj, n, r')
      else if ai = 25 then (arg 2 256 r).map fun (n, r') => (maj, n, r')
      else if ai = 26 then (arg 4 65536 r).map fun (n, r') => (maj, n, r')
      else if ai = 27 then (arg 8 4294967296 r).map fun (n, r') => (maj, n, r')
      else none) := by
  have hb : (UInt8.ofNat (maj * 32 + ai)).toNat = maj * 32 + ai := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (maj * 32 + ai) / 32 = maj := by omega
  have h2 : (maj * 32 + ai) % 32 = ai := by omega
  simp only [decHead, hb, h1, h2]

theorem decHead_head (maj n : Nat) (r : List UInt8) (hm : maj < 8) (hn : n < 2 ^ 64) :
    decHead (head maj n ++ r) = some (maj, n, r) := by
  unfold head
  by_cases h1 : n < 24
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    rw [decHead_cons maj n hm (by omega)]; simp [h1]
  by_cases h2 : n < 256
  · simp only [h1, h2, ↓reduceIte, List.cons_append]
    rw [decHead_cons maj 24 hm (by omega), arg_be 1 24 n r (by omega) (by omega)]; rfl
  by_cases h3 : n < 65536
  · simp only [h1, h2, h3, ↓reduceIte, List.cons_append]
    rw [decHead_cons maj 25 hm (by omega), arg_be 2 256 n r (by omega) (by omega)]; rfl
  by_cases h4 : n < 4294967296
  · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append]
    rw [decHead_cons maj 26 hm (by omega), arg_be 4 65536 n r (by omega) (by omega)]; rfl
  · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append]
    rw [decHead_cons maj 27 hm (by omega), arg_be 8 4294967296 n r (by omega) (by omega)]; rfl

theorem head_decHead (bs : List UInt8) (maj n : Nat) (r : List UInt8)
    (h : decHead bs = some (maj, n, r)) : bs = head maj n ++ r ∧ maj < 8 ∧ n < 2 ^ 64 := by
  cases bs with
  | nil => simp [decHead] at h
  | cons b r0 =>
    have hb := b.toNat_lt
    have hbe : ∀ ai, b.toNat % 32 = ai → b = UInt8.ofNat (b.toNat / 32 * 32 + ai) := by
      intro ai hai
      have : b.toNat / 32 * 32 + ai = b.toNat := by omega
      rw [this, UInt8.ofNat_toNat]
    have key : ∀ k lo ai, b.toNat % 32 = ai →
        (arg k lo r0).map (fun (p : Nat × List UInt8) => (b.toNat / 32, p.1, p.2)) = some (maj, n, r) →
        b :: r0 = (UInt8.ofNat (maj * 32 + ai) :: be k n) ++ r ∧ lo ≤ n ∧ n < 256 ^ k ∧ maj < 8 := by
      intro k lo ai hai ha
      cases hx : arg k lo r0 with
      | none => rw [hx] at ha; cases ha
      | some p =>
        rw [hx] at ha
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, h2, h3⟩ := ha
        obtain ⟨n', r'⟩ := p
        simp only at h2 h3; subst h2; subst h3
        obtain ⟨rfl, hlo, hhi⟩ := arg_inv _ _ _ _ _ hx
        exact ⟨by rw [← hbe ai hai]; rfl, hlo, hhi, by omega⟩
    simp only [decHead] at h
    split at h
    · rename_i hai
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨?_, by omega, by omega⟩
      simp only [head, hai, ↓reduceIte, List.cons_append, List.nil_append]
      rw [← hbe _ rfl]
    · split at h
      · rename_i hai
        obtain ⟨e, hlo, hhi, hm⟩ := key 1 24 24 hai h
        refine ⟨?_, hm, by omega⟩
        rw [e]; simp only [head]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · split at h
        · rename_i hai
          obtain ⟨e, hlo, hhi, hm⟩ := key 2 256 25 hai h
          refine ⟨?_, hm, by omega⟩
          rw [e]; simp only [head]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · split at h
          · rename_i hai
            obtain ⟨e, hlo, hhi, hm⟩ := key 4 65536 26 hai h
            refine ⟨?_, hm, by omega⟩
            rw [e]; simp only [head]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          · split at h
            · rename_i hai
              obtain ⟨e, hlo, hhi, hm⟩ := key 8 4294967296 27 hai h
              refine ⟨?_, hm, by omega⟩
              rw [e]; simp only [head]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            · cases h

/-! ## Canonicity & Soundness -/

def Good (d : Dec) : Prop := ∀ bs v r, d bs = some (v, r) → bs = enc v ++ r ∧ WF v = true

theorem decL_good (d : Dec) (hd : Good d) : ∀ c r xs r', decL d c r = some (xs, r') →
    r = encL xs ++ r' ∧ xs.length = c ∧ WFL xs = true := by
  intro c
  induction c with
  | zero =>
    intro r xs r' h
    simp only [decL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encL, WFL]
  | succ c ih =>
    intro r xs r' h
    simp only [decL] at h
    split at h
    · cases h
    · rename_i x r1 hx
      split at h
      · cases h
      · rename_i xs' r2 hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, hwx⟩ := hd _ _ _ hx
        obtain ⟨rfl, hlen, hwxs⟩ := ih _ _ _ hxs
        simp [encL, WFL, hwx, hwxs, hlen, List.append_assoc]

theorem decM_good (d : Dec) (hd : Good d) : ∀ c prev r kvs r', decM d c prev r = some (kvs, r') →
    r = encM kvs ++ r' ∧ kvs.length = c ∧ WFM prev kvs = true := by
  intro c
  induction c with
  | zero =>
    intro prev r kvs r' h
    simp only [decM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encM, WFM]
  | succ c ih =>
    intro prev r kvs r' h
    simp only [decM] at h
    split at h
    · cases h
    · rename_i k r1 hk
      split at h
      · rename_i hord
        split at h
        · cases h
        · rename_i v r2 hv
          split at h
          · cases h
          · rename_i kvs' r3 hrest
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨rfl, hwk⟩ := hd _ _ _ hk
            obtain ⟨rfl, hwv⟩ := hd _ _ _ hv
            obtain ⟨rfl, hlen, hwr⟩ := ih _ _ _ _ hrest
            simp [encM, WFM, hord, hwk, hwv, hwr, hlen, List.append_assoc]
      · cases h

theorem dec_good : ∀ f, Good (dec f) := by
  intro f
  induction f with
  | zero => intro bs v r h; simp [dec] at h
  | succ f ih =>
    intro bs v r h
    simp only [dec] at h
    split at h
    · cases h
    · rename_i maj n r0 hh
      obtain ⟨rfl, hm, hn⟩ := head_decHead _ _ _ _ hh
      split at h
      · rename_i e; subst e
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp [enc, WF, hn]
      split at h
      · rename_i e; subst e
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp [enc, WF, hn]
      split at h
      · rename_i e; subst e
        split at h
        · cases h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hlen : (r0.take n).length = n := by have := List.length_take_le n r0; omega
          simp [enc, WF, hlen, hn, List.append_assoc]
      split at h
      · rename_i e; subst e
        split at h
        · cases h
        · rename_i hl
          split at h
          · rename_i hutf
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            have hlen : (r0.take n).length = n := by have := List.length_take_le n r0; omega
            simp [enc, WF, hlen, hn, hutf, List.append_assoc]
          · cases h
      split at h
      · rename_i e; subst e
        cases hL : decL (dec f) n r0 with
        | none => rw [hL] at h; cases h
        | some p =>
          rw [hL] at h
          obtain ⟨xs, r'⟩ := p
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, hlen, hw⟩ := decL_good _ ih _ _ _ _ hL
          simp [enc, WF, hlen, hn, hw, List.append_assoc]
      split at h
      · rename_i e; subst e
        cases hM : decM (dec f) n none r0 with
        | none => rw [hM] at h; cases h
        | some p =>
          rw [hM] at h
          obtain ⟨kvs, r'⟩ := p
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, hlen, hw⟩ := decM_good _ ih _ _ _ _ _ hM
          simp [enc, WF, hlen, hn, hw, List.append_assoc]
      · cases h

/-! ## Completeness & Round-Trip Theorems -/

def Compl (d : Dec) (N : Nat) : Prop :=
  ∀ v r, WF v = true → depth v ≤ N → d (enc v ++ r) = some (v, r)

theorem decL_compl (d : Dec) (N : Nat) (hd : Compl d N) : ∀ xs r, WFL xs = true → depthL xs ≤ N →
    decL d xs.length (encL xs ++ r) = some (xs, r) := by
  intro xs
  induction xs with
  | nil => intro r _ _; simp [decL, encL]
  | cons x xs ih =>
    intro r hw hdp
    simp only [WFL, Bool.and_eq_true] at hw
    simp only [depthL] at hdp
    simp only [List.length_cons, decL, encL, List.append_assoc]
    rw [hd x _ hw.1 (by omega)]
    simp only
    rw [ih r hw.2 (by omega)]

theorem decM_compl (d : Dec) (N : Nat) (hd : Compl d N) : ∀ kvs prev r, WFM prev kvs = true →
    depthM kvs ≤ N → decM d kvs.length prev (encM kvs ++ r) = some (kvs, r) := by
  intro kvs
  induction kvs with
  | nil => intro prev r _ _; simp [decM, encM]
  | cons kv kvs ih =>
    intro prev r hw hdp
    obtain ⟨k, v⟩ := kv
    simp only [WFM, Bool.and_eq_true] at hw
    simp only [depthM] at hdp
    simp only [List.length_cons, decM, encM, List.append_assoc]
    rw [hd k _ hw.1.1.2 (by omega)]
    simp only [hw.1.1.1, ↓reduceIte]
    rw [hd v _ hw.1.2 (by omega)]
    simp only
    rw [ih _ r hw.2 (by omega)]

theorem depth_pos (v : Cbor) : 1 ≤ depth v := by cases v <;> simp [depth]

theorem dec_compl : ∀ f, Compl (dec f) f := by
  intro f
  induction f with
  | zero => intro v r _ hdp; exact absurd (Nat.le_trans (depth_pos v) hdp) (by decide)
  | succ f ih =>
    intro v r hw hdp
    cases v with
    | uint n =>
      simp only [WF, decide_eq_true_eq] at hw
      simp only [enc, dec, decHead_head 0 n r (by omega) hw, ↓reduceIte]
    | nint n =>
      simp only [WF, decide_eq_true_eq] at hw
      simp only [enc, dec, decHead_head 1 n r (by omega) hw, Nat.reduceEqDiff, ↓reduceIte]
    | bytes b =>
      simp only [WF, decide_eq_true_eq] at hw
      have hh := decHead_head 2 b.length (b ++ r) (by omega) hw
      simp only [enc, List.append_assoc, dec, hh, Nat.lt_irrefl, Nat.reduceEqDiff, ↓reduceIte,
        List.take_left' rfl, List.drop_left' rfl]
    | text b =>
      simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hh := decHead_head 3 b.length (b ++ r) (by omega) hw.1
      simp only [enc, List.append_assoc, dec, hh, Nat.lt_irrefl, Nat.reduceEqDiff, ↓reduceIte,
        List.take_left' rfl, List.drop_left' rfl, hw.2]
    | array xs =>
      simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [depth] at hdp
      have hh := decHead_head 4 xs.length (encL xs ++ r) (by omega) hw.1
      have hL := decL_compl (dec f) f ih xs r hw.2 (by omega)
      simp only [enc, List.append_assoc, dec, hh, hL, Nat.reduceEqDiff, ↓reduceIte, Option.map_some]
    | map kvs =>
      simp only [WF, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [depth] at hdp
      have hh := decHead_head 5 kvs.length (encM kvs ++ r) (by omega) hw.1
      have hM := decM_compl (dec f) f ih kvs none r hw.2 (by omega)
      simp only [enc, List.append_assoc, dec, hh, hM, Nat.reduceEqDiff, ↓reduceIte, Option.map_some]

mutual
theorem depth_le : ∀ v, depth v ≤ (enc v).length
  | .uint n => by have := head_pos 0 n; simp [depth, enc]; omega
  | .nint n => by have := head_pos 1 n; simp [depth, enc]; omega
  | .bytes b => by have := head_pos 2 b.length; simp [depth, enc]; omega
  | .text b => by have := head_pos 3 b.length; simp [depth, enc]; omega
  | .array xs => by have := head_pos 4 xs.length; have := depthL_le xs; simp [depth, enc]; omega
  | .map kvs => by have := head_pos 5 kvs.length; have := depthM_le kvs; simp [depth, enc]; omega
theorem depthL_le : ∀ xs, depthL xs ≤ (encL xs).length
  | [] => by simp [depthL]
  | x :: xs => by have := depth_le x; have := depthL_le xs; simp [depthL, encL]; omega
theorem depthM_le : ∀ kvs, depthM kvs ≤ (encM kvs).length
  | [] => by simp [depthM]
  | (k, v) :: r => by
    have := depth_le k; have := depth_le v; have := depthM_le r; simp [depthM, encM]; omega
end

theorem decode_encode (v : Cbor) (h : WF v = true) : decode (enc v) = some v := by
  have := dec_compl (enc v).length v [] h (depth_le v)
  rw [List.append_nil] at this
  simp [decode, this]

theorem encode_decode (bs : List UInt8) (v : Cbor) (h : decode bs = some v) :
    enc v = bs ∧ WF v = true := by
  unfold decode at h
  split at h
  · rename_i v' hd
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨e, hw⟩ := dec_good _ _ _ _ hd
    exact ⟨by rw [e, List.append_nil], hw⟩
  · cases h

theorem decode_injective (a b : List UInt8) (v : Cbor) (ha : decode a = some v) (hb : decode b = some v) :
    a = b := by rw [← (encode_decode a v ha).1, ← (encode_decode b v hb).1]

theorem enc_injective (a b : Cbor) (ha : WF a = true) (hb : WF b = true) (h : enc a = enc b) : a = b := by
  have := decode_encode a ha; rw [h, decode_encode b hb] at this; exact (Option.some.inj this).symm

theorem enc_prefix_free (a b : Cbor) (r r' : List UInt8) (ha : WF a = true) (hb : WF b = true)
    (h : enc a ++ r = enc b ++ r') : a = b ∧ r = r' := by
  have h1 := dec_compl (max (depth a) (depth b)) a r ha (Nat.le_max_left _ _)
  have h2 := dec_compl (max (depth a) (depth b)) b r' hb (Nat.le_max_right _ _)
  rw [h, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

end Dsig.Emit.Dcbor
