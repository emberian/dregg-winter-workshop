import Dsig.Emit.WotsMerkleWiring
import Dsig.Ir.LogUpBridge

/-! # The WOTS+C/Merkle wiring statement as the aggregate verifier reads it

The aggregate's wiring verifier does not see the descriptor's public columns row by row. It reads a
statement of runs of bytes (`WiringStmt`): for each permutation and each Keccak side, sorted runs of
state bytes that share their flag byte and link, with a bit-column byte per state byte and, on input
copy runs, a link byte counting up. `WiringStmt.byte` is the byte a run gives, `stmtPub` the public
columns those bytes fill (row `2048 p + 8 c + k` is bit `k` of byte `c` of permutation `p`).

From the statement the verifier derives one `WiringPermInfo` per permutation and proves, by
sumcheck, that the boundary table satisfies its equations (`PermInfoHolds`). `PermInfoOf` states
what the derivation checks and produces; `DigestCover` and `SpongeCover` state its pointer
resolution: an input copy byte names the output byte `(link, link_byte)`, an output `next` byte
names the input byte `(link, c)`, and per bus the names are in range, land on active bytes, are
pairwise distinct and reach every active byte.

`wiringStmt_sound` is the composition: an accepted statement and a boundary table satisfying the
derived equations give the explicit witness `stmtWitness` (the table, with `block` and `prev` read
off the resolved pointers) satisfying `compileWotsMerkleWiringDescriptor`, hence exact digest
copies, exact sponge chaining and the public constants and roots for that witness. -/

namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir

set_option autoImplicit false

/-- Bytes `start .. start + len` of one side of one permutation: byte `start + i` has flag byte
    `flags`, link `link`, bit-column byte `bits i` and (on an input copy run) link byte
    `linkByte + i`. -/
structure WiringRun where
  start : Nat
  len : Nat
  flags : Nat
  linkByte : Nat
  link : Nat
  bits : Nat → Nat

/-- A wiring statement: `perms` permutations, the runs of each input (`kin`) and output (`kout`)
    state. -/
structure WiringStmt where
  perms : Nat
  kin : Nat → List WiringRun
  kout : Nat → List WiringRun

/-- What one state byte carries. -/
structure WiringByte where
  flags : Nat := 0
  bits : Nat := 0
  link : Nat := 0
  linkByte : Nat := 0

def WiringByte.flag (b : WiringByte) (f : Nat) : Bool := b.flags.testBit f

/-- The first run holding byte `c`. -/
def runAt (runs : List WiringRun) (c : Nat) : Option WiringRun :=
  runs.find? (fun r => decide (r.start ≤ c) && decide (c < r.start + r.len))

/-- Byte `c` of the input (`input = true`) or output state of permutation `p`; all zero outside
    the runs, past byte `200` and past the statement's permutations. -/
def WiringStmt.byte (s : WiringStmt) (input : Bool) (p c : Nat) : WiringByte :=
  if p < s.perms ∧ c < 200 then
    match runAt (if input then s.kin p else s.kout p) c with
    | none => {}
    | some r =>
      { flags := r.flags, bits := r.bits (c - r.start), link := r.link,
        linkByte := if input && r.flags.testBit 1 then r.linkByte + (c - r.start) else 0 }
  else {}

/-- Input flags: `0` constant byte, `1` digest copy, `2` continuation. -/
def WiringStmt.isConst (s : WiringStmt) (p c : Nat) : Bool := (s.byte true p c).flag 0
def WiringStmt.isCopy (s : WiringStmt) (p c : Nat) : Bool := (s.byte true p c).flag 1
def WiringStmt.isSponge (s : WiringStmt) (p c : Nat) : Bool := (s.byte true p c).flag 2
/-- Output flags: `0` copied digest, `1` continued state, `2` expected digest. -/
def WiringStmt.isDigest (s : WiringStmt) (p c : Nat) : Bool := (s.byte false p c).flag 0
def WiringStmt.isNext (s : WiringStmt) (p c : Nat) : Bool := (s.byte false p c).flag 1
def WiringStmt.isRoot (s : WiringStmt) (p c : Nat) : Bool := (s.byte false p c).flag 2

/-- The descriptor's public columns as the statement fills them. -/
def stmtPub (s : WiringStmt) : TableAssignment := fun tbl col r =>
  let p := r / 2048
  let x := r % 2048
  let c := x / 8
  let k := x % 8
  if tbl = "kin" then
    let b := s.byte true p c
    if col = "is_const" then bitOf (b.flag 0)
    else if col = "const" then bitOf (b.bits.testBit k)
    else if col = "copy" then bitOf (b.flag 1)
    else if col = "copy_src" then Fp61.ofNat b.link
    else if col = "copy_slot" then Fp61.ofNat (8 * b.linkByte + k)
    else if col = "sponge" then bitOf (b.flag 2)
    else if col = "id" then Fp61.ofNat p
    else if col = "slot" then Fp61.ofNat x
    else Fp61.ofNat 0
  else if tbl = "kout" then
    let b := s.byte false p c
    if col = "digest" then bitOf (b.flag 0)
    else if col = "id" then Fp61.ofNat p
    else if col = "slot" then Fp61.ofNat x
    else if col = "next" then bitOf (b.flag 1)
    else if col = "next_id" then Fp61.ofNat b.link
    else if col = "is_root" then bitOf (b.flag 2)
    else if col = "root" then bitOf (b.bits.testBit k)
    else Fp61.ofNat 0
  else Fp61.ofNat 0

/-! ## Pointer resolution -/

/-- Input copy bytes name output bytes in range. -/
def DigestPtrInRange (s : WiringStmt) : Prop :=
  ∀ p, p < s.perms → ∀ c, c < 200 → s.isCopy p c = true →
    (s.byte true p c).link < s.perms ∧ (s.byte true p c).linkByte < 200

/-- The named output bytes are copied digests. -/
def DigestPtrNamed (s : WiringStmt) : Prop :=
  ∀ p, p < s.perms → ∀ c, c < 200 → s.isCopy p c = true →
    s.isDigest (s.byte true p c).link (s.byte true p c).linkByte = true

/-- No output byte is named twice. -/
def DigestPtrInj (s : WiringStmt) : Prop :=
  ∀ p₀, p₀ < s.perms → ∀ c₀, c₀ < 200 → ∀ p₁, p₁ < s.perms → ∀ c₁, c₁ < 200 →
    s.isCopy p₀ c₀ = true → s.isCopy p₁ c₁ = true →
    (s.byte true p₀ c₀).link = (s.byte true p₁ c₁).link →
    (s.byte true p₀ c₀).linkByte = (s.byte true p₁ c₁).linkByte → p₀ = p₁ ∧ c₀ = c₁

/-- Every copied digest byte is named. -/
def DigestPtrOnto (s : WiringStmt) : Prop :=
  ∀ q, q < s.perms → ∀ d, d < 200 → s.isDigest q d = true →
    ∃ p, p < s.perms ∧ ∃ c, c < 200 ∧ s.isCopy p c = true ∧
      (s.byte true p c).link = q ∧ (s.byte true p c).linkByte = d

/-- The `digest_copy` pointers: in range, onto active bytes, one to one, covering. -/
def DigestCover (s : WiringStmt) : Prop :=
  DigestPtrInRange s ∧ DigestPtrNamed s ∧ DigestPtrInj s ∧ DigestPtrOnto s

/-- Output `next` byte `(p', c)` names input byte `(p, c)`. -/
def spongeNames (s : WiringStmt) (p' p c : Nat) : Bool :=
  s.isNext p' c && (s.byte false p' c).link == p

/-- The `sponge_copy` pointers: in range, onto continuation bytes, one to one, covering. -/
def SpongeCover (s : WiringStmt) : Prop :=
  (∀ p', p' < s.perms → ∀ c, c < 200 → s.isNext p' c = true → (s.byte false p' c).link < s.perms) ∧
  (∀ p', p' < s.perms → ∀ c, c < 200 → s.isNext p' c = true →
    s.isSponge (s.byte false p' c).link c = true) ∧
  (∀ p₀, p₀ < s.perms → ∀ p₁, p₁ < s.perms → ∀ c, c < 200 →
    s.isNext p₀ c = true → s.isNext p₁ c = true →
    (s.byte false p₀ c).link = (s.byte false p₁ c).link → p₀ = p₁) ∧
  (∀ p, p < s.perms → ∀ c, c < 200 → s.isSponge p c = true →
    ∃ p', p' < s.perms ∧ spongeNames s p' p c = true)

/-- The permutation whose output continues into input byte `(p, c)`. -/
def spongeSrcPerm (s : WiringStmt) (p c : Nat) : Nat :=
  ((List.range s.perms).find? (fun p' => spongeNames s p' p c)).getD 0

/-! ## The derived equations -/

/-- Output bytes a digest copy or an expected digest may read: the 32 bytes of a Keccak-256 or
    TurboSHAKE256 digest, four lanes. A call copies or expects a whole number of these lanes from
    the start (16 bytes for leanXMSS and XMSS values, 24 for qAx's values and roots, 32 for qAx's
    message digest). -/
def digestBytes : Nat := 32

/-- The equations of one permutation, as the sumcheck proves them: every anchored input byte `c`
    (bit `c mod 8` of `masks (c / 8)`) is `consts c`, XOR the previous output byte if `chain`,
    XOR byte `8 l + c mod 8` of output `q` for each copy `(c / 8, q, l)`; with `expect`, output
    bytes `0 .. 8 * expectLanes` are the expected digest. -/
structure WiringPermInfo where
  perm : Nat
  chain : Bool
  masks : Nat → Nat
  consts : Nat → Nat
  copies : List (Nat × Nat × Nat)
  expect : Option (Nat → Nat)
  /-- Lanes of the expected digest, from lane 0 (at most `digestBytes / 8`). -/
  expectLanes : Nat

/-- The copy terms of bit `j` of input byte `c`. -/
def copyTerm (tout : Nat → Nat → Bool) : List (Nat × Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | e :: es, c, j =>
    if e.1 = c / 8 then (tout e.2.1 (8 * (8 * e.2.2 + c % 8) + j) != copyTerm tout es c j)
    else copyTerm tout es c j

/-- The boundary table (`tin p i`, `tout p i`: bit `i` of the input/output state of permutation
    `p`) satisfies the equations of `info`. (`PermInfoOf` never sets `chain` on permutation `0`, so
    `info.perm - 1` is the previous permutation wherever it is read.) -/
def PermInfoHolds (tin tout : Nat → Nat → Bool) (info : WiringPermInfo) : Prop :=
  (∀ lane, lane < 25 → ∀ k, k < 8 → (info.masks lane).testBit k = true → ∀ j, j < 8 →
    tin info.perm (8 * (8 * lane + k) + j) =
      (((info.consts (8 * lane + k)).testBit j != (info.chain && tout (info.perm - 1) (8 * (8 * lane + k) + j)))
        != copyTerm tout info.copies (8 * lane + k) j)) ∧
  (∀ e, info.expect = some e → ∀ c, c < 8 * info.expectLanes → ∀ j, j < 8 →
    tout info.perm (8 * c + j) = (e c).testBit j)

/-- An input byte with an equation: constant or copied. -/
def WiringStmt.anchored (s : WiringStmt) (p c : Nat) : Bool := s.isConst p c || s.isCopy p c

/-- The output bytes an input byte reads: its copy source and its continuation source. -/
def WiringStmt.srcs (s : WiringStmt) (p c : Nat) : List (Nat × Nat) :=
  (if s.isCopy p c then [((s.byte true p c).link, (s.byte true p c).linkByte)] else []) ++
    (if s.isSponge p c then [(spongeSrcPerm s p c, c)] else [])

/-- A source that is the same byte of the previous permutation's output, counted in the `chain`
    term when `allow` (else it is an ordinary copy). -/
def isChainSrc (allow : Bool) (p c : Nat) (q : Nat × Nat) : Bool :=
  allow && decide (0 < p) && q.1 == p - 1 && q.2 == c

/-- The non-chain sources of a byte are at most one lane-aligned digest copy in `copies`. -/
def copyOk (copies : List (Nat × Nat × Nat)) (c : Nat) : List (Nat × Nat) → Bool
  | [] => copies.all (fun e => e.1 != c / 8)
  | [(q, sc)] => decide (sc < digestBytes) && sc % 8 == c % 8 && decide ((c / 8, q, sc / 8) ∈ copies)
  | _ => false

/-- What the derivation of permutation `p`'s equations checks and produces, with
    previous-permutation sources in the `chain` term (`allow`) or all sources as lane copies. -/
def PermInfoOfIn (allow : Bool) (s : WiringStmt) (p : Nat) (info : WiringPermInfo) : Prop :=
  info.perm = p ∧
  (∀ c, c < 200 → ¬(s.isConst p c = true ∧ s.isCopy p c = true)) ∧
  (∀ c, c < 200 → (info.masks (c / 8)).testBit (c % 8) = s.anchored p c) ∧
  (∀ c, c < 200 → s.anchored p c = true → ∀ j, j < 8 →
    (info.consts c).testBit j = (s.isConst p c && (s.byte true p c).bits.testBit j)) ∧
  (∀ c, c < 200 → s.anchored p c = true →
    info.chain = (((s.srcs p c).filter (isChainSrc allow p c)).length % 2 == 1)) ∧
  ((∀ c, c < 200 → s.anchored p c = false) → info.chain = false) ∧
  (∀ c, c < 200 → s.anchored p c = true →
    copyOk info.copies c ((s.srcs p c).filter (fun q => !isChainSrc allow p c q)) = true) ∧
  info.copies.Pairwise (fun a b => a.1 ≠ b.1) ∧
  (∀ e, e ∈ info.copies → e.1 < 25 ∧ ∀ k, k < 8 → s.anchored p (8 * e.1 + k) = true ∧
    (s.srcs p (8 * e.1 + k)).filter (fun q => !isChainSrc allow p (8 * e.1 + k) q) =
      [(e.2.1, 8 * e.2.2 + k)]) ∧
  (∀ c, c < 200 → s.isRoot p c = true → c < digestBytes) ∧
  (match info.expect with
    | none => ∀ c, c < 200 → s.isRoot p c = false
    | some e => 8 * info.expectLanes ≤ digestBytes ∧
        (∀ c, c < digestBytes → s.isRoot p c = decide (c < 8 * info.expectLanes)) ∧
        ∀ c, c < 8 * info.expectLanes → ∀ j, j < 8 → (e c).testBit j = (s.byte false p c).bits.testBit j)

/-- The derivation's checks hold in one of its two modes. -/
def PermInfoOf (s : WiringStmt) (p : Nat) (info : WiringPermInfo) : Prop :=
  ∃ allow, PermInfoOfIn allow s p info

/-- The verifier accepts the statement with derived equations `infos`. -/
def WiringStmtAccepted (s : WiringStmt) (infos : Nat → WiringPermInfo) : Prop :=
  DigestCover s ∧ SpongeCover s ∧ ∀ p, p < s.perms → PermInfoOf s p (infos p)

/-! ## The extracted witness -/

def tableRow (t : Nat → Nat → Bool) (r : Nat) : Bool := t (r / 2048) (r % 2048)

/-- The output row an input copy row reads. -/
def stmtCopySrc (s : WiringStmt) (r : Nat) : Nat :=
  let b := s.byte true (r / 2048) ((r % 2048) / 8)
  2048 * b.link + (8 * b.linkByte + r % 8)

/-- The output row an input continuation row reads. -/
def stmtSpongeSrc (s : WiringStmt) (r : Nat) : Nat :=
  2048 * spongeSrcPerm s (r / 2048) ((r % 2048) / 8) + r % 2048

/-- The witness: the boundary table, `block` and `prev` through the resolved pointers. -/
def stmtWitness (s : WiringStmt) (tin tout : Nat → Nat → Bool) : TableAssignment :=
  elimWitness (stmtPub s) (tableRow tin) (tableRow tout) (stmtCopySrc s) (stmtSpongeSrc s)

/-! ## Reading the public columns -/

section Columns
variable (s : WiringStmt) (r : Nat)

theorem stmtPub_kin_is_const : stmtPub s "kin" "is_const" r = bitOf (s.isConst (r / 2048) ((r % 2048) / 8)) := by
  simp [stmtPub, WiringStmt.isConst]
theorem stmtPub_kin_const :
    stmtPub s "kin" "const" r = bitOf ((s.byte true (r / 2048) ((r % 2048) / 8)).bits.testBit (r % 2048 % 8)) := by
  simp [stmtPub]
theorem stmtPub_kin_copy : stmtPub s "kin" "copy" r = bitOf (s.isCopy (r / 2048) ((r % 2048) / 8)) := by
  simp [stmtPub, WiringStmt.isCopy]
theorem stmtPub_kin_copy_src :
    stmtPub s "kin" "copy_src" r = Fp61.ofNat (s.byte true (r / 2048) ((r % 2048) / 8)).link := by
  simp [stmtPub]
theorem stmtPub_kin_copy_slot : stmtPub s "kin" "copy_slot" r =
    Fp61.ofNat (8 * (s.byte true (r / 2048) ((r % 2048) / 8)).linkByte + r % 2048 % 8) := by
  simp [stmtPub]
theorem stmtPub_kin_sponge : stmtPub s "kin" "sponge" r = bitOf (s.isSponge (r / 2048) ((r % 2048) / 8)) := by
  simp [stmtPub, WiringStmt.isSponge]
theorem stmtPub_kin_id : stmtPub s "kin" "id" r = Fp61.ofNat (r / 2048) := by simp [stmtPub]
theorem stmtPub_kin_slot : stmtPub s "kin" "slot" r = Fp61.ofNat (r % 2048) := by simp [stmtPub]
theorem stmtPub_kout_digest : stmtPub s "kout" "digest" r = bitOf (s.isDigest (r / 2048) ((r % 2048) / 8)) := by
  simp [stmtPub, WiringStmt.isDigest]
theorem stmtPub_kout_id : stmtPub s "kout" "id" r = Fp61.ofNat (r / 2048) := by simp [stmtPub]
theorem stmtPub_kout_slot : stmtPub s "kout" "slot" r = Fp61.ofNat (r % 2048) := by simp [stmtPub]
theorem stmtPub_kout_next : stmtPub s "kout" "next" r = bitOf (s.isNext (r / 2048) ((r % 2048) / 8)) := by
  simp [stmtPub, WiringStmt.isNext]
theorem stmtPub_kout_next_id :
    stmtPub s "kout" "next_id" r = Fp61.ofNat (s.byte false (r / 2048) ((r % 2048) / 8)).link := by
  simp [stmtPub]
theorem stmtPub_kout_is_root : stmtPub s "kout" "is_root" r = bitOf (s.isRoot (r / 2048) ((r % 2048) / 8)) := by
  simp [stmtPub, WiringStmt.isRoot]
theorem stmtPub_kout_root :
    stmtPub s "kout" "root" r = bitOf ((s.byte false (r / 2048) ((r % 2048) / 8)).bits.testBit (r % 2048 % 8)) := by
  simp [stmtPub]

end Columns

theorem byte_flag_inside {s : WiringStmt} {input : Bool} {p c f : Nat}
    (h : (s.byte input p c).flag f = true) : p < s.perms ∧ c < 200 := by
  refine Classical.byContradiction fun hn => ?_
  simp only [WiringStmt.byte, if_neg hn, WiringByte.flag, Nat.zero_testBit] at h
  exact Bool.false_ne_true h

theorem pubFlag_bitOf (pub : TableAssignment) (tbl col : String) (r : Nat) (b : Bool)
    (h : pub tbl col r = bitOf b) : pubFlag pub tbl col r = b := by
  unfold pubFlag; rw [h, bitOf_beq_one]

theorem ofNat_inj_small {a b : Nat} (ha : a < p61) (hb : b < p61) (h : Fp61.ofNat a = Fp61.ofNat b) :
    a = b := fp61_ofNat_inj_lt ha hb h

theorem row_decode (r : Nat) : r = 2048 * (r / 2048) + (8 * ((r % 2048) / 8) + r % 2048 % 8) := by
  omega

theorem pubFlag_eq_one {pub : TableAssignment} {tbl col : String} {r : Nat} :
    pubFlag pub tbl col r = true ↔ pub tbl col r = Fp61.ofNat 1 := by
  unfold pubFlag; exact beq_iff_eq

/-! ## The pointer covers give the one-to-one matchings -/

theorem pop_key_unique {N : Nat} {pop push : Nat → Bool} {src : Nat → Nat}
    {popKey pushKey : Nat → List Fp61} (h : OneToOneMatch N pop push src popKey pushKey)
    {r₀ r₁ : Nat} (h₀ : r₀ < N) (h₁ : r₁ < N) (a₀ : pop r₀ = true) (a₁ : pop r₁ = true)
    (hk : popKey r₀ = popKey r₁) : r₀ = r₁ := by
  obtain ⟨hM, hI, -, hK, hE⟩ := h
  apply hI r₀ h₀ r₁ h₁ a₀ a₁
  exact hK _ (hM r₀ h₀ a₀).1 _ (hM r₁ h₁ a₁).1 (hM r₀ h₀ a₀).2 (hM r₁ h₁ a₁).2
    ((hE r₀ h₀ a₀).symm.trans (hk.trans (hE r₁ h₁ a₁)))

theorem stmt_digest_match (s : WiringStmt) (logRows : Nat) (hRows : 2048 * s.perms ≤ 1 <<< logRows)
    (hp : s.perms < p61) (hC : DigestCover s) :
    DigestCopyMatch logRows (stmtPub s) (stmtCopySrc s) := by
  obtain ⟨hR, hNm, hI, hO⟩ := hC
  have pop : ∀ r, pubFlag (stmtPub s) "kin" "copy" r = s.isCopy (r / 2048) ((r % 2048) / 8) :=
    fun r => pubFlag_bitOf _ _ _ _ _ (stmtPub_kin_copy s r)
  have push : ∀ r, pubFlag (stmtPub s) "kout" "digest" r = s.isDigest (r / 2048) ((r % 2048) / 8) :=
    fun r => pubFlag_bitOf _ _ _ _ _ (stmtPub_kout_digest s r)
  have hp2 : 2048 < p61 := by decide
  -- An active copy row: inside the statement, its pointer in range, and the decoded source row.
  have dec : ∀ r, s.isCopy (r / 2048) ((r % 2048) / 8) = true →
      r / 2048 < s.perms ∧ (r % 2048) / 8 < 200 ∧
      (s.byte true (r / 2048) ((r % 2048) / 8)).link < s.perms ∧
      (s.byte true (r / 2048) ((r % 2048) / 8)).linkByte < 200 ∧
      stmtCopySrc s r / 2048 = (s.byte true (r / 2048) ((r % 2048) / 8)).link ∧
      (stmtCopySrc s r % 2048) / 8 = (s.byte true (r / 2048) ((r % 2048) / 8)).linkByte ∧
      stmtCopySrc s r % 2048 % 8 = r % 2048 % 8 ∧
      stmtCopySrc s r % 2048 = 8 * (s.byte true (r / 2048) ((r % 2048) / 8)).linkByte + r % 2048 % 8 ∧
      stmtCopySrc s r < 2048 * s.perms := by
    intro r hc
    obtain ⟨hin, hc200⟩ := byte_flag_inside hc
    obtain ⟨hl, hb⟩ := hR _ hin _ hc200 hc
    dsimp only [stmtCopySrc]
    refine ⟨hin, hc200, hl, hb, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r _ ha
    rw [pop] at ha
    obtain ⟨hin, hc200, hl, hb, e1, e2, -, -, hlt⟩ := dec r ha
    refine ⟨Nat.lt_of_lt_of_le hlt hRows, ?_⟩
    rw [push, e1, e2]
    exact hNm _ hin _ hc200 ha
  · intro r₀ _ r₁ _ a₀ a₁ he
    rw [pop] at a₀ a₁
    obtain ⟨i₀, c₀, -, -, e₀1, e₀2, e₀3, -, -⟩ := dec r₀ a₀
    obtain ⟨i₁, c₁, -, -, e₁1, e₁2, e₁3, -, -⟩ := dec r₁ a₁
    obtain ⟨hp', hc'⟩ := hI _ i₀ _ c₀ _ i₁ _ c₁ a₀ a₁ (by rw [← e₀1, ← e₁1, he]) (by rw [← e₀2, ← e₁2, he])
    have : r₀ % 2048 % 8 = r₁ % 2048 % 8 := by rw [← e₀3, ← e₁3, he]
    omega
  · intro t ht ha
    rw [push] at ha
    obtain ⟨hin, hd⟩ := byte_flag_inside ha
    obtain ⟨p, hpp, c, hc, hcopy, hl, hb⟩ := hO _ hin _ hd ha
    refine ⟨2048 * p + (8 * c + t % 2048 % 8), ?_, ?_, ?_⟩
    · have : 2048 * p + (8 * c + t % 2048 % 8) < 2048 * s.perms := by omega
      omega
    · rw [pop]
      have e1 : (2048 * p + (8 * c + t % 2048 % 8)) / 2048 = p := by omega
      have e2 : (2048 * p + (8 * c + t % 2048 % 8)) % 2048 / 8 = c := by omega
      rw [e1, e2]; exact hcopy
    · have e1 : (2048 * p + (8 * c + t % 2048 % 8)) / 2048 = p := by omega
      have e2 : (2048 * p + (8 * c + t % 2048 % 8)) % 2048 / 8 = c := by omega
      have e3 : (2048 * p + (8 * c + t % 2048 % 8)) % 8 = t % 2048 % 8 := by omega
      dsimp only [stmtCopySrc]
      simp only [e1, e2, e3, hl, hb]
      omega
  · intro t₀ _ t₁ _ a₀ a₁ hk
    rw [push] at a₀ a₁
    obtain ⟨i₀, -⟩ := byte_flag_inside a₀
    obtain ⟨i₁, -⟩ := byte_flag_inside a₁
    simp only [stmtPub_kout_id, stmtPub_kout_slot, List.cons.injEq, and_true] at hk
    have h1 := ofNat_inj_small (by omega) (by omega) hk.1
    have h2 := ofNat_inj_small (by omega) (by omega) hk.2
    omega
  · intro r _ ha
    rw [pop] at ha
    obtain ⟨-, -, hl, -, e1, -, -, e4, -⟩ := dec r ha
    dsimp only
    rw [stmtPub_kin_copy_src, stmtPub_kin_copy_slot, stmtPub_kout_id, stmtPub_kout_slot, e1, e4]

theorem spongeSrcPerm_spec (s : WiringStmt) (p c : Nat)
    (h : ∃ p', p' < s.perms ∧ spongeNames s p' p c = true) :
    spongeSrcPerm s p c < s.perms ∧ spongeNames s (spongeSrcPerm s p c) p c = true := by
  unfold spongeSrcPerm
  cases hf : (List.range s.perms).find? (fun p' => spongeNames s p' p c) with
  | none =>
    obtain ⟨p', hp', hn⟩ := h
    exact absurd hn (List.find?_eq_none.mp hf p' (List.mem_range.mpr hp'))
  | some q =>
    simp only [Option.getD_some]
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),
      List.find?_some (p := fun p' => spongeNames s p' p c) hf⟩

theorem stmt_sponge_match (s : WiringStmt) (logRows : Nat) (hRows : 2048 * s.perms ≤ 1 <<< logRows)
    (hp : s.perms < p61) (hC : SpongeCover s) :
    SpongeCopyMatch logRows (stmtPub s) (stmtSpongeSrc s) := by
  obtain ⟨hR, hNm, hI, hO⟩ := hC
  have pop : ∀ r, pubFlag (stmtPub s) "kin" "sponge" r = s.isSponge (r / 2048) ((r % 2048) / 8) :=
    fun r => pubFlag_bitOf _ _ _ _ _ (stmtPub_kin_sponge s r)
  have push : ∀ r, pubFlag (stmtPub s) "kout" "next" r = s.isNext (r / 2048) ((r % 2048) / 8) :=
    fun r => pubFlag_bitOf _ _ _ _ _ (stmtPub_kout_next s r)
  have hp2 : 2048 < p61 := by decide
  -- An active continuation row: its source permutation names it.
  have dec : ∀ r, s.isSponge (r / 2048) ((r % 2048) / 8) = true →
      r / 2048 < s.perms ∧ (r % 2048) / 8 < 200 ∧
      spongeSrcPerm s (r / 2048) ((r % 2048) / 8) < s.perms ∧
      s.isNext (spongeSrcPerm s (r / 2048) ((r % 2048) / 8)) ((r % 2048) / 8) = true ∧
      (s.byte false (spongeSrcPerm s (r / 2048) ((r % 2048) / 8)) ((r % 2048) / 8)).link = r / 2048 ∧
      stmtSpongeSrc s r / 2048 = spongeSrcPerm s (r / 2048) ((r % 2048) / 8) ∧
      stmtSpongeSrc s r % 2048 = r % 2048 ∧
      stmtSpongeSrc s r < 2048 * s.perms := by
    intro r ha
    obtain ⟨hin, hc⟩ := byte_flag_inside ha
    obtain ⟨hlt, hn⟩ := spongeSrcPerm_spec s _ _ (hO _ hin _ hc ha)
    simp only [spongeNames, Bool.and_eq_true, beq_iff_eq] at hn
    unfold stmtSpongeSrc
    refine ⟨hin, hc, hlt, hn.1, hn.2, ?_, ?_, ?_⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r _ ha
    rw [pop] at ha
    obtain ⟨-, -, -, hn, -, e1, e2, hlt⟩ := dec r ha
    refine ⟨Nat.lt_of_lt_of_le hlt hRows, ?_⟩
    rw [push, e1, e2]; exact hn
  · intro r₀ _ r₁ _ a₀ a₁ he
    rw [pop] at a₀ a₁
    obtain ⟨-, -, -, -, l₀, e₀1, e₀2, -⟩ := dec r₀ a₀
    obtain ⟨-, -, -, -, l₁, e₁1, e₁2, -⟩ := dec r₁ a₁
    have hx : r₀ % 2048 = r₁ % 2048 := by rw [← e₀2, ← e₁2, he]
    have hP : spongeSrcPerm s (r₀ / 2048) ((r₀ % 2048) / 8) = spongeSrcPerm s (r₁ / 2048) ((r₁ % 2048) / 8) := by
      rw [← e₀1, ← e₁1, he]
    rw [hx] at l₀ hP
    rw [hP] at l₀
    have : r₀ / 2048 = r₁ / 2048 := l₀.symm.trans l₁
    omega
  · intro t ht ha
    rw [push] at ha
    obtain ⟨hin, hc⟩ := byte_flag_inside ha
    have hl := hR _ hin _ hc ha
    have hs := hNm _ hin _ hc ha
    refine ⟨2048 * (s.byte false (t / 2048) ((t % 2048) / 8)).link + t % 2048, ?_, ?_, ?_⟩
    · have : 2048 * (s.byte false (t / 2048) ((t % 2048) / 8)).link + t % 2048 < 2048 * s.perms := by omega
      omega
    · rw [pop]
      have e1 : (2048 * (s.byte false (t / 2048) ((t % 2048) / 8)).link + t % 2048) / 2048 =
          (s.byte false (t / 2048) ((t % 2048) / 8)).link := by omega
      have e2 : (2048 * (s.byte false (t / 2048) ((t % 2048) / 8)).link + t % 2048) % 2048 = t % 2048 := by omega
      rw [e1, e2]; exact hs
    · have e1 : (2048 * (s.byte false (t / 2048) ((t % 2048) / 8)).link + t % 2048) / 2048 =
          (s.byte false (t / 2048) ((t % 2048) / 8)).link := by omega
      have e2 : (2048 * (s.byte false (t / 2048) ((t % 2048) / 8)).link + t % 2048) % 2048 = t % 2048 := by omega
      obtain ⟨hlt, hn⟩ := spongeSrcPerm_spec s ((s.byte false (t / 2048) ((t % 2048) / 8)).link) ((t % 2048) / 8)
        ⟨t / 2048, hin, by simp [spongeNames, ha]⟩
      simp only [spongeNames, Bool.and_eq_true, beq_iff_eq] at hn
      have := hI _ hlt _ hin _ hc hn.1 ha hn.2
      unfold stmtSpongeSrc
      rw [e1, e2, this]
      omega
  · intro t₀ _ t₁ _ a₀ a₁ hk
    rw [push] at a₀ a₁
    obtain ⟨i₀, c₀⟩ := byte_flag_inside a₀
    obtain ⟨i₁, c₁⟩ := byte_flag_inside a₁
    simp only [stmtPub_kout_next_id, stmtPub_kout_slot, List.cons.injEq, and_true] at hk
    have hx := ofNat_inj_small (by omega) (by omega) hk.2
    have hc : (t₀ % 2048) / 8 = (t₁ % 2048) / 8 := by rw [hx]
    have l₀ := hR _ i₀ _ c₀ a₀
    have l₁ := hR _ i₁ _ c₁ a₁
    rw [hc] at a₀ l₀ hk
    have hl := ofNat_inj_small (by omega) (by omega) hk.1
    have := hI _ i₀ _ i₁ _ c₁ a₀ a₁ hl
    omega
  · intro r _ ha
    rw [pop] at ha
    obtain ⟨-, -, -, -, l, e1, e2, -⟩ := dec r ha
    dsimp only
    rw [stmtPub_kin_id, stmtPub_kin_slot, stmtPub_kout_next_id, stmtPub_kout_slot, e1, e2, l]

/-! ## The derived equations are the eliminated equations -/

/-- XOR of `F` over a list. -/
def xorList {α : Type} (F : α → Bool) (l : List α) : Bool := l.foldr (fun q acc => F q != acc) false

theorem xorList_filter_split {α : Type} (F : α → Bool) (g : α → Bool) :
    ∀ l : List α, xorList F l = (xorList F (l.filter g) != xorList F (l.filter (fun q => !g q)))
  | [] => rfl
  | a :: l => by
    have ih := xorList_filter_split F g l
    cases hg : g a <;> simp [xorList, hg] at ih ⊢ <;> rw [ih] <;> cases F a <;> simp

theorem parity_succ (n : Nat) : ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem xorList_filter_const {α : Type} (F : α → Bool) (g : α → Bool) (v : Bool) :
    ∀ l : List α, (∀ q ∈ l, g q = true → F q = v) →
      xorList F (l.filter g) = (((l.filter g).length % 2 == 1) && v)
  | [] => fun _ => by simp [xorList]
  | a :: l => fun h => by
    have ih := xorList_filter_const F g v l (fun q hq => h q (List.mem_cons_of_mem a hq))
    cases hg : g a
    · simp only [List.filter_cons, hg, Bool.false_eq_true, ite_false]; exact ih
    · have hF := h a List.mem_cons_self hg
      simp only [List.filter_cons, hg, ite_true, List.length_cons, parity_succ]
      simp only [xorList, List.foldr_cons] at ih ⊢
      rw [ih, hF]; cases v <;> simp

theorem copyTerm_none (tout : Nat → Nat → Bool) (c j : Nat) :
    ∀ copies : List (Nat × Nat × Nat), (∀ e ∈ copies, e.1 ≠ c / 8) → copyTerm tout copies c j = false
  | [] => fun _ => rfl
  | e :: es => fun h => by
    simp only [copyTerm, if_neg (h e List.mem_cons_self)]
    exact copyTerm_none tout c j es (fun x hx => h x (List.mem_cons_of_mem e hx))

theorem copyTerm_unique (tout : Nat → Nat → Bool) (c j q l : Nat) :
    ∀ copies : List (Nat × Nat × Nat), copies.Pairwise (fun a b => a.1 ≠ b.1) →
      (c / 8, q, l) ∈ copies → copyTerm tout copies c j = tout q (8 * (8 * l + c % 8) + j)
  | [] => fun _ h => absurd h List.not_mem_nil
  | e :: es => fun hp hm => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with he | he
    · subst he
      simp only [copyTerm]
      rw [copyTerm_none tout c j es (fun x hx => fun hx1 => hp.1 x hx hx1.symm)]
      simp
    · have hne : e.1 ≠ c / 8 := fun h1 => hp.1 _ he (by rw [h1])
      simp only [copyTerm, if_neg hne]
      exact copyTerm_unique tout c j q l es hp.2 he

theorem copyTerm_of_copyOk (tout : Nat → Nat → Bool) (copies : List (Nat × Nat × Nat)) (c j : Nat)
    (hp : copies.Pairwise (fun a b => a.1 ≠ b.1)) :
    ∀ l : List (Nat × Nat), copyOk copies c l = true →
      copyTerm tout copies c j = xorList (fun q => tout q.1 (8 * q.2 + j)) l
  | [] => fun h => by
    simp only [copyOk, List.all_eq_true, bne_iff_ne, ne_eq] at h
    rw [copyTerm_none tout c j copies h]; rfl
  | [(q, sc)] => fun h => by
    simp only [copyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨_, hmod⟩, hmem⟩ := h
    rw [copyTerm_unique tout c j q (sc / 8) copies hp hmem]
    simp only [xorList, List.foldr_cons, List.foldr_nil, Bool.bne_false]
    rw [show 8 * (sc / 8) + c % 8 = sc by omega]
  | _ :: _ :: _ => fun h => by simp [copyOk] at h

theorem srcs_xor (s : WiringStmt) (p c : Nat) (F : Nat × Nat → Bool) :
    xorList F (s.srcs p c) =
      ((s.isCopy p c && F ((s.byte true p c).link, (s.byte true p c).linkByte)) !=
        (s.isSponge p c && F (spongeSrcPerm s p c, c))) := by
  unfold WiringStmt.srcs
  cases s.isCopy p c <;> cases s.isSponge p c <;> simp [xorList]

/-- One anchored input bit, from the derived equations: the constant, XOR the copy source, XOR
    the continuation source. -/
theorem kin_byte_eq (s : WiringStmt) (p : Nat) (info : WiringPermInfo) (tin tout : Nat → Nat → Bool)
    (hInfo : PermInfoOf s p info) (hH : PermInfoHolds tin tout info) (c : Nat) (hc : c < 200)
    (ha : s.anchored p c = true) (j : Nat) (hj : j < 8) :
    tin p (8 * c + j) =
      ((s.isConst p c && (s.byte true p c).bits.testBit j) !=
        ((s.isCopy p c && tout (s.byte true p c).link (8 * (s.byte true p c).linkByte + j)) !=
          (s.isSponge p c && tout (spongeSrcPerm s p c) (8 * c + j)))) := by
  obtain ⟨allow, hperm, -, hmask, hconst, hchain, -, hcopy, hlanes, -, -, -⟩ := hInfo
  have hcc : 8 * (c / 8) + c % 8 = c := by omega
  have h := hH.1 (c / 8) (by omega) (c % 8) (by omega) (by rw [hmask c hc, ha]) j hj
  rw [hcc, hperm, hconst c hc ha j hj] at h
  rw [h]
  let F : Nat × Nat → Bool := fun q => tout q.1 (8 * q.2 + j)
  have hChain : (info.chain && tout (p - 1) (8 * c + j)) =
      xorList F ((s.srcs p c).filter (isChainSrc allow p c)) := by
    rw [xorList_filter_const F (isChainSrc allow p c) (tout (p - 1) (8 * c + j)) (s.srcs p c), hchain c hc ha]
    intro q _ hq
    simp only [isChainSrc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
    show tout q.1 (8 * q.2 + j) = _
    rw [hq.1.2, hq.2]
  have hCopy : copyTerm tout info.copies c j = xorList F ((s.srcs p c).filter (fun q => !isChainSrc allow p c q)) :=
    copyTerm_of_copyOk tout info.copies c j hlanes _ (hcopy c hc ha)
  rw [hChain, hCopy, Bool.bne_assoc, ← xorList_filter_split F (isChainSrc allow p c) (s.srcs p c), srcs_xor]

theorem stmt_pub_bits (s : WiringStmt) (logRows : Nat) : WiringPubBits logRows (stmtPub s) := by
  intro r _
  rw [stmtPub_kin_is_const, stmtPub_kin_const, stmtPub_kin_copy, stmtPub_kin_sponge,
    stmtPub_kout_digest, stmtPub_kout_next, stmtPub_kout_is_root, stmtPub_kout_root]
  exact ⟨bitOf_isBit _, bitOf_isBit _, bitOf_isBit _, bitOf_isBit _, bitOf_isBit _, bitOf_isBit _,
    bitOf_isBit _, bitOf_isBit _⟩

theorem stmt_eliminated (s : WiringStmt) (logRows : Nat) (infos : Nat → WiringPermInfo)
    (tin tout : Nat → Nat → Bool) (hAcc : WiringStmtAccepted s infos)
    (hH : ∀ p, p < s.perms → PermInfoHolds tin tout (infos p)) :
    EliminatedWiringEqs logRows (stmtPub s) (tableRow tin) (tableRow tout) (stmtCopySrc s)
      (stmtSpongeSrc s) := by
  obtain ⟨⟨hR, -⟩, -, hInfo⟩ := hAcc
  intro r _
  rw [pubFlag_bitOf _ _ _ _ _ (stmtPub_kin_is_const s r), pubFlag_bitOf _ _ _ _ _ (stmtPub_kin_copy s r),
    pubFlag_bitOf _ _ _ _ _ (stmtPub_kin_sponge s r), pubFlag_bitOf _ _ _ _ _ (stmtPub_kin_const s r),
    pubFlag_bitOf _ _ _ _ _ (stmtPub_kout_is_root s r), pubFlag_bitOf _ _ _ _ _ (stmtPub_kout_root s r)]
  have hx : r % 2048 = 8 * ((r % 2048) / 8) + r % 2048 % 8 := by omega
  have hk : r % 2048 % 8 < 8 := by omega
  have hss : tableRow tout (stmtSpongeSrc s r) =
      tout (spongeSrcPerm s (r / 2048) ((r % 2048) / 8)) (8 * ((r % 2048) / 8) + r % 2048 % 8) := by
    unfold tableRow stmtSpongeSrc
    rw [show (2048 * spongeSrcPerm s (r / 2048) (r % 2048 / 8) + r % 2048) / 2048 =
        spongeSrcPerm s (r / 2048) (r % 2048 / 8) by omega,
      show (2048 * spongeSrcPerm s (r / 2048) (r % 2048 / 8) + r % 2048) % 2048 = r % 2048 by omega, ← hx]
  have hrow : tableRow tin r = tin (r / 2048) (8 * ((r % 2048) / 8) + r % 2048 % 8) := by
    unfold tableRow; rw [← hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hK, hC⟩
    obtain ⟨hin, hc⟩ := byte_flag_inside hK
    exact (hInfo _ hin).choose_spec.2.1 _ hc ⟨hK, hC⟩
  · intro hK
    obtain ⟨hin, hc⟩ := byte_flag_inside hK
    have hC : s.isCopy (r / 2048) ((r % 2048) / 8) = false := by
      cases h : s.isCopy (r / 2048) ((r % 2048) / 8)
      · rfl
      · exact absurd ⟨hK, h⟩ ((hInfo _ hin).choose_spec.2.1 _ hc)
    have e := kin_byte_eq s _ _ tin tout (hInfo _ hin) (hH _ hin) _ hc
      (by simp [WiringStmt.anchored, hK]) _ hk
    rw [hrow, e, hss, hK, hC]
    simp
  · intro hC
    obtain ⟨hin, hc⟩ := byte_flag_inside hC
    have hK : s.isConst (r / 2048) ((r % 2048) / 8) = false := by
      cases h : s.isConst (r / 2048) ((r % 2048) / 8)
      · rfl
      · exact absurd ⟨h, hC⟩ ((hInfo _ hin).choose_spec.2.1 _ hc)
    obtain ⟨_, hb⟩ := hR _ hin _ hc hC
    have e := kin_byte_eq s _ _ tin tout (hInfo _ hin) (hH _ hin) _ hc
      (by simp [WiringStmt.anchored, hC]) _ hk
    have hcs : tableRow tout (stmtCopySrc s r) =
        tout (s.byte true (r / 2048) ((r % 2048) / 8)).link
          (8 * (s.byte true (r / 2048) ((r % 2048) / 8)).linkByte + r % 2048 % 8) := by
      unfold tableRow stmtCopySrc
      dsimp only
      rw [show (2048 * (s.byte true (r / 2048) (r % 2048 / 8)).link +
            (8 * (s.byte true (r / 2048) (r % 2048 / 8)).linkByte + r % 8)) / 2048 =
          (s.byte true (r / 2048) (r % 2048 / 8)).link by omega,
        show (2048 * (s.byte true (r / 2048) (r % 2048 / 8)).link +
            (8 * (s.byte true (r / 2048) (r % 2048 / 8)).linkByte + r % 8)) % 2048 =
          8 * (s.byte true (r / 2048) (r % 2048 / 8)).linkByte + r % 2048 % 8 by omega]
    rw [hrow, e, hss, hcs, hK, hC]
    simp
  · intro hRt
    obtain ⟨hin, hc⟩ := byte_flag_inside hRt
    obtain ⟨_, -, -, -, -, -, -, -, -, -, hLow, hexp⟩ := hInfo _ hin
    have h32 := hLow _ hc hRt
    have hperm := (hInfo _ hin).choose_spec.1
    cases he : (infos (r / 2048)).expect with
    | none =>
      rw [he] at hexp
      exact absurd hRt (by rw [hexp _ hc]; decide)
    | some e =>
      rw [he] at hexp
      have hlt : (r % 2048) / 8 < 8 * (infos (r / 2048)).expectLanes := by
        have := hexp.2.1 _ h32
        rw [hRt] at this
        exact of_decide_eq_true this.symm
      have h1 := (hH _ hin).2 e he _ hlt _ hk
      rw [hperm, ← hx] at h1
      unfold tableRow
      rw [h1, hexp.2.2 _ hlt _ hk]

/-! ## Soundness of the aggregate's wiring check -/

/-- **The statement-level check is complete for the descriptor.** If the verifier accepts the
    statement `s` with derived equations `infos` (pointer covers in range, onto active bytes, one
    to one and covering; the derivation's checks) and the boundary table satisfies them, then the
    explicit witness `stmtWitness s tin tout` satisfies `compileWotsMerkleWiringDescriptor` on the
    statement's public columns. -/
theorem wiringStmt_sat (s : WiringStmt) (logRows : Nat) (hRows : 2048 * s.perms ≤ 1 <<< logRows)
    (hp : s.perms < p61) (infos : Nat → WiringPermInfo) (tin tout : Nat → Nat → Bool)
    (hAcc : WiringStmtAccepted s infos) (hH : ∀ p, p < s.perms → PermInfoHolds tin tout (infos p)) :
    Sat (compileWotsMerkleWiringDescriptor logRows) (stmtPub s) (stmtWitness s tin tout) :=
  compileWotsMerkleWiringDescriptor_complete logRows (stmtPub s) _ _ _ _ (stmt_pub_bits s logRows)
    (stmt_digest_match s logRows hRows hp hAcc.1) (stmt_sponge_match s logRows hRows hp hAcc.2.1)
    (stmt_eliminated s logRows infos tin tout hAcc hH)

/-- **Soundness of the aggregate's wiring check.** An accepted statement and a boundary table
    satisfying the derived equations: the extracted witness `stmtWitness s tin tout` has exactly
    that boundary table, satisfies the descriptor, and so has bit-exact digest copies, bit-exact
    sponge chaining, and the statement's constants and expected roots. -/
theorem wiringStmt_sound (s : WiringStmt) (logRows : Nat) (hRows : 2048 * s.perms ≤ 1 <<< logRows)
    (hp : s.perms < p61) (infos : Nat → WiringPermInfo) (tin tout : Nat → Nat → Bool)
    (hAcc : WiringStmtAccepted s infos) (hH : ∀ p, p < s.perms → PermInfoHolds tin tout (infos p)) :
    (∀ r, stmtWitness s tin tout "kin" "bit" r = bitOf (tableRow tin r)) ∧
    (∀ r, stmtWitness s tin tout "kout" "bit" r = bitOf (tableRow tout r)) ∧
    Sat (compileWotsMerkleWiringDescriptor logRows) (stmtPub s) (stmtWitness s tin tout) ∧
    DigestCopiesCorrect logRows (stmtPub s) (stmtWitness s tin tout) ∧
    SpongeCopiesCorrect logRows (stmtPub s) (stmtWitness s tin tout) ∧
    BoundaryBitsCorrect logRows (stmtPub s) (stmtWitness s tin tout) := by
  have hSat := wiringStmt_sat s logRows hRows hp infos tin tout hAcc hH
  have hD := stmt_digest_match s logRows hRows hp hAcc.1
  have hS := stmt_sponge_match s logRows hRows hp hAcc.2.1
  have hDU : DigestDestinationUnique logRows (stmtPub s) := by
    intro r₀ r₁ h₀ h₁ a₀ a₁ e₁ e₂
    exact pop_key_unique hD h₀ h₁ (pubFlag_eq_one.mpr a₀) (pubFlag_eq_one.mpr a₁) (by
      show [stmtPub s "kin" "copy_src" r₀, stmtPub s "kin" "copy_slot" r₀] =
        [stmtPub s "kin" "copy_src" r₁, stmtPub s "kin" "copy_slot" r₁]
      rw [e₁, e₂])
  have hSU : SpongeDestinationUnique logRows (stmtPub s) := by
    intro r₀ r₁ h₀ h₁ a₀ a₁ e₁ e₂
    exact pop_key_unique hS h₀ h₁ (pubFlag_eq_one.mpr a₀) (pubFlag_eq_one.mpr a₁) (by
      show [stmtPub s "kin" "id" r₀, stmtPub s "kin" "slot" r₀] =
        [stmtPub s "kin" "id" r₁, stmtPub s "kin" "slot" r₁]
      rw [e₁, e₂])
  obtain ⟨h1, h2, h3⟩ := compileWotsMerkleWiringDescriptor_sound logRows _ _ hDU hSU hSat
  exact ⟨fun r => (witness_kin _ _ _ _ _ r).1, fun r => (witness_kin _ _ _ _ _ r).2.2.2, hSat, h1, h2, h3⟩

/-! ## Falsifiers -/

/-- One copy run: input lane 0 of permutation 0 copies its own output lane 0. -/
def copyRun (start : Nat) : WiringRun :=
  { start := start, len := 8, flags := 2, linkByte := 0, link := 0, bits := fun _ => 0 }

def digestRun : WiringRun :=
  { start := 0, len := 8, flags := 1, linkByte := 0, link := 0, bits := fun _ => 0 }

def oneCopyStmt : WiringStmt := { perms := 1, kin := fun _ => [copyRun 0], kout := fun _ => [digestRun] }

def oneCopyInfo : WiringPermInfo :=
  { perm := 0, chain := false, masks := fun l => if l = 0 then 255 else 0, consts := fun _ => 0,
    copies := [(0, 0, 0)], expect := none, expectLanes := 0 }

/-- The two input lanes 0 and 1 both name output lane 0. -/
def dupCopyStmt : WiringStmt :=
  { perms := 1, kin := fun _ => [copyRun 0, copyRun 8], kout := fun _ => [digestRun] }

def dupCopyInfo : WiringPermInfo :=
  { perm := 0, chain := false, masks := fun l => if l < 2 then 255 else 0, consts := fun _ => 0,
    copies := [(0, 0, 0), (1, 0, 0)], expect := none, expectLanes := 0 }

theorem permInfoOf_oneCopy : PermInfoOf oneCopyStmt 0 oneCopyInfo := by
  refine ⟨true, ?_⟩
  unfold PermInfoOfIn
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  show ∀ c, c < 200 → oneCopyStmt.isRoot 0 c = false
  decide +kernel

theorem oneCopy_copy : ∀ c, c < 200 → oneCopyStmt.isCopy 0 c = true →
    (oneCopyStmt.byte true 0 c).linkByte = c := by decide +kernel

theorem oneCopy_inj : DigestPtrInj oneCopyStmt := by
  intro p₀ h₀ c₀ hc₀ p₁ h₁ c₁ hc₁ a₀ a₁ _ hb
  have e₀ : p₀ = 0 := by simp [oneCopyStmt] at h₀; omega
  have e₁ : p₁ = 0 := by simp [oneCopyStmt] at h₁; omega
  subst e₀ e₁
  rw [oneCopy_copy _ hc₀ a₀, oneCopy_copy _ hc₁ a₁] at hb
  exact ⟨rfl, hb⟩

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The hypotheses of `wiringStmt_sound` are met by a statement with a digest copy. -/
theorem wiringStmt_accepts_a_copy :
    WiringStmtAccepted oneCopyStmt (fun _ => oneCopyInfo) ∧
    PermInfoHolds (fun _ _ => false) (fun _ _ => false) oneCopyInfo := by
  have h1 : oneCopyStmt.perms = 1 := rfl
  refine ⟨⟨⟨by unfold DigestPtrInRange; rw [h1]; decide +kernel, by unfold DigestPtrNamed; rw [h1]; decide +kernel,
    oneCopy_inj, by unfold DigestPtrOnto; rw [h1]; decide +kernel⟩,
    by unfold SpongeCover; rw [h1]; decide +kernel, ?_⟩, by unfold PermInfoHolds; decide +kernel⟩
  intro p hp
  have : p = 0 := by simp [oneCopyStmt] at hp; omega
  subst this; exact permInfoOf_oneCopy

/-- Permutation 0 absorbs a constant block and continues into permutation 1, whose output is an
    expected digest. -/
def chainStmt : WiringStmt :=
  { perms := 2
    kin := fun p => if p = 0 then [{ start := 0, len := 200, flags := 1, linkByte := 0, link := 0, bits := fun _ => 0 }]
      else [{ start := 0, len := 200, flags := 5, linkByte := 0, link := 0, bits := fun _ => 0 }]
    kout := fun p => if p = 0 then [{ start := 0, len := 200, flags := 2, linkByte := 0, link := 1, bits := fun _ => 0 }]
      else [{ start := 0, len := 16, flags := 4, linkByte := 0, link := 0, bits := fun _ => 255 }] }

def chainInfo (p : Nat) : WiringPermInfo :=
  { perm := p, chain := p == 1, masks := fun l => if l < 25 then 255 else 0, consts := fun _ => 0,
    copies := [], expect := if p = 1 then some (fun _ => 255) else none,
    expectLanes := if p = 1 then 2 else 0 }

theorem permInfoOf_chain (p : Nat) (hp : p < 2) : PermInfoOf chainStmt p (chainInfo p) := by
  have h : p = 0 ∨ p = 1 := by omega
  rcases h with rfl | rfl
  · refine ⟨true, ?_⟩
    unfold PermInfoOfIn
    refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    show ∀ c, c < 200 → chainStmt.isRoot 0 c = false
    decide +kernel
  · refine ⟨true, ?_⟩
    unfold PermInfoOfIn
    refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    show 8 * 2 ≤ digestBytes ∧ (∀ c, c < digestBytes → chainStmt.isRoot 1 c = decide (c < 8 * 2)) ∧
      ∀ c, c < 8 * 2 → ∀ j, j < 8 → ((255 : Nat).testBit j) = (chainStmt.byte false 1 c).bits.testBit j
    decide +kernel

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The hypotheses of `wiringStmt_sound` are met by a sponge continuation into an expected
    digest, on a table whose bits are not all zero: every output bit is one, so permutation 1's
    input (zero block XOR permutation 0's output) is all ones and its output is the expected
    all-ones digest. -/
theorem wiringStmt_accepts_a_chain :
    WiringStmtAccepted chainStmt chainInfo ∧
    ∀ p, p < chainStmt.perms →
      PermInfoHolds (fun p _ => p == 1) (fun _ _ => true) (chainInfo p) := by
  have h2 : chainStmt.perms = 2 := rfl
  refine ⟨⟨⟨by unfold DigestPtrInRange; rw [h2]; decide +kernel, by unfold DigestPtrNamed; rw [h2]; decide +kernel,
    ?_, by unfold DigestPtrOnto; rw [h2]; decide +kernel⟩, by unfold SpongeCover; rw [h2]; decide +kernel,
    fun p hp => permInfoOf_chain p (by rw [h2] at hp; exact hp)⟩, ?_⟩
  · intro p₀ _ c₀ hc₀ _ _ _ _ a₀
    exact absurd a₀ (by
      have : p₀ < 2 := by assumption
      have h : p₀ = 0 ∨ p₀ = 1 := by omega
      rcases h with rfl | rfl <;> revert c₀ <;> decide +kernel)
  · intro p hp
    rw [h2] at hp
    have h : p = 0 ∨ p = 1 := by omega
    rcases h with rfl | rfl <;> (unfold PermInfoHolds; decide +kernel)

/-- `wiringStmt_sound` applies to `chainStmt`: its extracted witness satisfies the descriptor,
    chains exactly, and meets the expected digest and the constants. -/
theorem wiringStmt_sound_on_a_chain :
    Sat (compileWotsMerkleWiringDescriptor 12) (stmtPub chainStmt)
      (stmtWitness chainStmt (fun p _ => p == 1) (fun _ _ => true)) ∧
    SpongeCopiesCorrect 12 (stmtPub chainStmt) (stmtWitness chainStmt (fun p _ => p == 1) (fun _ _ => true)) ∧
    BoundaryBitsCorrect 12 (stmtPub chainStmt) (stmtWitness chainStmt (fun p _ => p == 1) (fun _ _ => true)) :=
  let h := wiringStmt_sound chainStmt 12 (by decide) (by decide) chainInfo _ _
    wiringStmt_accepts_a_chain.1 wiringStmt_accepts_a_chain.2
  ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem permInfoOf_dupCopy : PermInfoOf dupCopyStmt 0 dupCopyInfo := by
  refine ⟨true, ?_⟩
  unfold PermInfoOfIn
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  show ∀ c, c < 200 → dupCopyStmt.isRoot 0 c = false
  decide +kernel

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The one-to-one pointer check is needed: two input lanes naming the one copied output lane
    pass every other check of the verifier (pointers in range, onto copied digests, covering;
    the continuation cover; the derivation) and the all-zero table satisfies the derived
    equations, yet no witness satisfies the descriptor (`digest_copy` pushes 64 tuples and pops
    128). A verifier without `DigestPtrInj` accepts it. -/
theorem falsifier_wiring_stmt_needs_one_to_one_pointers :
    DigestPtrInRange dupCopyStmt ∧ DigestPtrNamed dupCopyStmt ∧ DigestPtrOnto dupCopyStmt ∧
    SpongeCover dupCopyStmt ∧ PermInfoOf dupCopyStmt 0 dupCopyInfo ∧
    PermInfoHolds (fun _ _ => false) (fun _ _ => false) dupCopyInfo ∧
    ¬ DigestPtrInj dupCopyStmt ∧
    ¬ ∃ wit, Sat (compileWotsMerkleWiringDescriptor 11) (stmtPub dupCopyStmt) wit := by
  have h1 : dupCopyStmt.perms = 1 := rfl
  refine ⟨by unfold DigestPtrInRange; rw [h1]; decide +kernel, by unfold DigestPtrNamed; rw [h1]; decide +kernel,
    by unfold DigestPtrOnto; rw [h1]; decide +kernel, by unfold SpongeCover; rw [h1]; decide +kernel,
    permInfoOf_dupCopy, by unfold PermInfoHolds; decide +kernel, ?_, ?_⟩
  · intro h
    have := (h 0 (by decide) 0 (by decide) 0 (by decide) 8 (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
    exact absurd this (by decide)
  rintro ⟨wit, hSat⟩
  have hBus := hSat.2.2.1 digestCopyBus (by simp [compileWotsMerkleWiringDescriptor])
  obtain ⟨pushes, pops, hP, hQ, -, hPerm⟩ := linmemBusSat_sound_counts hBus
  have hFindKin : (compileWotsMerkleWiringDescriptor 11).tables.find? (fun t => t.name == "kin") =
      some (wiringKinTable 11) := by
    show [wiringKinTable 11, wiringKoutTable 11].find? _ = _
    simp only [List.find?]; rfl
  have hFindKout : (compileWotsMerkleWiringDescriptor 11).tables.find? (fun t => t.name == "kout") =
      some (wiringKoutTable 11) := by
    show [wiringKinTable 11, wiringKoutTable 11].find? _ = _
    simp only [List.find?]; rfl
  obtain ⟨Lp, hLp, hLpLen⟩ := collect_length_of_flags (stmtPub dupCopyStmt) wit digestPushTerm
    (wiringKoutTable 11) hFindKout rfl (fun r => dupCopyStmt.isDigest (r / 2048) ((r % 2048) / 8)) (by
      intro r _
      show evalEmitColAt (d := compileWotsMerkleWiringDescriptor 11) (stmtPub dupCopyStmt) wit
        (wiringKoutTable 11) r "digest" = _
      rw [colAt_pub (by rw [koutCols]; decide)]
      exact stmtPub_kout_digest _ _)
  obtain ⟨Lq, hLq, hLqLen⟩ := collect_length_of_flags (stmtPub dupCopyStmt) wit digestPopTerm
    (wiringKinTable 11) hFindKin rfl (fun r => dupCopyStmt.isCopy (r / 2048) ((r % 2048) / 8)) (by
      intro r _
      show evalEmitColAt (d := compileWotsMerkleWiringDescriptor 11) (stmtPub dupCopyStmt) wit
        (wiringKinTable 11) r "copy" = _
      rw [colAt_pub (by rw [kinCols]; decide)]
      exact stmtPub_kin_copy _ _)
  have hPush : collectLinMemOp (compileWotsMerkleWiringDescriptor 11) (stmtPub dupCopyStmt) wit "push"
      digestCopyBus.terms = some Lp := by
    simp only [digestCopyBus, collectLinMemOp, hLp, hLq,
      show (digestPopTerm.op == "push") = false from by decide,
      show (digestPushTerm.op == "push") = true from by decide,
      ite_true, Bool.false_eq_true, ite_false, List.append_nil]
  have hPop : collectLinMemOp (compileWotsMerkleWiringDescriptor 11) (stmtPub dupCopyStmt) wit "pop"
      digestCopyBus.terms = some Lq := by
    simp only [digestCopyBus, collectLinMemOp, hLp, hLq,
      show (digestPushTerm.op == "pop") = false from by decide,
      show (digestPopTerm.op == "pop") = true from by decide,
      ite_true, Bool.false_eq_true, ite_false, List.append_nil]
  rw [hPush] at hP; rw [hPop] at hQ
  cases hP; cases hQ
  have hLen := hPerm.length_eq
  rw [hLpLen, hLqLen] at hLen
  have c64 : ((List.range (1 <<< 11)).filter (fun r => dupCopyStmt.isDigest (r / 2048) ((r % 2048) / 8))).length = 64 := by
    decide +kernel
  have c128 : ((List.range (1 <<< 11)).filter (fun r => dupCopyStmt.isCopy (r / 2048) ((r % 2048) / 8))).length = 128 := by
    decide +kernel
  rw [c64, c128] at hLen
  exact absurd hLen (by decide)

end Dsig.Emit
