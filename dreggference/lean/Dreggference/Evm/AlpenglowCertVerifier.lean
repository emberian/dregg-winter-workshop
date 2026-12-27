-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.AlpenglowBls
import Dreggference.Evm.AlpenglowBlockId
import Dreggference.Evm.WhirOrderGate
import Dsig.Tooth

/-!
# Finalized Solana slots on Ethereum, by Alpenglow certificates

`verifier p` keeps, for a Solana slot, the bank hash that a quorum of a pinned table of voters finalized.

* `finalize()`: anybody. The call data (packed, `hdr`) has a certificate, the table's rows, and the opening of the certified BlockId. The
  rows hash to `p.table`. The notarization's signers have four fifths of the stake, or three fifths in each of the
  notarization and finalization rounds (two thirds on the strict epoch profile). Their keys are added up by `0x0b`; each aggregate signature is checked on Votor's payload (`AlpenglowBls`); the BlockId is opened to
  the bank hash (`AlpenglowOpening`). The slot is in the table's epoch. Storage word `slot` gets the bank hash.
* `finalizedBank(uint64 slot)`: that word, or 0.
* `pinned()`: the table's hash, the number of voters, the shred version, the epoch's first slot and its length.

**What a finishing call says** (`verifier_outcome`). With `Pinned p s rows` (the bytes the contract was made with are the schedule `s`), either
`Votor.receive (evmChecks w) s [] c f = some t` for some certificate `c`, footer `f` and opening `w`, with `t.slot` and `t.bank` the slot
and the word stored, or the call showed another table with the same Keccak hash. `evmChecks w` is `AlpenglowBlock.runChecks w` with the BLS check
made by the precompiles as Jaune runs them (`EvmBls`): keys and signatures enter by dsig's compressed forms, the message is spread by dsig's
`expandMessageXmd`, and the maps, sums and pairings are Jaune's. **No theorem joins Jaune's curve with dsig's**, whose `blsVerify` is the check in
`runChecks` itself. `alpenglow-cert` runs both on one mainnet certificate. `pinned_of_check`: `Pinned` is a check that a deployment runs.

**What it does not say.**
* The table is `s` for one epoch. Nothing here derives the next epoch's table, and slots outside the epoch are refused.
* An aggregate signature shows that each signer signed only if the keys in the table had proofs of possession: a voter who may choose
  a key after seeing the others' can cancel them. Solana's vote program checks a proof of possession when a key is registered; this contract
  does not, and `Votor` takes it as a premise on the schedule.
* Validators sign the bank hash, and no root of records (`CertifiedAnchors.tooth_certificate_leaves_root_free`).
-/

namespace Dreggference.Evm.AlpenglowCertVerifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.AlpenglowOpening Dreggference.Evm.AlpenglowBls
open Dreggference.Evm.Erc8551.Verifier (swapE)
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Dreggference.Evm.Straight (toNat_cons')
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open Solana (Votor.Schedule Votor.Voter Votor.Certificate Votor.Vote)
open Solana.AlpenglowBlock (Witness runChecks)
open PanZk.Solana (leBytes leBytes_length)
set_option autoImplicit false

/-! ## The table -/

/-- One voter: its vote account, its node, its BLS key and its stake. -/
structure Row where
  vote : Nat
  node : Nat
  key : Bls12G1
  stake : Nat

/-- A Jaune point as dsig's. -/
def pt1 (P : Bls12G1) : Dsig.Bls12381.Pt Dsig.Bls12381.Fp :=
  if P = ⟨0, 0⟩ then .inf else .aff (Fin.ofNat _ P.x.val) (Fin.ofNat _ P.y.val)
def pt2 (S : Bls12G2) : Dsig.Bls12381.Pt Dsig.Bls12381.Fp2 :=
  let e (a : Bls12Fp2) : Dsig.Bls12381.Fp2 := ⟨Fin.ofNat _ (bls12Fp2Coefficients a).1.val, Fin.ofNat _ (bls12Fp2Coefficients a).2.val⟩
  if S = ⟨0, 0⟩ then .inf else .aff (e S.x) (e S.y)

/-- A key as Votor has it: its 48 compressed bytes, as a number. -/
def keyOf (P : Bls12G1) : Nat := PanZk.Passkey.beNat (Dsig.Bls12381.encodeG1 (pt1 P))
/-- A signature as Votor has it: its 96 compressed bytes, as a number. -/
def sigOf (S : Bls12G2) : Nat := PanZk.Passkey.beNat (Dsig.Bls12381.encodeG2 (pt2 S))

def Row.voter (r : Row) : Solana.Votor.Voter := ⟨r.vote, r.node, keyOf r.key, r.stake⟩

/-- A key that may stand in a table: a point of the subgroup other than the identity, in reduced coordinates. -/
def KeyOk (P : Bls12G1) : Prop := G1Reduced P ∧ P.isOnCurve ∧ P.mulBy blsCurveOrder = ⟨0, 0⟩ ∧ P ≠ ⟨0, 0⟩

/-- 104 bytes: the key's two coordinates and the stake. -/
def Row.bytes (r : Row) : Bytes :=
  Bytes.pack (Jaune.Nat.toBytes r.key.x.val) 48 ++ (Bytes.pack (Jaune.Nat.toBytes r.key.y.val) 48 ++ Bytes.pack (Jaune.Nat.toBytes r.stake) 8)

def tableBytes (rows : List Row) : Bytes := rows.flatMap Row.bytes

/-! ## The contract -/

/-- What a verifier is made with. -/
structure Params where
  /-- Keccak-256 of the rows, in Votor's rank order. -/
  table : Nat
  voters : Nat
  version : Nat
  /-- The first slot of the table's epoch, and the number of its slots. -/
  first : Nat
  width : Nat
  small : table < 2 ^ 256 ∧ 0 < voters ∧ voters ≤ 2000 ∧ version < 65536 ∧ first + width < 2 ^ 64

namespace Sel
def finalize : Nat := 0x4bb278f3
def finalizedBank : Nat := 0xcfdb00e6
def pinned : Nat := 0xc3543eb4
end Sel

#guard (abiSelector32 "finalize()").toNat == Sel.finalize
#guard (abiSelector32 "finalizedBank(uint64)").toNat == Sel.finalizedBank
#guard (abiSelector32 "pinned()").toNat == Sel.pinned

/-- Bit `v 42` of the bitmap at `v o`, one bit a voter, the lowest bit of a byte first. -/
def bitE (o : Fin 48) : Exp := band (.bin .shr (cdN (v o + shr (v 42) 3) 1) (field (v 42) 0 3)) 1

def zero16 : List UInt8 := List.replicate 16 0

/-- Add the key at `v 43` to the point in four words. -/
def addC (a b c d : Fin 48) : Cmd :=
  .raw 0x0b [pointP a b c d, const zero16, .data 48 (v 43), const zero16, .data 48 (at' 43 48)] [a, b, c, d] 17

/-- Voter `v 42`: its stake to the total and, for each bitmap that names it, its stake and its key to that sum. -/
def voterC : Cmd := .block [
  .set 43 (v 5 + .lit 104 * v 42),
  .set 44 (cdN (at' 43 96) 8),
  .set 4 (v 4 + v 44),
  .ite (bitE 6) (.seq (.set 40 (v 40 + v 44)) (addC 8 9 10 11)) .skip,
  .ite (bitE 7) (.seq (.set 41 (v 41 + v 44)) (addC 12 13 14 15)) .skip,
  .set 42 (v 42 + .lit 1)]

/-- The bytes of `Vote.notarize`, the slot's little-endian bytes in `v 3` and the BlockId in `v 2`. -/
def notarP (version : Nat) : List Piece := [const [1], numP 8 (v 3), head 32 2, const (leBytes 2 version)]
def finalP (version : Nat) : List Piece := [const [2], numP 8 (v 3), const (leBytes 2 version)]

/-- Not the identity. -/
def someE (a b c d : Fin 48) : Exp := bor (bor (v a) (v b)) (bor (v c) (v d))

section
variable (p : Params)

/-- Words of the call data after the selector: 0 the slot, 1 the BlockId, 2 to 9 the notarization's signature (256 bytes), 10 whether there is a
finalization, 11 to 18 its signature, 19 the offset of the table's rows, 20 and 21 the offsets of the two bitmaps, 22 to 30 the opening (`openC`). -/
def roundThreshold (strict : Bool) (j : Fin 48) : Exp :=
  if strict then le (.lit 2 * v 4) (.lit 3 * v j) else le (.lit 3 * v 4) (.lit 5 * v j)

def finalizeC (strict : Bool := false) : Cmd := ([
  .require (.isz (.env .value)) 6,
  .set 1 (hdr 0),
  .require (le (.lit p.first) (v 1)) 40,
  .require (lt (v 1) (.lit (p.first + p.width))) 40,
  .set 2 (hdr 1),
  .set 3 (swapE (v 1) 0 8),
  .set 5 (hdr 19),
  .require (lt (v 5) (.lit (2 ^ 64))) 25,
  .require (eq (.hashCd (v 5) (.lit (104 * p.voters))) (.lit p.table)) 41,
  .set 6 (hdr 20),
  .require (lt (v 6) (.lit (2 ^ 64))) 25,
  .set 7 (hdr 21),
  .require (lt (v 7) (.lit (2 ^ 64))) 25,
  .loop (lt (v 42) (.lit p.voters)) voterC,
  .set 45 (hdr 10),
  .ite (v 45)
    (.seq (.require (roundThreshold strict 40) 42) (.require (roundThreshold strict 41) 42))
    (.require (le (.lit 4 * v 4) (.lit 5 * v 40)) 42),
  .require (someE 8 9 10 11) 43] : List Cmd).foldr .seq
  ((blsC (notarP p.version) 8 9 10 11 68).foldr .seq
    (.seq (.ite (v 45) (.seq (.require (someE 12 13 14 15) 43) ((blsC (finalP p.version) 12 13 14 15 356).foldr .seq .skip)) .skip)
      ((openC p.version).foldr .seq (.block [
        .require (lt (.lit 0) (v 16)) 44,
        .sstore (v 1) (v 16),
        .stop]))))

def bankC : Cmd := .block [.require (.isz (.env .value)) 6, .require (eq (.env .cdsize) 36) 1, .ret (.ofList [.sload (.cd 4)])]

def pinnedC : Cmd := .block [.require (.isz (.env .value)) 6, .require (eq (.env .cdsize) 4) 1,
  .ret (.ofList [.lit p.table, .lit p.voters, .lit p.version, .lit p.first, .lit p.width])]

def routes (strict : Bool := false) : List (Nat × Cmd) := [(Sel.finalize, finalizeC p strict), (Sel.finalizedBank, bankC), (Sel.pinned, pinnedC p)]

def verifier (strict : Bool := false) : Cmd := .seq (.set 0 (shr (.cd 0) 224)) (dispatch (routes p strict))
end

/-! ## What it says -/

/-- **The BLS check of the precompiles**, in Votor's terms: the keys are the compressed forms of points fit for a table, the signature of a
point `S`, and `S` is a signature of the vote's payload under the sum of the points, which is not the identity. -/
def EvmBls (vote : Solana.Votor.Vote) (keys : List Nat) (sig : Nat) : Prop :=
  ∃ msg pts S, vote.payload = some msg ∧ keys = pts.map keyOf ∧ sig = sigOf S ∧ pts ≠ [] ∧ (∀ P ∈ pts, KeyOk P) ∧
    pts.foldl (· + ·) ⟨0, 0⟩ ≠ (⟨0, 0⟩ : Bls12G1) ∧ Signed msg (pts.foldl (· + ·) ⟨0, 0⟩) S

/-- Votor's checks as this contract makes them: the opening computed from the witness `w`, no succession, and `EvmBls`. -/
noncomputable def evmChecks (w : Witness) : Solana.Votor.Checks := by
  classical
  exact { runChecks w with bls := fun vote keys sig => decide (EvmBls vote keys sig) }

/-- **`s` finalized `bank` at `slot`**: Votor's receiver, holding the table `s` and no succession, receives a target with them from some
certificate and some opening of its BlockId. -/
def Final (s : Solana.Votor.Schedule) (slot bank : Nat) : Prop :=
  ∃ w c t, Solana.Votor.receive (evmChecks w) s [] c ⟨t, 0⟩ = some t ∧ t.slot = slot ∧ t.bank = bank

/-- The contract was made with the table `s`: `rows` are its ranked voters with their keys as points. -/
structure Pinned (p : Params) (s : Solana.Votor.Schedule) (rows : List Row) : Prop where
  table : p.table = keccakNat (tableBytes rows)
  count : rows.length = p.voters
  ranked : Solana.Votor.ranks s = rows.map Row.voter
  formed : Solana.Votor.wellFormed s = true
  version : s.version = p.version
  first : p.first = s.epoch * s.width
  width : p.width = s.width
  keys : ∀ r ∈ rows, KeyOk r.key

theorem Pinned.keyOk {p : Params} {s : Solana.Votor.Schedule} {rows : List Row} (pin : Pinned p s rows) {r : Row} (hr : r ∈ rows) : KeyOk r.key :=
  pin.keys r hr

/-- Two byte strings with one Keccak hash. -/
def Clash (a b : Bytes) : Prop := a ≠ b ∧ keccakNat a = keccakNat b

/-- The table that a call of `finalize` shows. -/
def shownTable (p : Params) (ctx : CallContext) : Bytes := cdRange ctx (arg ctx 19) (104 * p.voters)

/-- What a finished call did. -/
inductive Outcome (p : Params) (s : Solana.Votor.Schedule) (ctx : CallContext) (w : World) : List Nat → World → Prop where
  /-- `finalize`: the word at the slot in the call data is a bank hash that `s` finalized there, and it is not zero. Nothing else changed. -/
  | marked (w' : World) (bank : Nat) (sel : WhirOrderGate.selOf ctx = Sel.finalize) (small : arg ctx 0 < 2 ^ 64) (final : Final s (arg ctx 0) bank) (some_ : bank ≠ 0)
      (now_ : slot ctx w' (arg ctx 0) = bank) (others : ∀ k, k < 2 ^ 256 → k ≠ arg ctx 0 → slot ctx w' k = slot ctx w k) : Outcome p s ctx w [] w'
  | said (sel : WhirOrderGate.selOf ctx = Sel.finalizedBank) : Outcome p s ctx w [slot ctx w (arg ctx 0)] w
  | saidPins (sel : WhirOrderGate.selOf ctx = Sel.pinned) : Outcome p s ctx w [p.table, p.voters, p.version, p.first, p.width] w

/-! ## Bytes and numbers -/

variable {ctx : CallContext} {Z : List Nat → World → Prop}

theorem beNat_eq (b : List UInt8) : PanZk.Passkey.beNat b = Bytes.toNat b := by
  have go : ∀ (b : List UInt8) (acc : Nat), b.foldl (fun acc b => acc * 256 + b.toNat) acc = Bytes.toNat.go acc b := by
    intro b
    induction b with
    | nil => exact fun _ => rfl
    | cons x b ih => exact fun acc => ih _
  exact go b 0

theorem beBytes_len : ∀ (k n : Nat), (Dsig.Sha256.beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [Dsig.Sha256.beBytes, List.length_cons, beBytes_len k n]

theorem toNat_beBytes : ∀ (k n : Nat), Bytes.toNat (Dsig.Sha256.beBytes k n) = n % 256 ^ k
  | 0, n => by simp [Dsig.Sha256.beBytes, Bytes.toNat, Bytes.toNat.go, Nat.mod_one]
  | k + 1, n => by
    rw [Dsig.Sha256.beBytes, toNat_cons', toNat_beBytes k n, beBytes_len, UInt8.toNat_ofNat', Nat.mod_mod, Nat.pow_succ, Nat.mod_mul, Nat.mul_comm, Nat.add_comm]

theorem beBytes_of {B : Bytes} (h : B.length = 32) : PanZk.Passkey.beBytes 32 (Bytes.toNat B) = B :=
  bytes_inj ((beBytes_len 32 _).trans h.symm) ((toNat_beBytes 32 _).trans (Nat.mod_eq_of_lt (num_lt h)))

theorem toNat_le_rev : ∀ (k n : Nat), Bytes.toNat (leBytes k n).reverse = n % 256 ^ k
  | 0, n => by simp [leBytes, Bytes.toNat, Bytes.toNat.go, Nat.mod_one]
  | k + 1, n => by
    rw [leBytes, List.reverse_cons, toNat_append, toNat_le_rev k (n / 256), Nat.pow_succ', Nat.mod_mul]
    simp only [Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat', List.length_cons, List.length_nil]
    omega

theorem rev_of {B : Bytes} (h : B.length = 32) : (leBytes 32 (Bytes.toNat B)).reverse = B :=
  bytes_inj (by simp [h]) ((toNat_le_rev 32 _).trans (Nat.mod_eq_of_lt (num_lt h)))

theorem pack_wide {k : Nat} (h : k < 256 ^ 48) : Bytes.pack (Jaune.Nat.toBytes k) 64 = zero16 ++ Bytes.pack (Jaune.Nat.toBytes k) 48 :=
  bytes_inj (by rw [pack_length, List.length_append, pack_length]; rfl) (by
    rw [toNat_packed (Nat.lt_trans h (by decide)), toNat_append, toNat_packed h, show Bytes.toNat zero16 = 0 by decide, Nat.zero_mul, Nat.zero_add])

theorem prime48 : blsPrime < 256 ^ 48 := by decide

theorem row_length (r : Row) : r.bytes.length = 104 := by simp only [Row.bytes, List.length_append, pack_length]

theorem table_length (rows : List Row) : (tableBytes rows).length = 104 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => rw [tableBytes, List.flatMap_cons, List.length_append, row_length, List.length_cons]; rw [tableBytes] at ih; omega

theorem table_row : ∀ (rows : List Row) (i : Nat) (r : Row), rows[i]? = some r → ((tableBytes rows).drop (104 * i)).take 104 = r.bytes
  | [], i, r, h => by simp at h
  | a :: rows, 0, r, h => by
    obtain rfl : a = r := by simpa using h
    rw [Nat.mul_zero, List.drop_zero, tableBytes, List.flatMap_cons, List.take_left' (row_length _)]
  | a :: rows, i + 1, r, h => by
    rw [tableBytes, List.flatMap_cons, show 104 * (i + 1) = 104 + 104 * i by omega, ← List.drop_drop, List.drop_left' (row_length _)]
    exact table_row rows i r (by simpa using h)

/-! ## Adding a key -/

theorem add_wp {a b c d : Fin 48} (S : List Nat) (hS : ∀ i ∈ [a, b, c, d], i.val ∈ S) (hn : [a, b, c, d].Nodup) {P : Bls12G1} (hP : G1Reduced P)
    {Q : St → Prop} {σ : St} (nat : Natives ctx blsPre σ.w) (hw : abi [σ.v a, σ.v b, σ.v c, σ.v d] = Bls12G1.toBytes P)
    {o : Nat} (h43 : σ.v 43 = o) (ho : o < 2 ^ 65) {r : Row} (hr : G1Reduced r.key) (row : cdRange ctx o 104 = r.bytes)
    (h : ∀ τ, Same S σ τ → (∀ j ∈ [a, b, c, d], τ.v j < 2 ^ 256) → abi [τ.v a, τ.v b, τ.v c, τ.v d] = Bls12G1.toBytes (P + r.key) → Q τ) :
    wp ctx Z True (addC a b c d) Q σ := by
  have r1 : cdRange ctx o 48 = Bytes.pack (Jaune.Nat.toBytes r.key.x.val) 48 := by
    rw [← take_range (n := 104) (by decide), row, Row.bytes, List.take_left' (pack_length _ _)]
  have r2 : cdRange ctx (o + 48) 48 = Bytes.pack (Jaune.Nat.toBytes r.key.y.val) 48 := by
    rw [← sub_range (n := 104) (by decide), row, Row.bytes, List.drop_left' (pack_length _ _), List.take_left' (pack_length _ _)]
  have hin : rawInput ctx σ [pointP a b c d, const zero16, .data 48 (v 43), const zero16, .data 48 (at' 43 48)] =
      Bls12G1.toBytes P ++ Bls12G1.toBytes r.key := by
    rw [raw_cons, raw_cons, raw_cons, raw_cons, raw_cons, raw_nil, pointP, words4, const_ev (by decide),
      data_ev 48 (show (v 43).ev ctx σ = o from h43), data_ev 48 (at'_ev h43 ho (by decide)), r1, r2, List.append_nil]
    rw [hw]
    have e : Bls12G1.toBytes r.key = Bytes.pack (Jaune.Nat.toBytes r.key.x.val) 64 ++ Bytes.pack (Jaune.Nat.toBytes r.key.y.val) 64 := rfl
    rw [e, pack_wide (Nat.lt_trans hr.1 prime48), pack_wide (Nat.lt_trans hr.2 prime48)]
    simp only [List.append_assoc]
  refine raw_last S hS hn (P := fun outs => (∀ x ∈ outs, x < 2 ^ 256) ∧ abi outs = Bls12G1.toBytes (P + r.key)) (fun w' outs hl ran => ?_)
    fun τ sm hp => h τ sm (fun j hj => hp.1 _ (List.mem_map_of_mem hj)) hp.2
  have lt := ran.outs_lt
  rw [hin] at ran
  obtain ⟨hw', P', K, h1, h2, h3⟩ := ran.g1Add nat (by decide) hl (by rw [List.length_append, g1_length, g1_length])
  rw [List.take_left' (g1_length _)] at h1
  rw [List.drop_left' (g1_length _)] at h2
  obtain ⟨-, a1, a2, -⟩ := readG1_ok h1
  obtain ⟨-, b1, b2, -⟩ := readG1_ok h2
  obtain rfl := a2.inj hP a1
  obtain rfl := b2.inj hr b1
  exact ⟨hw', lt, h3⟩

/-! ## The signers -/

/-- The first `n` rows that `f` names. -/
def picked (rows : List Row) (f : Nat → Bool) : Nat → List Row
  | 0 => []
  | n + 1 => picked rows f n ++ (if f n then (rows[n]?).toList else [])

def stakes (l : List Row) : Nat := (l.map Row.stake).sum
def keySum (l : List Row) : Bls12G1 := (l.map Row.key).foldl (· + ·) ⟨0, 0⟩

theorem stakes_append (a b : List Row) : stakes (a ++ b) = stakes a + stakes b := by simp [stakes]
theorem keySum_snoc (a : List Row) (r : Row) : keySum (a ++ [r]) = keySum a + r.key := by simp [keySum, List.foldl_append]

theorem picked_mem {rows : List Row} {f : Nat → Bool} {r : Row} : ∀ {n : Nat}, r ∈ picked rows f n → r ∈ rows
  | n + 1, h => by
    rcases List.mem_append.mp h with h | h
    · exact picked_mem h
    · split at h
      · rw [Option.mem_toList] at h; exact List.mem_of_getElem? h
      · cases h

theorem keySum_reduced : ∀ (l : List Row), (∀ r ∈ l, G1Reduced r.key) → G1Reduced (keySum l) := by
  intro l h
  have go : ∀ (l : List Row) (A : Bls12G1), G1Reduced A → (∀ r ∈ l, G1Reduced r.key) → G1Reduced ((l.map Row.key).foldl (· + ·) A) := by
    intro l
    induction l with
    | nil => exact fun _ hA _ => hA
    | cons r l ih => exact fun A hA hl => ih _ (hA.add (hl r List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem _ hx)
  exact go l _ zero_reduced h

theorem take_snoc {rows : List Row} {n : Nat} {r : Row} (h : rows[n]? = some r) : rows.take (n + 1) = rows.take n ++ [r] := by
  rw [List.take_add_one, h]; rfl

theorem picked_le (rows : List Row) (f : Nat → Bool) : ∀ n, stakes (picked rows f n) ≤ stakes (rows.take n)
  | 0 => Nat.le_refl _
  | n + 1 => by
    have ih := picked_le rows f n
    cases h : rows[n]? with
    | none =>
      have : picked rows f (n + 1) = picked rows f n := by simp [picked, h]
      rw [this, List.take_add_one, h]; simpa using ih
    | some r =>
      rw [picked, h, take_snoc h, stakes_append, stakes_append]
      split <;> simp only [Option.toList, stakes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢ <;> omega

/-- The signers are what `Votor.select` selects. -/
theorem select_picked (rows : List Row) (f : Nat → Bool) : ∀ n, n ≤ rows.length →
    Solana.Votor.select ((rows.take n).map Row.voter) ((List.range n).map f) = (picked rows f n).map Row.voter := by
  have app : ∀ (vs us : List Solana.Votor.Voter) (bs cs : List Bool), vs.length = bs.length →
      Solana.Votor.select (vs ++ us) (bs ++ cs) = Solana.Votor.select vs bs ++ Solana.Votor.select us cs := by
    intro vs
    induction vs with
    | nil => intro us bs cs h; cases bs with | nil => rfl | cons _ _ => simp at h
    | cons x vs ih =>
      intro us bs cs h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        have := ih us bs cs (by simpa using h)
        cases b <;> simp [Solana.Votor.select, this]
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    obtain ⟨r, hr⟩ : ∃ r, rows[n]? = some r := ⟨rows[n], List.getElem?_eq_getElem (by omega)⟩
    rw [take_snoc hr, List.map_append, List.range_succ, List.map_append, app _ _ _ _ (by simp; omega), ih (by omega), picked, hr, List.map_append]
    congr 1
    cases hf : f n <;> simp [Solana.Votor.select, hf]

theorem weight_voter (l : List Row) : Solana.Votor.weight (l.map Row.voter) = stakes l := by
  simp only [Solana.Votor.weight, stakes, List.map_map]; rfl

/-- Bit `i` of the bitmap at `o`. -/
def bitAt (ctx : CallContext) (o i : Nat) : Bool := (Bytes.toNat (cdRange ctx (o + i / 8) 1)).testBit (i % 8)

theorem bitE_ev {σ : St} {q : Fin 48} {o i : Nat} (hq : σ.v q = o) (ho : o < 2 ^ 64) (h42 : σ.v 42 = i) (hi : i < 2 ^ 32) :
    (bitE q).ev ctx σ = if bitAt ctx o i then 1 else 0 := by
  have e1 : (v q + shr (v 42) 3).ev ctx σ = o + i / 8 := by
    rw [ev_add, ev_v, hq, ev_shr _ _ (by decide), ev_v, h42]; omega
  have e2 : (field (v 42) 0 3).ev ctx σ = i % 8 := by
    rw [ev_field _ _ (by decide) (by decide), ev_v, h42]; omega
  show ((cdN (v q + shr (v 42) 3) 1).ev ctx σ >>> (field (v 42) 0 3).ev ctx σ) &&& 1 = _
  rw [cdN_ev e1 (by decide), e2, Nat.and_one_is_mod, bitAt, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_two_eq_zero_or_one (Bytes.toNat (cdRange ctx (o + i / 8) 1) / 2 ^ (i % 8))
  rcases this with h | h <;> simp [h]

/-! ## The loop over the table -/

def tallyVars : List Nat := [4, 8, 9, 10, 11, 12, 13, 14, 15, 40, 41, 42, 43, 44]

/-- What the words hold after `i` voters. -/
structure Tally (ctx : CallContext) (rows : List Row) (o1 o2 : Nat) (σ τ : St) (i : Nat) : Prop where
  same : Same tallyVars σ τ
  at_ : τ.v 42 = i
  le : i ≤ rows.length
  total : τ.v 4 = stakes (rows.take i)
  s1 : τ.v 40 = stakes (picked rows (bitAt ctx o1) i)
  s2 : τ.v 41 = stakes (picked rows (bitAt ctx o2) i)
  b1 : ∀ j ∈ ([8, 9, 10, 11] : List (Fin 48)), τ.v j < 2 ^ 256
  b2 : ∀ j ∈ ([12, 13, 14, 15] : List (Fin 48)), τ.v j < 2 ^ 256
  k1 : abi [τ.v 8, τ.v 9, τ.v 10, τ.v 11] = Bls12G1.toBytes (keySum (picked rows (bitAt ctx o1) i))
  k2 : abi [τ.v 12, τ.v 13, τ.v 14, τ.v 15] = Bls12G1.toBytes (keySum (picked rows (bitAt ctx o2) i))

theorem zero_words : abi [0, 0, 0, 0] = Bls12G1.toBytes ⟨0, 0⟩ := by
  have h : Bytes.pack (Jaune.Nat.toBytes (0 : Bls12Fp).val) 64 = word 0 ++ word 0 := pack_words (by decide) (by decide) (by decide)
  show _ = Bytes.pack _ 64 ++ Bytes.pack _ 64
  rw [h]; simp [abi]

theorem tally_wp {rows : List Row} {n ot o1 o2 : Nat} (hn : n = rows.length) (hn' : n ≤ 2000) (hot : ot < 2 ^ 64) (ho1 : o1 < 2 ^ 64) (ho2 : o2 < 2 ^ 64)
    (table : cdRange ctx ot (104 * n) = tableBytes rows) (keys : ∀ r ∈ rows, G1Reduced r.key) (small : stakes rows < 2 ^ 64)
    {Q : St → Prop} {σ : St} (nat : Natives ctx blsPre σ.w) (h5 : σ.v 5 = ot) (h6 : σ.v 6 = o1) (h7 : σ.v 7 = o2)
    (z : ∀ i : Fin 48, i.val ∈ tallyVars → σ.v i = 0) (h : ∀ τ, Tally ctx rows o1 o2 σ τ n → Q τ) :
    wp ctx Z True (.loop (lt (v 42) (.lit n)) voterC) Q σ := by
  refine wp_loop (fun τ => ∃ i, Tally ctx rows o1 o2 σ τ i) ⟨0, Same.refl _ _, z 42 (by decide), Nat.zero_le _, z 4 (by decide), z 40 (by decide), z 41 (by decide),
    fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩ ?_ ?_
  · rw [z j (by revert j; decide)]; decide
  · rw [z j (by revert j; decide)]; decide
  · rw [z 8 (by decide), z 9 (by decide), z 10 (by decide), z 11 (by decide)]; exact zero_words
  · rw [z 12 (by decide), z 13 (by decide), z 14 (by decide), z 15 (by decide)]; exact zero_words
  · rintro τ ⟨i, t⟩ c
    rw [ev_lt, ev_v, t.at_, ev_lit, Nat.mod_eq_of_lt (by omega)] at c
    have hi : i < n := bit_ne.mp c
    obtain ⟨r, hr⟩ : ∃ r, rows[i]? = some r := ⟨rows[i], List.getElem?_eq_getElem (by omega)⟩
    have rk := keys r (List.mem_of_getElem? hr)
    have row : cdRange ctx (ot + 104 * i) 104 = r.bytes := by
      rw [← sub_range (n := 104 * n) (by omega), table]; exact table_row rows i r hr
    have t5 : τ.v 5 = ot := (t.same.2 5 (by decide)).trans h5
    have t6 : τ.v 6 = o1 := (t.same.2 6 (by decide)).trans h6
    have t7 : τ.v 7 = o2 := (t.same.2 7 (by decide)).trans h7
    have le1 : stakes (rows.take (i + 1)) ≤ stakes rows := by
      conv => rhs; rw [← List.take_append_drop (i + 1) rows, stakes_append]
      exact Nat.le_add_right _ _
    have e0 : stakes (rows.take (i + 1)) = stakes (rows.take i) + r.stake := by
      rw [take_snoc hr, stakes_append]; simp [stakes]
    have p1 := picked_le rows (bitAt ctx o1) i
    have p2 := picked_le rows (bitAt ctx o2) i
    have rs : r.stake < 256 ^ 8 := by have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
                                      omega
    simp only [voterC, Cmd.block]
    refine wp_set fun a ha => wp_set fun st hst => wp_set fun tot htot => ?_
    obtain rfl : a = ot + 104 * i := by rw [ha, ev_add, ev_mul, ev_v, ev_v, t5, t.at_, ev_lit]; omega
    have q43 : (τ.set 43 (ot + 104 * i)).v 43 = ot + 104 * i := set_same _ _ _
    obtain rfl : st = r.stake := by
      rw [hst, cdN_ev (at'_ev q43 (by omega) (by decide)) (by decide), ← sub_range (n := 104) (by decide), row, Row.bytes, ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, pack_length, pack_length]), List.take_of_length_le (Nat.le_of_eq (pack_length _ _)), toNat_packed rs]
    obtain rfl : tot = stakes (rows.take (i + 1)) := by
      rw [htot, ev_add, ev_v, ev_v, set_same, St.set_v, ite_eq_right (by decide), St.set_v, ite_eq_right (by decide), t.total, e0]; omega
    generalize hυ : ((τ.set 43 (ot + 104 * i)).set 44 r.stake).set 4 (stakes (rows.take (i + 1))) = υ
    have uv : ∀ j : Fin 48, j ≠ 43 → j ≠ 44 → j ≠ 4 → υ.v j = τ.v j := fun j a b c => by
      rw [← hυ, St.set_v, ite_eq_right c, St.set_v, ite_eq_right b, St.set_v, ite_eq_right a]
    have u43 : υ.v 43 = ot + 104 * i := by rw [← hυ]; simp
    have u44 : υ.v 44 = r.stake := by rw [← hυ]; simp
    have u4 : υ.v 4 = stakes (rows.take (i + 1)) := by rw [← hυ]; simp
    have uw : υ.w = τ.w := by rw [← hυ]; rfl
    clear hυ ha hst htot
    -- one bitmap: its two words
    have stepS : ∀ f : Nat → Bool, stakes (picked rows f (i + 1)) = stakes (picked rows f i) + if f i then r.stake else 0 := by
      intro f; rw [picked, hr, stakes_append]; split <;> simp [stakes]
    have stepK : ∀ f : Nat → Bool, keySum (picked rows f (i + 1)) = if f i then keySum (picked rows f i) + r.key else keySum (picked rows f i) := by
      intro f; rw [picked, hr]; split
      · exact keySum_snoc _ _
      · rw [List.append_nil]
    have red : ∀ f : Nat → Bool, G1Reduced (keySum (picked rows f i)) := fun f => keySum_reduced _ fun x hx => keys x (picked_mem hx)
    have natu : Natives ctx blsPre υ.w := by rw [uw, t.same.1]; exact nat
    -- the second bitmap and the end, from any state that has the first one done
    have rest : ∀ φ : St, Same [8, 9, 10, 11, 40] υ φ → φ.v 40 = stakes (picked rows (bitAt ctx o1) (i + 1)) →
        (∀ j ∈ ([8, 9, 10, 11] : List (Fin 48)), φ.v j < 2 ^ 256) →
        abi [φ.v 8, φ.v 9, φ.v 10, φ.v 11] = Bls12G1.toBytes (keySum (picked rows (bitAt ctx o1) (i + 1))) →
        wp ctx Z True (.seq (.ite (bitE 7) (.seq (.set 41 (v 41 + v 44)) (addC 12 13 14 15)) .skip) (.set 42 (v 42 + .lit 1)))
          (fun τ => ∃ i, Tally ctx rows o1 o2 σ τ i) φ := by
      intro φ sφ f40 fb fk
      have fv : ∀ j : Fin 48, j ≠ 43 → j ≠ 44 → j ≠ 4 → j.val ∉ [8, 9, 10, 11, 40] → φ.v j = τ.v j := fun j a b c d => (sφ.2 j d).trans (uv j a b c)
      have f42 : φ.v 42 = i := (fv 42 (by decide) (by decide) (by decide) (by decide)).trans t.at_
      have f41 : φ.v 41 = _ := (fv 41 (by decide) (by decide) (by decide) (by decide)).trans t.s2
      have f44 : φ.v 44 = r.stake := (sφ.2 44 (by decide)).trans u44
      have f43 : φ.v 43 = ot + 104 * i := (sφ.2 43 (by decide)).trans u43
      have f4 : φ.v 4 = _ := (sφ.2 4 (by decide)).trans u4
      have f2 : abi [φ.v 12, φ.v 13, φ.v 14, φ.v 15] = Bls12G1.toBytes (keySum (picked rows (bitAt ctx o2) i)) := by
        rw [fv 12 (by decide) (by decide) (by decide) (by decide), fv 13 (by decide) (by decide) (by decide) (by decide), fv 14 (by decide) (by decide) (by decide) (by decide),
          fv 15 (by decide) (by decide) (by decide) (by decide)]
        exact t.k2
      have sσ : Same tallyVars σ φ := ⟨(sφ.1.trans uw).trans t.same.1, fun j hj => by
        have hj' : j.val ∉ [8, 9, 10, 11, 40] ∧ j ≠ 43 ∧ j ≠ 44 ∧ j ≠ 4 := by
          simp only [tallyVars, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj ⊢
          refine ⟨by omega, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (rw [e] at hj; exact absurd hj (by decide))
        rw [fv j hj'.2.1 hj'.2.2.1 hj'.2.2.2 hj'.1]; exact t.same.2 j hj⟩
      have fin : ∀ ψ : St, Same [12, 13, 14, 15, 41] φ ψ → ψ.v 41 = stakes (picked rows (bitAt ctx o2) (i + 1)) →
          (∀ j ∈ ([12, 13, 14, 15] : List (Fin 48)), ψ.v j < 2 ^ 256) →
          abi [ψ.v 12, ψ.v 13, ψ.v 14, ψ.v 15] = Bls12G1.toBytes (keySum (picked rows (bitAt ctx o2) (i + 1))) →
          wp ctx Z True (.set 42 (v 42 + .lit 1)) (fun τ => ∃ i, Tally ctx rows o1 o2 σ τ i) ψ := by
        intro ψ sψ g41 gb gk
        have g42 : (v 42 + .lit 1).ev ctx ψ = i + 1 := by rw [ev_add, ev_v, sψ.2 42 (by decide), f42, ev_lit]; omega
        refine wp_put g42 ?_
        have gv : ∀ j : Fin 48, j ≠ 42 → (ψ.set 42 (i + 1)).v j = ψ.v j := fun j hj => by rw [St.set_v, ite_eq_right hj]
        refine ⟨i + 1, (sσ.trans (sψ.mono (by decide)) fun _ h => h).set (by decide) _, set_same _ _ _, by omega, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
        · rw [gv 4 (by decide), sψ.2 4 (by decide)]; exact f4
        · rw [gv 40 (by decide), sψ.2 40 (by decide)]; exact f40
        · rw [gv 41 (by decide)]; exact g41
        · rw [gv j (by revert j; decide), sψ.2 j (by revert j; decide)]; exact fb j hj
        · rw [gv j (by revert j; decide)]; exact gb j hj
        · rw [gv 8 (by decide), gv 9 (by decide), gv 10 (by decide), gv 11 (by decide), sψ.2 8 (by decide), sψ.2 9 (by decide), sψ.2 10 (by decide), sψ.2 11 (by decide)]
          exact fk
        · rw [gv 12 (by decide), gv 13 (by decide), gv 14 (by decide), gv 15 (by decide)]; exact gk
      have b := bitE_ev (ctx := ctx) (σ := φ) (q := 7) ((fv 7 (by decide) (by decide) (by decide) (by decide)).trans t7) ho2 f42 (by omega)
      refine wp_seq (wp_ite (fun c => ?_) fun c => ?_)
      · rw [b] at c
        have c : bitAt ctx o2 i = true := bit_ne.mp c
        refine wp_set fun x hx => ?_
        obtain rfl : x = stakes (picked rows (bitAt ctx o2) i) + r.stake := by rw [hx, ev_add, ev_v, ev_v, f41, f44]; omega
        refine add_wp [12, 13, 14, 15] (by decide) (by decide) (red (bitAt ctx o2))
          (o := ot + 104 * i) (r := r) (by rw [St.set_w, sφ.1]; exact natu) ?_ ?_ (by omega) rk row fun ψ sψ gb gk => ?_
        · rw [St.set_v, St.set_v, St.set_v, St.set_v, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact f2
        · rw [St.set_v, ite_eq_right (by decide)]; exact f43
        · refine fin ψ (((Same.refl _ φ).set (by decide) _).trans (sψ.mono (by decide)) fun _ h => h) ?_ gb ?_
          · rw [sψ.2 41 (by decide), set_same, stepS, c]; rfl
          · rw [stepK, c]; exact gk
      · rw [b] at c
        have c : bitAt ctx o2 i = false := by simpa using bit_eq.mp c
        refine wp_skip (fin φ (Same.refl _ _) ?_ (fun j hj => ?_) ?_)
        · rw [f41, stepS, c]; rfl
        · rw [fv j (by revert j; decide) (by revert j; decide) (by revert j; decide) (by revert j; decide)]; exact t.b2 j hj
        · rw [stepK, c]; exact f2
    have u1 : abi [υ.v 8, υ.v 9, υ.v 10, υ.v 11] = Bls12G1.toBytes (keySum (picked rows (bitAt ctx o1) i)) := by
      rw [uv 8 (by decide) (by decide) (by decide), uv 9 (by decide) (by decide) (by decide), uv 10 (by decide) (by decide) (by decide), uv 11 (by decide) (by decide) (by decide)]
      exact t.k1
    have u40 : υ.v 40 = _ := (uv 40 (by decide) (by decide) (by decide)).trans t.s1
    have b := bitE_ev (ctx := ctx) (σ := υ) (q := 6) ((uv 6 (by decide) (by decide) (by decide)).trans t6) ho1 ((uv 42 (by decide) (by decide) (by decide)).trans t.at_)
      (by omega)
    refine wp_seq (wp_ite (fun c => ?_) fun c => ?_)
    · rw [b] at c
      have c : bitAt ctx o1 i = true := bit_ne.mp c
      refine wp_set fun x hx => ?_
      obtain rfl : x = stakes (picked rows (bitAt ctx o1) i) + r.stake := by rw [hx, ev_add, ev_v, ev_v, u40, u44]; omega
      refine add_wp [8, 9, 10, 11] (by decide) (by decide) (red (bitAt ctx o1)) (o := ot + 104 * i) (r := r) natu ?_ ?_ (by omega) rk row fun ψ sψ gb gk => ?_
      · rw [St.set_v, St.set_v, St.set_v, St.set_v, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact u1
      · rw [St.set_v, ite_eq_right (by decide)]; exact u43
      · refine rest ψ (((Same.refl _ υ).set (by decide) _).trans (sψ.mono (by decide)) fun _ h => h) ?_ gb ?_
        · rw [sψ.2 40 (by decide), set_same, stepS, c]; rfl
        · rw [stepK, c]; exact gk
    · rw [b] at c
      have c : bitAt ctx o1 i = false := by simpa using bit_eq.mp c
      refine wp_skip (rest υ (Same.refl _ _) ?_ (fun j hj => ?_) ?_)
      · rw [u40, stepS, c]; rfl
      · rw [uv j (by revert j; decide) (by revert j; decide) (by revert j; decide)]; exact t.b1 j hj
      · rw [stepK, c]; exact u1
  · rintro τ ⟨i, t⟩ c
    rw [ev_lt, ev_v, t.at_, ev_lit, Nat.mod_eq_of_lt (by omega)] at c
    have := bit_eq.mp c
    have := t.le
    obtain rfl : i = n := by omega
    exact h τ t

#assert_std_axioms tally_wp select_picked

/-! ## `finalize` -/

theorem abi_inj4 {a b c d a' b' c' d' : Nat} (h : abi [a, b, c, d] = abi [a', b', c', d']) (la : a < 2 ^ 256) (lb : b < 2 ^ 256) (lc : c < 2 ^ 256)
    (ld : d < 2 ^ 256) (la' : a' < 2 ^ 256) (lb' : b' < 2 ^ 256) (lc' : c' < 2 ^ 256) (ld' : d' < 2 ^ 256) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  have wl : ∀ x y : Nat, (word x).length = (word y).length := fun x y => by rw [word_length, word_length]
  obtain ⟨h1, h⟩ := List.append_inj h (wl _ _)
  obtain ⟨h2, h⟩ := List.append_inj h (wl _ _)
  obtain ⟨h3, h4⟩ := List.append_inj h (wl _ _)
  have e : ∀ {x y : Nat}, x < 2 ^ 256 → y < 2 ^ 256 → word x = word y → x = y := fun hx hy h => by
    rw [← toNat_word hx, h, toNat_word hy]
  exact ⟨e la la' h1, e lb lb' h2, e lc lc' h3, e ld ld' h4⟩

/-- Words that are not all zero are not the identity's. -/
theorem some_ne {a b c d : Fin 48} {σ : St} {P : Bls12G1} (hb : ∀ j ∈ [a, b, c, d], σ.v j < 2 ^ 256)
    (hw : abi [σ.v a, σ.v b, σ.v c, σ.v d] = Bls12G1.toBytes P) (h : (someE a b c d).ev ctx σ ≠ 0) : P ≠ ⟨0, 0⟩ := by
  rintro rfl
  rw [← zero_words] at hw
  obtain ⟨h1, h2, h3, h4⟩ := abi_inj4 hw (hb a (by simp)) (hb b (by simp)) (hb c (by simp)) (hb d (by simp)) (by decide) (by decide) (by decide) (by decide)
  apply h
  simp only [someE, ev_bor, ev_v, h1, h2, h3, h4]; rfl

/-- The signers of a checked aggregate pass `EvmBls`. -/
theorem evmBls_of {rows : List Row} {f : Nat → Bool} {n : Nat} {vote : Solana.Votor.Vote} {m : List UInt8} {S : Bls12G2} (hm : vote.payload = some m)
    (keys : ∀ r ∈ rows, KeyOk r.key) (hne : keySum (picked rows f n) ≠ ⟨0, 0⟩) (hs : Signed m (keySum (picked rows f n)) S) :
    EvmBls vote ((picked rows f n).map (keyOf ∘ Row.key)) (sigOf S) := by
  refine ⟨m, (picked rows f n).map Row.key, S, hm, by rw [List.map_map], rfl, fun e => hne ?_, fun P hP => ?_, hne, hs⟩
  · rw [keySum, e]; rfl
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hP
    exact keys r (picked_mem hr)

theorem finalize_wp {strict : Bool} {p : Params} {s : Solana.Votor.Schedule} {rows : List Row} (pin : Pinned p s rows)
    (clean : ¬ Clash (shownTable p ctx) (tableBytes rows)) {σ : St} {Q : St → Prop} (hsel : WhirOrderGate.selOf ctx = Sel.finalize)
    (nat : Natives ctx blsPre σ.w) (z : ∀ i : Fin 48, i.val ∈ tallyVars → σ.v i = 0) :
    wp ctx (fun l w' => Outcome p s ctx σ.w l w') True (finalizeC p strict) Q σ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := p.small
  have h2 : 2 ∈ blsPre := by decide
  have formed := pin.formed
  simp only [Solana.Votor.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at formed
  obtain ⟨⟨w0, -, -, -, -, -, -, wpos, wlt⟩, -⟩ := formed
  have tot : stakes rows = Solana.Votor.weight s.voters := by
    rw [← weight_voter, ← pin.ranked, Solana.Votor.same_denominator]
  rw [← tot] at wpos wlt
  have reduced : ∀ r ∈ rows, G1Reduced r.key := fun r hr => (pin.keyOk hr).1
  unfold finalizeC
  simp only [List.foldr_cons, List.foldr_nil]
  refine wp_req (fun _ => trivial) fun _ => wp_set fun sl hsl => wp_req (fun _ => trivial) fun c1 => wp_req (fun _ => trivial) fun c2 => ?_
  rw [hdr_ev (by decide)] at hsl
  subst hsl
  rw [ev_le, ev_v, set_same, ev_lit, Nat.mod_eq_of_lt (by omega)] at c1
  have c1 : p.first ≤ arg ctx 0 := bit_ne.mp c1
  rw [ev_lt, ev_v, set_same, ev_lit, Nat.mod_eq_of_lt (by omega)] at c2
  have c2 : arg ctx 0 < p.first + p.width := bit_ne.mp c2
  have slt : arg ctx 0 < 2 ^ 64 := by omega
  refine wp_set fun bn hbn => wp_set fun le hle => wp_set fun ot hot => wp_req (fun _ => trivial) fun c3 => ?_
  rw [hdr_ev (by decide)] at hbn hot
  rw [swap8_le (x := arg ctx 0) (by rw [ev_v, St.set_v, ite_eq_right (by decide)]; exact set_same _ _ _) slt] at hle
  subst hbn; subst hle; subst hot
  rw [ev_lt, ev_v, set_same, ev_lit] at c3
  have c3 : arg ctx 19 < 2 ^ 64 := bit_ne.mp c3
  refine wp_req (fun _ => trivial) fun c4 => ?_
  have table : cdRange ctx (arg ctx 19) (104 * p.voters) = tableBytes rows := by
    have e : (Exp.hashCd (v 5) (.lit (104 * p.voters))).ev ctx ((((σ.set 1 (arg ctx 0)).set 2 (arg ctx 1)).set 3 (Bytes.toNat (leBytes 8 (arg ctx 0)))).set 5 (arg ctx 19)) =
        keccakNat (shownTable p ctx) := by
      show keccakNat (cdRange ctx ((v 5).ev ctx _) (104 * p.voters % 2 ^ 256)) = _
      rw [ev_v, set_same, Nat.mod_eq_of_lt (by omega)]; rfl
    rw [ev_eq, e, ev_lit, Nat.mod_eq_of_lt p1, pin.table] at c4
    exact Classical.byContradiction fun ne => clean ⟨ne, bit_ne.mp c4⟩
  refine wp_set fun o1 ho1 => wp_req (fun _ => trivial) fun c5 => wp_set fun o2 ho2 => wp_req (fun _ => trivial) fun c6 => ?_
  clear ho1 ho2
  rw [ev_lt, ev_v, set_same, ev_lit] at c5 c6
  have c5 : o1 < 2 ^ 64 := bit_ne.mp c5
  have c6 : o2 < 2 ^ 64 := bit_ne.mp c6
  generalize hυ : (((((σ.set 1 (arg ctx 0)).set 2 (arg ctx 1)).set 3 (Bytes.toNat (leBytes 8 (arg ctx 0)))).set 5 (arg ctx 19)).set 6 o1).set 7 o2 = υ
  have uw : υ.w = σ.w := by rw [← hυ]; rfl
  have u : υ.v 1 = arg ctx 0 ∧ υ.v 2 = arg ctx 1 ∧ υ.v 3 = Bytes.toNat (leBytes 8 (arg ctx 0)) ∧ υ.v 5 = arg ctx 19 ∧ υ.v 6 = o1 ∧ υ.v 7 = o2 := by
    rw [← hυ]; simp
  have uz : ∀ i : Fin 48, i.val ∈ tallyVars → υ.v i = 0 := fun i hi => by
    rw [← hυ]
    have q : ∀ j : Fin 48, j.val ∉ tallyVars → i ≠ j := fun j hj e => hj (e ▸ hi)
    rw [St.set_v, ite_eq_right (q 7 (by decide)), St.set_v, ite_eq_right (q 6 (by decide)), St.set_v, ite_eq_right (q 5 (by decide)), St.set_v, ite_eq_right (q 3 (by decide)),
      St.set_v, ite_eq_right (q 2 (by decide)), St.set_v, ite_eq_right (q 1 (by decide))]
    exact z i hi
  clear hυ c4
  obtain ⟨u1, u2, u3, u5, u6, u7⟩ := u
  refine wp_seq (tally_wp (n := p.voters) pin.count.symm p3 c3 c5 c6 table reduced wlt (by rw [uw]; exact nat) u5 u6 u7 uz fun τ t => ?_)
  have full : rows.take p.voters = rows := by rw [← pin.count, List.take_length]
  have t4 : τ.v 4 = stakes rows := by rw [t.total, full]
  refine wp_set fun fl hfl => ?_
  let φ := τ.set 45 fl
  have fv : ∀ j : Fin 48, j ≠ 45 → φ.v j = τ.v j := fun j hj => by show (τ.set 45 fl).v j = _; rw [St.set_v, ite_eq_right hj]
  have f45 : φ.v 45 = fl := set_same _ _ _
  let f1 := bitAt ctx o1
  let f2 := bitAt ctx o2
  let S1 := picked rows f1 p.voters
  let S2 := picked rows f2 p.voters
  have b1 : stakes S1 ≤ stakes rows := by have := picked_le rows f1 p.voters; rwa [full] at this
  have b2 : stakes S2 ≤ stakes rows := by have := picked_le rows f2 p.voters; rwa [full] at this
  have e4 : φ.v 4 = stakes rows := (fv 4 (by decide)).trans t4
  have e40 : φ.v 40 = stakes S1 := (fv 40 (by decide)).trans t.s1
  have e41 : φ.v 41 = stakes S2 := (fv 41 (by decide)).trans t.s2
  have cmp : ∀ (k : Nat) (j : Fin 48) (x : Nat), k < 10 → φ.v j = x → x ≤ stakes rows →
      (le (.lit k * v 4) (.lit 5 * v j)).ev ctx φ ≠ 0 → k * stakes rows ≤ 5 * x := by
    intro k j x hk hj hx c
    rw [ev_le, ev_mul, ev_mul, ev_v, ev_v, ev_lit, ev_lit, e4, hj, Nat.mod_eq_of_lt (show k < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show 5 < 2 ^ 256 by decide)] at c
    have c := bit_ne.mp c
    have l1 : k * stakes rows < 2 ^ 256 := by
      have : k * stakes rows ≤ 10 * 2 ^ 64 := Nat.mul_le_mul (by omega) (Nat.le_of_lt wlt)
      omega
    rwa [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt (by omega)] at c
  -- The deployment asks for two thirds in each slow round. This also
  -- discharges the weaker threshold required by Votor.receive.
  have slow : ∀ (j : Fin 48) (x : Nat), φ.v j = x → x ≤ stakes rows →
      (roundThreshold strict j).ev ctx φ ≠ 0 → 3 * stakes rows ≤ 5 * x := by
    intro j x hj hx c
    unfold roundThreshold at c
    split at c
    case isFalse => exact cmp 3 j x (by decide) hj hx c
    rw [ev_le, ev_mul, ev_mul, ev_v, ev_v, ev_lit, ev_lit, e4, hj,
      Nat.mod_eq_of_lt (show 2 < 2 ^ 256 by decide), Nat.mod_eq_of_lt (show 3 < 2 ^ 256 by decide)] at c
    have d := bit_ne.mp c
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at d
    omega
  -- after the thresholds
  have after : (if fl ≠ 0 then 3 else 4) * stakes rows ≤ 5 * stakes S1 → (fl ≠ 0 → 3 * stakes rows ≤ 5 * stakes S2) →
      wp ctx (fun l w' => Outcome p s ctx σ.w l w') True (.seq (.require (someE 8 9 10 11) 43)
        ((blsC (notarP p.version) 8 9 10 11 68).foldr .seq
          (.seq (.ite (v 45) (.seq (.require (someE 12 13 14 15) 43) ((blsC (finalP p.version) 12 13 14 15 356).foldr .seq .skip)) .skip)
            ((openC p.version).foldr .seq (.block [.require (lt (.lit 0) (v 16)) 44, .sstore (v 1) (v 16), .stop]))))) Q φ := by
    intro th1 th2
    refine wp_req (fun _ => trivial) fun d1 => ?_
    have fw : φ.w = σ.w := t.same.1.trans uw
    have k1 : abi [φ.v 8, φ.v 9, φ.v 10, φ.v 11] = Bls12G1.toBytes (keySum S1) := by
      rw [fv 8 (by decide), fv 9 (by decide), fv 10 (by decide), fv 11 (by decide)]; exact t.k1
    have k2 : abi [φ.v 12, φ.v 13, φ.v 14, φ.v 15] = Bls12G1.toBytes (keySum S2) := by
      rw [fv 12 (by decide), fv 13 (by decide), fv 14 (by decide), fv 15 (by decide)]; exact t.k2
    have n1 : keySum S1 ≠ ⟨0, 0⟩ := some_ne (fun j hj => by rw [fv j (by revert j; decide)]; exact t.b1 j hj) k1 d1
    have g1 : φ.v 1 = arg ctx 0 := (fv 1 (by decide)).trans ((t.same.2 1 (by decide)).trans u1)
    have g2 : φ.v 2 = arg ctx 1 := (fv 2 (by decide)).trans ((t.same.2 2 (by decide)).trans u2)
    have g3 : φ.v 3 = Bytes.toNat (leBytes 8 (arg ctx 0)) := (fv 3 (by decide)).trans ((t.same.2 3 (by decide)).trans u3)
    let B := cdRange ctx (4 + 32 * 1) 32
    have Bl : B.length = 32 := cdRange_length _ _
    have hB : arg ctx 1 = Bytes.toNat B := rfl
    let m1 := 1 :: (leBytes 8 (arg ctx 0) ++ (B ++ leBytes 2 p.version))
    let m2 := 2 :: (leBytes 8 (arg ctx 0) ++ leBytes 2 p.version)
    have pay1 : (Solana.Votor.Vote.notarize (arg ctx 0) (Bytes.toNat B) s.version).payload = some m1 := by
      have := num_lt Bl
      simp only [Solana.Votor.Vote.payload, pin.version, rev_of Bl]
      rw [ite_eq_left ⟨by omega, this, by omega⟩]
    have pay2 : (Solana.Votor.Vote.finalize (arg ctx 0) s.version).payload = some m2 := by
      simp only [Solana.Votor.Vote.payload, pin.version]
      rw [ite_eq_left ⟨by omega, by omega⟩]
    have two : (leBytes 2 p.version).length ≤ 32 := by rw [leBytes_length]; decide
    refine bls_wp (m := m1) (P := keySum S1) (by decide) (by rw [fw]; exact nat) ?_ (by simp [m1, Bl]) (keySum_reduced _ fun r hr => reduced r (picked_mem hr)) k1 (by decide)
      fun ψ Sg1 sψ _ sg1 => ?_
    · simp only [notarP, raw_cons, raw_nil]
      rw [const_ev (by decide), const_ev two, numP_ev (leBytes_length 8 _) (by decide) (show (v 3).ev ctx φ = _ from g3), head_ev 32 Bl (g2.trans hB),
        List.take_of_length_le (Nat.le_of_eq Bl), List.append_nil]
      rfl
    have ψw : ψ.w = σ.w := sψ.1.trans fw
    -- what follows the second check
    have last : ∀ χ : St, Same blsVars φ χ → (fl ≠ 0 → ∃ Sg2, keySum S2 ≠ ⟨0, 0⟩ ∧ Signed m2 (keySum S2) Sg2) →
        wp ctx (fun l w' => Outcome p s ctx σ.w l w') True
          ((openC p.version).foldr .seq (.block [.require (lt (.lit 0) (v 16)) 44, .sstore (v 1) (v 16), .stop])) Q χ := by
      intro χ sχ sg2
      have χw : χ.w = σ.w := sχ.1.trans fw
      refine open_wp (L := blsPre) (slot := arg ctx 0) (by rw [χw]; exact nat) h2 ((sχ.2 1 (by decide)).trans g1) slt ((sχ.2 3 (by decide)).trans g3)
        fun ω block w o sω bl hb op ol h16 => ?_
      obtain rfl : block = B := bytes_inj (bl.trans Bl.symm) (by rw [hb, sχ.2 2 (by decide), g2, hB])
      have ω1 : ω.v 1 = arg ctx 0 := (sω.2 1 (by decide)).trans ((sχ.2 1 (by decide)).trans g1)
      have ωw : ω.w = σ.w := sω.1.trans χw
      refine wp_req (fun _ => trivial) fun q1 => wp_sstore fun a b ha hb' => ?_
      rw [ev_lt, ev_lit, ev_v] at q1
      have q1 : 0 < ω.v 16 := bit_ne.mp q1
      obtain rfl : a = arg ctx 0 := ha.trans ω1
      obtain rfl : b = Bytes.toNat o.bank := hb'.trans h16
      have bankLt : Bytes.toNat o.bank < 2 ^ 256 := num_lt ol
      -- the certificate
      let t' : Solana.Votor.Target := ⟨s.network, s.version, arg ctx 0, Bytes.toNat B, PanZk.Passkey.beNat o.bank, PanZk.Passkey.beNat o.last, o.producerNs⟩
      have sel : ∀ f : Nat → Bool, Solana.Votor.select (Solana.Votor.ranks s) ((List.range p.voters).map f) = (picked rows f p.voters).map Row.voter := by
        intro f
        have := select_picked rows f p.voters (Nat.le_of_eq pin.count.symm)
        rwa [full, ← pin.ranked] at this
      have keyEq : ∀ l : List Row, (l.map Row.voter).map Solana.Votor.Voter.key = l.map (keyOf ∘ Row.key) := fun l => by rw [List.map_map]; rfl
      have vote_ok : ∀ (f : Nat → Bool) (msg : Solana.Votor.Vote) (m : List UInt8) (Sg : Bls12G2) (k : Nat), msg.payload = some m →
          k * stakes rows ≤ 5 * stakes (picked rows f p.voters) → keySum (picked rows f p.voters) ≠ ⟨0, 0⟩ → Signed m (keySum (picked rows f p.voters)) Sg →
          Solana.Votor.votes (evmChecks w) (Solana.Votor.ranks s) msg ⟨(List.range p.voters).map f, sigOf Sg⟩ k = true := by
        intro f msg m Sg k hm hk hne hs
        simp only [Solana.Votor.votes, Solana.Votor.threshold, Bool.and_eq_true, decide_eq_true_eq, sel, keyEq]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [pin.ranked]; simp [pin.count]
        · rw [pin.ranked, weight_voter]; exact wpos
        · rw [pin.ranked, weight_voter, weight_voter]; exact hk
        · simp only [evmChecks, decide_eq_true_eq]
          exact evmBls_of hm (fun r hr => pin.keyOk hr) hne hs
      have fin : Final s (arg ctx 0) (Bytes.toNat o.bank) := by
        by_cases hf : fl = 0
        · refine ⟨w, ⟨arg ctx 0, Bytes.toNat B, ⟨(List.range p.voters).map f1, sigOf Sg1⟩, none⟩, t', ?_, rfl, beNat_eq _⟩
          refine Solana.Votor.receive_exact.mpr ⟨pin.formed, s, .start s, Solana.Votor.verify_exact.mpr ⟨pin.formed, ?_, ?_, ?_, rfl⟩⟩
          · simp only [Solana.Votor.matchesTarget, decide_eq_true_eq]
            refine ⟨?_, rfl, rfl, rfl, rfl⟩
            rw [pin.first] at c1; rw [pin.first, pin.width] at c2
            exact (Nat.div_eq_of_lt_le c1 (by rw [Nat.succ_mul]; exact c2)).symm
          · simp only [Solana.Votor.quorum, Option.isSome_none, Bool.false_eq_true, ite_false, Bool.and_true]
            exact vote_ok f1 _ m1 Sg1 4 pay1 (by simpa [hf] using th1) n1 sg1
          · simp only [evmChecks, runChecks, Solana.AlpenglowBlock.target, t']
            rw [beBytes_of Bl, pin.version, op]; simp
        · obtain ⟨Sg2, n2, sg2⟩ := sg2 hf
          refine ⟨w, ⟨arg ctx 0, Bytes.toNat B, ⟨(List.range p.voters).map f1, sigOf Sg1⟩, some ⟨(List.range p.voters).map f2, sigOf Sg2⟩⟩, t', ?_, rfl, beNat_eq _⟩
          refine Solana.Votor.receive_exact.mpr ⟨pin.formed, s, .start s, Solana.Votor.verify_exact.mpr ⟨pin.formed, ?_, ?_, ?_, rfl⟩⟩
          · simp only [Solana.Votor.matchesTarget, decide_eq_true_eq]
            refine ⟨?_, rfl, rfl, rfl, rfl⟩
            rw [pin.first] at c1; rw [pin.first, pin.width] at c2
            exact (Nat.div_eq_of_lt_le c1 (by rw [Nat.succ_mul]; exact c2)).symm
          · simp only [Solana.Votor.quorum, Option.isSome_some, ite_true, Bool.and_eq_true]
            exact ⟨vote_ok f1 _ m1 Sg1 3 pay1 (by simpa [hf] using th1) n1 sg1, vote_ok f2 _ m2 Sg2 3 pay2 (th2 hf) n2 sg2⟩
          · simp only [evmChecks, runChecks, Solana.AlpenglowBlock.target, t']
            rw [beBytes_of Bl, pin.version, op]; simp
      refine wp_stop ?_
      show Outcome p s ctx σ.w [] (write ctx ω.w (arg ctx 0) (Bytes.toNat o.bank))
      rw [ωw]
      refine .marked _ (Bytes.toNat o.bank) hsel slt fin (by omega) ?_ fun k hk ne => ?_
      · rw [slot_write, ite_eq_left rfl, Nat.mod_eq_of_lt bankLt]
      · rw [slot_write, ite_eq_right]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk]; exact fun e => ne e.symm
    have ψ45 : ψ.v 45 = fl := (sψ.2 45 (by decide)).trans f45
    refine wp_seq (wp_ite (fun c => ?_) fun c => ?_)
    · have hf : fl ≠ 0 := by rw [ev_v, ψ45] at c; exact c
      refine wp_req (fun _ => trivial) fun d2 => ?_
      have kp : ∀ j : Fin 48, j.val < 17 → ψ.v j = φ.v j := fun j hj => sψ.2 j (by simp only [blsVars, List.mem_cons, List.not_mem_nil, or_false]; omega)
      have k2' : abi [ψ.v 12, ψ.v 13, ψ.v 14, ψ.v 15] = Bls12G1.toBytes (keySum S2) := by
        rw [kp 12 (by decide), kp 13 (by decide), kp 14 (by decide), kp 15 (by decide)]; exact k2
      have n2 : keySum S2 ≠ ⟨0, 0⟩ := some_ne (fun j hj => by
        rw [kp j (by revert j; decide), fv j (by revert j; decide)]; exact t.b2 j hj) k2' d2
      refine bls_wp (m := m2) (P := keySum S2) (by decide) (by rw [ψw]; exact nat) ?_ (by simp [m2]) (keySum_reduced _ fun r hr => reduced r (picked_mem hr)) k2' (by decide)
        fun χ Sg2 sχ _ sg2 => wp_skip (last χ (sψ.trans sχ fun _ h => h) fun _ => ⟨Sg2, n2, sg2⟩)
      simp only [finalP, raw_cons, raw_nil]
      rw [const_ev (by decide), const_ev two, numP_ev (leBytes_length 8 _) (by decide) (show (v 3).ev ctx ψ = _ from (kp 3 (by decide)).trans g3), List.append_nil]
      rfl
    · have hf : fl = 0 := by rw [ev_v, ψ45] at c; exact c
      exact wp_skip (last ψ sψ fun h => absurd hf h)
  refine wp_seq (wp_ite (fun c => ?_) fun c => ?_)
  · have hf : fl ≠ 0 := by rw [ev_v] at c; exact (set_same τ 45 fl) ▸ c
    refine wp_req (fun _ => trivial) fun d1 => wp_need fun d2 => ?_
    exact after (by rw [ite_eq_left hf]; exact slow 40 _ e40 b1 d1) fun _ => slow 41 _ e41 b2 d2
  · have hf : fl = 0 := by rw [ev_v] at c; exact (set_same τ 45 fl) ▸ c
    refine wp_need fun d1 => ?_
    exact after (by rw [ite_eq_right (by simp [hf])]; exact cmp 4 40 _ (by decide) e40 b1 d1) fun h => absurd hf h

/-! ## The bytes -/

set_option maxRecDepth 16000 in
theorem verifier_ok (p : Params) (strict : Bool := false) : (verifier p strict).ok = true := by cases strict <;> rfl

/-- **What a finishing call of the verifier's bytes did**, when the contract was made with the table `s`: it showed another table with the same
hash; or it stored at a slot the bank hash that `s` finalized there (`Final`); or it answered from storage. -/
theorem verifier_outcome {strict : Bool} {p : Params} {s : Solana.Votor.Schedule} {rows : List Row} (pin : Pinned p s rows) {st t : Frame.State} {o : Bytes}
    (r : OrderEscrow.Runs (verifier p strict) ctx st) (nat : Natives ctx blsPre st.world) (h : Frame.run ⟨0, ctx, st⟩ = .ok (.finished o t)) :
    (WhirOrderGate.selOf ctx = Sel.finalize ∧ Clash (shownTable p ctx) (tableBytes rows)) ∨ ∃ l, o = abi l ∧ Outcome p s ctx st.world l t.world := by
  by_cases clean : WhirOrderGate.selOf ctx = Sel.finalize ∧ Clash (shownTable p ctx) (tableBytes rows)
  · exact .inl clean
  refine .inr ?_
  have g := Cmd.run_sound (Z := fun l w' => Outcome p s ctx st.world l w') (Rv := True) (verifier_ok p strict) r.code rfl r.stack r.memory
    (WhirOrderGate.wp_dispatch_sel trivial _ fun x hx h0 => by
      have h0 : WhirOrderGate.selOf ctx = x.1 % 2 ^ 256 := (WhirOrderGate.sel_ev _).symm.trans h0
      simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact finalize_wp (strict := strict) (σ := St.set ⟨fun _ => 0, st.world⟩ 0 _) pin (fun c => clean ⟨h0, c⟩) h0 nat fun i hi => by
          rw [St.set_v, ite_eq_right (fun e => by rw [e] at hi; exact absurd hi (by decide))]
      · refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun _ => wp_ret ?_
        exact .said h0
      · refine wp_req (fun _ => trivial) fun _ => wp_req (fun _ => trivial) fun _ => wp_ret ?_
        obtain ⟨p1, p2, p3, p4, p5⟩ := p.small
        show Outcome p s ctx st.world [p.table % 2 ^ 256, p.voters % 2 ^ 256, p.version % 2 ^ 256, p.first % 2 ^ 256, p.width % 2 ^ 256] st.world
        rw [Nat.mod_eq_of_lt p1, Nat.mod_eq_of_lt (show p.voters < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show p.version < 2 ^ 256 by omega),
          Nat.mod_eq_of_lt (show p.first < 2 ^ 256 by omega), Nat.mod_eq_of_lt (show p.width < 2 ^ 256 by omega)]
        exact .saidPins h0)
  rw [h] at g
  obtain ⟨l, h1, -, hz⟩ := g
  exact ⟨l, h1, hz⟩

/-! ## The marks -/

/-- Every word of the contract's storage that is not zero is the bank hash that `s` finalized at that slot. -/
def Marks (s : Solana.Votor.Schedule) (ctx : CallContext) (w : World) : Prop := ∀ k, k < 2 ^ 256 → slot ctx w k ≠ 0 → Final s k (slot ctx w k)

theorem marks_new {s : Solana.Votor.Schedule} {w : World} (h : ∀ k, slot ctx w k = 0) : Marks s ctx w := fun k _ ne => absurd (h k) ne

/-- **A call keeps the marks true.** -/
theorem marks_step {p : Params} {s : Solana.Votor.Schedule} {w w' : World} {l : List Nat} (o : Outcome p s ctx w l w') (m : Marks s ctx w) : Marks s ctx w' := by
  cases o with
  | marked _ bank _ _ fin _ now_ others =>
    intro k hk ne
    by_cases e : k = arg ctx 0
    · rw [e, now_]; exact fin
    · rw [others k hk e] at ne ⊢; exact m k hk ne
  | said _ => exact m
  | saidPins _ => exact m

/-- A mark is a finalized bank hash. -/
theorem Marks.final {s : Solana.Votor.Schedule} {w : World} (m : Marks s ctx w) {k bank : Nat} (hk : k < 2 ^ 256) (h : slot ctx w k = bank) (hb : bank ≠ 0) :
    Final s k bank := by
  subst h; exact m k hk hb

/-! ## Pinning a table -/

instance (P : Bls12G1) : Decidable (KeyOk P) := by unfold KeyOk G1Reduced; infer_instance

/-- What whoever makes the contract runs on the table, and whoever relies on it runs again: everything that `Pinned` says. A proof of possession of
each key is not among it. -/
def pinnedCheck (p : Params) (s : Solana.Votor.Schedule) (rows : List Row) : Bool :=
  decide (p.table = keccakNat (tableBytes rows)) && decide (rows.length = p.voters) && decide (Solana.Votor.ranks s = rows.map Row.voter) &&
    Solana.Votor.wellFormed s && decide (s.version = p.version) && decide (p.first = s.epoch * s.width) && decide (p.width = s.width) &&
    rows.all fun r => decide (KeyOk r.key)

theorem pinned_of_check {p : Params} {s : Solana.Votor.Schedule} {rows : List Row} (h : pinnedCheck p s rows = true) : Pinned p s rows := by
  simp only [pinnedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

#assert_std_axioms verifier_outcome marks_step pinned_of_check

end Dreggference.Evm.AlpenglowCertVerifier
