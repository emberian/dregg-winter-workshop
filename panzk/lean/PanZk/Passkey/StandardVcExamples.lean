-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Passkey.StandardVcOnce

/-!
# An SD-JWT and an mDL that show what is asked

Instances of what the theorems on standard credentials suppose, with nothing left out: for each format a request that a verifier's checks take
(`StmtOk`, `Readable`), whose forms have a meaning, and a credential that shows it (`Shows`). The family name's length is hidden in both; in the
SD-JWT it has an escaped quote. So `shown_holds` and `lengths_hidden` are about something, and `Holds` has an opening for each circuit.

The texts are shaped as RFC 9901 and ISO/IEC 18013-5 have them, with the members that the circuit reads. No signature is in this module: it has the
messages that an issuer signs.
-/

namespace PanZk.Passkey.StandardVc.Examples

open PanZk.Passkey.VcGadgets
open PanZk.Passkey.Sha256Words

set_option autoImplicit false

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat
def lits (l : List UInt8) : Form := l.map .lit

/-- The contents of a form's cells, given those of the cells that are no literals. -/
def values : Form → List (List UInt8) → List (List UInt8)
  | [], _ => []
  | .lit c :: r, vs => [c] :: values r vs
  | _ :: r, v :: vs => v :: values r vs
  | _ :: r, [] => [] :: values r []

/-! ## Checks a machine can make -/

def jsonCheck (F : Form) (nums : List Num) : Bool :=
  (List.range F.length).all fun i => match F[i]? with
    | some (.text n _) => (decide (F.off i = 0) || !F.strs (F.off i - 1)) && !F.strs (F.off i + n)
    | some (.digits n _) => decide (0 < n) && nums.any fun m => decide (m.off ≤ F.off i) && decide (F.off i + n ≤ m.off + 20) &&
        (List.range n).all fun j => m.act (F.off i + j - m.off)
    | some (.raw _) | some (.cborText _) => false
    | _ => true

theorem jsonOk_of (F : Form) (nums : List Num) (h : jsonCheck F nums = true) : JsonOk F nums := by
  have at' : ∀ (i : Nat) (c : Cell), F[i]? = some c → _ := fun i c hc =>
    List.all_eq_true.1 h i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hc).1)
  refine ⟨fun i n any hc => ?_, fun i n any hc => ?_, fun i n => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have := at' i _ hc
    simpa [hc] using this
  · have := at' i _ hc
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range] at this
    obtain ⟨h0, m, hm, ⟨h1, h2⟩, h3⟩ := this
    exact ⟨h0, m, hm, h1, h2, h3⟩
  · have := at' i _ hc
    simp [hc] at this
  · have := at' i _ hc
    simp [hc] at this

theorem apart_of_json {F : Form} {nums : List Num} (h : JsonOk F nums) : F.Apart := h.text

theorem apart_of_cbor {F : Form} (h : F.Cbor) : F.Apart := fun _ _ _ hc => (h _ (List.mem_of_getElem? hc)).elim

def fitsCheck : Form → List (List UInt8) → Bool
  | [], [] => true
  | c :: r, v :: vs => (match c with
      | .lit c => decide (v = [c])
      | .text n any => decide (JsonText.body false v = some false) && if any then decide (v.length ≤ n) else decide (v.length = n)
      | .digits n any => (!v.isEmpty && v.all fun c => decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)) &&
          if any then decide (v.length ≤ n) else decide (v.length = n)
      | .raw n => decide (v.length = n)
      | .cborText n => !v.isEmpty && decide (v.length ≤ n)) && fitsCheck r vs
  | _, _ => false

theorem fits_of : ∀ (F : Form) (vs : List (List UInt8)), fitsCheck F vs = true → F.Fits vs
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [fitsCheck] at h
  | _ :: _, [], h => by simp [fitsCheck] at h
  | c :: r, v :: vs, h => by
    simp only [fitsCheck, Bool.and_eq_true] at h
    refine ⟨?_, fits_of r vs h.2⟩
    have h1 := h.1
    cases c with
    | lit c => simpa [Cell.Fits] using h1
    | text n any => cases any <;> simpa [Cell.Fits, JsonText.Body] using h1
    | digits n any => cases any <;> simpa [Cell.Fits, JsonText.Digits] using h1
    | raw n => simpa [Cell.Fits] using h1
    | cborText n => simpa [Cell.Fits] using h1

/-- `NumHolds`, checked. -/
def numCheck (n : Num) (doc : Nat → UInt8) (v : BitVec 64) : Bool :=
  ((List.range 20).all fun p => !n.act p || decide (48 ≤ (doc (n.off + p)).toNat ∧ (doc (n.off + p)).toNat ≤ 57)) &&
    decide (v.toNat = digits n.act (fun p => doc (n.off + p)) 20 % 2 ^ 64) && decide (n.lo ≤ v.toNat) && decide (v.toNat ≤ n.hi)

theorem num_of (n : Num) (doc : Nat → UInt8) (v : BitVec 64) (h : numCheck n doc v = true) : NumHolds n doc v := by
  simp only [numCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun p hp ha => ?_, h.1.1.2, h.1.2, h.2⟩
  rcases h.1.1.1 p hp with h | h
  · rw [ha] at h; cases h
  · exact h

def none : Num := ⟨0, fun _ => false, 0, 0⟩
def noScope : List (BitVec 64) := [1, 2, 3, 4]
def keyX : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
def keyY : List UInt8 := [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132]

/-! ## An SD-JWT -/

def jwtForm : Form :=
  lits (ascii "{\"iss\":\"https://issuer.example\",\"sub\":\"") ++ [.text 24 true] ++ lits (ascii "\",\"exp\":") ++ [.digits 10 false] ++
  lits (ascii ",\"_sd\":[\"") ++ [.text 43 false] ++ lits (ascii "\",\"") ++ [.text 43 false] ++
  lits (ascii "\"],\"cnf\":{\"jwk\":{\"kty\":\"EC\",\"crv\":\"P-256\",\"x\":\"") ++ [.text 43 false] ++ lits (ascii "\",\"y\":\"") ++ [.text 43 false] ++ lits (ascii "\"}}}")

def birthForm : Form := lits (ascii "[\"") ++ [.text 22 false] ++ lits (ascii "\",\"birthdate\",\"") ++ [.text 10 false] ++ lits (ascii "\"]")
def nameForm : Form := lits (ascii "[\"") ++ [.text 22 false] ++ lits (ascii "\",\"family_name\",\"") ++ [.text 40 true] ++ lits (ascii "\"]")

/-- Born before 2008-12-24; the credential's last second is after the start of 2026-12-23. -/
def jwtStmt : Stmt where
  pre := fun _ => 0
  a := 0
  head := ascii "eyJhbGciOiJFUzI1NiIsInR5cCI6ImRjK3NkLWp3dCJ9."
  form := jwtForm
  slots := fun j => if j = 1 then 136 else 90
  xOff := 226
  yOff := 276
  nums := fun k => if k = 0 then ⟨71, fun p => decide (p < 10), 1797984000, 9999999999⟩ else none
  items := fun i => if i = 0 then ⟨birthForm, ⟨39, fun p => decide (p < 10 ∧ p ≠ 4 ∧ p ≠ 7), 10000101, 20081223⟩⟩ else ⟨nameForm, none⟩
  saltOff := 2
  issuerPkDigest := noScope
  schemaId := 7
  issuerEpoch := 0
  scope := noScope
  scopeTag := noScope
  leafHolder := noScope
  effBudget := 0
  effOps := 0
  busSchema := 9
  busPortCommit := noScope
  issuerX := fun _ => 0
  issuerY := fun _ => 0
  holderE := fun _ => 0

def jwt : Values where
  doc := values jwtForm [ascii "u-7", ascii "1829000000", ascii "z8m75lGzPiCE3_cu4BRfRFj4KD0_i9Whd-5yShP4sTw", ascii "Mz9wkv5-jgkqDFAOmY9-7H1-O4JL3XWKK2dhpmMgBus",
    ascii "AQIDBAUGBwgJCgsMDQ4PEBESExQVFhcYGRobHB0eHyA", ascii "ZWZnaGlqa2xtbm9wcXJzdHV2d3h5ent8fX5_gIGCg4Q"]
  item := fun i => if i = 0 then values birthForm [ascii "AAECAwQFBgcICQoLDA0ODw", ascii "1990-05-17"]
    else values nameForm [ascii "EBESExQVFhcYGRobHB0eHw", ascii "O\\\"Neil-Z\\u00fa"]
  x := keyX
  y := keyY
  n := fun i => if i = 0 then 19900517 else 0
  m := fun k => if k = 0 then 1829000000 else 0

/-! ## An mDL -/

def mdlForm : Form :=
  lits [163, 108, 118, 97, 108, 117, 101, 68, 105, 103, 101, 115, 116, 115, 161, 113, 111, 114, 103, 46, 105, 115, 111, 46, 49, 56, 48, 49, 51, 46, 53, 46, 49, 162, 0, 88, 32] ++
  [.raw 32] ++
  lits [1, 88, 32] ++
  [.raw 32] ++
  lits [109, 100, 101, 118, 105, 99, 101, 75, 101, 121, 73, 110, 102, 111, 161, 105, 100, 101, 118, 105, 99, 101, 75, 101, 121, 164, 1, 2, 32, 1, 33, 88, 32] ++
  [.raw 32] ++
  lits [34, 88, 32] ++
  [.raw 32] ++
  lits [108, 118, 97, 108, 105, 100, 105, 116, 121, 73, 110, 102, 111, 161, 106, 118, 97, 108, 105, 100, 85, 110, 116, 105, 108, 192, 116] ++
  [.raw 20]
def mdlBirthBody : Form := lits [164, 104, 100, 105, 103, 101, 115, 116, 73, 68, 0, 102, 114, 97, 110, 100, 111, 109, 88, 32] ++ [.raw 32] ++ lits [113, 101, 108, 101, 109, 101, 110, 116, 73, 100, 101, 110, 116, 105, 102, 105, 101, 114, 106, 98, 105, 114, 116, 104, 95, 100, 97, 116, 101, 108, 101, 108, 101, 109, 101, 110, 116, 86, 97, 108, 117, 101, 217, 3, 236, 106] ++ [.raw 10]
def mdlNameBody : Form := lits [164, 104, 100, 105, 103, 101, 115, 116, 73, 68, 1, 102, 114, 97, 110, 100, 111, 109, 88, 32] ++ [.raw 32] ++ lits [113, 101, 108, 101, 109, 101, 110, 116, 73, 100, 101, 110, 116, 105, 102, 105, 101, 114, 107, 102, 97, 109, 105, 108, 121, 95, 110, 97, 109, 101, 108, 101, 108, 101, 109, 101, 110, 116, 86, 97, 108, 117, 101] ++ [.cborText 40]
def signedItem (B : Form) : Form := .lit 0xD8 :: .lit 0x18 :: .lit 0x58 :: .raw 1 :: B

def mdlStmt : Stmt :=
  { jwtStmt with
    head := [132, 106, 83, 105, 103, 110, 97, 116, 117, 114, 101, 49, 67, 161, 1, 38, 64, 88, 255, 216, 24, 88, 251]
    form := mdlForm
    slots := fun j => if j = 1 then 72 else 37
    xOff := 137
    yOff := 172
    nums := fun k => if k = 0 then ⟨231, fun p => decide (p < 19 ∧ p ≠ 4 ∧ p ≠ 7 ∧ p ≠ 10 ∧ p ≠ 13 ∧ p ≠ 16), 20261223000000, 99991231235959⟩ else none
    items := fun i => if i = 0 then ⟨signedItem mdlBirthBody, ⟨102, fun p => decide (p < 10 ∧ p ≠ 4 ∧ p ≠ 7), 10000101, 20081223⟩⟩
      else ⟨signedItem mdlNameBody, none⟩
    saltOff := 24 }

def mdl : Values where
  doc := values mdlForm [[82, 18, 244, 217, 30, 168, 180, 177, 199, 8, 26, 178, 143, 140, 70, 112, 229, 145, 206, 182, 57, 176, 19, 17, 202, 45, 40, 126, 94, 81, 184, 228],
    [184, 213, 33, 27, 123, 142, 47, 248, 199, 34, 124, 39, 119, 76, 48, 21, 27, 77, 178, 129, 0, 185, 20, 193, 12, 235, 151, 78, 144, 111, 9, 51], keyX, keyY, ascii "2027-01-02T03:04:05Z"]
  item := fun i => if i = 0 then values (signedItem mdlBirthBody) [[108], [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71], ascii "1990-05-17"]
    else values (signedItem mdlNameBody) [[100], [150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181], [100, 90, 111, 195, 171]]
  x := keyX
  y := keyY
  n := fun i => if i = 0 then 19900517 else 0
  m := fun k => if k = 0 then 20270102030405 else 0

/-! ## They are what the theorems suppose -/

theorem two {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, i < itemCount → P i := fun i hi => by
  obtain h | h : i = 0 ∨ i = 1 := by unfold itemCount at hi; omega
  · subst h; exact h0
  · subst h; exact h1

theorem three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, i < docNums → P i := fun i hi => by
  obtain h | h | h : i = 0 ∨ i = 1 ∨ i = 2 := by unfold docNums at hi; omega
  · subst h; exact h0
  · subst h; exact h1
  · subst h; exact h2

/-- The conditions of `FormOk`, for a shape with at most two values of hidden lengths. -/
def formCheck (b64 : Bool) (h : Shape) (F : Form) (start a : Nat) (shift : Bool) : Bool :=
  decide (F.len ≤ 4 * h.W) && decide ((F.gapsFrom 0).length ≤ h.V) && decide (h.V ≤ 2) &&
  ((List.range h.V).all fun v => decide ((F.gap v).most < 2 ^ h.gb) && decide ((F.gap v).start + (F.gap v).most ≤ F.len)) &&
  decide (h.V < 2 ∨ (F.gap 0).start + (F.gap 0).most ≤ (F.gap 1).start) &&
  decide (h.gb ≤ 64) && decide (h.r ≤ 64) && decide (start < 64) && (shift || decide (start = 0)) &&
  decide (4 * h.nc b64 + (if shift then 64 else 0) ≤ 64 * h.K) && decide (blocks (start + textLen b64 F.len) ≤ h.K) &&
  decide (start + textLen b64 F.len < 2 ^ h.r) && decide (8 * (64 * a + (start + textLen b64 F.len)) < 2 ^ 19)

theorem formOk_of {b64 : Bool} {h : Shape} {F : Form} {start a : Nat} {shift : Bool} (hc : formCheck b64 h F start a shift = true) :
    FormOk b64 h F start a shift := by
  simp only [formCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hc
  refine ⟨h1, h2, fun v hv => (h4 v hv).1, fun v hv => ?_, fun v hv => (h4 v (by omega)).2, h6, h7, h8, fun hs => ?_, ?_, h11, h12, h13⟩
  · have : v = 0 := by omega
    subst this
    exact h5.resolve_left (by omega)
  · rcases h9 with h | h
    · rw [hs] at h; cases h
    · exact h
  · cases shift with
    | true => left; simpa using h10
    | false => right; exact ⟨rfl, by simpa using h10⟩

set_option maxRecDepth 100000

theorem jwt_slots : ∀ j, j < 2 ^ slotBits → jwtStmt.slots j < 2 ^ offBits := fun j _ => by
  show (if j = 1 then 136 else 90) < 4096
  by_cases h : j = 1 <;> simp [h]
theorem mdl_slots : ∀ j, j < 2 ^ slotBits → mdlStmt.slots j < 2 ^ offBits := fun j _ => by
  show (if j = 1 then 72 else 37) < 4096
  by_cases h : j = 1 <;> simp [h]

theorem jwt_ok : StmtOk sdJwtSize jwtStmt where
  form := formOk_of (by decide +kernel)
  K := by decide
  xOff := by decide
  yOff := by decide
  slots := jwt_slots
  nums := three (by decide) (by decide) (by decide)
  item0 := ⟨formOk_of (by decide +kernel), by decide, by decide, by decide, fun h => by cases h⟩
  item1 := ⟨formOk_of (by decide +kernel), by decide, by decide, by decide, fun h => by cases h⟩
  cred := ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

theorem jwt_json : JsonOk jwtStmt.form [jwtStmt.nums 0, jwtStmt.nums 1, jwtStmt.nums 2] ∧
    ∀ i, i < itemCount → JsonOk (jwtStmt.items i).form [(jwtStmt.items i).num] :=
  ⟨jsonOk_of _ _ (by decide +kernel), two (jsonOk_of _ _ (by decide +kernel)) (jsonOk_of _ _ (by decide +kernel))⟩

def onceCheck : Form → Bool
  | [] => true
  | c :: r => (match c with
    | .text _ true => match r with | .lit d :: _ => decide (d = 34) | _ => false
    | .digits _ true => match r with | .lit d :: _ => !decide (48 ≤ d.toNat ∧ d.toNat ≤ 57) | _ => false
    | .cborText _ => r.all fun d => d.most.isNone
    | _ => true) && onceCheck r

theorem once_of : ∀ F : Form, onceCheck F = true → F.Once
  | [], _ => trivial
  | c :: r, h => by
    simp only [onceCheck, Bool.and_eq_true] at h
    refine ⟨?_, once_of r h.2⟩
    have h1 := h.1
    cases c with
    | lit c => trivial
    | raw n => trivial
    | cborText n => intro d hd; simpa using List.all_eq_true.1 h1 d hd
    | text n any =>
      cases any with
      | false => trivial
      | true =>
        cases r with
        | nil => simp at h1
        | cons d r =>
          cases d <;> simp at h1
          subst h1; exact ⟨r, rfl⟩
    | digits n any =>
      cases any with
      | false => trivial
      | true =>
        cases r with
        | nil => simp at h1
        | cons d r =>
          cases d <;> simp at h1
          exact ⟨_, r, rfl, by omega⟩

theorem jwt_readable : Readable sdJwtSize jwtStmt where
  once := ⟨once_of _ (by decide +kernel), once_of _ (by decide +kernel)⟩
  json := fun _ => jwt_json
  cbor := fun h => by cases h
  key := by decide +kernel
  salt := by decide +kernel

/-- The document and the claims' forms are JSON. -/
theorem jwt_reads : (JsonText.read (jwtForm.json 0)).isSome = true ∧ (JsonText.read (birthForm.json 0)).isSome = true ∧
    (JsonText.read (nameForm.json 0)).isSome = true := by decide +kernel

/-- **The SD-JWT shows what is asked.** -/
theorem jwt_shows : Shows sdJwtSize jwtStmt jwt where
  doc := fits_of _ _ (by decide +kernel)
  item := two (fits_of _ _ (by decide +kernel)) (fits_of _ _ (by decide +kernel))
  key := ⟨rfl, rfl⟩
  hx := by unfold Written; decide +kernel
  hy := by unfold Written; decide +kernel
  nums := three (num_of _ _ _ (by decide +kernel)) (num_of _ _ _ (by decide +kernel)) (num_of _ _ _ (by decide +kernel))
  itemNum := two (num_of _ _ _ (by decide +kernel)) (num_of _ _ _ (by decide +kernel))
  place := two ⟨0, by decide, by unfold Written; decide +kernel⟩ ⟨1, by decide, by unfold Written; decide +kernel⟩
  cbor := fun h => by cases h

theorem cell_cases {P : Cell → Prop} (F : Form) (p : Cell → Bool) (hp : ∀ c, p c = true → P c) (h : F.all p = true) :
    ∀ c ∈ F, P c := fun c hc => hp c (List.all_eq_true.1 h c hc)

theorem cbor_of (F : Form) (h : (F.all fun | .lit _ | .raw _ => true | .cborText n => decide (0 < n) | _ => false) = true) : F.Cbor :=
  cell_cases F _ (fun c hc => by cases c <;> simp at hc ⊢; exact hc) h

theorem mdl_items : ∀ i, i < itemCount → (mdlStmt.items i).form.Cbor ∧ ∃ B, ItemForm (mdlStmt.items i).form B := by
  refine two ⟨cbor_of _ (by decide +kernel), mdlBirthBody, rfl, fun i c hc => .inl ?_⟩ ⟨cbor_of _ (by decide +kernel), mdlNameBody, rfl, fun i c hc => ?_⟩
  · exact cell_cases (P := fun c => c.most = Option.none) (signedItem mdlBirthBody) (fun c => c.most.isNone) (fun c h => by simpa using h)
      (by decide +kernel) c (List.mem_of_getElem? hc)
  · have hlt : i < (signedItem mdlNameBody).length := (List.getElem?_eq_some_iff.1 hc).1
    have key : ∀ i : Fin (signedItem mdlNameBody).length, (match (signedItem mdlNameBody)[i.val]? with
        | some (.cborText n) => decide ((signedItem mdlNameBody).cborCell = some ((signedItem mdlNameBody).off i.val, n))
        | some c => c.most.isNone
        | Option.none => false) = true := by decide +kernel
    have := key ⟨i, hlt⟩
    simp only [show (signedItem mdlNameBody)[i]? = some c from hc] at this
    cases c with
    | cborText n => right; exact ⟨n, rfl, of_decide_eq_true this⟩
    | _ => left; simpa using this

theorem mdl_itemOk (B : Form) (n : Num) (hF : formCheck false mdlSize.item (signedItem B) 0 0 false = true)
    (hn : n.off < 2 ^ itemOffBits ∧ n.lo < 2 ^ 64 ∧ n.hi < 2 ^ 64)
    (hmin : 4 + ((signedItem B).gap 0).most ≤ (signedItem B).len)
    (hcell : (match (signedItem B).cborCell with
      | some (o, n) => decide ((signedItem B).gap 0 = ⟨o, n - 1⟩ ∧ 0 < n ∧ n < 256 ∧ o + n ≤ (signedItem B).len)
      | Option.none => true) = true) : ItemOk mdlSize ⟨signedItem B, n⟩ where
  form := formOk_of hF
  off := hn.1
  lo := hn.2.1
  hi := hn.2.2
  cbor := fun _ => ⟨⟨by decide, fun g hg => by
    have : g 0 ≤ ((signedItem B).gap 0).most := hg 0 (by decide)
    show 4 + (0 + g 0) ≤ (signedItem B).len
    omega, fun o n hc => by
      rw [hc] at hcell
      simp only [decide_eq_true_eq] at hcell
      exact ⟨rfl, hcell⟩⟩, by decide⟩

theorem mdl_ok : StmtOk mdlSize mdlStmt where
  form := formOk_of (by decide +kernel)
  K := by decide
  xOff := by decide
  yOff := by decide
  slots := mdl_slots
  nums := three (by decide) (by decide) (by decide)
  item0 := mdl_itemOk _ _ (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  item1 := mdl_itemOk _ _ (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  cred := ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

theorem mdl_readable : Readable mdlSize mdlStmt where
  once := ⟨once_of _ (by decide +kernel), once_of _ (by decide +kernel)⟩
  json := fun h => by cases h
  cbor := fun _ => ⟨cbor_of _ (by decide +kernel), fun i c hc =>
    cell_cases (P := fun c => c.most = Option.none) mdlForm (fun c => c.most.isNone) (fun c h => by simpa using h) (by decide +kernel) c
      (List.mem_of_getElem? hc), mdl_items⟩
  key := by decide +kernel
  salt := by decide +kernel

/-- The security object and the two signed items' forms are CBOR. -/
theorem mdl_reads : (CborText.read (mdlForm.cbor 0)).isSome = true ∧ (CborText.read (mdlBirthBody.cbor 4)).isSome = true ∧
    (CborText.read (mdlNameBody.cbor 4)).isSome = true := by decide +kernel

theorem mdl_lens (B : Form) (vs : List (List UInt8)) (hc : (
    let F := signedItem B; let f := squeeze (F.fillers (F.fillerLens vs) 1) (F.padded vs); let L := vs.flatten.length
    decide (f 0 = 0xD8 ∧ f 1 = 0x18 ∧ f 2 = 0x58 ∧ (f 3).toNat + 4 = L) && match F.cborCell with
      | some (o, n) => decide ((1 ≤ n - F.fillerLens vs 0 ∧ n - F.fillerLens vs 0 ≤ 24 ∧ (f o).toNat = 95 + (n - F.fillerLens vs 0)) ∨
          (26 ≤ n - F.fillerLens vs 0 ∧ f o = 0x78 ∧ (f (o + 1)).toNat + 2 = n - F.fillerLens vs 0))
      | Option.none => true) = true) :
    CborLens (signedItem B) (squeeze ((signedItem B).fillers ((signedItem B).fillerLens vs) mdlSize.item.V) ((signedItem B).padded vs))
      ((signedItem B).fillerLens vs) vs.flatten.length := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1, fun o n h => ?_⟩
  have := hc.2
  rw [h] at this
  exact of_decide_eq_true this

/-- **The mDL shows what is asked.** -/
theorem mdl_shows : Shows mdlSize mdlStmt mdl where
  doc := fits_of _ _ (by decide +kernel)
  item := two (fits_of _ _ (by decide +kernel)) (fits_of _ _ (by decide +kernel))
  key := ⟨rfl, rfl⟩
  hx := by unfold Written; decide +kernel
  hy := by unfold Written; decide +kernel
  nums := three (num_of _ _ _ (by decide +kernel)) (num_of _ _ _ (by decide +kernel)) (num_of _ _ _ (by decide +kernel))
  itemNum := two (num_of _ _ _ (by decide +kernel)) (num_of _ _ _ (by decide +kernel))
  place := two ⟨0, by decide, by unfold Written; decide +kernel⟩ ⟨1, by decide, by unfold Written; decide +kernel⟩
  cbor := fun _ => two (mdl_lens _ _ (by decide +kernel)) (mdl_lens _ _ (by decide +kernel))

/-- Both have an opening. -/
theorem both_open : (∃ s e x y o, Holds sdJwtSize s e x y o) ∧ ∃ s e x y o, Holds mdlSize s e x y o :=
  ⟨⟨_, _, _, _, _, shown_holds _ _ jwt_ok (apart_of_json jwt_json.1) (fun i hi => apart_of_json (jwt_json.2 i hi)) jwt jwt_shows noScope rfl⟩,
    ⟨_, _, _, _, _, shown_holds _ _ mdl_ok (apart_of_cbor (cbor_of _ (by decide +kernel))) (fun i hi => apart_of_cbor (mdl_items i hi).1) mdl mdl_shows
      noScope rfl⟩⟩

#assert_std_axioms jwt_ok jwt_readable jwt_reads jwt_shows mdl_ok mdl_readable mdl_reads mdl_shows both_open

end PanZk.Passkey.StandardVc.Examples
