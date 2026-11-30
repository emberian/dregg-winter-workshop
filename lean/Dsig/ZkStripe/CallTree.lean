import Dsig.Emit.Relations
import Dsig.Automata.DcborTreeAut

/-! # `Dsig.ZkStripe.CallTree` — Descriptors of the three-hop agentic `ZkStripe` call tree

Three Lean-emitted descriptors, each proved here against `Sat`:

1. **Hop 1, `zkstripe_json`** (`compileDetVpaDescriptor zkstripeJsonVpaSpec 8 6 8`): a byte-class
   JSON `DetVpa` with call-epoch stack tags and redaction confinement. Beyond the confinement of
   `jsonRedactionVpaSpec`, an escape opened inside a redacted span must close inside it and one
   opened in clear text must close in clear text (state `3` vs state `2`). With that rule every
   maximal redacted run is entered and left in the plain string state `1` and leaves the stack
   untouched (`zkstripeJson_redaction_entry`, `zkstripeJson_redaction_exit`,
   `zkstripeJson_redacted_interior`), and clear transitions are a function of `(state, class)`
   (`zkstripeJson_clear_deterministic`). So a verifier that replays the clear transitions over
   the public classes, and treats each redacted run as an opaque string body, recovers the true
   state and depth at every clear byte: an injected `"amount":999` inside a string body can never
   be read as a top-level key.
2. **Hop 2, `zkstripe_policy`** (`compileCborTreeAutDescriptor zkPolicyAut 5 5`): the policy
   manifest schema as a bottom-up hedge automaton over `Dcbor.Cbor`. `zkstripePolicy_sat_iff`
   instantiates `compileCborTreeAutDescriptor_sat_iff`.
3. **Hop 3, `zkstripe_exfil`** (`compileZkStripeExfilDescriptor 9 8 13`): `□ ¬ exfiltrate`. Every
   window `(secret s, start)` that the verifier enumerates over the public outbound bytes must be
   covered exactly once (`window_degree`, the non-omission pin) by a check row that exhibits an
   offset where the outbound byte and the committed secret byte differ (`window_differs`,
   an inverse witness). `zkstripeExfil_sound` states exactly that; `#tooth`
   `tooth_exfil_without_window_degree_leaks` shows that dropping the pin admits a body that
   contains the secret verbatim, while the real descriptor rejects every witness for it.

`zkstripeKatLines` renders the cross-language vectors (pins, the byte-class map, the Hop-2
linearization of a sample manifest) that `crates/dsig-zkstripe/tests/lean_kat.rs` recomputes.
-/
namespace Dsig.ZkStripe

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit
open Dsig.Automata

set_option autoImplicit false

/-! ## 1. Hop 1: byte-class JSON `DetVpa` with redaction-bounded escapes -/

/-- Byte to character class. `1 {`, `2 }`, `3 [`, `4 ]`, `5 "`, `6 \`, `7` ASCII letter, `8 ,`,
    `9 :`, `10` digit, `11` other printable ASCII, `12` JSON whitespace, `13` anything else (no
    transition consumes it). Class `0` is never produced by a byte: it marks padding rows. -/
def zkstripeByteClass (b : Nat) : Nat :=
  if b == 0x7B then 1
  else if b == 0x7D then 2
  else if b == 0x5B then 3
  else if b == 0x5D then 4
  else if b == 0x22 then 5
  else if b == 0x5C then 6
  else if b == 0x2C then 8
  else if b == 0x3A then 9
  else if 0x30 ≤ b && b ≤ 0x39 then 10
  else if (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A) then 7
  else if b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D then 12
  else if 0x21 ≤ b && b ≤ 0x7E then 11
  else 13

/-- Classes that may appear in a string body without changing state. -/
def zkStringBodyClasses : List Nat := [1, 2, 3, 4, 7, 8, 9, 10, 11, 12]

/-- Classes that may follow a backslash (`\"`, `\\`, `\n`/`\u`/..., `\/`). -/
def zkEscapeClasses : List Nat := [5, 6, 7, 11]

/-- States: `0` outside strings, `1` string body, `2` escape opened in clear text, `3` escape
    opened inside a redacted span. Clear transitions never read or enter `3`; redacted
    transitions only read `1` or `3`, never close a string and never touch the stack. -/
def zkstripeJsonVpaSpec : DetVpaConfinementSpec where
  initState := 0
  acceptState := 0
  padTrans := ⟨0, 0, 0, 0, 0, 0, 0⟩
  transitions :=
    -- Outside strings, clear: brackets push / pop with sort tags, `"` opens a string.
    [⟨0, 1, 0, 0, 1, 0, 1⟩, ⟨0, 3, 0, 0, 1, 0, 2⟩, ⟨0, 2, 0, 0, 0, 1, 1⟩, ⟨0, 4, 0, 0, 0, 1, 2⟩,
     ⟨0, 5, 0, 1, 0, 0, 0⟩] ++
    ([0, 7, 8, 9, 10, 11, 12].map fun c => ⟨0, c, 0, 0, 0, 0, 0⟩) ++
    -- String body, clear.
    (zkStringBodyClasses.map fun c => ⟨1, c, 0, 1, 0, 0, 0⟩) ++
    [⟨1, 6, 0, 2, 0, 0, 0⟩, ⟨1, 5, 0, 0, 0, 0, 0⟩] ++
    (zkEscapeClasses.map fun c => ⟨2, c, 0, 1, 0, 0, 0⟩) ++
    -- String body, redacted: no closing quote, escapes stay redacted.
    (zkStringBodyClasses.map fun c => ⟨1, c, 1, 1, 0, 0, 0⟩) ++
    [⟨1, 6, 1, 3, 0, 0, 0⟩] ++
    (zkEscapeClasses.map fun c => ⟨3, c, 1, 1, 0, 0, 0⟩)

theorem zkstripeJsonVpaSpec_length : zkstripeJsonVpaSpec.transitions.length = 43 := by decide

theorem zkstripeJsonVpaSpec_wf : zkstripeJsonVpaSpec.WF := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro t ht
  have hCheck : zkstripeJsonVpaSpec.transitions.all (fun tr =>
      decide (tr.st < p61 ∧ tr.ch < p61 ∧ (tr.red = 0 ∨ tr.red = 1) ∧ tr.nxt < p61 ∧
        (tr.call = 0 ∨ tr.call = 1) ∧ (tr.ret = 0 ∨ tr.ret = 1) ∧
        tr.call + tr.ret ≤ 1 ∧ tr.ssym < p61)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hCheck t ht)

/-- 256 bytes, 64 transition rows, mate gaps up to 256. -/
def zkstripeJsonDescriptor : CanonicalDescriptor :=
  compileDetVpaDescriptor zkstripeJsonVpaSpec 8 6 8

theorem zkstripeJson_sound (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) :
    DetVpaRunSpec zkstripeJsonVpaSpec 8 pub wit :=
  compileDetVpaDescriptor_sound zkstripeJsonVpaSpec zkstripeJsonVpaSpec_wf 8 6 8 (by decide) pub wit hSat

theorem zk_spec_redacted :
    ∀ t ∈ zkstripeJsonVpaSpec.transitions, t.red = 1 →
      (t.st = 1 ∨ t.st = 3) ∧ (t.nxt = 1 ∨ t.nxt = 3) ∧ t.call = 0 ∧ t.ret = 0 := by
  decide

theorem zk_spec_clear :
    ∀ t ∈ zkstripeJsonVpaSpec.transitions, t.red = 0 → t.st ≠ 3 ∧ t.nxt ≠ 3 := by
  decide

theorem zk_spec_clear_det :
    ∀ t₁ ∈ zkstripeJsonVpaSpec.transitions, ∀ t₂ ∈ zkstripeJsonVpaSpec.transitions,
      t₁.red = 0 → t₂.red = 0 → t₁.st = t₂.st → t₁.ch = t₂.ch → t₁ = t₂ := by
  decide

theorem zk_spec_small : ∀ t ∈ zkstripeJsonVpaSpec.transitions,
    t.st < 4 ∧ t.ch < 14 ∧ t.red < 2 ∧ t.nxt < 4 ∧ t.call < 2 ∧ t.ret < 2 ∧ t.ssym < 3 := by
  decide

private theorem ofNat_eq_small {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b :=
  fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega) h

/-- The transition taken at row `r` of a satisfying run, with its fields as naturals. -/
private theorem zk_row (pub wit : TableAssignment) (hSat : Sat zkstripeJsonDescriptor pub wit)
    (r : Nat) (hr : r < 1 <<< 8) :
    ∃ t ∈ zkstripeJsonVpaSpec.transitions,
      wit "tok" "st" r = Fp61.ofNat t.st ∧ wit "tok" "ch" r = Fp61.ofNat t.ch ∧
      pub "tok" "red" r = Fp61.ofNat t.red ∧ wit "tok" "nxt" r = Fp61.ofNat t.nxt ∧
      wit "tok" "call" r = Fp61.ofNat t.call ∧ wit "tok" "ret" r = Fp61.ofNat t.ret :=
  let ⟨_, hDelta, _⟩ := zkstripeJson_sound pub wit hSat
  let ⟨t, ht, hSt, hCh, hRed, hNxt, hCall, hRet, _⟩ := hDelta r hr
  ⟨t, ht, hSt, hCh, hRed, hNxt, hCall, hRet⟩

/-- Inside a redacted row the run is in a string body (or a redacted escape), stays there, and
    neither pushes nor pops. -/
theorem zkstripeJson_redacted_interior (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r < 1 <<< 8)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) :
    (wit "tok" "st" r = Fp61.ofNat 1 ∨ wit "tok" "st" r = Fp61.ofNat 3) ∧
    (wit "tok" "nxt" r = Fp61.ofNat 1 ∨ wit "tok" "nxt" r = Fp61.ofNat 3) ∧
    wit "tok" "call" r = Fp61.ofNat 0 ∧ wit "tok" "ret" r = Fp61.ofNat 0 := by
  obtain ⟨t, ht, hSt, _, hR, hNxt, hCall, hRet⟩ := zk_row pub wit hSat r hr
  have hs := zk_spec_small t ht
  have hRed1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
  obtain ⟨hS, hN, hC, hT⟩ := zk_spec_redacted t ht hRed1
  refine ⟨?_, ?_, by rw [hCall, hC], by rw [hRet, hT]⟩
  · rcases hS with h | h <;> rw [hSt, h] <;> simp
  · rcases hN with h | h <;> rw [hNxt, h] <;> simp

/-- A clear row that follows a redacted row is read in the plain string state. -/
theorem zkstripeJson_redaction_exit (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r + 1 < 1 <<< 8)
    (hRed : pub "tok" "red" r = Fp61.ofNat 1) (hClear : pub "tok" "red" (r + 1) = Fp61.ofNat 0) :
    wit "tok" "st" (r + 1) = Fp61.ofNat 1 := by
  obtain ⟨_, _, _, _, hStep, _⟩ := zkstripeJson_sound pub wit hSat
  obtain ⟨t, ht, _, _, hR, hNxt, _, _⟩ := zk_row pub wit hSat r (by omega)
  obtain ⟨u, hu, hSu, _, hRu, _, _, _⟩ := zk_row pub wit hSat (r + 1) hr
  have hts := zk_spec_small t ht
  have hus := zk_spec_small u hu
  have hT1 : t.red = 1 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hRed)
  have hU0 : u.red = 0 := ofNat_eq_small (by omega) (by omega) (hRu.symm.trans hClear)
  have hLink : t.nxt = u.st :=
    ofNat_eq_small (by omega) (by omega) (hNxt.symm.trans ((hStep r hr).1.symm.trans hSu))
  have hN := (zk_spec_redacted t ht hT1).2.1
  have hU3 := (zk_spec_clear u hu hU0).1
  have hu1 : u.st = 1 := by omega
  rw [hSu, hu1]

/-- A redacted row that follows a clear row is entered in the plain string state. -/
theorem zkstripeJson_redaction_entry (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r + 1 < 1 <<< 8)
    (hClear : pub "tok" "red" r = Fp61.ofNat 0) (hRed : pub "tok" "red" (r + 1) = Fp61.ofNat 1) :
    wit "tok" "st" (r + 1) = Fp61.ofNat 1 := by
  obtain ⟨_, _, _, _, hStep, _⟩ := zkstripeJson_sound pub wit hSat
  obtain ⟨t, ht, _, _, hR, hNxt, _, _⟩ := zk_row pub wit hSat r (by omega)
  obtain ⟨u, hu, hSu, _, hRu, _, _, _⟩ := zk_row pub wit hSat (r + 1) hr
  have hts := zk_spec_small t ht
  have hus := zk_spec_small u hu
  have hT0 : t.red = 0 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hClear)
  have hU1 : u.red = 1 := ofNat_eq_small (by omega) (by omega) (hRu.symm.trans hRed)
  have hLink : t.nxt = u.st :=
    ofNat_eq_small (by omega) (by omega) (hNxt.symm.trans ((hStep r hr).1.symm.trans hSu))
  have hN3 := (zk_spec_clear t ht hT0).2
  have hS := (zk_spec_redacted u hu hU1).1
  have hu1 : u.st = 1 := by omega
  rw [hSu, hu1]

/-- On a clear row the next state is a function of the current state and the public class. -/
theorem zkstripeJson_clear_deterministic (pub wit : TableAssignment)
    (hSat : Sat zkstripeJsonDescriptor pub wit) (r : Nat) (hr : r < 1 <<< 8)
    (hClear : pub "tok" "red" r = Fp61.ofNat 0) :
    ∃ t ∈ zkstripeJsonVpaSpec.transitions, t.red = 0 ∧
      wit "tok" "st" r = Fp61.ofNat t.st ∧ pub "tok" "pub_ch" r = Fp61.ofNat t.ch ∧
      wit "tok" "nxt" r = Fp61.ofNat t.nxt ∧
      wit "tok" "call" r = Fp61.ofNat t.call ∧ wit "tok" "ret" r = Fp61.ofNat t.ret ∧
      ∀ u ∈ zkstripeJsonVpaSpec.transitions, u.red = 0 → u.st = t.st → u.ch = t.ch → u = t := by
  obtain ⟨hPT, _⟩ := zkstripeJson_sound pub wit hSat
  obtain ⟨t, ht, hSt, hCh, hR, hNxt, hCall, hRet⟩ := zk_row pub wit hSat r hr
  have hts := zk_spec_small t ht
  have hT0 : t.red = 0 := ofNat_eq_small (by omega) (by omega) (hR.symm.trans hClear)
  refine ⟨t, ht, hT0, hSt, (hPT r hr hClear).symm.trans hCh, hNxt, hCall, hRet, ?_⟩
  intro u hu hu0 hus huc
  exact zk_spec_clear_det u hu t ht hu0 hT0 hus huc

/-! ## 2. Hop 2: policy manifest schema as a `CborTreeAut` -/

def kV : List UInt8 := [0x76]
def kCap : List UInt8 := [0x63, 0x61, 0x70]
def kKinds : List UInt8 := [0x6B, 0x69, 0x6E, 0x64, 0x73]
def kSameCustomer : List UInt8 :=
  [0x73, 0x61, 0x6D, 0x65, 0x5F, 0x63, 0x75, 0x73, 0x74, 0x6F, 0x6D, 0x65, 0x72]
def kRefund : List UInt8 := [0x72, 0x65, 0x66, 0x75, 0x6E, 0x64]
def kWebhook : List UInt8 := [0x77, 0x65, 0x62, 0x68, 0x6F, 0x6F, 0x6B]

/-- Upper bound (exclusive) on a policy cap, in minor currency units. -/
def zkPolicyCapBound : Nat := 16777216

/-- Leaf classes: `1 "v"`, `2 "cap"`, `3 "kinds"`, `4 "same_customer"`, `5 "refund"`,
    `6 "webhook"`, `7` other text, `8` uint in `[2, 2^24)` or `0`, `9` uint `1`, `10` anything else. -/
def zkPolicyLeafClass : Dcbor.Cbor → Nat
  | .text b =>
    if b == kV then 1
    else if b == kCap then 2
    else if b == kKinds then 3
    else if b == kSameCustomer then 4
    else if b == kRefund then 5
    else if b == kWebhook then 6
    else 7
  | .uint n => if n == 1 then 9 else if n < zkPolicyCapBound then 8 else 10
  | _ => 10

/-- Manifest `{"v": 1, "cap": <uint < 2^24>, "kinds": [<"refund" | "webhook">, distinct, >= 1],
    "same_customer": 1}` in canonical key order. Leaves map to their class; the kinds array
    tracks the set of kinds seen (`1` refund, `2` webhook, `3` both) and ends in `11`; the map
    counts the four entries in order and ends in the accepting state `12`. -/
def zkPolicyAut : CborTreeAut where
  numQ := 13
  numH := 5
  numLeafSym := 11
  acc := fun q => q == 12
  leafClass := zkPolicyLeafClass
  leafDelta := fun s => if s < 11 then some s else none
  hstartArr := 0
  hstepArr := fun h q =>
    if q == 5 then (if h == 0 then some 1 else if h == 2 then some 3 else none)
    else if q == 6 then (if h == 0 then some 2 else if h == 1 then some 3 else none)
    else none
  hfinalArr := fun h => if h == 1 || h == 2 || h == 3 then some 11 else none
  hstartMap := 0
  hstepMap := fun h qk qv =>
    if h == 0 && qk == 1 && qv == 9 then some 1
    else if h == 1 && qk == 2 && (qv == 8 || qv == 9) then some 2
    else if h == 2 && qk == 3 && qv == 11 then some 3
    else if h == 3 && qk == 4 && qv == 9 then some 4
    else none
  hfinalMap := fun h => if h == 4 then some 12 else none

theorem zkPolicyLeafClass_lt (v : Dcbor.Cbor) : zkPolicyLeafClass v < 11 := by
  cases v with
  | text b => simp only [zkPolicyLeafClass]; repeat' split <;> try omega
  | uint n => simp only [zkPolicyLeafClass]; repeat' split <;> try omega
  | _ => simp [zkPolicyLeafClass]

private theorem opt_lt_of_all {o : Option Nat} {n : Nat} (h : o.all (· < n) = true) :
    ∀ x, o = some x → x < n := by
  intro x hx
  subst hx
  simpa using h

theorem zkPolicyAut_wf : zkPolicyAut.WF := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, zkPolicyLeafClass_lt, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ s < 11, (zkPolicyAut.leafDelta s).all (· < 13) = true := by decide
    exact fun s hs => opt_lt_of_all (h s hs)
  · have h : ∀ h < 5, ∀ q < 13, (zkPolicyAut.hstepArr h q).all (· < 5) = true := by decide
    exact fun hh hhl q hq => opt_lt_of_all (h hh hhl q hq)
  · have h : ∀ h < 5, (zkPolicyAut.hfinalArr h).all (· < 13) = true := by decide
    exact fun hh hhl => opt_lt_of_all (h hh hhl)
  · have h : ∀ h < 5, ∀ qk < 13, ∀ qv < 13, (zkPolicyAut.hstepMap h qk qv).all (· < 5) = true := by
      decide
    exact fun hh hhl qk hqk qv hqv => opt_lt_of_all (h hh hhl qk hqk qv hqv)
  · have h : ∀ h < 5, (zkPolicyAut.hfinalMap h).all (· < 13) = true := by decide
    exact fun hh hhl => opt_lt_of_all (h hh hhl)

theorem zkPolicyAut_bounded : zkPolicyAut.BoundedFp61 :=
  ⟨zkPolicyAut_wf, by decide, by decide, by decide⟩

/-- 32 linearized steps, 32 transition rows. -/
def zkstripePolicyDescriptor : CanonicalDescriptor :=
  compileCborTreeAutDescriptor zkPolicyAut 5 5

theorem zkstripePolicy_sat_iff (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom zkPolicyAut 0 v).length ≤ 1 <<< 5) :
    (∃ w : TableAssignment, Sat zkstripePolicyDescriptor (cborTreePub zkPolicyAut 5 v) w) ↔
      acceptsCbor zkPolicyAut v = true :=
  compileCborTreeAutDescriptor_sat_iff zkPolicyAut zkPolicyAut_bounded 5 5 (by decide) (by decide) v hFit

/-- The sample manifest of the demo and the KAT: cap `5000`, both kinds. -/
def zkSamplePolicy : Dcbor.Cbor :=
  .map [(.text kV, .uint 1), (.text kCap, .uint 5000),
        (.text kKinds, .array [.text kRefund, .text kWebhook]), (.text kSameCustomer, .uint 1)]

theorem zkSamplePolicy_accepted : acceptsCbor zkPolicyAut zkSamplePolicy = true := by decide

theorem zkSamplePolicy_fits : (linearizeCborFrom zkPolicyAut 0 zkSamplePolicy).length = 19 := by decide

/-- A cap at or above `2^24` is a class-`10` leaf: no map step accepts it. -/
theorem zkPolicy_rejects_huge_cap :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint zkPolicyCapBound),
             (.text kKinds, .array [.text kRefund]), (.text kSameCustomer, .uint 1)]) = false := by
  decide

/-- Without `same_customer` the map never reaches the accepting state. -/
theorem zkPolicy_rejects_missing_same_customer :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint 5000), (.text kKinds, .array [.text kRefund])]) = false := by
  decide

/-- A repeated kind is refused by the kinds-set automaton. -/
theorem zkPolicy_rejects_repeated_kind :
    acceptsCbor zkPolicyAut
      (.map [(.text kV, .uint 1), (.text kCap, .uint 5000),
             (.text kKinds, .array [.text kRefund, .text kRefund]), (.text kSameCustomer, .uint 1)]) = false := by
  decide

/-! ## 3. Hop 3: `□ ¬ exfiltrate` over every outbound window -/

def exfilOutTable (logOut : Nat) : EmitTable :=
  { name := "out", logRows := logOut, columns := [.preprocessedIndex "i", .pubCol "ob", .committed "m"] }

def exfilSecTable (logSec : Nat) : EmitTable :=
  { name := "sec", logRows := logSec
    columns := [.pubCol "sid", .pubCol "koff", .pubCol "slive", .committed "sb", .committed "m"] }

def exfilWinTable (logWin : Nat) : EmitTable :=
  { name := "win", logRows := logWin, columns := [.pubCol "wsid", .pubCol "wstart", .pubCol "wlive", .committed "m"] }

def exfilChkTable (logWin : Nat) : EmitTable :=
  { name := "chk", logRows := logWin
    columns := [.committed "live", .committed "sid", .committed "start", .committed "k",
                .committed "ov", .committed "sv", .committed "inv"] }

def exfilWindowCover : EmitLogUpPull :=
  { name := "window_cover", source := "chk", target := "win", selector := .col "live", multiplicity := "m"
    sourceTuple := [.col "sid", .col "start"], targetTuple := [.col "wsid", .col "wstart"] }

def exfilOutByte : EmitLogUpPull :=
  { name := "out_byte", source := "chk", target := "out", selector := .col "live", multiplicity := "m"
    sourceTuple := [.add [.col "start", .col "k"], .col "ov"], targetTuple := [.col "i", .col "ob"] }

def exfilSecretByte : EmitLogUpPull :=
  { name := "secret_byte", source := "chk", target := "sec", selector := .col "live", multiplicity := "m"
    sourceTuple := [.col "sid", .col "k", .const 1, .col "sv"]
    targetTuple := [.col "sid", .col "koff", .col "slive", .col "sb"] }

/-- Tables: `out` (public outbound bytes), `sec` (committed secret bytes at public
    `(sid, koff)` addresses; `slive = 1` on real bytes), `win` (the public enumeration of
    windows `(wsid, wstart)`), `chk` (one committed mismatch witness per covered window). -/
def compileZkStripeExfilDescriptor (logOut logSec logWin : Nat) : CanonicalDescriptor :=
  { tables := [exfilOutTable logOut, exfilSecTable logSec, exfilWinTable logWin, exfilChkTable logWin]
    polyGates := [
      mkBoolGate "wlive_bool" "win" "wlive",
      { name := "window_degree"
        table := "win"
        expr := .sub (.col "m") (.col "wlive") },
      mkBoolGate "chk_live_bool" "chk" "live",
      { name := "window_differs"
        table := "chk"
        expr := .mul [.col "live", .sub (.mul [.sub (.col "ov") (.col "sv"), .col "inv"]) (.const 1)] }
    ]
    logupPulls := [exfilWindowCover, exfilOutByte, exfilSecretByte]
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

/-- 512 outbound bytes, 256 guarded bytes (thirty-two 8-byte chunks), 8192 windows. -/
def zkstripeExfilDescriptor : CanonicalDescriptor :=
  compileZkStripeExfilDescriptor 9 8 13

/-- Reverse direction of a `Shape B` pull: a target row whose multiplicity is `1`, when every
    target multiplicity is `0` or `1`, is matched by an active source row. -/
theorem logupPullSat_target_row {d : CanonicalDescriptor} {pub : PublicAssign d} {w : WitnessAssign d}
    {p : EmitLogUpPull} {src tgt : EmitTable}
    (hSrc : d.tables.find? (fun t => t.name == p.source) = some src)
    (hTgt : d.tables.find? (fun t => t.name == p.target) = some tgt)
    (hTgtLt : (1 <<< tgt.logRows) < p61)
    (hSat : logupPullSat d pub w p = true)
    (hMulBool : ∀ j < 1 <<< tgt.logRows,
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) = Fp61.ofNat 1)
    (j : Nat) (hj : j < 1 <<< tgt.logRows)
    (hOne : evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) = Fp61.ofNat 1)
    (hNoExtra : p.extraSources = [] := by rfl) :
    ∃ r < 1 <<< src.logRows,
      evalEmitExpr (evalEmitColAt pub w src r) p.selector = Fp61.ofNat 1 ∧
      evalEmitTuple (evalEmitColAt pub w src r) p.sourceTuple =
        evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple := by
  rw [logupPullSat_eq_one hSrc hTgt hNoExtra] at hSat
  dsimp only at hSat
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hSat
  let selF (i : Nat) := evalEmitExpr (evalEmitColAt pub w src i) p.selector
  let tupS (i : Nat) := evalEmitTuple (evalEmitColAt pub w src i) p.sourceTuple
  let multT (k : Nat) := evalEmitExpr (evalEmitColAt pub w tgt k) (.col p.multiplicity)
  let tupT (k : Nat) := evalEmitTuple (evalEmitColAt pub w tgt k) p.targetTuple
  let srcEntries := (List.range (1 <<< src.logRows)).map fun i => (selF i, tupS i)
  let tgtEntries := (List.range (1 <<< tgt.logRows)).map fun k => (multT k, tupT k)
  have hSrcBool : ∀ i ∈ List.range (1 <<< src.logRows), selF i = Fp61.ofNat 0 ∨ selF i = Fp61.ofNat 1 := by
    intro i hi
    have hb := hSat.1 (selF i, tupS i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [Bool.or_eq_true, beq_iff_eq] using hb
  have hMemJ : (multT j, tupT j) ∈ srcEntries ++ tgtEntries :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hWeightEq : tupleWeightSum srcEntries (tupT j) = tupleWeightSum tgtEntries (tupT j) :=
    hSat.2 (multT j, tupT j) hMemJ
  have hTgtSum := tupleWeightSum_bool_map multT tupT (List.range (1 <<< tgt.logRows)) (tupT j)
    (fun k hk => hMulBool k (List.mem_range.mp hk))
  let filt := (List.range (1 <<< tgt.logRows)).filter (fun k => multT k == Fp61.ofNat 1 && tupT k == tupT j)
  have hCntPos : 1 ≤ filt.length := by
    have hm : j ∈ filt := List.mem_filter.mpr
      ⟨List.mem_range.mpr hj, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hOne, beq_self_eq_true _⟩⟩
    cases hf : filt with
    | nil => rw [hf] at hm; cases hm
    | cons _ _ => simp
  have hCntLe : filt.length ≤ 1 <<< tgt.logRows := by
    have hl := List.length_filter_le
      (fun k => multT k == Fp61.ofNat 1 && tupT k == tupT j) (List.range (1 <<< tgt.logRows))
    rwa [List.length_range] at hl
  have hSrcNz : tupleWeightSum srcEntries (tupT j) ≠ Fp61.ofNat 0 := by
    rw [hWeightEq, hTgtSum]
    intro hZero
    have := fp61_ofNat_inj_lt (by omega : filt.length < p61) (by decide : 0 < p61) hZero
    omega
  cases hFind : (List.range (1 <<< src.logRows)).find?
      (fun i => tupS i == tupT j && !(selF i == Fp61.ofNat 0)) with
  | some r =>
    have hMem := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
    have hPred := (List.find?_eq_some_iff_append.mp hFind).1
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hPred
    refine ⟨r, hMem, ?_, hPred.1⟩
    rcases hSrcBool r (List.mem_range.mpr hMem) with h0 | h1
    · exact absurd h0 hPred.2
    · exact h1
  | none =>
    exfalso
    apply hSrcNz
    apply tupleWeightSum_zero_of_no_match
    intro e he hEqT
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    have hNo := List.find?_eq_none.mp hFind i hi
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hNo
    exact Decidable.byContradiction fun hNe => hNo ⟨hEqT, hNe⟩

private theorem fp61_ne_of_sub_mul_eq_one {a b c : Fp61}
    (h : CommRingOps.mul (CommRingOps.sub a b) c = Fp61.ofNat 1) : a ≠ b := by
  intro hab
  subst hab
  rw [LawfulCommRing.sub_self, LawfulCommRing.zero_mul] at h
  exact absurd h (by decide)

/-- **`□ ¬ exfiltrate`.** For every window `w` the verifier enumerated (`wlive = 1`), there is a
    live byte `s` of the same secret and an outbound row `j = wstart + koff(s)` whose public byte
    differs from the committed secret byte. -/
theorem zkstripeExfil_sound (logOut logSec logWin : Nat) (hWin : 1 <<< logWin < p61)
    (pub wit : TableAssignment)
    (hSat : Sat (compileZkStripeExfilDescriptor logOut logSec logWin) pub wit)
    (w : Nat) (hw : w < 1 <<< logWin) (hLive : pub "win" "wlive" w = Fp61.ofNat 1) :
    ∃ j < 1 <<< logOut, ∃ s < 1 <<< logSec,
      pub "sec" "sid" s = pub "win" "wsid" w ∧
      pub "sec" "slive" s = Fp61.ofNat 1 ∧
      Fp61.ofNat j = CommRingOps.add (pub "win" "wstart" w) (pub "sec" "koff" s) ∧
      pub "out" "ob" j ≠ wit "sec" "sb" s := by
  obtain ⟨hGates, hPulls, _, _⟩ := hSat
  -- `wlive_bool` and `window_degree`: every window multiplicity equals its 0/1 `wlive`.
  have hWBool : ((List.range (1 <<< logWin)).all fun r =>
      CommRingOps.mul (pub "win" "wlive" r)
        (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "win" "wlive" r)) CommRingOps.one)
        == Fp61.ofNat 0) = true := hGates _ List.mem_cons_self
  have hDeg : ((List.range (1 <<< logWin)).all fun r =>
      CommRingOps.sub (wit "win" "m" r) (pub "win" "wlive" r) == Fp61.ofNat 0) = true :=
    hGates _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hDiff : ((List.range (1 <<< logWin)).all fun r =>
      CommRingOps.mul (wit "chk" "live" r)
        (CommRingOps.mul
          (CommRingOps.sub
            (CommRingOps.mul (CommRingOps.sub (wit "chk" "ov" r) (wit "chk" "sv" r))
              (CommRingOps.mul (wit "chk" "inv" r) CommRingOps.one))
            (Fp61.ofNat 1))
          CommRingOps.one) == Fp61.ofNat 0) = true :=
    hGates _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hM : ∀ r < 1 <<< logWin, wit "win" "m" r = pub "win" "wlive" r := fun r hr =>
    LawfulCommRing.eq_of_sub_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp hDeg r (List.mem_range.mpr hr)))
  have hMulBool : ∀ r < 1 <<< logWin,
      wit "win" "m" r = Fp61.ofNat 0 ∨ wit "win" "m" r = Fp61.ofNat 1 := by
    intro r hr
    rw [hM r hr]
    exact fp61_bool_of_mul_sub_one (beq_iff_eq.mp (List.all_eq_true.mp hWBool r (List.mem_range.mpr hr)))
  -- `window_cover`: the live window is matched by a live check row.
  obtain ⟨r, hr, hSel, hTupCover⟩ := logupPullSat_target_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin)
    (p := exfilWindowCover)
    (src := exfilChkTable logWin)
    (tgt := exfilWinTable logWin)
    rfl rfl hWin (hPulls _ List.mem_cons_self) hMulBool w hw ((hM w hw).trans hLive)
  have hLiveR : wit "chk" "live" r = Fp61.ofNat 1 := hSel
  have hCover : [wit "chk" "sid" r, wit "chk" "start" r] = [pub "win" "wsid" w, pub "win" "wstart" w] :=
    hTupCover
  -- `window_differs` at the check row.
  have hDr := beq_iff_eq.mp (List.all_eq_true.mp hDiff r (List.mem_range.mpr hr))
  rw [hLiveR] at hDr
  rcases fp61_mul2_eq_zero hDr with h1 | hSub
  · exact absurd h1 (by decide)
  have hProd := LawfulCommRing.eq_of_sub_eq_zero hSub
  rw [LawfulCommRing.mul_one] at hProd
  have hNe := fp61_ne_of_sub_mul_eq_one hProd
  -- `out_byte` and `secret_byte` at the check row.
  obtain ⟨j, hj, hTupOut, _⟩ := logupPullSat_sound_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin)
    (p := exfilOutByte)
    (src := exfilChkTable logWin)
    (tgt := exfilOutTable logOut)
    rfl rfl hWin (hPulls _ (List.mem_cons_of_mem _ List.mem_cons_self)) r hr hSel
  obtain ⟨s, hs, hTupSec, _⟩ := logupPullSat_sound_row
    (d := compileZkStripeExfilDescriptor logOut logSec logWin)
    (p := exfilSecretByte)
    (src := exfilChkTable logWin)
    (tgt := exfilSecTable logSec)
    rfl rfl hWin (hPulls _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) r hr hSel
  have hOut : [Fp61.ofNat j, pub "out" "ob" j] =
      [CommRingOps.add (wit "chk" "start" r) (CommRingOps.add (wit "chk" "k" r) CommRingOps.zero),
       wit "chk" "ov" r] := hTupOut
  have hSec : [pub "sec" "sid" s, pub "sec" "koff" s, pub "sec" "slive" s, wit "sec" "sb" s] =
      [wit "chk" "sid" r, wit "chk" "k" r, Fp61.ofNat 1, wit "chk" "sv" r] := hTupSec
  simp only [List.cons.injEq, and_true] at hCover hOut hSec
  obtain ⟨hSid, hStart⟩ := hCover
  obtain ⟨hJ, hOb⟩ := hOut
  obtain ⟨hSs, hKoff, hSl, hSb⟩ := hSec
  refine ⟨j, hj, s, hs, hSs.trans hSid, hSl, ?_, ?_⟩
  · rw [hJ, LawfulCommRing.add_zero, hStart, hKoff]
  · rw [hOb, hSb]
    exact hNe

/-- The exfiltration descriptor with the non-omission pin `window_degree` dropped. -/
def mutantNoWindowDegreeExfil : CanonicalDescriptor :=
  let d := compileZkStripeExfilDescriptor 1 0 1
  { d with polyGates := d.polyGates.filter (fun g => g.name != "window_degree") }

/-- Outbound body `[7, 7]`, secret `[7]`: both windows `(0, 0)` and `(0, 1)` contain the secret. -/
def exfilLeakPub : TableAssignment := fun tbl col r =>
  if tbl == "out" && col == "ob" then Fp61.ofNat 7
  else if tbl == "sec" && col == "slive" then Fp61.ofNat 1
  else if tbl == "win" && col == "wstart" then Fp61.ofNat r
  else if tbl == "win" && col == "wlive" then Fp61.ofNat 1
  else Fp61.ofNat 0

/-- `#tooth` (`tooth_exfil_without_window_degree_leaks`): without `window_degree` the prover
    leaves every window uncovered (`m = 0`, no check rows) and a body carrying the secret
    verbatim is accepted. The real descriptor rejects every witness whose committed secret byte is
    the real one. -/
#tooth tooth_exfil_without_window_degree_leaks :
    let leakWit : TableAssignment := fun tbl col _ =>
      if tbl == "sec" && col == "sb" then Fp61.ofNat 7 else Fp61.ofNat 0
    checkSatBool mutantNoWindowDegreeExfil exfilLeakPub leakWit = true ∧
    (∀ anyWit : TableAssignment, anyWit "sec" "sb" 0 = Fp61.ofNat 7 →
      ¬ Sat (compileZkStripeExfilDescriptor 1 0 1) exfilLeakPub anyWit) := by
  refine ⟨by decide +kernel, fun anyWit hSb hSat => ?_⟩
  obtain ⟨j, hj, s, hs, _, _, hJ, hNe⟩ :=
    zkstripeExfil_sound 1 0 1 (by decide) exfilLeakPub anyWit hSat 0 (by decide) rfl
  have hs0 : s = 0 := by simp at hs; omega
  subst hs0
  have hJ0 : j = 0 := by
    have h : Fp61.ofNat j = Fp61.ofNat 0 := by
      rw [hJ]
      show CommRingOps.add (Fp61.ofNat 0) (Fp61.ofNat 0) = Fp61.ofNat 0
      exact LawfulCommRing.add_zero _
    exact fp61_ofNat_inj_lt (by unfold p61; simp at hj; omega) (by decide) h
  subst hJ0
  exact hNe (hSb.symm ▸ rfl)

/-- An honest run: body `[7, 9]`, secret `[8]`; both windows differ at offset `0`
    (`inv = (7 - 8)⁻¹ = p - 1`, `(9 - 8)⁻¹ = 1`). -/
theorem exfil_honest_sample_sat :
    let pub : TableAssignment := fun tbl col r =>
      if tbl == "out" && col == "ob" then Fp61.ofNat (if r == 0 then 7 else 9)
      else if tbl == "sec" && col == "slive" then Fp61.ofNat 1
      else if tbl == "win" && col == "wstart" then Fp61.ofNat r
      else if tbl == "win" && col == "wlive" then Fp61.ofNat 1
      else Fp61.ofNat 0
    let wit : TableAssignment := fun tbl col r =>
      if tbl == "sec" && col == "sb" then Fp61.ofNat 8
      else if tbl == "sec" && col == "m" then Fp61.ofNat 2
      else if tbl == "win" && col == "m" then Fp61.ofNat 1
      else if tbl == "out" && col == "m" then Fp61.ofNat 1
      else if tbl == "chk" && col == "live" then Fp61.ofNat 1
      else if tbl == "chk" && col == "start" then Fp61.ofNat r
      else if tbl == "chk" && col == "ov" then Fp61.ofNat (if r == 0 then 7 else 9)
      else if tbl == "chk" && col == "sv" then Fp61.ofNat 8
      else if tbl == "chk" && col == "inv" then Fp61.ofNat (if r == 0 then p61 - 1 else 1)
      else Fp61.ofNat 0
    checkSatBool (compileZkStripeExfilDescriptor 1 0 1) pub wit = true := by
  decide +kernel

/-! ## 4. Emission list and known-answer vectors -/

def zkstripeDescriptors : List (String × CanonicalDescriptor) := [
  ("zkstripe_json", zkstripeJsonDescriptor),
  ("zkstripe_policy", zkstripePolicyDescriptor),
  ("zkstripe_exfil", zkstripeExfilDescriptor)
]

private def optNat : Option Nat → String
  | some n => toString n
  | none => "-"

def zkstripeKatLines : List String :=
  let ops := linearizeCborFrom zkPolicyAut 0 zkSamplePolicy
  let outs := (evalStepOps zkPolicyAut ops []).getD []
  ["# Lean-computed known-answer vectors (written by `lake exe dsig-emit`; do not edit)."] ++
  zkstripeDescriptors.map (fun (name, d) =>
    let (bytes, pin) := descriptorCborBytesAndPin d
    s!"pin {name} {bytes.size} {pin}") ++
  (List.range 256).map (fun b => s!"byteclass {b} {zkstripeByteClass b}") ++
  [s!"policy_cbor {byteListToHexLower (Dcbor.enc zkSamplePolicy)}"] ++
  (ops.zipIdx.map fun (op, i) =>
    s!"policy_op {i} {op.tag} {op.sym} {optNat op.in1} {optNat op.in2} {optNat op.in3} {outs[i]?.getD 0}") ++
  [s!"policy_accepts {if acceptsCbor zkPolicyAut zkSamplePolicy then 1 else 0}"]

end Dsig.ZkStripe
