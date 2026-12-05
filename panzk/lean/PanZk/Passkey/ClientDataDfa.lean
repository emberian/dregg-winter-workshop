import PanZk.Passkey.ClientDataDfaSound
import Dsig.Automata.Compositional

/-! # The clientDataJSON automaton as a `FinDfa`

`cdjDfa` numbers the states of `PanZk.Passkey.ClientDataDfa.St` by `enc`; the language and its
restrictions are described in `PanZk.Passkey.ClientDataDfaMachine`. `cdjDfa_sound` is the
headline: an accepted padded clientDataJSON that passes limited verification passes
`clientDataOk`. -/

namespace PanZk.Passkey.ClientDataDfa

open Dsig.Automata (FinDfa finDfaAccepts finDfaRunFrom)

set_option autoImplicit false

/-! ## The automaton -/

def cdjDfaOf (track : Bool) : FinDfa where
  numStates := numSt
  alphabetSize := 256
  init := enc (.seg ⟨0, by decide⟩)
  acc := fun q => q == enc .done || q == enc .pad
  step := fun q a => enc (stepS track (dec q) (UInt8.ofNat a))

/-- **The clientDataJSON automaton.** -/
def cdjDfa : FinDfa := cdjDfaOf true

/-- The longest clientDataJSON the deployed trace holds: `cdj_dfa.dsig.cbor` is `cdjDescriptor 9`, the
automaton on `2^9` symbols, the clientDataJSON followed by zeros. Real macOS, iOS, Android and
cross-origin assertions run 260 to 450 bytes. -/
def cdjMaxLen : Nat := 512

/-- The same automaton without the reserved-key matching: top-level keys after the fourth member
go straight to the string lexer. Only the teeth use it. -/
def weakDfa : FinDfa := cdjDfaOf false

theorem cdjDfaOf_wf (track : Bool) : (cdjDfaOf track).WF :=
  ⟨enc_lt (.seg ⟨0, by decide⟩), fun _ _ _ _ => enc_lt _⟩

theorem cdjDfa_wf : cdjDfa.WF := cdjDfaOf_wf true

/-- The automaton on numbered states follows `stepS` on `St`. -/
theorem runFrom_enc (track : Bool) (s : St) (bs : List UInt8) :
    finDfaRunFrom (cdjDfaOf track) (enc s) (bs.map UInt8.toNat) = enc (runS track s bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, finDfaRunFrom, runS, List.foldl_cons]
    have : (cdjDfaOf track).step (enc s) b.toNat = enc (stepS track s b) := by
      simp only [cdjDfaOf, dec_enc, UInt8.ofNat_toNat]
    rw [this, ih]
    rfl

/-! ## Padding -/

theorem afterStr_ne_pad (c : SC) : afterStr c ≠ .pad := by cases c <;> simp [afterStr]

theorem step_pad {q : St} {b : UInt8} (h : stepS true q b = .pad) : b = 0 := by
  cases q <;> simp only [stepS, strStep, trieStep, segStep, numStep, litStep, afterStep,
    valStart] at h
  all_goals (repeat' split at h)
  all_goals first | cases h | exact absurd h (afterStr_ne_pad _) | simp_all
  all_goals (rename_i hb; simpa using hb)


theorem segStep_zero : ∀ i : Fin 67, segStep i 0 = .dead := by decide +kernel
theorem trieStep_zero : ∀ i : Fin 38, trieStep i 0 = .dead := by decide +kernel

/-- Only `done` and `pad` read a `0x00` byte without dying. -/
theorem step_zero {q : St} (hd : q ≠ .done) (hp : q ≠ .pad) : stepS true q 0 = .dead := by
  cases q with
  | seg i => exact segStep_zero i
  | trie i => exact trieStep_zero i
  | done => exact absurd rfl hd
  | pad => exact absurd rfl hp
  | str c l => cases l <;> rfl
  | num v n => cases v <;> cases n <;> rfl
  | lit v l => cases v <;> cases l <;> rfl
  | after v => cases v <;> rfl
  | valExp v => cases v <;> rfl
  | _ => rfl


theorem runS_zeros {q : St} (n : Nat)
    (h : runS true q (List.replicate n 0) = .done ∨ runS true q (List.replicate n 0) = .pad) :
    q = .done ∨ q = .pad := by
  induction n generalizing q with
  | zero => exact h
  | succ n ih =>
    by_cases hd : q = .done
    · exact .inl hd
    by_cases hp : q = .pad
    · exact .inr hp
    rw [List.replicate_succ, runS_cons, step_zero hd hp, runS_dead] at h
    rcases h with h | h <;> cases h

theorem enc_inj {s t : St} (h : enc s = enc t) : s = t := by
  rw [← dec_enc s, ← dec_enc t, h]

/-! ## Soundness -/

/-- **Soundness of the clientDataJSON automaton.** If the automaton accepts the clientDataJSON
padded with zero bytes, the clientDataJSON passes limited verification (§5.8.1.2) for the challenge
and the origin, its last byte is not `0x00`, and the origin is a list of code points, then it
passes `clientDataOk`: both readings of §7.2 hold.

The last two hypotheses are not about the automaton. A text and the same text followed by
`0x00` are the same padded word, and the second is not JSON; the glue that knows the length checks
the last byte. A number above `U+10FFFF` in the origin is written by `ccdChar` as a `\u` escape
of other bits, so the JSON reading of the bytes `limitedVerify` fixes is not the origin; the origin
is public, so its verifier checks it. The teeth at the end of this file show both failures. -/
theorem cdjDfa_sound (cdj challenge : List UInt8) (origin : List Nat) (n : Nat)
    (hacc : finDfaAccepts cdjDfa (cdj.map UInt8.toNat ++ List.replicate n 0) = true)
    (hlast : cdj.getLast? ≠ some 0) (horigin : ∀ c ∈ origin, c ≤ 0x10FFFF)
    (hlim : limitedVerify cdj challenge origin = true) :
    clientDataOk cdj challenge origin = true := by
  have e : cdj.map UInt8.toNat ++ List.replicate n 0 =
      (cdj ++ List.replicate n (0 : UInt8)).map UInt8.toNat := by simp
  unfold finDfaAccepts at hacc
  rw [e] at hacc
  change (cdjDfaOf true).acc
    (finDfaRunFrom (cdjDfaOf true) (enc (.seg ⟨0, by decide⟩)) _) = true at hacc
  rw [runFrom_enc, runS_append] at hacc
  have hacc' : runS true (runS true (.seg ⟨0, by decide⟩) cdj) (List.replicate n 0) = .done ∨
      runS true (runS true (.seg ⟨0, by decide⟩) cdj) (List.replicate n 0) = .pad := by
    simp only [cdjDfaOf, Bool.or_eq_true, beq_iff_eq] at hacc
    exact hacc.imp enc_inj enc_inj
  rcases runS_zeros n hacc' with hd | hp
  · exact clientDataOk_of_reach cdj challenge origin horigin hd hlim
  · exfalso
    cases hc : cdj.reverse with
    | nil =>
      rw [List.reverse_eq_nil_iff] at hc; subst hc; cases hp
    | cons b xs =>
      have hcdj : cdj = xs.reverse ++ [b] := by
        rw [← List.reverse_reverse cdj, hc]; simp
      rw [hcdj, runS_append] at hp
      have hb := step_pad hp
      apply hlast
      rw [hcdj, hb]; simp

/-! ## Known answers -/

/-- The automaton on a clientDataJSON padded with `n` zero bytes. -/
def acceptsPadded (A : FinDfa) (cdj : List UInt8) (n : Nat) : Bool :=
  finDfaAccepts A (cdj.map UInt8.toNat ++ List.replicate n 0)

private def chal : List UInt8 := ascii "test-challenge-bytes"
private def exampleOrigin : List Nat := codePoints (ascii "https://example.com")

/-- The four members of §5.8.1.1, as Firefox and Safari emit them. -/
private def l3 : List UInt8 := limitedExpected chal exampleOrigin

private def firefox : List UInt8 := l3 ++ ascii "}"
private def chrome : List UInt8 :=
  l3 ++ ascii (",\"other_keys_can_be_added_here\":\"do not compare clientDataJSON against a " ++
    "template. See https://goo.gl/yabPex\"}")
private def android : List UInt8 := l3 ++ ascii ",\"androidPackageName\":\"com.example.app\"}"
private def tokenBinding : List UInt8 := l3 ++ ascii ",\"tokenBinding\":{\"status\":\"supported\"}}"
/-- An origin with non-ASCII characters (`ü` and `😀`) through `CCDToString`. -/
private def idnOrigin : List Nat :=
  codePoints (ascii "https://b") ++ [0xFC] ++ codePoints (ascii "cher.") ++ [0x1F600] ++
    codePoints (ascii ".example")
private def idn : List UInt8 := limitedExpected chal idnOrigin ++ ascii "}"
/-- An origin with a quote, a backslash and a control character, which `CCDToString` escapes. -/
private def oddOrigin : List Nat := codePoints (ascii "https://a\"b\\c") ++ [0x01]
private def odd : List UInt8 := limitedExpected chal oddOrigin ++ ascii "}"

#guard firefox.length ≤ cdjMaxLen && chrome.length ≤ cdjMaxLen
#guard acceptsPadded cdjDfa firefox (cdjMaxLen - firefox.length)
#guard acceptsPadded cdjDfa chrome (cdjMaxLen - chrome.length)
#guard acceptsPadded cdjDfa android (cdjMaxLen - android.length)
#guard acceptsPadded cdjDfa tokenBinding (cdjMaxLen - tokenBinding.length)
#guard acceptsPadded cdjDfa idn (cdjMaxLen - idn.length)
#guard acceptsPadded cdjDfa odd (cdjMaxLen - odd.length)
#guard acceptsPadded cdjDfa firefox 0
#guard clientDataOk firefox chal exampleOrigin && clientDataOk chrome chal exampleOrigin &&
  clientDataOk android chal exampleOrigin && clientDataOk tokenBinding chal exampleOrigin &&
  clientDataOk idn chal idnOrigin && clientDataOk odd chal oddOrigin
-- whitespace, numbers, literals and an escape-bearing key in the tail
#guard acceptsPadded cdjDfa (l3 ++ ascii ", \"n\" : -0.5e+3 ,\"a\":[1, true,null ,\"x\"], \"x\\u0041\":{} }\n") 7
#guard clientDataOk (l3 ++ ascii ", \"n\" : -0.5e+3 ,\"a\":[1, true,null ,\"x\"], \"x\\u0041\":{} }\n") chal exampleOrigin

/-! ## Teeth

Each text below passes `limitedVerify` and fails `clientDataOk`. -/

private def dupOrigin : List UInt8 := l3 ++ ascii ",\"origin\":\"https://evil.com\"}"
private def escOrigin : List UInt8 := l3 ++ ascii ",\"\\u006frigin\":\"https://evil.com\"}"
private def escPartial : List UInt8 := l3 ++ ascii ",\"orig\\u0069n\":\"https://evil.com\"}"
private def topOrigin : List UInt8 := l3 ++ ascii ",\"topOrigin\":\"https://evil.com\"}"
private def dupType : List UInt8 := l3 ++ ascii ",\"type\":\"webauthn.create\"}"
private def badTail : List UInt8 := l3 ++ ascii ",\"x\":}"
private def ctrlTail : List UInt8 := l3 ++ ascii ",\"x\":\"a" ++ [0x0A] ++ ascii "\"}"
private def overlongTail : List UInt8 := l3 ++ ascii ",\"x\":\"" ++ [0xC0, 0xAF] ++ ascii "\"}"
private def surrogateTail : List UInt8 := l3 ++ ascii ",\"x\":\"" ++ [0xED, 0xA0, 0x80] ++ ascii "\"}"

#guard [dupOrigin, escOrigin, escPartial, topOrigin, dupType, badTail, ctrlTail, overlongTail,
  surrogateTail].all fun t => limitedVerify t chal exampleOrigin && !clientDataOk t chal exampleOrigin

-- (a) a second `origin` member: the weakened automaton accepts it, the real one does not
#guard acceptsPadded weakDfa dupOrigin 10 && !acceptsPadded cdjDfa dupOrigin 10
#guard acceptsPadded weakDfa topOrigin 10 && !acceptsPadded cdjDfa topOrigin 10
#guard acceptsPadded weakDfa dupType 10 && !acceptsPadded cdjDfa dupType 10
-- (b) the key `origin` spelled with an escape
#guard acceptsPadded weakDfa escOrigin 10 && !acceptsPadded cdjDfa escOrigin 10
#guard acceptsPadded weakDfa escPartial 10 && !acceptsPadded cdjDfa escPartial 10
-- (c) a malformed tail
#guard !acceptsPadded weakDfa badTail 10 && !acceptsPadded cdjDfa badTail 10
-- (d) a raw control byte, an overlong `/`, an encoded surrogate inside a tail string
#guard !acceptsPadded weakDfa ctrlTail 10 && !acceptsPadded cdjDfa ctrlTail 10
#guard !acceptsPadded weakDfa overlongTail 10 && !acceptsPadded cdjDfa overlongTail 10
#guard !acceptsPadded weakDfa surrogateTail 10 && !acceptsPadded cdjDfa surrogateTail 10

/-! The two side conditions of `cdjDfa_sound` that the automaton cannot see. -/

-- The last byte of the clientDataJSON is not `0x00`: padding and a trailing `0x00` of the text
-- are the same word.
#guard acceptsPadded cdjDfa (firefox ++ [0]) 0 && !clientDataOk (firefox ++ [0]) chal exampleOrigin
-- Every origin code point is at most `U+10FFFF`: `ccdChar` writes a larger one as a `\u` escape of
-- other bits, which the JSON reading decodes to a different unit.
#guard limitedVerify (limitedExpected chal [0x110000] ++ ascii "}") chal [0x110000] &&
  acceptsPadded cdjDfa (limitedExpected chal [0x110000] ++ ascii "}") 0 &&
  !clientDataOk (limitedExpected chal [0x110000] ++ ascii "}") chal [0x110000]

end PanZk.Passkey.ClientDataDfa
