-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierMachine
import PanZk.ZkLean.SlbcEscrow
import PanZk.ZkLean.ExportFiles

/-! `agile-kat-emit OUTDIR`: writes `agile_kat.txt`, what the verifier machine (`PanZk.ZkLean.AgileVerifierMachine`) computes, for the
machine of `panzk_zkvm::agile_verifier` to reproduce. A line is one s-expression:

* `(alu o a b r)`: `alu64 o a b = r`;
* `(eval NAME TAPES REGS TERM r)`, `(check NAME TAPES REGS FORMULA t|f)`, `(go NAME TAPES REGS CODE t|f (r0 r1 …))`: under `toy`, at the
  tapes `((…) (…) …)` and the registers `(…)`, the most recent first. `go` gives the registers after, sixteen of them;
* `(chal NAME seed PROOF (s0 s1 …) (c0 c1 …))`: `fsState` and `fsChal`, after each of five messages;
* `(accepts NAME CODE VK rounds (pre post ctx) IN OUT seed PROOF t|f)`: `accepts`, `VK` the key's tape. A change of layout has no `ctx`;
* `(root NAME TERM STATE r)`: a term on the state's words, on every tape;
* `(value NAME CLASS VALUE)`: a named value.

Words are in hexadecimal, indices in decimal; a `Bits` is `b` and its digits, the least first. -/

open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.VaultFloor (Bits)

namespace AgileKat

/-! ## A reading of the symbols that is easy to write twice -/

/-- A block is hashed to 255 bits. The high half is added into the low one, so that every bit of a block is in the low half. -/
def toyHash (a b : Nat) : Nat :=
  let t := (a * 0x5851f42d4c957f2d14057b7ef767814f27bb2ee687b0b0fd2545f4914f6cdd1d + b * 0x369dea0f31a53f85da942042e4dd58b59e3779b97f4a7c15d6e8feb86659fd93 +
    0x3c6ef372fe94f82b) % 2 ^ 256
  (t + t / 2 ^ 128) % 2 ^ 255

def toy : Interp where
  H := toyHash
  alu := alu64
  sg k m r s := if (k + 3 * m + 5 * r) % 2 ^ 64 = s % 2 ^ 64 then 1 else 0
  ex k tp := if tp 5 0 = 42 + k then 1 else 0

/-- The signature `toy` takes. -/
def sign (k d r : Nat) : Nat := (k + 3 * d + 5 * r) % 2 ^ 64

/-! ## Writing -/

def paren (l : List String) : String := "(" ++ " ".intercalate l ++ ")"
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def words (l : List Nat) : String := paren (l.map hex)
def tapesS (l : List (List Nat)) : String := paren (l.map words)
def boolS (b : Bool) : String := if b then "t" else "f"

def digits : Bits → String
  | .nil => ""
  | .b0 r => "0" ++ digits r
  | .b1 r => "1" ++ digits r
def bitsS (b : Bits) : String := "b" ++ digits b

def tmS : Tm → String
  | .lit b => paren ["lit", bitsS b]
  | .reg r => paren ["reg", toString r]
  | .rd t i => paren ["rd", tmS t, tmS i]
  | .hash a b => paren ["hash", tmS a, tmS b]
  | .add a b => paren ["add", tmS a, tmS b]
  | .mul a b => paren ["mul", tmS a, tmS b]
  | .op o a b => paren ["op", bitsS o, tmS a, tmS b]
  | .sig k m r s => paren ["sig", tmS k, tmS m, tmS r, tmS s]
  | .ext k => paren ["ext", toString k]

def fmS : Fm → String
  | .tt => "(tt)"
  | .eq a b => paren ["eq", tmS a, tmS b]
  | .and f g => paren ["and", fmS f, fmS g]
  | .or f g => paren ["or", fmS f, fmS g]

def codeS : Code → String
  | .set e => paren ["set", tmS e]
  | .assert f => paren ["assert", fmS f]
  | .seq c d => paren ["seq", codeS c, codeS d]
  | .loop n c => paren ["loop", bitsS n, codeS c]

def tmsL : Tms → List String
  | .nil => []
  | .cons t r => tmS t :: tmsL r
def portsL : Ports → List String
  | .nil => []
  | .cons k c r => paren [toString k, bitsS c] :: portsL r
def lblsL : Lbls → List String
  | .nil => []
  | .cons k c r => paren [toString k, codeS c] :: lblsL r

def identityS (i : Identity) : String := paren [paren (portsL i.ports), toString i.exit, paren (lblsL i.permitted)]
def implS (i : Impl) : String :=
  paren [codeS i.code, paren (tmsL i.vk), toString i.rounds, bitsS i.bound, tmS i.com, paren (tmsL i.view), fmS i.inv, paren (lblsL i.labels)]
def migS (m : Mig) : String := paren [codeS m.code, paren (tmsL m.vk), toString m.rounds, bitsS m.bound]

/-! ## Terms -/

def bits (n : Nat) : Bits :=
  if h : n = 0 then .nil else if n % 2 = 1 then .b1 (bits (n / 2)) else .b0 (bits (n / 2))
termination_by n
decreasing_by all_goals omega

def n (k : Nat) : Tm := .lit (bits k)
/-- Word `i` of tape `t`. -/
def at_ (t i : Nat) : Tm := .rd (n t) (n i)

/-! ## The 64-bit unit -/

def aluPairs : List (Nat × Nat) :=
  let m := 2 ^ 64 - 1
  let x := 0xdeadbeefcafebabe
  let y := 0x0123456789abcdef
  [(0, 0), (0, 1), (1, 0), (1, 1), (m, m), (m, 1), (1, m), (0, m), (m, 0), (2 ^ 63, 2), (2, 2 ^ 63), (2 ^ 63, 2 ^ 63), (2 ^ 63, 2 ^ 63 - 1),
   (2 ^ 63 - 1, 2 ^ 63), (2 ^ 32, 2 ^ 32), (2 ^ 32 - 1, 2 ^ 32 + 1), (x, y), (y, x), (x, x), (x, 0), (x, 1), (x, 4), (x, 31), (x, 32), (x, 63),
   (x, 64), (x, 65), (x, 127), (x, 128), (m, 63), (m, 64), (1, 63), (1, 64), (2 ^ 64 + 5, 7), (7, 2 ^ 64 + 5), (2 ^ 255 + 9, 2 ^ 200 + 3),
   (2 ^ 64, 2 ^ 64), (2 ^ 256 - 1, 2 ^ 256 - 1)]

def aluLines : List String :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255].flatMap fun o => aluPairs.map fun (a, b) =>
    paren ["alu", toString o, hex a, hex b, hex (alu64 o a b)]

/-! ## Terms, formulas and code -/

def tp0 : List (List Nat) :=
  [[1000, 1001, 1002], [2000, 2001], [3000, 3001, 3002], [4000, 4001, 4002], [5000, 5001], [42, 6001, 6002, 6003], [7000], [8000, 8001]]
def st0 : List Nat := [11, 22, 33]

/-- The tapes and registers of a list, as the machine's functions. -/
def fnT (tp : List (List Nat)) : Nat → Nat → Nat := fun t => tapeOf (tp.getD t [])

def big : Nat := 2 ^ 256 - 1

def evals : List (String × Tm) :=
  [("lit_zero", n 0), ("lit_one", n 1), ("lit_least_bit_first", n 6), ("lit_a_zero_on_top", .lit (.b1 (.b0 (.b0 .nil)))),
   ("lit_only_zeros", .lit (.b0 (.b0 .nil))), ("lit_word", n (2 ^ 64 - 1)), ("lit_past_a_word", n (2 ^ 64)), ("lit_cell", n big),
   ("lit_past_a_cell", n (2 ^ 256)),
   ("reg_most_recent", .reg 0), ("reg_second", .reg 1), ("reg_last", .reg 2), ("reg_past", .reg 3), ("reg_far_past", .reg 900),
   ("rd_tape_then_word", at_ 1 0), ("rd_word_then_tape", at_ 0 1), ("rd_last_word", at_ 5 3), ("rd_past_the_tape", at_ 1 2),
   ("rd_past_the_tapes", at_ 8 0), ("rd_word_2_64", at_ 0 (2 ^ 64)), ("rd_tape_2_64", at_ (2 ^ 64) 0), ("rd_word_2_128", at_ 0 (2 ^ 128 + 1)),
   ("rd_at_a_register", .rd (n 5) (.op (bits 1) (.reg 1) (n 20))), ("rd_through_a_word", .rd (.rd (n 1) (n 7)) (.op (bits 6) (.reg 0) (n 1))),
   ("hash_in_order", .hash (n 3) (n 5)), ("hash_other_order", .hash (n 5) (n 3)), ("hash_wide", .hash (n (2 ^ 126 + 2 ^ 70)) (n (2 ^ 125 + 9))),
   ("hash_of_hash", .hash (.hash (n 1) (n 2)) (n 3)), ("hash_other_nesting", .hash (n 1) (.hash (n 2) (n 3))),
   ("add_does_not_wrap_at_64", .add (n (2 ^ 64 - 1)) (n 1)), ("add_carries_to_the_top", .add (n (2 ^ 192 - 1)) (n 1)),
   ("add_fills_the_cell", .add (n (2 ^ 255)) (n (2 ^ 255 - 1))), ("add_past_the_cell", .add (n (2 ^ 255)) (n (2 ^ 255))),
   ("add_zero_to_the_largest", .add (n big) (n 0)), ("add_one_to_the_largest", .add (n big) (n 1)),
   ("mul_does_not_wrap_at_64", .mul (n (2 ^ 64 - 1)) (n (2 ^ 64 - 1))), ("mul_of_halves", .mul (n (2 ^ 128 - 1)) (n (2 ^ 128 - 1))),
   ("mul_past_the_cell", .mul (n (2 ^ 128)) (n (2 ^ 128))), ("mul_uneven", .mul (n (2 ^ 64 - 1)) (n (2 ^ 192 - 1))),
   ("mul_mixed_limbs", .mul (n (2 ^ 100 + 2 ^ 65 + 12345)) (n (2 ^ 150 + 2 ^ 90 + 67891))),
   ("mul_to_the_top", .mul (n (2 ^ 255)) (n 1)), ("mul_over_the_top", .mul (n (2 ^ 255)) (n 2)), ("mul_by_zero", .mul (n big) (n 0)),
   ("mul_carry_out_of_the_top", .mul (n (2 ^ 192 + 2 ^ 64 - 1)) (n (2 ^ 64 - 1))),
   ("op_subtracts_the_second", .op (bits 1) (n 9) (n 4)), ("op_wraps", .op (bits 0) (n (2 ^ 64 - 1)) (n 2)),
   ("op_high_word", .op (bits 3) (n (2 ^ 63 + 7)) (n (2 ^ 63 + 9))), ("op_carryless_high", .op (bits 11) (n (2 ^ 63 + 7)) (n (2 ^ 63 + 9))),
   ("op_of_wide_cells", .op (bits 5) (n (2 ^ 200 + 12)) (n (2 ^ 100 + 10))), ("op_shift_by_64", .op (bits 8) (n 5) (n 64)),
   ("op_rotate_by_0", .op (bits 12) (n (2 ^ 63 + 1)) (n 0)), ("op_unknown", .op (bits 77) (n 5) (n 6)),
   ("sig_taken", .sig (n 7) (n 100) (n 13) (n (sign 7 100 13))), ("sig_key_and_message_swapped", .sig (n 100) (n 7) (n 13) (n (sign 7 100 13))),
   ("sig_halves_swapped", .sig (n 7) (n 100) (n (sign 7 100 13)) (n 13)), ("sig_another_message", .sig (n 7) (n 101) (n 13) (n (sign 7 100 13))),
   ("ext_accepts", .ext 0), ("ext_other", .ext 1),
   ("all_of_it", .add (.mul (.reg 1) (.hash (at_ 2 1) (.reg 0))) (.op (bits 9) (at_ 3 2) (.sig (.reg 0) (.reg 1) (.reg 2) (n (sign 11 22 33)))))]

def checks : List (String × Fm) :=
  let t := Fm.eq (n 4) (.add (n 1) (n 3))
  let f := Fm.eq (n 4) (n 5)
  [("tt", .tt), ("eq", t), ("eq_not", f), ("eq_low_limb_alike", .eq (n 7) (n (2 ^ 64 + 7))), ("eq_top_limb_apart", .eq (n (2 ^ 255 + 7)) (n (2 ^ 254 + 7))),
   ("eq_two_strings_of_one_value", .eq (.lit (.b1 .nil)) (.lit (.b1 (.b0 .nil)))),
   ("and_tt", .and t t), ("and_tf", .and t f), ("and_ft", .and f t), ("and_ff", .and f f),
   ("or_tt", .or t t), ("or_tf", .or t f), ("or_ft", .or f t), ("or_ff", .or f f),
   ("and_of_or", .and (.or f t) (.or t f)), ("or_of_and", .or (.and t f) (.and f t)), ("eq_of_registers", .eq (.add (.reg 0) (.reg 1)) (.reg 2))]

def three : Code :=
  .seq (.set (.add (.reg 2) (n 1))) (.seq (.set (.mul (.reg 2) (n 2))) (.set (.add (.reg 2) (.reg 0))))

def gos : List (String × Code) :=
  [("set_pushes", .set (n 5)), ("set_reads_the_old_registers", .seq (.set (.add (.reg 0) (n 1))) (.set (.add (.reg 1) (.reg 0)))),
   ("assert_holds", .assert (.eq (.reg 0) (n 11))), ("assert_fails", .assert (.eq (.reg 0) (n 12))),
   ("a_failed_assertion_stays", .seq (.assert (.eq (n 0) (n 1))) (.seq (.set (n 9)) (.assert .tt))),
   ("a_later_assertion_fails", .seq (.set (n 9)) (.seq (.assert (.eq (.reg 0) (n 9))) (.assert (.eq (.reg 1) (n 9))))),
   ("seq_nested_left", .seq (.seq (.set (n 1)) (.set (n 2))) (.set (.add (.reg 0) (.reg 1)))),
   ("loop_never", .loop (bits 0) (.seq (.set (n 1)) (.assert (.eq (n 0) (n 1))))),
   ("loop_only_zeros", .loop (.b0 (.b0 .nil)) (.set (n 1))),
   ("loop_once", .loop (bits 1) three), ("loop_three_registers", .loop (bits 4) three),
   ("loop_then_read", .seq (.loop (bits 2) three) (.set (.add (.mul (.reg 0) (n 10000)) (.add (.mul (.reg 1) (n 100)) (.reg 3))))),
   ("loop_six_is_not_three", .loop (bits 6) (.set (.add (.reg 0) (n 1)))),
   ("loop_fails_in_its_last_turn", .loop (bits 3) (.seq (.set (.add (.reg 0) (n 1))) (.assert (.or (.eq (.reg 0) (n 12)) (.eq (.reg 0) (n 13)))))),
   ("loop_fails_in_its_first_turn", .loop (bits 3) (.seq (.set (.add (.reg 0) (n 1))) (.assert (.or (.eq (.reg 0) (n 13)) (.eq (.reg 0) (n 14)))))),
   ("loop_in_a_loop", .loop (bits 2) (.seq (.loop (bits 3) (.set (.add (.reg 0) (.reg 1)))) (.set (.mul (.reg 0) (n 2))))),
   ("loop_over_a_tape", .seq (.set (n 0)) (.loop (bits 3) (.seq (.set (.rd (n 5) (.reg 0))) (.set (.add (.reg 1) (n 1)))))),
   ("fold_body", .seq (.set (n 0)) (.seq (.set (n 0)) (.seq (.set (n 0)) (.loop (bits 2) foldBody))))]

def termLines : List String :=
  let tp := fnT tp0
  let st := tapeOf st0
  let pre := fun (k nm : String) => [k, nm, tapesS tp0, words st0]
  evals.map (fun (nm, t) => paren (pre "eval" nm ++ [tmS t, hex (t.eval toy tp st)]))
    ++ checks.map (fun (nm, f) => paren (pre "check" nm ++ [fmS f, boolS (f.check toy tp st)]))
    ++ gos.map (fun (nm, c) =>
      let r := c.go toy tp st
      paren (pre "go" nm ++ [codeS c, boolS r.1, words ((List.range 16).map r.2)]))

/-! ## Challenges -/

def chals : List (String × Nat × List (List Nat)) :=
  [("no_message", 7, []), ("one_empty", 7, [[]]), ("two_empty", 7, [[], []]), ("another_seed", 8, []), ("a_zero_word", 7, [[0]]),
   ("two_zero_words", 7, [[0, 0]]), ("one_word", 7, [[1]]), ("a_prefix", 7, [[1, 2]]), ("and_what_it_is_a_prefix_of", 7, [[1, 2, 3]]),
   ("cut_elsewhere", 7, [[1], [2, 3]]), ("cut_elsewhere_again", 7, [[1, 2], [3]]), ("words_in_order", 7, [[2, 1]]),
   ("messages_in_order", 7, [[2, 3], [1]]), ("a_length_as_a_word", 7, [[1, 1]]), ("wide", 2 ^ 200 + 3, [[2 ^ 255 + 1, 2 ^ 100], [], [5], [6, 7, 8, 9], [10], [11]])]

def chalLines : List String :=
  chals.map fun (nm, seed, p) => paren ["chal", nm, hex seed, tapesS p, words ((List.range 5).map (fsState toy seed p)), words ((List.range 5).map (fsChal toy seed p))]

/-! ## Proofs -/

/-- A step offered to a verifier. -/
structure Case where
  name : String
  code : Code
  vk : List Nat := []
  rounds : Nat := 0
  pre : Nat := 0
  post : Nat := 0
  ctx : Option Nat := none
  inn : List Nat := []
  out : List Nat := []
  seed : Nat := 7
  proof : List (List Nat) := []

def Case.head (c : Case) : List Nat := [c.pre, c.post] ++ c.ctx.toList

def Case.line (c : Case) : String :=
  paren ["accepts", c.name, codeS c.code, words c.vk, toString c.rounds, words c.head, words c.inn, words c.out, hex c.seed, tapesS c.proof,
    boolS (accepts toy c.code (tapeOf c.vk) c.rounds (tapeOf c.head) (tapeOf c.inn) (tapeOf c.out) c.seed c.proof)]

/-- A term on a state: every tape reads it. -/
def onState (t : Tm) (s : List Nat) : Nat := t.eval toy (fun _ => tapeOf s) zerosC

def digestOf (ctx pre post : Nat) (inn out : List Nat) : Nat :=
  stepDigest.eval toy (tapesC zerosC (tapeOf [pre, post, ctx]) (tapeOf inn) (tapeOf out) zerosC (fun _ => zerosC)) zerosC

/-- How a verifier of the wallet is offered a step: its layout and what follows the opening. -/
structure Way where
  name : String
  impl : Impl
  /-- The state of two balances and a key. -/
  lay : Nat → Nat → Nat → List Nat
  rest : List (List Nat) := []

def ways : List Way :=
  [⟨"direct", directImpl, fun a b k => [a, b, k], []⟩, ⟨"tree", treeImpl, fun a b k => [k, a, b], []⟩, ⟨"fold", foldImpl, fun a b k => [k, a, b], [[], []]⟩]

/-- The context of the steps. -/
def context : Nat := 41

/-- A step from `(a, b, k)` to `(a', b', k')`. `lie` changes the message after everything else is made from it; `signed` gives the signature
over a digest. -/
def Way.step (w : Way) (nm : String) (s s' : Nat × Nat × Nat) (inn out : List Nat) (signed : Nat → Nat × Nat := fun _ => (0, 0))
    (lie : List Nat → List Nat := id) (post : Nat → Nat := id) : Case :=
  let (a, b, k) := s
  let (a', b', k') := s'
  let r := onState w.impl.com (w.lay a b k)
  let r' := post (onState w.impl.com (w.lay a' b' k'))
  let (x, y) := signed (digestOf context r r' inn out)
  { name := s!"{w.name}_{nm}", code := w.impl.code, rounds := w.impl.rounds, pre := r, post := r', ctx := some context, inn, out,
    proof := lie [a, b, k, a', b', k', x, y] :: w.rest }

def Way.cases (w : Way) : List Case :=
  let s := (100, 200, 77)
  let by_ (k : Nat) : Nat → Nat × Nat := fun d => (13, sign k d 13)
  let bump (i : Nat) (l : List Nat) := l.set i (l.getD i 0 + 1)
  [w.step "everything_leaves_signed" s (0, 0, 77) [] [100, 200] (by_ 77),
   w.step "a_deposit_nobody_signs" s (105, 207, 77) [5, 7] [],
   w.step "in_and_out_signed" s (95, 207, 77) [5, 7] [10, 0] (by_ 77),
   w.step "a_new_key_signed" s (100, 200, 78) [] [] (by_ 77),
   w.step "the_third_port_is_signed_too" s (99, 200, 77) [0, 0, 6] [1, 0, 8] (by_ 77),
   w.step "nothing_happens" s s [] [],
   w.step "wide_balances" (2 ^ 120 + 1, 2 ^ 70, 2 ^ 126 + 77) (2 ^ 120 + 2 ^ 64 + 1, 2 ^ 70, 2 ^ 126 + 77) [2 ^ 64] [],
   -- Refused, each for one reason.
   w.step "bad_opening_of_the_old_root" s (105, 207, 77) [5, 7] [] (lie := bump 0) (post := fun _ => onState w.impl.com (w.lay 106 207 77)) |> fun c =>
     { c with proof := c.proof.map fun m => if m.isEmpty then m else m.set 3 106 },
   w.step "bad_opening_of_the_new_root" s (105, 207, 77) [5, 7] [] (post := (· + 1)),
   w.step "bad_key_in_the_opening" s (105, 207, 77) [5, 7] [] (lie := fun m => (m.set 2 78).set 5 78),
   w.step "bad_first_asset_up_by_one" s (106, 207, 77) [5, 7] [],
   w.step "bad_first_asset_down_by_one" s (104, 207, 77) [5, 7] [],
   w.step "bad_second_asset_by_one" s (105, 208, 77) [5, 7] [],
   w.step "bad_one_asset_for_the_other" s (106, 206, 77) [5, 7] [],
   w.step "bad_second_asset_leaves_unsigned" s (100, 199, 77) [] [0, 1],
   w.step "bad_first_asset_leaves_unsigned" s (99, 200, 77) [] [1, 0],
   w.step "bad_new_key_unsigned" s (100, 200, 78) [] [],
   w.step "bad_new_key_signed_by_itself" s (100, 200, 78) [] [] (by_ 78),
   w.step "bad_signature_of_another_digest" s (99, 200, 77) [] [1, 0] (fun d => by_ 77 (d + 1)),
   w.step "bad_signature_of_another_outflow" s (98, 200, 77) [] [2, 0]
     (fun _ => by_ 77 (digestOf context (onState w.impl.com (w.lay 100 200 77)) (onState w.impl.com (w.lay 98 200 77)) [] [1, 0])),
   w.step "bad_third_port_not_signed" s (99, 200, 77) [0, 0, 6] [1, 0, 8]
     (fun _ => by_ 77 (digestOf context (onState w.impl.com (w.lay 100 200 77)) (onState w.impl.com (w.lay 99 200 77)) [] [1, 0])),
   { w.step "bad_signed_in_the_context_before" s (99, 200, 77) [] [1, 0] (by_ 77) with ctx := some (context + 1) },
   { w.step "bad_signed_in_the_context_after" s (99, 200, 77) [] [1, 0] (by_ 77) with ctx := some (context - 1) },
   { w.step "bad_a_new_key_in_another_context" s (100, 200, 78) [] [] (by_ 77) with ctx := some (context + 1) },
   { w.step "bad_signed_and_offered_with_no_context" s (99, 200, 77) [] [1, 0] (by_ 77) with ctx := none },
   { w.step "a_deposit_in_any_context" s (105, 207, 77) [5, 7] [] with ctx := some (2 ^ 200) },
   { w.step "bad_no_message" s s [] [] with proof := [] }]

/-- The first seed from `seed` on under which the first two challenges after `m` and `second` are below `2 ^ 127`: then what `fold`
compares fits a cell. -/
def seedFor (m second : List Nat) (seed : Nat) : Nat :=
  ((List.range 200).map (seed + ·)).find? (fun s => fsChal toy s [m, second] 0 < 2 ^ 127 && fsChal toy s [m, second] 1 < 2 ^ 127) |>.getD 0

/-- What `fold` compares when both equations fail: `(l₀ - r₀) c₁ = (r₁ - l₁) c₀` for the first challenge `c₀` and the second `c₁`. The
messages are made first and what comes in, which they do not hold, from the challenges: the two bad challenges the bound of `fold` counts.
Whoever gives the program other challenges, or in another order, refuses it. -/
def foldLucky (seed : Nat) (second third : List Nat) : Case :=
  let d := 2 ^ 127
  let m := [100, 200, 77, 100, 200 + d, 77, 0, 0]
  let p := [m, second, third]
  let seed := seedFor m second seed
  { name := "", code := foldCode, rounds := 2, pre := onState treeCom [77, 100, 200], post := onState treeCom [77, 100, 200 + d],
    inn := [fsChal toy seed p 0, d - fsChal toy seed p 1], seed, proof := p }

def foldCases : List Case :=
  let c := foldLucky 7 [] []
  [{ c with name := "fold_bad_challenges_are_taken" },
   { foldLucky 9 [4, 5] [6] with name := "fold_bad_challenges_are_taken_with_words_in_every_message" },
   { c with name := "fold_combination_fails_under_another_seed", seed := c.seed + 1 },
   { c with name := "fold_combination_fails_after_another_second_message", proof := c.proof.set 1 [0] },
   { c with name := "fold_combination_ignores_the_last_message", proof := c.proof.set 2 [1, 2] },
   { c with name := "fold_combination_ignores_messages_past_the_last", proof := c.proof ++ [[1, 2]] },
   { c with name := "fold_missing_messages_are_empty", proof := c.proof.take 1 },
   { c with name := "fold_combination_fails_off_by_one", inn := [c.inn.getD 0 0 + 1, c.inn.getD 1 0] },
   { c with name := "fold_combination_fails_with_the_flows_swapped", inn := c.inn.reverse }]

def migCases : List Case :=
  let s := [100, 200, 77]
  let a := onState chainCom s
  let b := onState treeCom [77, 100, 200]
  let mk := fun (nm : String) (g : Mig) (pre post : Nat) (proof : List (List Nat)) =>
    ({ name := nm, code := g.code, rounds := g.rounds, pre, post, proof } : Case)
  [mk "to_tree" toTree a b [s], mk "to_tree_bad_word" toTree a b [[100, 201, 77]], mk "to_tree_bad_new_root" toTree a (b + 1) [s],
   mk "to_tree_bad_old_root" toTree (a + 1) b [s], mk "to_tree_words_in_the_new_layout" toTree a b [[77, 100, 200]], mk "to_tree_backwards" toTree b a [s],
   mk "to_chain" toChain b a [s], mk "to_chain_bad_word" toChain b a [[101, 200, 77]], mk "to_chain_bad_new_root" toChain b (a + 1) [s],
   mk "to_chain_backwards" toChain a b [s], mk "stay" stay a a [], mk "stay_moved" stay a b [], mk "stay_moved_by_a_high_bit" stay a (a + 2 ^ 200) []]

/-- Programs of two rounds that name one word of a tape: a tape in another place is a failure with its name. -/
def tapeCases : List Case :=
  let p := [[10, 11], [20], [30, 31, 32]]
  let c := fsChal toy 7 p
  let one := fun (nm : String) (t i v : Nat) =>
    ({ name := s!"tape_{nm}", code := .assert (.eq (at_ t i) (n v)), vk := [901, 902], rounds := 2, pre := 903, post := 904, ctx := some 909, inn := [905, 906],
       out := [907, 908], proof := p } : Case)
  [one "0_key" 0 0 901, one "0_key_second_word" 0 1 902, one "1_old_root" 1 0 903, one "1_new_root" 1 1 904, one "1_context" 1 2 909, one "1_nothing_past_the_context" 1 3 0,
   { one "1_no_context" 1 2 0 with ctx := none },
   one "2_in" 2 0 905, one "2_in_second_port" 2 1 906, one "3_out" 3 0 907, one "3_out_second_port" 3 1 908,
   one "4_last_challenge" 4 0 (c 1), one "4_first_challenge" 4 1 (c 0), one "4_no_third_challenge" 4 2 0, one "bad_4_first_challenge_first" 4 0 (c 0),
   one "bad_4_a_challenge_is_not_the_transcript" 4 0 (fsState toy 7 p 1),
   one "bad_4_the_next_challenge_is_not_from_the_last" 4 0 (absorb toy (c 0) [20] % 2 ^ 128),
   one "5_last_message" 5 0 30, one "5_last_message_third_word" 5 2 32, one "5_past_the_message" 5 3 0, one "6_second_message" 6 0 20,
   one "7_first_message" 7 1 11, one "8_no_message" 8 0 0, one "bad_5_first_message_first" 5 0 10,
   { one "one_round_drops_the_third_message" 5 0 20 with rounds := 1 }, { one "one_round_first_message" 6 0 10 with rounds := 1 },
   { one "one_round_one_challenge" 4 0 (c 0) with rounds := 1 }, { one "one_round_no_second_challenge" 4 1 0 with rounds := 1 },
   { one "no_round_no_challenge" 4 0 0 with rounds := 0 }, { one "no_round_first_message" 5 1 11 with rounds := 0 }]

def attestedCode : Code := .assert (.eq (.ext 7) (n 1))

def extCases : List Case :=
  [{ name := "ext_taken", code := attestedCode, proof := [[49]] }, { name := "ext_refused", code := attestedCode, proof := [[42]] }]

def cases : List Case := ways.flatMap Way.cases ++ foldCases ++ migCases ++ tapeCases ++ extCases

/-! ## Named values -/

def rootLines : List String :=
  let line := fun (nm : String) (t : Tm) (s : List Nat) => paren ["root", nm, tmS t, words s, hex (onState t s)]
  [line "chain" chainCom [100, 200, 77], line "tree" treeCom [77, 100, 200], line "of_zeros" chainCom [], line "reads_no_register" (.add (.reg 0) (at_ 9 1)) [3, 4]]

/-- The implementation by an external verifier labelled with `direct`, and the identity that permits it. -/
def attested : Impl := ⟨attestedCode, .cons (.lit (.b0 .nil)) .nil, 0, .nil, chainCom, chainView, .tt, .cons 7 directCode .nil⟩
def attestedIdentity : Identity := ⟨walletPorts, 1, .cons 7 directCode (.cons 0 foldCode .nil)⟩

def valueLines : List String :=
  let v := fun (nm cls s : String) => paren ["value", nm, cls, s]
  [v "walletPorts" "ports" (paren (portsL walletPorts)), v "wallet" "identity" (identityS wallet), v "chainCom" "tm" (tmS chainCom),
   v "treeCom" "tm" (tmS treeCom), v "chainView" "tms" (paren (tmsL chainView)), v "treeView" "tms" (paren (tmsL treeView)),
   v "stepDigest" "tm" (tmS stepDigest), v "directCode" "code" (codeS directCode), v "treeCode" "code" (codeS treeCode),
   v "foldBody" "code" (codeS foldBody), v "foldCode" "code" (codeS foldCode), v "directImpl" "impl" (implS directImpl),
   v "treeImpl" "impl" (implS treeImpl), v "foldImpl" "impl" (implS foldImpl), v "toTree" "mig" (migS toTree), v "toChain" "mig" (migS toChain),
   v "stay" "mig" (migS stay), v "attestedIdentity" "identity" (identityS attestedIdentity), v "attested" "impl" (implS attested)]

def run (args : List String) : IO UInt32 := do
  let [dir] := args | throw (IO.userError "usage: agile-kat-emit OUTDIR")
  -- A name says whether its step is taken.
  for c in cases do
    let taken := c.line.endsWith " t)"
    let bad := (c.name.splitOn "bad_").length > 1 && !c.name.startsWith "fold_bad_challenges" || c.name.startsWith "fold_combination_fails" ||
      ["to_tree_words_in_the_new_layout", "to_tree_backwards", "to_chain_backwards", "stay_moved", "stay_moved_by_a_high_bit", "ext_refused"].contains c.name
    if taken == bad then throw (IO.userError s!"{c.name}: accepts is {taken}")
  -- A transcript is wider than its challenge, and what is above the challenge is in the next one.
  for (nm, seed, p) in chals do
    let next := fun s => absorb toy s (p.getD 1 []) % 2 ^ 128
    if fsState toy seed p 0 == fsChal toy seed p 0 || next (fsState toy seed p 0) == next (fsChal toy seed p 0) then
      throw (IO.userError s!"{nm}: a transcript cut to its challenge is not told from it")
  let parts := [("alu", aluLines), ("term", termLines), ("chal", chalLines), ("accepts", cases.map Case.line), ("root", rootLines), ("value", valueLines)]
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/agile_kat.txt" ("\n".intercalate (parts.flatMap (·.2)) ++ "\n")
  IO.println (", ".intercalate (parts.map fun (k, l) => s!"{k} {l.length}"))
  return 0

end AgileKat

open Lean PanZk.ZkLean.LeanExport PanZk.ZkLean.ExportFiles in
/-- Export the private proof against the same public declarations as zklean_slbc_upgrade.
The receiver rebuilds its goal from the decoded SLBC and the finder. -/
private def writeExitProof (dir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let ns := `PanZk.ZkLean.SlbcEscrow
  let lenv ← importModules #[{ module := ns }] {} (trustLevel := 1024)
  let iface := [``Eq, ``rfl, ``congrArg, ``And, ``Exists, ``True, ``Nat,
    ``PanZk.ZkLean.VaultFloor.num, ``PanZk.ZkLean.SlbcUpgradeFloor.SlbcAdmits]
  let priv := privNames lenv [ns, `PanZk.ZkLean.VkRefinement]
  let base ← ok "export SLBC interface" (exportTerm lenv iface priv (.const ``True []) (.const ``True.intro []) 6000)
  let (goal, pf) ← instanceOf lenv ns "exit" #[]
  let text ← proofsExport lenv base priv (ns ++ `Export) #[("exit", goal, pf)]
  IO.FS.writeFile (dir / "exit.export") text

open PanZk.ZkLean.SlbcEscrow in
/-- Write exactly the bytes checked in SlbcEscrow.emitted. -/
private def escrow (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  for (name, k) in [("routed", routed), ("ports", ports)] do
    IO.FS.writeBinFile (dir / (name ++ ".slbc")) (slbc k)
    IO.FS.writeBinFile (dir / (name ++ ".slrn")) (slrn k)
  IO.FS.writeBinFile (dir / "rewrite.passes") passes
  IO.FS.writeBinFile (dir / "inbox.slbc") Inbox.bytes
  writeExitProof dir
  return 0

def main : List String → IO UInt32
  | ["--slbc-escrow", dir] => escrow dir
  | args => AgileKat.run args
