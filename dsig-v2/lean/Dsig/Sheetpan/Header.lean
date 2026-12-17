import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.Header`: a child's statement header, linked to the digest the gate selects

A cycle key verifies each child against the compact statement its child
verifier absorbs: the bytes `SFP1 ‖ digest ‖ pins` (an 8-byte tag, the
50-byte key digest, eight bytes per pin) as little-endian words, then the
six-word root. The digest is the one the key's counter gate selects for the
child's slot (`PanZk.Zkvm.CycleStep.select`: the registered digest of the
child's kind), and the pins are the child's statement words as its unified
segment holds them. `template` is what ties the header to both
(`dynamic_header::record`, piece-local segment `0` the counter segment,
`1` the child's unified segment, `2` its header segment, one word a lane):

* header words `1 … 6` are the selected digest's words `0 … 5`, and the
  digest tail, header word `n + 14`, is its word 6 (`digest`);
* header word `n + 15 + i` is the child's pin `i` (`pins`), in links of at
  most 250 pairs;
* header word 0 is the tag; word 7 is pin 0 shifted up 16 bits over the
  digest tail; word `7 + i`, `0 < i < n`, is pin `i` shifted up 16 bits
  over the top 16 bits of pin `i - 1`; word `7 + n` is the top 16 bits of
  pin `n - 1` (`rows`). So the 50-byte digest's last two bytes share word 7
  with the first six bytes of pin zero, as in the byte string.

Words `n + 8 … n + 13` are the root, which the caller writes and absorbs.
Parameters `[chosen, n, laneVars, pinWord]`: the counter word of the
selected digest, the number of pins, the header segment's lane variables
(its variables less six) and the unified segment's first pin word.
`Dsig.Sheetpan.HeaderSound` states what a satisfying table holds.
-/

namespace Dsig.Sheetpan.Header

open Dsig.Sheetpan Dsig.Sheetpan.Gen

set_option autoImplicit false

def P (i : Nat) : Ex := .param (.lit i)

def chosen : Ex := P 0
def n : Ex := P 1
def laneVars : Ex := P 2
def pinWord : Ex := P 3

/-- Header word of the digest tail: after the packed statement (`n + 8`
    words) and the root (six). -/
def tail : Ex := n + 14
/-- Header word of raw pin 0. -/
def raw : Ex := n + 15

/-- `SFP1` followed by four zero bytes, little-endian. -/
def tag : Nat := 0x31504653

/-- `pinAt`: the unified-segment word of child statement word `i`. -/
def pin (i : Ex) : Ex := pinWord + i / 5 * 8 + i % 5

/-- The selected digest's words into the header. -/
def digest : TLink :=
  { srcSeg := 0, srcBase := chosen, dstSeg := 2, copy := false,
    pairs := .app (.range 6 (.one (.var 0, .var 0 + 1))) (.one (6, tail)) }

/-- Pin links carry at most this many pairs. -/
def chunk : Nat := 250

/-- Pins `chunk k … chunk k + chunk - 1` into the raw pin words. -/
def pinPiece : TLink :=
  { srcSeg := 1, dstSeg := 2, dstBase := raw, copy := false,
    pairs := .range (.min (.lit chunk) (n - .lit chunk * .var 0))
      (.one (pin (.lit chunk * .var 1 + .var 0), .lit chunk * .var 1 + .var 0)) }

def pins : Many TItem := .range ((n + .lit (chunk - 1)) / .lit chunk) (.one (.link pinPiece))

/-- `ShiftOp::Sll(16).pack()` and `ShiftOp::Srl(48).pack()`. -/
def sll16 : Nat := 1 + 16 * 256
def srl48 : Nat := 2 + 48 * 256

/-- The row's own word. -/
def me : TWTerm := { word := 0 }
/-- The word `d` lanes on, under shift code `op`. -/
def at_ (d : Ex) (op : Nat) : TWTerm := { word := 0, op := .lit op, lane := .shift d 0 }

/-- The digest tail, pin `i` shifted up, the top of pin `i - 1`, read from
    header word `7 + i`. -/
def tailT : TWTerm := at_ (n + 7) 0
def lo : TWTerm := at_ (n + 8) sll16
def hi : TWTerm := at_ (n + 7) srl48

def lin (ts : List TWTerm) (c : Ex := 0) : TWLin := { terms := ts.foldr (fun t m => .app (.one t) m) .nil, const := c }

/-- The terms of each row in the order `StructWordLin::canonicalize` puts
    them, so the registered rows are those `push_xor` registered: word 0 the
    tag, word 7 the digest tail and pin 0 shifted up, words `8 … 6 + n` pin
    `i` shifted up over the top of pin `i - 1`, word `7 + n` the top of the
    last pin. -/
def tagRow : TWRow := { start := 0, count := 1, c := lin [me] (.lit tag) }
def firstRow : TWRow := { start := 7, count := 1, c := lin [me, tailT, lo] }
def middleRow : TWRow := { start := 8, count := n - 1, c := lin [me, lo, hi] }
def lastRow : TWRow := { start := 7 + n, count := 1, c := lin [me, hi] }

def rows : Many TWRow :=
  .app (.one tagRow) (.app (.one firstRow) (.app (.when (.lt 1 n) (.one middleRow)) (.one lastRow)))

def region : TWRegion := { seg := 2, laneVars := laneVars, wordVars := 0, rows := rows }

def template : Tmpl := .app (.one (.link digest)) (.app pins (.one (.word region)))

end Dsig.Sheetpan.Header
