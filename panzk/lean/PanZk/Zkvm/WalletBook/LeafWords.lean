-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Commit

/-!
# The two Keccak inputs in `releaseProg`

Each is a padded block of 17 lanes followed by eight zero capacity lanes.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book (Word Dg)

set_option autoImplicit false

def seedWords (seed : List Word) : List Word :=
  seed ++ [1#64] ++ List.replicate 7 0#64 ++ [0x8000000000000000#64] ++ List.replicate 8 0#64

def leafBlock (g : Dg) (lane : Word) (h key : Dg) : List Word :=
  [0x2f32762f72747170#64, 0x61656c2d746f6c73#64,
   (g.a <<< 8) ^^^ 0x7170000000000066#64, 0x6c732f31762f7274#64,
   0x746f#64 ^^^ (g.b <<< 16), (g.b >>> 48) ^^^ (g.c <<< 16), (g.c >>> 48) ^^^ (lane <<< 16),
   (lane >>> 48) ^^^ (h.a <<< 48), (h.a >>> 16) ^^^ (h.b <<< 48), (h.b >>> 16) ^^^ (h.c <<< 48),
   (h.c >>> 16) ^^^ (h.d <<< 48), (h.d >>> 16) ^^^ (key.a <<< 48), (key.a >>> 16) ^^^ (key.b <<< 48),
   (key.b >>> 16) ^^^ (key.c <<< 48), (key.c >>> 16) ^^^ (key.d <<< 48),
   (key.d >>> 16) ^^^ 0x0001000000000000#64, 0x8000000000000000#64]

def leafWords (g : Dg) (lane : Word) (h key : Dg) : List Word :=
  leafBlock g lane h key ++ List.replicate 8 0#64

end PanZk.Zkvm.WalletBook
