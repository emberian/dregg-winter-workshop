import PanZk.Solana.Blake3Arx

/-!
# A BLAKE3 tree node as one compression instance

A parent node of BLAKE3's chunk tree compresses its two children's chaining values under the
key `iv`, counter 0, length 64 and the parent flag (`Blake3.parentOutput`). `nodeInst` is that
compression as an instance of `Blake3Arx.prog` whose ports are chaining values: the eight words of
each child and the node's output words, with the key, the zero counter, the length and the flags
read from words the circuit holds once and every node shares.

* `node_sound`: a satisfied node instance's 16 output words carry
  `compress iv (l ++ r) 0 64 flags` of the chaining values its child words carry.
* `node_chain`: with the parent flag, its first eight output words carry the node's chaining value
  `(parentOutput l r).chain`, the words a node above reads as a child.
* `node_root`: with the parent and root flags, its output words carry the root's first output
  block `(parentOutput l r).root 0`.

A chunk's blocks are plain instances (`Blake3Arx.inst_sound`) chained through their first eight
output words.
-/

namespace PanZk.Solana.Blake3Arx

open PanZk.Solana.Blake3

set_option autoImplicit false

/-- The message words of a node: the left child's chaining-value words, then the right child's. -/
def nodeMsg (l r : Fin 8 → Nat) (i : Fin 16) : Nat :=
  if h : i.val < 8 then l ⟨i.val, h⟩ else r ⟨i.val - 8, by omega⟩

/-- The parameter words of a node: the counter's two words are `zeroW`, then the length and flags. -/
def nodeParam (zeroW len64 flag : Nat) (k : Fin 4) : Nat := #v[zeroW, zeroW, len64, flag][k]

/-- A tree node over the children's chaining-value words `l` and `r`, with output words
`out .. out + 15`: the key words `key`, the zero word, the length word and the flag word are
shared constants of the circuit. -/
def nodeInst (key l r : Fin 8 → Nat) (zeroW len64 flag out : Nat) : List Nat × List Nat :=
  inst key (nodeMsg l r) (nodeParam zeroW len64 flag) out

/-- **A satisfied tree node.** If the key words carry `iv`, the child words carry the chaining
values `lv` and `rv`, and the constants carry 0, 64 and `flags`, the output words carry
`compress iv (lv ++ rv) 0 64 flags`. -/
theorem node_sound (w : Nat → BitVec 64) (key l r : Fin 8 → Nat) (zeroW len64 flag out : Nat)
    (h : InstSat w (nodeInst key l r zeroW len64 flag out)) (lv rv : W8) (flags : UInt32)
    (hkey : ∀ i : Fin 8, UInt32.ofBitVec ((w (key i)).setWidth 32) = iv[i])
    (hl : ∀ i : Fin 8, UInt32.ofBitVec ((w (l i)).setWidth 32) = lv[i])
    (hr : ∀ i : Fin 8, UInt32.ofBitVec ((w (r i)).setWidth 32) = rv[i])
    (h0 : UInt32.ofBitVec ((w zeroW).setWidth 32) = 0)
    (h64 : UInt32.ofBitVec ((w len64).setWidth 32) = 64)
    (hf : UInt32.ofBitVec ((w flag).setWidth 32) = flags) :
    ∀ i : Fin 16, UInt32.ofBitVec ((w (out + i.val)).setWidth 32) =
      (compress iv (lv ++ rv) 0 64 flags)[i] := by
  have hm : ∀ i : Fin 16, UInt32.ofBitVec ((w (nodeMsg l r i)).setWidth 32) = (lv ++ rv)[i] := by
    intro i
    by_cases c : i.val < 8
    · simp only [nodeMsg, c, ↓reduceDIte, hl]
      show lv[i.val] = (lv ++ rv)[i.val]
      rw [Vector.getElem_append_left c]
    · simp only [nodeMsg, c, ↓reduceDIte, hr]
      show rv[i.val - 8] = (lv ++ rv)[i.val]
      rw [Vector.getElem_append_right (by omega)]
      omega
  exact inst_sound w key (nodeMsg l r) (nodeParam zeroW len64 flag) out h iv (lv ++ rv) 0 64 flags
    hkey hm h0 h0 h64 hf

/-- **A parent node's chaining value.** With the parent flag, the first eight output words carry
`(parentOutput lv rv).chain`. -/
theorem node_chain (w : Nat → BitVec 64) (key l r : Fin 8 → Nat) (zeroW len64 flag out : Nat)
    (h : InstSat w (nodeInst key l r zeroW len64 flag out)) (lv rv : W8)
    (hkey : ∀ i : Fin 8, UInt32.ofBitVec ((w (key i)).setWidth 32) = iv[i])
    (hl : ∀ i : Fin 8, UInt32.ofBitVec ((w (l i)).setWidth 32) = lv[i])
    (hr : ∀ i : Fin 8, UInt32.ofBitVec ((w (r i)).setWidth 32) = rv[i])
    (h0 : UInt32.ofBitVec ((w zeroW).setWidth 32) = 0)
    (h64 : UInt32.ofBitVec ((w len64).setWidth 32) = 64)
    (hf : UInt32.ofBitVec ((w flag).setWidth 32) = parentFlag) :
    ∀ i : Fin 8, UInt32.ofBitVec ((w (out + i.val)).setWidth 32) = (parentOutput lv rv).chain[i] := by
  intro i
  have e := node_sound w key l r zeroW len64 flag out h lv rv parentFlag hkey hl hr h0 h64 hf
    ⟨i.val, by omega⟩
  rw [e]
  simp [Output.chain, parentOutput, first8]

/-- **The root node's output.** With the parent and root flags, the output words carry the first
block of the extendable output, `(parentOutput lv rv).root 0`. -/
theorem node_root (w : Nat → BitVec 64) (key l r : Fin 8 → Nat) (zeroW len64 flag out : Nat)
    (h : InstSat w (nodeInst key l r zeroW len64 flag out)) (lv rv : W8)
    (hkey : ∀ i : Fin 8, UInt32.ofBitVec ((w (key i)).setWidth 32) = iv[i])
    (hl : ∀ i : Fin 8, UInt32.ofBitVec ((w (l i)).setWidth 32) = lv[i])
    (hr : ∀ i : Fin 8, UInt32.ofBitVec ((w (r i)).setWidth 32) = rv[i])
    (h0 : UInt32.ofBitVec ((w zeroW).setWidth 32) = 0)
    (h64 : UInt32.ofBitVec ((w len64).setWidth 32) = 64)
    (hf : UInt32.ofBitVec ((w flag).setWidth 32) = parentFlag ||| rootFlag) :
    ∀ i : Fin 16, UInt32.ofBitVec ((w (out + i.val)).setWidth 32) = ((parentOutput lv rv).root 0)[i] :=
  node_sound w key l r zeroW len64 flag out h lv rv (parentFlag ||| rootFlag) hkey hl hr h0 h64 hf

end PanZk.Solana.Blake3Arx
