/-!
# `Dsig.Sidecar.QuadCircuit` — layered quadratic circuits over a prime field

The circuits the prime-field sidecar prover (`dsig-v2/crates/dsig-circle-p256`, a layered
quadratic GKR over a committed input vector) runs. The field is `Fin q`; `q` is a parameter.

## Shape

Values live at *heights* `0 .. D`. Height `0` is the committed input vector; height `h + 1` is
computed from height `h` by `layers[h]`. In the numbering of the GKR prover (`j = D - h`) layer
`D` is the input and layer `0` the output.

* Wire `w` at height `h + 1` is `Σ coeff * V_h[left] * V_h[right]` over the terms
  `layers[h].wires[w]`; a wire with no terms (or past the end of the list) is `0`.
* `layers[h].checks` are zero checks over height `h`: each is a list of terms whose sum must be `0`.
* Slot `0` of the input is the constant one, and wire `0` of every height is the one again: its
  terms are exactly `[(0, 0, 1)]`, so `V_{h+1}[0] = V_h[0] * V_h[0]`.
* `linkRange = (start, count)`: input slots `start .. start + count - 1` are bits that a MAC ties
  to a proof of the binary-field prover; `pubBits` are the input slots the verifier pins to public
  values when the circuit is proved on its own.

`Holds c input` is `input 0 = 1` and every zero check vanishes; `WF` is what the loader relies
on (index ranges, one wires). `replicate n c` lays `n` copies side by side and `replicate_holds`
shows that the batch holds exactly when every copy holds on its own block.

## Byte format (`encode`), all integers little-endian

```
magic      4 bytes   "QCR1"
fb         u32       width in bytes of a field element: (log2 q) / 8 + 1  (32 for 2^255 - 19)
q          fb bytes  the modulus
D          u32       number of layers
inSize     u32       input slots, slot 0 the one
size[j]    u32 × D   wires of GKR layer j = 0 .. D - 1 (layer j is height D - j; layer 0 the output)
per GKR layer j = 0 .. D - 1 (height D - j, reading height D - j - 1, i.e. layer j + 1):
  nEntries u32, then nEntries × (out u32, left u32, right u32, coeff fb bytes)
  nChecks  u32, then per check: nTerms u32, then nTerms × (left u32, right u32, coeff fb bytes)
linkStart  u32
linkCount  u32
nPub       u32, then nPub × u32 input slots
```

Entries of a layer come wire by wire (`out` ascending) and, within a wire, in term order; the
loader may sort and merge them. Every coefficient is the canonical residue below `q`. Input
indices (`left`, `right` of GKR layer `D - 1`) are slot numbers, with slot `0` the one; the prover
places slot `0` at the commitment's pad boundary and offsets every input index by it.

`fnv1a64` (FNV-1a, 64-bit) is the digest the emitter pins.
-/

namespace Dsig.Sidecar

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Circuits and their values -/

/-- `coeff * V[left] * V[right]`. -/
structure Term (q : Nat) where
  left : Nat
  right : Nat
  coeff : Fin q
  deriving DecidableEq, Repr

section Field

variable {q : Nat} [NeZero q]

/-- `Σ coeff * V[left] * V[right]`. -/
def sumTerms (V : Nat → Fin q) : List (Term q) → Fin q
  | [] => 0
  | t :: ts => t.coeff * V t.left * V t.right + sumTerms V ts

@[simp] theorem sumTerms_nil (V : Nat → Fin q) : sumTerms V [] = 0 := rfl
@[simp] theorem sumTerms_cons (V : Nat → Fin q) (t : Term q) (ts : List (Term q)) :
    sumTerms V (t :: ts) = t.coeff * V t.left * V t.right + sumTerms V ts := rfl

theorem sumTerms_append (V : Nat → Fin q) : ∀ (a b : List (Term q)),
    sumTerms V (a ++ b) = sumTerms V a + sumTerms V b
  | [], b => by simp
  | t :: a, b => by simp only [List.cons_append, sumTerms_cons, sumTerms_append V a b]; grind

/-- The one term `1 * V[0] * V[0]`. -/
def oneTerm : Term q := ⟨0, 0, 1⟩

end Field

/-- One layer: the terms of each wire it computes, and the zero checks over the height below. -/
structure Layer (q : Nat) where
  wires : List (List (Term q))
  checks : List (List (Term q))
  deriving Repr, Inhabited

structure QCircuit (q : Nat) where
  inSize : Nat
  /-- `layers[h]` computes height `h + 1` from height `h`. -/
  layers : List (Layer q)
  linkRange : Nat × Nat
  pubBits : List Nat
  deriving Repr, Inhabited

namespace QCircuit

variable {q : Nat} [NeZero q]

def depth (c : QCircuit q) : Nat := c.layers.length

def layerAt (c : QCircuit q) (h : Nat) : Layer q := c.layers.getD h ⟨[], []⟩

/-- Wires at height `h`: the input slots at `0`. -/
def sizeAt (c : QCircuit q) : Nat → Nat
  | 0 => c.inSize
  | h + 1 => (c.layerAt h).wires.length

/-- The value of wire `w` at height `h`, layer by layer from the input. -/
def val (c : QCircuit q) (input : Nat → Fin q) : Nat → Nat → Fin q
  | 0 => input
  | h + 1 => fun w => sumTerms (c.val input h) ((c.layerAt h).wires.getD w [])

/-- **The circuit holds on `input`**: slot `0` is one and every zero check vanishes. -/
def Holds (c : QCircuit q) (input : Nat → Fin q) : Prop :=
  input 0 = 1 ∧ ∀ h, h < c.layers.length → ∀ chk ∈ (c.layerAt h).checks, sumTerms (c.val input h) chk = 0

/-- Indices of a term below `n`. -/
def TermIn (n : Nat) (t : Term q) : Prop := t.left < n ∧ t.right < n

instance (n : Nat) (t : Term q) : Decidable (TermIn n t) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the loader relies on, for a layer reading `below` wires: wire `0` is the one and every
index is in range. -/
def LayerWF (l : Layer q) (below : Nat) : Prop :=
  l.wires.head? = some [oneTerm] ∧
    (∀ ws ∈ l.wires, ∀ t ∈ ws, TermIn below t) ∧
    (∀ chk ∈ l.checks, ∀ t ∈ chk, TermIn below t)

instance (l : Layer q) (below : Nat) : Decidable (LayerWF l below) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def WF (c : QCircuit q) : Prop :=
  0 < c.inSize ∧ c.linkRange.1 + c.linkRange.2 ≤ c.inSize ∧ (∀ s ∈ c.pubBits, s < c.inSize) ∧
    ∀ h, h < c.layers.length → LayerWF (c.layerAt h) (c.sizeAt h)

instance (c : QCircuit q) : Decidable c.WF := by
  unfold WF
  exact inferInstance

end QCircuit

/-! ## Batching: `n` copies side by side -/

/-- Copy `i` of index `w` at a height of `stride` wires: wire `0` is shared, the others of copy
`i` follow those of copies `0 .. i - 1`. -/
def shiftIdx (stride i w : Nat) : Nat := if w = 0 then 0 else w + i * (stride - 1)

def Term.shift {q : Nat} (stride i : Nat) (t : Term q) : Term q :=
  ⟨shiftIdx stride i t.left, shiftIdx stride i t.right, t.coeff⟩

section Replicate

variable {q : Nat} [NeZero q]

/-- The largest index a list of terms reads. -/
def termsMax (ts : List (Term q)) : Nat := ts.foldr (fun t m => max (max t.left t.right) m) 0

/-- The largest index a layer reads (in its wires and its checks). -/
def Layer.maxRef (l : Layer q) : Nat := (l.wires ++ l.checks).foldr (fun ts m => max (termsMax ts) m) 0

theorem le_termsMax {t : Term q} : ∀ {ts : List (Term q)}, t ∈ ts → t.left ≤ termsMax ts ∧ t.right ≤ termsMax ts
  | _ :: ts, h => by
    simp only [termsMax, List.foldr_cons] at *
    rcases List.mem_cons.1 h with e | e
    · subst e; omega
    · have := le_termsMax e; simp only [termsMax] at this; omega

theorem le_maxRef_of {l : Layer q} {ts : List (Term q)} (hts : ts ∈ l.wires ∨ ts ∈ l.checks) {t : Term q}
    (ht : t ∈ ts) : t.left ≤ l.maxRef ∧ t.right ≤ l.maxRef := by
  have key : ∀ (L : List (List (Term q))), ts ∈ L → termsMax ts ≤ L.foldr (fun ts m => max (termsMax ts) m) 0 := by
    intro L hL
    induction L with
    | nil => simp at hL
    | cons a L ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hL with e | e
      · subst e; omega
      · have := ih e; omega
  have h1 := key (l.wires ++ l.checks) (List.mem_append.2 hts)
  have h2 := le_termsMax ht
  simp only [Layer.maxRef]; omega

/-- Wires per copy at height `h`: the wires, and every index the layer reading `h` touches.
For a circuit satisfying `WF` this is `sizeAt h`. -/
def QCircuit.stride (c : QCircuit q) (h : Nat) : Nat := max (c.sizeAt h) ((c.layerAt h).maxRef + 1)

/-- Every layer's wire `0` is the one. -/
def QCircuit.OneWires (c : QCircuit q) : Prop :=
  ∀ h, h < c.layers.length → (c.layerAt h).wires.head? = some [oneTerm]

/-- `l` padded with empty wires to length `k`. -/
def padTo (k : Nat) (l : List (List (Term q))) : List (List (Term q)) := l ++ List.replicate (k - l.length) []

/-- `n` copies of a layer reading `sb` wires per copy and computing `so` wires per copy: the
shared one wire, then each copy's other wires (padded to `so - 1`); each copy's zero checks. -/
def replicateLayer (n : Nat) (l : Layer q) (sb so : Nat) : Layer q :=
  { wires := [oneTerm] :: (List.range n).flatMap (fun i => (padTo (so - 1) (l.wires.drop 1)).map (·.map (Term.shift sb i)))
    checks := (List.range n).flatMap (fun i => l.checks.map (·.map (Term.shift sb i))) }

/-- **`n` copies of `c` side by side.** Input slot `0` and wire `0` of every height are shared;
copy `i` of the other indices at height `h` is offset by `i (stride h - 1)`, so copy `i`
occupies input slots `1 + i (inSize - 1) .. (i + 1) (inSize - 1)` when `c` satisfies `WF`.
Its linked bits are `linkRange` offset the same way (the field names copy `0`'s), and `pubBits`
lists every copy's. -/
def replicate (n : Nat) (c : QCircuit q) : QCircuit q :=
  { inSize := 1 + n * (c.stride 0 - 1)
    layers := (List.range c.layers.length).map fun h =>
      replicateLayer n (c.layerAt h) (c.stride h) (c.stride (h + 1))
    linkRange := c.linkRange
    pubBits := (List.range n).flatMap fun i => c.pubBits.map (shiftIdx (c.stride 0) i) }

/-- The input copy `i` sees. -/
def block (c : QCircuit q) (i : Nat) (input : Nat → Fin q) : Nat → Fin q :=
  fun s => input (shiftIdx (c.stride 0) i s)

theorem getD_flatMap_range {α : Type} (f : Nat → List α) (k : Nat) (hf : ∀ i, (f i).length = k)
    (d : α) : ∀ (n i j : Nat), i < n → j < k → ((List.range n).flatMap f).getD (i * k + j) d = (f i).getD j d
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, j, hi, hj => by
    rw [List.range_succ, List.flatMap_append]
    have hl : ((List.range n).flatMap f).length = n * k := by
      rw [List.length_flatMap]; simp only [hf]
      clear hi; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]
    simp only [List.getD_eq_getElem?_getD]
    by_cases h : i < n
    · have hk : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hk
      rw [List.getElem?_append_left (by rw [hl]; omega)]
      have := getD_flatMap_range f k hf d n i j h hj
      simpa only [List.getD_eq_getElem?_getD] using this
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      simp

theorem sumTerms_shift (V V' : Nat → Fin q) (stride i : Nat)
    (hV : ∀ w, w < stride → V' (shiftIdx stride i w) = V w) :
    ∀ ts : List (Term q), (∀ t ∈ ts, t.left < stride ∧ t.right < stride) →
      sumTerms V' (ts.map (Term.shift stride i)) = sumTerms V ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.map_cons, sumTerms_cons, Term.shift]
    have ht := h t (List.mem_cons_self ..)
    rw [hV _ ht.1, hV _ ht.2, sumTerms_shift V V' stride i hV ts (fun t' h' => h t' (List.mem_cons_of_mem _ h'))]

theorem replicate_layerAt (n : Nat) (c : QCircuit q) {h : Nat} (hh : h < c.layers.length) :
    (replicate n c).layerAt h = replicateLayer n (c.layerAt h) (c.stride h) (c.stride (h + 1)) := by
  simp [QCircuit.layerAt, replicate, List.getD_eq_getElem?_getD, hh]

theorem terms_lt_stride (c : QCircuit q) (h : Nat) {ts : List (Term q)}
    (hts : ts ∈ (c.layerAt h).wires ∨ ts ∈ (c.layerAt h).checks) :
    ∀ t ∈ ts, t.left < c.stride h ∧ t.right < c.stride h := by
  intro t ht
  have := le_maxRef_of hts ht
  simp only [QCircuit.stride]; omega

/-- Values of copy `i` in the batch are the values of `c` on block `i`. -/
theorem replicate_val (n : Nat) (c : QCircuit q) (hone : c.OneWires) (input : Nat → Fin q) {i : Nat}
    (hi : i < n) : ∀ h, h ≤ c.layers.length → ∀ w, w < c.stride h →
      (replicate n c).val input h (shiftIdx (c.stride h) i w) = c.val (block c i input) h w
  | 0, _, w, _ => rfl
  | h + 1, hh, w, hw => by
    have hlt : h < c.layers.length := hh
    have ih := replicate_val n c hone input hi h (Nat.le_of_lt hlt)
    simp only [QCircuit.val]
    rw [replicate_layerAt n c hlt]
    simp only [replicateLayer]
    have hS : c.sizeAt (h + 1) = (c.layerAt h).wires.length := rfl
    have hs0 : 0 < c.stride h := by simp only [QCircuit.stride]; omega
    by_cases hw0 : w = 0
    · subst hw0
      have h0 : (c.layerAt h).wires.getD 0 [] = [oneTerm] := by
        have := hone h hlt
        cases e : (c.layerAt h).wires with
        | nil => rw [e] at this; simp at this
        | cons a l => rw [e] at this; simp at this; simp [this]
      have e0 := ih 0 hs0
      simp only [shiftIdx, ite_true] at e0
      simp only [shiftIdx, ite_true, List.getD_cons_zero, h0, sumTerms_cons, sumTerms_nil, oneTerm, e0]
    · have hle : (c.layerAt h).wires.length ≤ c.stride (h + 1) := by
        simp only [QCircuit.stride] at *; omega
      have hw' : w - 1 < c.stride (h + 1) - 1 := by omega
      have hidx : shiftIdx (c.stride (h + 1)) i w = (i * (c.stride (h + 1) - 1) + (w - 1)) + 1 := by
        simp only [shiftIdx, hw0, ite_false]; omega
      rw [hidx]
      have hlen : ∀ i, ((padTo (c.stride (h + 1) - 1) ((c.layerAt h).wires.drop 1)).map
          (·.map (Term.shift (c.stride h) i))).length = c.stride (h + 1) - 1 := by
        intro i; simp [padTo]; omega
      have hflat := getD_flatMap_range
        (fun i => (padTo (c.stride (h + 1) - 1) ((c.layerAt h).wires.drop 1)).map (·.map (Term.shift (c.stride h) i)))
        (c.stride (h + 1) - 1) hlen [] n i (w - 1) hi hw'
      rw [List.getD_cons_succ, hflat]
      have hpad : (padTo (c.stride (h + 1) - 1) ((c.layerAt h).wires.drop 1)).getD (w - 1) [] =
          (c.layerAt h).wires.getD w [] := by
        simp only [padTo, List.getD_eq_getElem?_getD]
        by_cases hl : w - 1 < ((c.layerAt h).wires.drop 1).length
        · rw [List.getElem?_append_left hl, List.getElem?_drop]; congr 2; omega
        · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
          have : (c.layerAt h).wires[w]? = none := List.getElem?_eq_none (by simp at hl; omega)
          rw [this]; split <;> rfl
      have hmap : ((padTo (c.stride (h + 1) - 1) ((c.layerAt h).wires.drop 1)).map
          (·.map (Term.shift (c.stride h) i))).getD (w - 1) [] =
          ((c.layerAt h).wires.getD w []).map (Term.shift (c.stride h) i) := by
        rw [← hpad]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (padTo (c.stride (h + 1) - 1) ((c.layerAt h).wires.drop 1))[w - 1]? <;> rfl
      rw [hmap]
      apply sumTerms_shift _ _ _ _ ih
      by_cases hm : w < (c.layerAt h).wires.length
      · apply terms_lt_stride c h (Or.inl ?_)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; exact List.getElem_mem _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; intro t ht; simp at ht

/-- **Batching is free**: `n ≥ 1` copies hold together exactly when each copy holds on its own
block of the input. The one hypothesis, `OneWires`, holds of every compiled circuit
(`compile_oneWires`). -/
theorem replicate_holds (n : Nat) (hn : 0 < n) (c : QCircuit q) (hone : c.OneWires) (input : Nat → Fin q) :
    (replicate n c).Holds input ↔ ∀ i, i < n → c.Holds (block c i input) := by
  have hlen : (replicate n c).layers.length = c.layers.length := by simp [replicate]
  have key : ∀ i, i < n → ∀ h, h < c.layers.length → ∀ chk ∈ (c.layerAt h).checks,
      sumTerms ((replicate n c).val input h) (chk.map (Term.shift (c.stride h) i)) =
        sumTerms (c.val (block c i input) h) chk := by
    intro i hi h hh chk hc
    exact sumTerms_shift _ _ _ _ (replicate_val n c hone input hi h (Nat.le_of_lt hh)) _
      (terms_lt_stride c h (Or.inr hc))
  constructor
  · rintro ⟨h1, hc⟩ i hi
    refine ⟨by simpa [block, shiftIdx] using h1, fun h hh chk hchk => ?_⟩
    rw [← key i hi h hh chk hchk]
    apply hc h (by rw [hlen]; exact hh)
    rw [replicate_layerAt n c hh]
    simp only [replicateLayer, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, hi, chk, hchk, rfl⟩
  · intro hall
    refine ⟨by simpa [block, shiftIdx] using (hall 0 hn).1, fun h hh chk hchk => ?_⟩
    rw [hlen] at hh
    rw [replicate_layerAt n c hh] at hchk
    simp only [replicateLayer, List.mem_flatMap, List.mem_range, List.mem_map] at hchk
    obtain ⟨i, hi, c0, hc0, rfl⟩ := hchk
    rw [key i hi h hh c0 hc0]
    exact (hall i hi).2 h hh c0 hc0

end Replicate

/-! ## Bytes -/

section Encode

variable {q : Nat}

def putU32 (b : ByteArray) (x : Nat) : ByteArray :=
  ((b.push (UInt8.ofNat x)).push (UInt8.ofNat (x / 256))).push (UInt8.ofNat (x / 65536))
    |>.push (UInt8.ofNat (x / 16777216))

/-- `x` as `k` little-endian bytes. -/
def putLE (b : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => b
  | k + 1, x => putLE (b.push (UInt8.ofNat x)) k (x / 256)

def feBytes (q : Nat) : Nat := Nat.log2 q / 8 + 1

def putEntry (fb : Nat) (b : ByteArray) (out : Nat) (t : Term q) : ByteArray :=
  putLE (putU32 (putU32 (putU32 b out) t.left) t.right) fb t.coeff.val

def putWire (fb : Nat) (b : ByteArray) (out : Nat) (ts : List (Term q)) : ByteArray :=
  ts.foldl (fun b t => putEntry fb b out t) b

def putCheck (fb : Nat) (b : ByteArray) (ts : List (Term q)) : ByteArray :=
  ts.foldl (fun b t => putLE (putU32 (putU32 b t.left) t.right) fb t.coeff.val) (putU32 b ts.length)

def putLayer (fb : Nat) (b : ByteArray) (l : Layer q) : ByteArray :=
  let n := (l.wires.map List.length).foldl (· + ·) 0
  let b := ((l.wires.zip (List.range l.wires.length)).foldl (fun b (ts, w) => putWire fb b w ts) (putU32 b n))
  l.checks.foldl (putCheck fb) (putU32 b l.checks.length)

/-- **The canonical bytes of a circuit** (format in the module doc). -/
def encode (c : QCircuit q) : ByteArray :=
  let fb := feBytes q
  let gkr := c.layers.reverse
  let b := putLE (putU32 ("QCR1".toUTF8) fb) fb q
  let b := putU32 (putU32 b c.layers.length) c.inSize
  let b := gkr.foldl (fun b l => putU32 b l.wires.length) b
  let b := gkr.foldl (putLayer fb) b
  let b := putU32 (putU32 b c.linkRange.1) c.linkRange.2
  c.pubBits.foldl putU32 (putU32 b c.pubBits.length)

/-- FNV-1a, 64-bit. -/
def fnv1a64 (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

#guard fnv1a64 "a".toUTF8 == 0xaf63dc4c8601ec8c
#guard feBytes (2 ^ 255 - 19) == 32
#guard (putLE ByteArray.empty 4 0x01020304).toList == [4, 3, 2, 1]

end Encode

end Dsig.Sidecar
