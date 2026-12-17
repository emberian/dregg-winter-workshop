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
on (index ranges, one wires). `stack n c lg` lays `n` copies in power-of-two blocks, copy `i`'s
index `w` at height `h` at `w + 2 ^ (lg h) * i`, each copy with its own one; `stack_holds` shows
that the batch, with every copy's slot `0` pinned to one, holds exactly when every copy holds on
its own block. The prover uses `lg = c.lgStride`, `⌈log2⌉` of each height's stride.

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
lays each copy's input block (slot `0` its one) in the committed vector as described in
`dsig-circle-p256/src/sidecar.rs`.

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

/-! ## Batching: `n` copies in power-of-two blocks

At height `h` copy `i` occupies the block of `2 ^ lg h` indices starting at `2 ^ (lg h) * i`, so
an index is a copy number above `lg h` low bits. Each copy keeps its own one: slot `0` of its
input block, and wire `0` of its block at every height. -/

/-- `⌈log2 n⌉`: the least `k` with `n ≤ 2 ^ k`. -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem le_two_pow_clog2 (n : Nat) : n ≤ 2 ^ clog2 n := by
  unfold clog2
  split
  · simp only [Nat.pow_zero]; omega
  · have := Nat.lt_log2_self (n := n - 1); omega

theorem clog2_le {n k : Nat} (h : n ≤ 2 ^ k) : clog2 n ≤ k := by
  unfold clog2
  split
  · omega
  · have := (Nat.log2_lt (n := n - 1) (k := k) (by omega)).2 (by omega); omega

#guard clog2 3343 == 12
#guard clog2 4096 == 12
#guard clog2 4097 == 13
#guard clog2 1 == 0
#guard clog2 0 == 0

/-- Index `w` of copy `i` in blocks of `2 ^ lg`. -/
def stackIdx (lg i w : Nat) : Nat := w + 2 ^ lg * i

def Term.stack {q : Nat} (lg i : Nat) (t : Term q) : Term q :=
  ⟨stackIdx lg i t.left, stackIdx lg i t.right, t.coeff⟩

section Stack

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

/-- The prover's block sizes: `⌈log2⌉` of each height's stride. -/
def QCircuit.lgStride (c : QCircuit q) (h : Nat) : Nat := clog2 (c.stride h)

theorem lgStride_spec (c : QCircuit q) (h : Nat) : c.stride h ≤ 2 ^ c.lgStride h :=
  le_two_pow_clog2 _

/-- `l` padded with empty wires to length `k`. -/
def padTo (k : Nat) (l : List (List (Term q))) : List (List (Term q)) := l ++ List.replicate (k - l.length) []

theorem padTo_getD (k : Nat) (l : List (List (Term q))) (w : Nat) : (padTo k l).getD w [] = l.getD w [] := by
  simp only [padTo, List.getD_eq_getElem?_getD]
  by_cases hl : w < l.length
  · rw [List.getElem?_append_left hl]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, List.getElem?_eq_none (by omega)]
    split <;> rfl

/-- `n` copies of a layer reading blocks of `2 ^ lb` wires and computing blocks of `2 ^ lo`. -/
def stackLayer (n : Nat) (l : Layer q) (lb lo : Nat) : Layer q :=
  { wires := (List.range n).flatMap fun i => (padTo (2 ^ lo) l.wires).map (·.map (Term.stack lb i))
    checks := (List.range n).flatMap fun i => l.checks.map (·.map (Term.stack lb i)) }

/-- **`n` copies of `c` in power-of-two blocks.** Copy `i`'s index `w` at height `h` is
`w + 2 ^ (lg h) * i`; each copy keeps its own one (slot `0` of its input block, wire `0` of its
block at every height). `linkRange` names copy `0`'s linked bits, and `pubBits` lists every
copy's. -/
def stack (n : Nat) (c : QCircuit q) (lg : Nat → Nat) : QCircuit q :=
  { inSize := n * 2 ^ lg 0
    layers := (List.range c.layers.length).map fun h => stackLayer n (c.layerAt h) (lg h) (lg (h + 1))
    linkRange := c.linkRange
    pubBits := (List.range n).flatMap fun i => c.pubBits.map (stackIdx (lg 0) i) }

/-- The input copy `i` sees. -/
def sblock (_c : QCircuit q) (lg : Nat → Nat) (i : Nat) (input : Nat → Fin q) : Nat → Fin q :=
  fun s => input (stackIdx (lg 0) i s)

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

theorem sumTerms_stack (V V' : Nat → Fin q) (lg i B : Nat)
    (hV : ∀ w, w < B → V' (stackIdx lg i w) = V w) :
    ∀ ts : List (Term q), (∀ t ∈ ts, t.left < B ∧ t.right < B) →
      sumTerms V' (ts.map (Term.stack lg i)) = sumTerms V ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.map_cons, sumTerms_cons, Term.stack]
    have ht := h t (List.mem_cons_self ..)
    rw [hV _ ht.1, hV _ ht.2, sumTerms_stack V V' lg i B hV ts (fun t' h' => h t' (List.mem_cons_of_mem _ h'))]

theorem stack_layerAt (n : Nat) (c : QCircuit q) (lg : Nat → Nat) {h : Nat} (hh : h < c.layers.length) :
    (stack n c lg).layerAt h = stackLayer n (c.layerAt h) (lg h) (lg (h + 1)) := by
  simp [QCircuit.layerAt, stack, List.getD_eq_getElem?_getD, hh]

theorem terms_lt_stride (c : QCircuit q) (h : Nat) {ts : List (Term q)}
    (hts : ts ∈ (c.layerAt h).wires ∨ ts ∈ (c.layerAt h).checks) :
    ∀ t ∈ ts, t.left < c.stride h ∧ t.right < c.stride h := by
  intro t ht
  have := le_maxRef_of hts ht
  simp only [QCircuit.stride]; omega

/-- **Values of copy `i` in the batch are the values of `c` on block `i`**, at every index of
its block of every height (indices past `c`'s own wires read `0` in both). -/
theorem stack_val (n : Nat) (c : QCircuit q) (lg : Nat → Nat) (hlg : ∀ h, c.stride h ≤ 2 ^ lg h)
    (input : Nat → Fin q) {i : Nat} (hi : i < n) :
    ∀ h, h ≤ c.layers.length → ∀ w, w < 2 ^ lg h →
      (stack n c lg).val input h (stackIdx (lg h) i w) = c.val (sblock c lg i input) h w
  | 0, _, _, _ => rfl
  | h + 1, hh, w, hw => by
    have hlt : h < c.layers.length := hh
    have ih := stack_val n c lg hlg input hi h (Nat.le_of_lt hlt)
    simp only [QCircuit.val]
    rw [stack_layerAt n c lg hlt]
    simp only [stackLayer]
    have hle : (c.layerAt h).wires.length ≤ 2 ^ lg (h + 1) := by
      have := hlg (h + 1); simp only [QCircuit.stride, QCircuit.sizeAt] at this; omega
    have hlen : ∀ i, ((padTo (2 ^ lg (h + 1)) (c.layerAt h).wires).map
        (·.map (Term.stack (lg h) i))).length = 2 ^ lg (h + 1) := by
      intro i; simp [padTo]; omega
    have hflat := getD_flatMap_range _ _ hlen [] n i w hi hw
    have hidx : stackIdx (lg (h + 1)) i w = i * 2 ^ lg (h + 1) + w := by
      unfold stackIdx; rw [Nat.add_comm, Nat.mul_comm]
    rw [hidx, hflat]
    have hmap : ((padTo (2 ^ lg (h + 1)) (c.layerAt h).wires).map (·.map (Term.stack (lg h) i))).getD w [] =
        ((c.layerAt h).wires.getD w []).map (Term.stack (lg h) i) := by
      rw [← padTo_getD (2 ^ lg (h + 1)) (c.layerAt h).wires w]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (padTo (2 ^ lg (h + 1)) (c.layerAt h).wires)[w]? <;> rfl
    rw [hmap]
    apply sumTerms_stack _ _ _ _ _ ih
    intro t ht
    by_cases hm : w < (c.layerAt h).wires.length
    · have hmem : (c.layerAt h).wires.getD w [] ∈ (c.layerAt h).wires := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; exact List.getElem_mem _
      have := terms_lt_stride c h (Or.inl hmem) t ht
      have := hlg h
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at ht; simp at ht

/-- **Copies in blocks hold together exactly when each holds on its block**, given each copy's
one is pinned (the prover's linear claim pins slot `0` of every input block to `1`). -/
theorem stack_holds (n : Nat) (hn : 0 < n) (c : QCircuit q) (lg : Nat → Nat)
    (hlg : ∀ h, c.stride h ≤ 2 ^ lg h) (input : Nat → Fin q) :
    ((stack n c lg).Holds input ∧ ∀ i, i < n → input (stackIdx (lg 0) i 0) = 1) ↔
      ∀ i, i < n → c.Holds (sblock c lg i input) := by
  have hlen : (stack n c lg).layers.length = c.layers.length := by simp [stack]
  have key : ∀ i, i < n → ∀ h, h < c.layers.length → ∀ chk ∈ (c.layerAt h).checks,
      sumTerms ((stack n c lg).val input h) (chk.map (Term.stack (lg h) i)) =
        sumTerms (c.val (sblock c lg i input) h) chk := by
    intro i hi h hh chk hc
    refine sumTerms_stack _ _ _ _ _ (stack_val n c lg hlg input hi h (Nat.le_of_lt hh)) _ fun t ht => ?_
    have := terms_lt_stride c h (Or.inr hc) t ht
    have := hlg h
    omega
  constructor
  · rintro ⟨⟨_, hc⟩, hones⟩ i hi
    refine ⟨hones i hi, fun h hh chk hchk => ?_⟩
    rw [← key i hi h hh chk hchk]
    apply hc h (by rw [hlen]; exact hh)
    rw [stack_layerAt n c lg hh]
    simp only [stackLayer, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, hi, chk, hchk, rfl⟩
  · intro hall
    refine ⟨⟨by simpa [sblock, stackIdx] using (hall 0 hn).1, fun h hh chk hchk => ?_⟩,
      fun i hi => (hall i hi).1⟩
    rw [hlen] at hh
    rw [stack_layerAt n c lg hh] at hchk
    simp only [stackLayer, List.mem_flatMap, List.mem_range, List.mem_map] at hchk
    obtain ⟨i, hi, c0, hc0, rfl⟩ := hchk
    rw [key i hi h hh c0 hc0]
    exact (hall i hi).2 h hh c0 hc0

end Stack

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
