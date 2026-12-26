-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.WorkSound

/-! # The final codeword and opening boundary in a recursive key

Each opening reads the final codeword at the transcript draws. One
transform serves all slots. Segments in `reads` are the opening data,
the lookup ports and (if shared) the coefficients. `finish` uses the
lookup ports and optional shared coefficients. `boundary` takes the
opening data, the child's root and its unified argument. -/
namespace Dsig.Sheetpan.Successor

open Gen
open WorkSound (word_mem link_mem mem_range_one)
set_option autoImplicit false

def p (i : Nat) : Ex := .param (.lit i)

def span (src base stride dst target step n width : Ex) : TLink :=
  {srcSeg := src, srcBase := base, srcStride := stride, dstSeg := dst, dstBase := target,
   dstStride := step, count := n, pairs := .range width (.one (.var 0, .var 0)), copy := false}

def field (w : Ex) (op c : Ex := 0) : TWLin :=
  {terms := .one {word := w, op}, const := c}

def zeroes (s vars start count lo n : Ex) : TWRegion :=
  {seg := s, laneVars := vars, wordVars := 3,
   rows := .range n (.one {start, count, c := field (lo + .var 0)})}

/-- Parameters are read lane variables, slot, number of queries, domain
bits, shift, query offset, shared flag and coefficient offset. -/
def pad := zeroes 0 13 513 511 0 8
def coeff := span 0 (p 7) 3 2 (p 1 * 8192) 3 1024 5
def query := span 0 (p 5) 0 1 (1024 * p 1 + 6) 3 (p 2) 1
def addr : TWRegion :=
  {seg := 1, laneVars := p 0, wordVars := 3, rows := .one {
    start := 128 * p 1, count := p 2,
    a := {const := .shl 1 (p 3) - 1}, b := field 6 (2 + 256 * p 4),
    c := field 5 0 (.shl (p 1) (p 3))}}

def reads : Tmpl :=
  .app (.one (.word pad)) (.app (.when (p 6) (.one (.link coeff)))
    (.app (.one (.word addr)) (.one (.link query))))

/-- Parameters are read lane variables, slot count, shared flag and
coefficient lane variables. The three unused limbs have a canonical
encoding. All lookup ports are enabled, even the spare reads of entry 0. -/
def tails := zeroes 1 (p 3) 0 (p 1 * 1024) 5 3
def enable : TWRegion :=
  {seg := 0, laneVars := p 0, wordVars := 3,
   rows := .one {start := 0, count := 128 * p 1, c := field 7 0 1}}

def finish : Tmpl := .app (.when (p 2) (.one (.word tails))) (.one (.word enable))

/-- Root, point and value offsets in the prefix, their local offsets
in the opening data and the number of point coordinates. -/
def root := span 1 (p 0) 0 0 (p 3) 0 1 6
def point := span 2 (p 1) 6 0 (p 4) 3 (p 6) 5
def value := span 2 (p 2) 0 0 (p 5) 0 1 5
def boundary : Tmpl :=
  .app (.one (.link root)) (.app (.one (.link point)) (.one (.link value)))

variable {ps : List Nat} {seg : Nat → Seg} {ops : Nat → UInt64 → UInt64}

/-- A link carries all the limbs, at the source and destination strides
of its respective segments. -/
theorem span_eq {src base stride dst target step n width : Ex}
    (h : ((span src base stride dst target step n width).inst ps []).Holds seg)
    (i j : Nat) (hi : i < n.eval ps []) (hj : j < width.eval ps []) :
    seg (src.eval ps []) (base.eval ps [] + i * 2 ^ stride.eval ps [] + j) =
    seg (dst.eval ps []) (target.eval ps [] + i * 2 ^ step.eval ps [] + j) := by
  exact h i hi _ (mem_range_one _ _ _ width (Ex.var 0, Ex.var 0) j hj)

theorem bound (off pt val ro po vo bits : Nat)
    (h : ∀ l ∈ (boundary.piece [off, pt, val, ro, po, vo, bits]).links, l.Holds seg) :
    (∀ j < 6, seg 0 (ro + j) = seg 1 (off + j)) ∧
    (∀ i < bits, ∀ j < 5, seg 0 (po + i * 8 + j) = seg 2 (pt + i * 64 + j)) ∧
    (∀ j < 5, seg 0 (vo + j) = seg 2 (val + j)) := by
  let params := [off, pt, val, ro, po, vo, bits]
  have hr := h (root.inst params []) (link_mem (by simp [boundary, Tmpl.piece, Many.eval, TItem.inst, params]))
  have hp := h (point.inst params []) (link_mem (by simp [boundary, Tmpl.piece, Many.eval, TItem.inst, params]))
  have hv := h (value.inst params []) (link_mem (by simp [boundary, Tmpl.piece, Many.eval, TItem.inst, params]))
  exact ⟨fun j hj => (span_eq hr 0 j (Nat.zero_lt_succ 0) hj).symm,
    fun i hi j hj => (span_eq hp i j hi hj).symm,
    fun j hj => (span_eq hv 0 j (Nat.zero_lt_succ 0) hj).symm⟩

theorem zeroes_hold {s vars start count lo n : Ex} (hid : ∀ v, ops 0 v = v)
    (h : ((zeroes s vars start count lo n).inst ps []).Holds ops seg)
    (i j : Nat) (h1 : start.eval ps [] ≤ i) (h2 : i < start.eval ps [] + count.eval ps [])
    (hj : j < n.eval ps []) (hl : lo.eval ps [j] = lo.eval ps [])
    (ha : start.eval ps [j] = start.eval ps []) (hb : count.eval ps [j] = count.eval ps []) :
    seg (s.eval ps []) (i * 8 + (lo.eval ps [] + j)) = 0 := by
  have z := h _ (mem_range_one TWRow.inst ps [] n
    {start, count, c := field (lo + .var 0)} j hj) i
    (by change start.eval ps [j] ≤ i; rw [ha]; exact h1)
    (by change i < start.eval ps [j] + count.eval ps [j]; rw [ha, hb]; exact h2)
  simp [TWRegion.inst, zeroes, TWRow.inst, field, WLin.eval, TWLin.inst, TWTerm.inst,
    WRow.crossVal, Many.eval, TLane.inst, LaneRef.resolve, Ex.eval, hid, hl] at z
  exact z

theorem padded (hid : ∀ v, ops 0 v = v) (h : (reads.piece ps).WordsHold ops seg) :
    ∀ i, 513 ≤ i → i < 1024 → ∀ j < 8, seg 0 (i * 8 + j) = 0 := by
  have hp := h (pad.inst ps []) (word_mem (by simp [reads, Tmpl.piece, Many.eval, TItem.inst]))
  intro i h1 h2 j hj
  simpa [Ex.eval] using zeroes_hold hid hp i j h1 h2 hj rfl rfl rfl

theorem coefficients (vars slot n d shift q start : Nat)
    (h : ∀ l ∈ (reads.piece [vars, slot, n, d, shift, q, 1, start]).links, l.Holds seg) :
    ∀ i < 1024, ∀ j < 5, seg 2 (slot * 8192 + i * 8 + j) = seg 0 (start + i * 8 + j) := by
  have hc := h (coeff.inst [vars, slot, n, d, shift, q, 1, start] [])
    (link_mem (by simp [reads, Tmpl.piece, Many.eval, TItem.inst, p, Ex.eval]))
  exact fun i hi j hj => (span_eq hc i j hi hj).symm

theorem enabled (hid : ∀ v, ops 0 v = v) (h : (finish.piece ps).WordsHold ops seg)
    (i : Nat) (hi : i < 128 * ps.getD 1 0) : seg 0 (i * 8 + 7) = 1 := by
  have he := h (enable.inst ps []) (word_mem (by simp [finish, Tmpl.piece, Many.eval, TItem.inst]))
  have e := he _ (List.mem_singleton_self _) i (Nat.zero_le _)
    (by change i < 0 + 128 * ps.getD 1 0; simpa using hi)
  simp [TWRegion.inst, enable, TWRow.inst, field, WLin.eval, TWLin.inst, TWTerm.inst,
    WRow.crossVal, Many.eval, TLane.inst, LaneRef.resolve, Ex.eval, hid] at e
  exact e.symm

theorem canonical (vars slots cv : Nat) (hid : ∀ v, ops 0 v = v)
    (h : (finish.piece [vars, slots, 1, cv]).WordsHold ops seg)
    (i j : Nat) (hi : i < slots * 1024) (hj : j < 3) : seg 1 (i * 8 + (5 + j)) = 0 := by
  have ht := h (tails.inst [vars, slots, 1, cv] [])
    (word_mem (by simp [finish, Tmpl.piece, Many.eval, TItem.inst, p, Ex.eval]))
  exact zeroes_hold hid ht i j (Nat.zero_le _) (by change i < 0 + slots * 1024; simpa using hi)
    hj rfl rfl rfl

/-- Each active port's address after removing the slot offset is the
shifted, masked draw from the opening data, read at the original index. -/
theorem address (vars slot n d shift q shared start : Nat) (hid : ∀ v, ops 0 v = v)
    (hsrl : ∀ v, ops (2 + 256 * shift) v = v >>> UInt64.ofNat shift)
    (hw : (reads.piece [vars, slot, n, d, shift, q, shared, start]).WordsHold ops seg)
    (hl : ∀ l ∈ (reads.piece [vars, slot, n, d, shift, q, shared, start]).links, l.Holds seg)
    (i : Nat) (hi : i < n) :
    UInt64.ofNat (slot * 2 ^ d) ^^^ seg 1 ((128 * slot + i) * 8 + 5) =
      UInt64.ofNat (2 ^ d - 1) &&& (seg 0 (q + i) >>> UInt64.ofNat shift) := by
  let params := [vars, slot, n, d, shift, q, shared, start]
  have hq := hl (query.inst params []) (link_mem (by simp [reads, Tmpl.piece, Many.eval, TItem.inst, params]))
  have raw : seg 0 (q + i) = seg 1 (1024 * slot + 6 + i * 8) := by
    simpa [Ex.eval, p, params] using span_eq hq i 0 hi (Nat.zero_lt_succ 0)
  have ha := hw (addr.inst params []) (word_mem (by simp [reads, Tmpl.piece, Many.eval, TItem.inst, params]))
  have z := ha _ (List.mem_singleton_self _) (128 * slot + i) (Nat.le_add_right _ _)
    (by change 128 * slot + i < 128 * slot + n; omega)
  simp [TWRegion.inst, addr, TWRow.inst, field, WLin.eval, TWLin.inst, TWTerm.inst,
    WRow.crossVal, Many.eval, TLane.inst, LaneRef.resolve, Ex.eval, hid, hsrl, params, p] at z
  rw [raw, show 1024 * slot + 6 + i * 8 = (128 * slot + i) * 8 + 6 by omega]
  simpa using z.symm

#assert_std_axioms bound padded coefficients enabled canonical address

end Dsig.Sheetpan.Successor
