import PanZk.Passkey.Sha256Chain
import Dsig.Compiler.SlabArx

/-!
# SHA-256 of a byte string in chained add-rotate-xor instances

`chainInsts hv mw ob n` is `n` chained instances of `Dsig.Curves.Sha256Arx.prog` (a slab circuit
runs them in its add-rotate-xor block): instance `k` reads its chaining value from `hv` (`k = 0`)
or from the previous instance's outputs, and message words `mw (16 k + i)`; it writes its eight
outputs at `ob + 8 k .. ob + 8 k + 7`. The message words can be any words of the trace, so a hash
of a hash reads the inner digest's output words directly.

`hashRows hv mw L n` pins the initial hash value at `hv` and the padding of an `L`-byte message
in the `n` blocks. `hash_sound`: on a trace satisfying them and the instances, the last outputs
are `sha256` of the first `L` message bytes.

A word circuit has no add-rotate-xor block, so it discharges its instances with rows:
`instRows x n` is one `Sha256Slab.compressRows` region at fresh words `n .. n + 935` reading the
instance's input words and naming its output words (`instRows_sound`), and `instsRows` one region
per instance (`instsRows_sound`). The region's output sums carry bits above bit 31, which the
add-rotate-xor relation leaves free; an output word is the region's output masked to its low 32
bits by an AND row, so it is below `2^32` (`instRows_out`) and two witnesses of the same inputs
agree on it in all 64 bits.
-/

namespace PanZk.Passkey.Sha256ArxChain

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabArx (ArxBlock low sha256_sound)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256Chain (pinByteRow pinByteRow_sound h0L)

set_option autoImplicit false

/-- One compression instance of `Sha256Arx.prog` holds on `w`. -/
def ShaSat (w : Nat → BitVec 64) (x : List Nat × List Nat) : Prop :=
  x.2.map (low 32 w) = Dsig.Curves.Sha256Arx.prog.eval (x.1.map (low 32 w))

/-- The compression reading its chaining value at `hv 0 .. hv 7`, its block at `mw 0 .. mw 15`,
writing `ob .. ob + 7`. -/
def inst (hv mw : Nat → Nat) (ob : Nat) : List Nat × List Nat :=
  ((List.range 8).map hv ++ (List.range 16).map mw, (List.range 8).map (ob + ·))

/-- `n` chained compressions. -/
def chainInsts (hv mw : Nat → Nat) (ob : Nat) : Nat → List (List Nat × List Nat)
  | 0 => []
  | n + 1 => inst hv mw ob :: chainInsts (ob + ·) (fun j => mw (16 + j)) (ob + 8) n

theorem inst_sound (w : Nat → BitVec 64) (hv mw : Nat → Nat) (ob : Nat) (h : ShaSat w (inst hv mw ob))
    (H : Vector UInt32 8) (hH : ∀ (i : Nat) (_ : i < 8), u (w (hv i)) = H[i]) :
    ∀ (i : Nat) (_ : i < 8),
      u (w (ob + i)) = (sha256Compress H (Vector.ofFn fun j : Fin 16 => u (w (mw j.val))))[i] := by
  have hs : (ArxBlock.mk 32 Dsig.Curves.Sha256Arx.prog [inst hv mw ob]).Sat w := by
    intro y hy
    rw [List.mem_singleton.1 hy]
    exact h
  have r := sha256_sound _ w hs (inst hv mw ob) (List.mem_singleton_self _) H
    (Vector.ofFn fun j : Fin 16 => u (w (mw j.val))) (by simp [inst])
    (fun i hi => by
      have := hH i hi
      simpa [u, inst, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi] using this)
    (fun j hj => by
      simp [inst, List.getD_eq_getElem?_getD, List.getElem?_append_right, hj]
      rfl)
  intro i hi
  have := r i hi
  simpa [u, inst, List.getD_eq_getElem?_getD, hi] using this

/-- **The chain.** With the chaining value `H` at `hv`, the last of `n + 1` chained instances
writes `iterW` of the message words. -/
theorem chain_sound (w : Nat → BitVec 64) :
    ∀ (n : Nat) (hv mw : Nat → Nat) (ob : Nat) (H : Vector UInt32 8),
      (∀ x ∈ chainInsts hv mw ob (n + 1), ShaSat w x) →
      (∀ (i : Nat) (_ : i < 8), u (w (hv i)) = H[i]) →
      ∀ (i : Nat) (_ : i < 8), u (w (ob + 8 * n + i)) = (iterW (fun j => u (w (mw j))) (n + 1) H)[i]
  | 0, hv, mw, ob, H, h, hH => by
    intro i hi
    have := inst_sound w hv mw ob (h _ (List.mem_cons_self ..)) H hH i hi
    simpa [iterW] using this
  | n + 1, hv, mw, ob, H, h, hH => by
    have h1 := inst_sound w hv mw ob (h _ (List.mem_cons_self ..)) H hH
    have rest := chain_sound w n (ob + ·) (fun j => mw (16 + j)) (ob + 8) _
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) h1
    intro i hi
    rw [show ob + 8 * (n + 1) + i = ob + 8 + 8 * n + i by omega, rest i hi]
    rfl

/-- The output words of instance `k` of a chain writing from `ob`. -/
def outVec (ob k : Nat) (w : Nat → BitVec 64) : Vector UInt32 8 :=
  Vector.ofFn fun i : Fin 8 => u (w (ob + 8 * k + i.val))

/-- The message bytes the words `mw 0 .. mw (16 n - 1)` hold. -/
def msgBytes (mw : Nat → Nat) (n : Nat) (w : Nat → BitVec 64) : List UInt8 :=
  stream (fun j => u (w (mw j))) (16 * n)

/-- The initial hash value at `hv`, and bytes `L ..< 64 n` of the message the padding of an
`L`-byte message. -/
def hashRows (hv mw : Nat → Nat) (L n : Nat) : List SlabAndRow :=
  (List.range 8).map (fun i => SlabAndRow.eqLin (wd (hv i)) (h0L i)) ++
    (List.range (64 * n - L)).map fun q =>
      pinByteRow (mw ((L + q) / 4)) ((L + q) % 4) (padByte L n (L + q))

/-- **SHA-256 of the message.** On a trace satisfying `hashRows` and the `n` chained instances,
`n = (L + 8) / 64 + 1`, the last instance's outputs are `sha256` of the first `L` message bytes. -/
theorem hash_sound (w : Nat → BitVec 64) (hv mw : Nat → Nat) (ob L n : Nat)
    (hn : n + 1 = (L + 8) / 64 + 1) (h : ∀ r ∈ hashRows hv mw L (n + 1), r.Sat w)
    (hs : ∀ x ∈ chainInsts hv mw ob (n + 1), ShaSat w x) :
    sha256 ((msgBytes mw (n + 1) w).take L) = digestBytes (outVec ob n w) := by
  have hiv : ∀ (i : Nat) (_ : i < 8), u (w (hv i)) = shaH0[i] := by
    intro i hi
    have hr := (eqLin_sat_iff w _ _).1
      (h (SlabAndRow.eqLin (wd (hv i)) (h0L i)) (List.mem_append_left _
        (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
    rw [eval_word, h0L, eval_const] at hr
    rw [hr, u_ofNat, UInt32.ofNat_toNat]
    simp only [vget, hi, ↓reduceDIte]
  have hc := chain_sound w n hv mw ob shaH0 hs hiv
  have hpad : ∀ p, L ≤ p → p < 64 * (n + 1) →
      (stream (fun j => u (w (mw j))) (16 * (n + 1))).getD p 0 = padByte L (n + 1) p := by
    intro p hp1 hp2
    have hrow := h (pinByteRow (mw ((L + (p - L)) / 4)) ((L + (p - L)) % 4)
        (padByte L (n + 1) (L + (p - L)))) (List.mem_append_right _
          (List.mem_map.2 ⟨p - L, List.mem_range.2 (by omega), rfl⟩))
    rw [show L + (p - L) = p by omega] at hrow
    rw [stream_getD _ _ p (by omega)]
    exact pinByteRow_sound (Nat.mod_lt _ (by decide)) hrow
  refine (sha256_of_stream _ L (n + 1) hn hpad).trans ?_
  congr 1
  apply Vector.ext
  intro i hi8
  rw [outVec, Vector.getElem_ofFn]
  exact (hc i hi8).symm

theorem length_msgBytes (mw : Nat → Nat) (n : Nat) (w : Nat → BitVec 64) :
    (msgBytes mw n w).length = 64 * n := by
  rw [msgBytes, length_stream]
  omega

theorem msgBytes_getD (mw : Nat → Nat) (n : Nat) (w : Nat → BitVec 64) (p : Nat) (hp : p < 64 * n) :
    (msgBytes mw n w).getD p 0 = beByte (u (w (mw (p / 4)))) (p % 4) := by
  rw [msgBytes, stream_getD _ _ p (by omega)]

/-! ## Instances discharged by rows -/

/-- Word `y` is the low 32 bits of word `o`: `w o &&& 0xFFFFFFFF = w y`. -/
def outRow (o y : Nat) : SlabAndRow := ⟨wd o, SlabLin.const 0xFFFFFFFF#64, wd y⟩

open PanZk.Passkey.Sha256Slab (compressRows compressRows_sound sIdx wIdx oIdx) in
/-- The rows computing the instance `x` (24 input words, 8 output words): a compression at fresh
words `n .. n + 935` whose chaining value and block are the instance's input words, and rows naming
its output words: each the low 32 bits of the region's output (`outRow`). -/
def instRows (x : List Nat × List Nat) (n : Nat) : List SlabAndRow :=
  compressRows n ++
    (List.range 8).map (fun i => SlabAndRow.eqLin (wd (sIdx n 0 i)) (wd (x.1.getD i 0))) ++
    (List.range 16).map (fun j => SlabAndRow.eqLin (wd (wIdx n j)) (wd (x.1.getD (8 + j) 0))) ++
    (List.range 8).map fun i => outRow (oIdx n i) (x.2.getD i 0)

theorem low_eq (w : Nat → BitVec 64) (i : Nat) : low 32 w i = (u (w i)).toBitVec := rfl

theorem mask_toNat (x : BitVec 64) : (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem outRow_sat {w : Nat → BitVec 64} {o y : Nat} (h : (outRow o y).Sat w) :
    w y = w o &&& 0xFFFFFFFF#64 := by
  have e : (w o &&& 0xFFFFFFFF#64) ^^^ w y = 0#64 := by
    have := h; unfold outRow SlabAndRow.Sat at this; rwa [eval_word, eval_const, eval_word] at this
  exact (BitVec.xor_eq_zero_iff.1 e).symm

theorem outRow_low {w : Nat → BitVec 64} {o y : Nat} (h : (outRow o y).Sat w) : u (w y) = u (w o) := by
  rw [outRow_sat h]
  unfold u
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, mask_toNat, Nat.mod_mod]

theorem outRow_lt {w : Nat → BitVec 64} {o y : Nat} (h : (outRow o y).Sat w) : (w y).toNat < 2 ^ 32 := by
  rw [outRow_sat h, mask_toNat]
  exact Nat.mod_lt _ (by decide)

open PanZk.Passkey.Sha256Slab (compressRows compressRows_sound sIdx wIdx oIdx) in
/-- **Rows discharge an instance.** -/
theorem instRows_sound (x : List Nat × List Nat) (n : Nat) (w : Nat → BitVec 64) (h1 : x.1.length = 24)
    (h2 : x.2.length = 8) (h : ∀ r ∈ instRows x n, r.Sat w) : ShaSat w x := by
  have row : ∀ r ∈ (List.range 8).map (fun i => SlabAndRow.eqLin (wd (sIdx n 0 i)) (wd (x.1.getD i 0))) ++
      (List.range 16).map (fun j => SlabAndRow.eqLin (wd (wIdx n j)) (wd (x.1.getD (8 + j) 0))) ++
      (List.range 8).map (fun i => outRow (oIdx n i) (x.2.getD i 0)), r.Sat w :=
    fun r hr => h r (by
      unfold instRows
      simp only [List.mem_append] at hr ⊢
      rcases hr with (hr | hr) | hr
      · exact .inl (.inl (.inr hr))
      · exact .inl (.inr hr)
      · exact .inr hr)
  have eq : ∀ {a b : Nat}, SlabAndRow.eqLin (wd a) (wd b) ∈
      (List.range 8).map (fun i => SlabAndRow.eqLin (wd (sIdx n 0 i)) (wd (x.1.getD i 0))) ++
      (List.range 16).map (fun j => SlabAndRow.eqLin (wd (wIdx n j)) (wd (x.1.getD (8 + j) 0))) ++
      (List.range 8).map (fun i => outRow (oIdx n i) (x.2.getD i 0)) → w a = w b :=
    fun hr => by
      have e := (eqLin_sat_iff w _ _).1 (row _ hr)
      rwa [eval_word, eval_word] at e
  let H : Vector UInt32 8 := Vector.ofFn fun i => u (w (x.1.getD i.val 0))
  let M : Vector UInt32 16 := Vector.ofFn fun j => u (w (x.1.getD (8 + j.val) 0))
  have out := compressRows_sound n w H M (fun r hr => h r (by
      unfold instRows; simp only [List.mem_append]; exact .inl (.inl (.inl hr))))
    (fun i hi => by
      rw [eq (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))]
      simp [H])
    (fun j hj => by
      rw [eq (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))]
      simp [M])
  have hin : x.1.map (low 32 w) = H.toList.map UInt32.toBitVec ++ M.toList.map UInt32.toBitVec := by
    apply List.ext_getElem (by simp [h1])
    intro k k1 k2
    have hk : k < 24 := by simpa [h1] using k1
    have xk : x.1[k]'(by omega) = x.1.getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [List.getElem_map, low_eq, xk]
    by_cases k8 : k < 8
    · rw [List.getElem_append_left (by simpa using k8), List.getElem_map, Vector.getElem_toList]
      simp [H]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, Vector.getElem_toList]
      simp only [List.length_map, Vector.length_toList, M, Vector.getElem_ofFn]
      rw [show 8 + (k - 8) = k by omega]
  unfold ShaSat
  rw [hin, Dsig.Curves.Sha256Arx.prog_eval]
  apply List.ext_getElem (by simp [h2])
  intro i i1 i2
  have hi : i < 8 := by simpa [h2] using i1
  have xi : x.2[i]'(by omega) = x.2.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [List.getElem_map, List.getElem_map, low_eq, xi, Vector.getElem_toList,
    outRow_low (row _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))),
    out i hi]

open PanZk.Passkey.Sha256Slab (oIdx) in
/-- **The output words are the low halves.** On a trace satisfying `instRows x n`, each output
word is below `2^32` and is the region's output word masked to its low 32 bits, so it is fixed by
the instance's inputs. -/
theorem instRows_out (x : List Nat × List Nat) (n : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ instRows x n, r.Sat w) (i : Nat) (hi : i < 8) :
    w (x.2.getD i 0) = w (oIdx n i) &&& 0xFFFFFFFF#64 ∧ (w (x.2.getD i 0)).toNat < 2 ^ 32 := by
  have r := h _ (by
    unfold instRows
    exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  exact ⟨outRow_sat r, outRow_lt r⟩

/-- One compression region per instance, from `n`. -/
def instsRows : List (List Nat × List Nat) → Nat → List SlabAndRow
  | [], _ => []
  | x :: xs, n => instRows x n ++ instsRows xs (n + 936)

/-- **Rows discharge instances.** -/
theorem instsRows_sound (w : Nat → BitVec 64) :
    ∀ (xs : List (List Nat × List Nat)) (n : Nat), (∀ x ∈ xs, x.1.length = 24 ∧ x.2.length = 8) →
      (∀ r ∈ instsRows xs n, r.Sat w) → ∀ x ∈ xs, ShaSat w x
  | [], _, _, _ => fun _ hx => nomatch hx
  | x :: xs, n, hs, h => by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact instRows_sound y n w (hs y List.mem_cons_self).1 (hs y List.mem_cons_self).2
        fun r hr => h r (List.mem_append_left _ hr)
    · exact instsRows_sound w xs (n + 936) (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun r hr => h r (List.mem_append_right _ hr)) y hy

/-- Every instance of a chain reads 24 words and writes 8. -/
theorem chainInsts_shape : ∀ (n : Nat) (hv mw : Nat → Nat) (ob : Nat),
    ∀ x ∈ chainInsts hv mw ob n, x.1.length = 24 ∧ x.2.length = 8
  | 0, _, _, _ => fun _ hx => nomatch hx
  | n + 1, hv, mw, ob => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [inst]
    · exact chainInsts_shape n _ _ _ x hx

end PanZk.Passkey.Sha256ArxChain
