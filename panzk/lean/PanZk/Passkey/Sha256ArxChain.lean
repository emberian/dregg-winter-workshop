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

end PanZk.Passkey.Sha256ArxChain
