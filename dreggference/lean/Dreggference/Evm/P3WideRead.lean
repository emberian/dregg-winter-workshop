-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryPublic

/-!
# The byte tables of `P3Wide.init` and the field words `P3Wide.readF` reads

`P3Wide.init table` writes eight rows of 256 words at `table + 8192 a`: entry `e` of row `a` is the
XOR of the columns `P3Wide.columns[8 (7 - a) + b]` over the bits `b` set in `e` (`Rows`). It first
stores the eight generators of each row at entries `128 ..< 136` (`seeds_run`), then fills each row
by doubling: generator `bit` turns the first `2 ^ bit` entries into the first `2 ^ (bit + 1)`
(`extend_nl_run`, straight-line for `bit ≤ 5`; `extend_lp`, a loop of 32-entry tiles for
`bit = 6, 7`). `init_spec` proves it for any base `T < 2^64` (`P3NativeOrdinary` uses `0x5000`, the round
evaluators `0x3800` and `0x4000`), with every byte outside `T ..< T + 65536` unchanged.

`P3Wide.readF T` reads the call-data word at the position held at `p` and XORs, for each of its three limbs and
each of the limb's eight bytes, the table entry the byte selects, the limbs shifted by `2 k`
(`readF_run`, as a function of memory). Over the tables, with the limbs of `x` little-endian at
the call-data bytes (`Limbs`), that word is `rep x` (`readV_eq`, through `rep_pack64`).
-/

namespace Dreggference.Evm.P3WideRead
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryNibble (sel)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

variable {T : Nat}

def opS (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
def dupS (n : Nat) : EvmStmt := opS (0x7f + n)
def cS := EvmDsl.pushNat

def tileS (n : Nat) : EvmStmt :=
  let loop := n > 32
  EvmDsl.seqList ((List.range (min 32 n)).flatMap fun j =>
    [dupS (if loop then 1 else 2), cS (32*j), opS 1, opS 0x51,
     dupS (if loop then 4 else 2), opS 0x18,
     dupS (if loop then 2 else 3), cS (32*(n+j)), opS 1, opS 0x52])

def extendS (bit : Nat) : EvmStmt :=
  let n := 2^bit
  let loop := n > 32
  EvmDsl.seqList [dupS 1, cS (4096+32*bit), opS 1, opS 0x51,
    if loop then EvmDsl.seqList [
      dupS 2, cS (32*n), opS 1, dupS 3,
      EvmDsl.whileDo (EvmDsl.seqList [dupS 2, dupS 2, opS 0x10]) (EvmDsl.seqList [tileS n, cS 1024, opS 1]),
      opS 0x50, opS 0x50] else tileS n,
    opS 0x50]

theorem extend_eq (bit : Nat) : P3Wide.extend bit = extendS bit := rfl

def seedsS (table : Nat) : EvmStmt :=
  EvmDsl.seqList ((List.range 64).map fun j =>
    EvmDsl.mstore (cS (table + 8192*(j/8) + 4096 + 32*(j%8))) (cS P3Wide.columns[j ^^^ 56]!))

theorem init_eq (table : Nat) : P3Wide.init table =
    .seq (seedsS table) (.seq (cS table)
      (.seq (.whileNz (EvmDsl.seqList [cS (table+65536), dupS 2, opS 0x10])
          (EvmDsl.seqList [cS 0, dupS 2, opS 0x52, EvmDsl.seqList ((List.range 8).map extendS), cS 8192, opS 1]))
        (opS 0x50))) := rfl


theorem prun_seqList (cd : Bytes) : ∀ (l : List EvmStmt) (σ : PS),
    prun cd (EvmDsl.seqList l) σ = l.foldlM (fun σ s => prun cd s σ) σ
  | [], σ => rfl
  | [s], σ => by
    show prun cd s σ = _
    simp only [List.foldlM_cons, List.foldlM_nil]
    cases prun cd s σ <;> rfl
  | s :: t :: rest, σ => by
    show (prun cd s σ).bind (prun cd (EvmDsl.seqList (t :: rest))) = _
    rw [List.foldlM_cons]
    cases prun cd s σ with
    | none => rfl
    | some σ' => exact prun_seqList cd (t :: rest) σ'

theorem foldlM_append_opt {α β : Type} (f : β → α → Option β) (l₁ l₂ : List α) (b : β) :
    (l₁ ++ l₂).foldlM f b = (l₁.foldlM f b).bind fun b' => l₂.foldlM f b' := by
  rw [List.foldlM_append]; rfl

/-- Word writes of constants at addresses at least a word apart. -/
theorem puts_val (cd : Bytes) (addr vals : Nat → Nat) : ∀ (l : List Nat) (F : Nat → UInt8) (st : List Nat),
    l.Nodup → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → addr i + 32 ≤ addr j ∨ addr j + 32 ≤ addr i) →
    (∀ i ∈ l, addr i < 2 ^ 256) →
    ∃ G, (l.map fun j => EvmDsl.mstore (cS (addr j)) (cS (vals j))).foldlM (fun σ s => prun cd s σ) (F, st) =
        some (G, st) ∧ (∀ j ∈ l, val G (addr j) = vals j % 2 ^ 256) ∧
        ∀ k, (∀ j ∈ l, k < addr j ∨ addr j + 32 ≤ k) → G k = F k
  | [], F, st, _, _, _ => ⟨F, rfl, by simp, fun _ _ => rfl⟩
  | x :: xs, F, st, hnd, hap, hlt => by
    have e1 : prun cd (EvmDsl.mstore (cS (addr x)) (cS (vals x))) (F, st) =
        some (upd F (addr x) (word (vals x % 2 ^ 256)), st) := by
      have := P3OrdinaryProg.put_run cd (addr x) (vals x) F st
      rwa [Nat.mod_eq_of_lt (hlt x (by simp))] at this
    obtain ⟨G, hG, hv, hf⟩ := puts_val cd addr vals xs (upd F (addr x) (word (vals x % 2 ^ 256))) st
      (List.nodup_cons.mp hnd).2 (fun i hi j hj => hap i (by simp [hi]) j (by simp [hj]))
      (fun i hi => hlt i (by simp [hi]))
    refine ⟨G, ?_, fun j hj => ?_, fun k hk => ?_⟩
    · rw [List.map_cons, List.foldlM_cons]; simp only [e1]; exact hG
    · rcases List.mem_cons.mp hj with rfl | hj
      · have hx := (List.nodup_cons.mp hnd).1
        rw [val_congr (G := G) (F := upd F (addr j) (word (vals j % 2 ^ 256))) fun k k1 k2 => hf k fun i hi => by
          have := hap j (by simp) i (by simp [hi]) (fun e => hx (e ▸ hi)); omega]
        exact val_upd_same _ _ (Nat.mod_lt _ (by decide))
      · exact hv j hj
    · rw [hf k fun j hj => hk j (by simp [hj])]
      exact upd_apart F _ _ (by rw [word_length]; exact hk x (by simp))

/-! ## The byte tables -/

/-- Generator `b` of row `a`: the column of bit `8 (7 - a) + b`. -/
def colw (a b : Nat) : Nat := P3Wide.columns[8 * (7 - a) + b]!

/-- Entry `e` of row `a` of the tables at `T`. -/
def rowA (T a e : Nat) : Nat := T + 8192 * a + 32 * e

theorem columns_lt : ∀ i : Fin 64, P3Wide.columns[i.val]! < 2 ^ 256 := by decide +kernel

theorem colw_lt {a b : Nat} (ha : a < 8) (hb : b < 8) : colw a b < 2 ^ 256 :=
  columns_lt ⟨8 * (7 - a) + b, by omega⟩

theorem xor56 : ∀ j : Fin 64, j.val ^^^ 56 = 8 * (7 - j.val / 8) + j.val % 8 := by decide

theorem seeds_run (hT : T < 2 ^ 64) (cd : Bytes) (F : Nat → UInt8) (st : List Nat) :
    ∃ G, prun cd (seedsS T) (F, st) = some (G, st) ∧
      (∀ a b, a < 8 → b < 8 → val G (rowA T a (128 + b)) = colw a b) ∧
      ∀ k, (k < T ∨ T + 65536 ≤ k) → G k = F k := by
  obtain ⟨G, hG, hv, hf⟩ := puts_val cd (fun j => T + 8192 * (j / 8) + 4096 + 32 * (j % 8))
    (fun j => P3Wide.columns[j ^^^ 56]!) (List.range 64) F st List.nodup_range
    (fun i hi j hj hij => by simp at hi hj; omega) (fun i hi => by simp at hi; omega)
  refine ⟨G, by rw [seedsS, prun_seqList]; exact hG, fun a b ha hb => ?_, fun k hk => hf k fun j hj => ?_⟩
  · have := hv (8 * a + b) (by simp; omega)
    rw [show T + 8192 * ((8 * a + b) / 8) + 4096 + 32 * ((8 * a + b) % 8) = rowA T a (128 + b) by
      unfold rowA; omega, xor56 ⟨8 * a + b, by omega⟩] at this
    simp only at this
    rw [this, show (8 * a + b) / 8 = a by omega, show (8 * a + b) % 8 = b by omega,
      Nat.mod_eq_of_lt (columns_lt ⟨_, by omega⟩)]; rfl
  · simp at hj; omega

set_option maxRecDepth 100000

theorem dup1_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (r : List Nat) :
    prun cd (dupS 1) (G, a :: r) = some (G, a :: a :: r) := rfl
theorem dup2_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (dupS 2) (G, a :: b :: r) = some (G, b :: a :: b :: r) := rfl
theorem dup3_run (cd : Bytes) (G : Nat → UInt8) (a b c : Nat) (r : List Nat) :
    prun cd (dupS 3) (G, a :: b :: c :: r) = some (G, c :: a :: b :: c :: r) := rfl
theorem dup4_run (cd : Bytes) (G : Nat → UInt8) (a b c d : Nat) (r : List Nat) :
    prun cd (dupS 4) (G, a :: b :: c :: d :: r) = some (G, d :: a :: b :: c :: d :: r) := rfl
theorem add_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 1) (G, a :: b :: r) = some (G, (a + b) % 2 ^ 256 :: r) := rfl
theorem mload_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (r : List Nat) :
    prun cd (opS 0x51) (G, a :: r) = some (G, val G a :: r) := rfl
theorem mstore_run (cd : Bytes) (G : Nat → UInt8) (a v : Nat) (r : List Nat) :
    prun cd (opS 0x52) (G, a :: v :: r) = some (upd G a (word v), r) := rfl
theorem xor_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 0x18) (G, a :: b :: r) = some (G, (a ^^^ b) :: r) := rfl
theorem pop_run (cd : Bytes) (G : Nat → UInt8) (a : Nat) (r : List Nat) :
    prun cd (opS 0x50) (G, a :: r) = some (G, r) := rfl
theorem lt_run' (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 0x10) (G, a :: b :: r) = some (G, (if a < b then 1 else 0) :: r) := rfl
theorem push_run (cd : Bytes) (G : Nat → UInt8) (k : Nat) (r : List Nat) :
    prun cd (cS k) (G, r) = some (G, k % 2 ^ 256 :: r) := prun_pushNat cd k G r

theorem bind_some' {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem step_nl_run (cd : Bytes) (G : Nat → UInt8) (g base n j : Nat) (hj : 32 * (n + j) < 2 ^ 256) :
    [dupS 2, cS (32 * j), opS 1, opS 0x51, dupS 2, opS 0x18, dupS 3, cS (32 * (n + j)), opS 1, opS 0x52].foldlM
      (fun σ s => prun cd s σ) (G, [g, base]) =
      some (upd G ((32 * (n + j) + base) % 2 ^ 256) (word (g ^^^ val G ((32 * j + base) % 2 ^ 256))), [g, base]) := by
  simp only [List.foldlM_cons, List.foldlM_nil, dup1_run, dup2_run, dup3_run, dup4_run, push_run,
    add_run, mload_run, xor_run, mstore_run, bind_some', Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt (show 32 * j < 2 ^ 256 by omega)]
  rfl

theorem step_lp_run (cd : Bytes) (G : Nat → UInt8) (cur en g base n j : Nat) (hj : 32 * (n + j) < 2 ^ 256) :
    [dupS 1, cS (32 * j), opS 1, opS 0x51, dupS 4, opS 0x18, dupS 2, cS (32 * (n + j)), opS 1, opS 0x52].foldlM
      (fun σ s => prun cd s σ) (G, [cur, en, g, base]) =
      some (upd G ((32 * (n + j) + cur) % 2 ^ 256) (word (g ^^^ val G ((32 * j + cur) % 2 ^ 256))),
        [cur, en, g, base]) := by
  simp only [List.foldlM_cons, List.foldlM_nil, dup1_run, dup2_run, dup3_run, dup4_run, push_run,
    add_run, mload_run, xor_run, mstore_run, bind_some', Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt (show 32 * j < 2 ^ 256 by omega)]
  rfl

def stepNL (n j : Nat) : List EvmStmt :=
  [dupS 2, cS (32 * j), opS 1, opS 0x51, dupS 2, opS 0x18, dupS 3, cS (32 * (n + j)), opS 1, opS 0x52]
def stepLP (n j : Nat) : List EvmStmt :=
  [dupS 1, cS (32 * j), opS 1, opS 0x51, dupS 4, opS 0x18, dupS 2, cS (32 * (n + j)), opS 1, opS 0x52]

theorem tile_nl_eq {n : Nat} (h : n ≤ 32) : tileS n = EvmDsl.seqList ((List.range n).flatMap (stepNL n)) := by
  unfold tileS
  rw [Nat.min_eq_right h]
  simp only [show ¬ (n > 32) by omega, ↓reduceIte]
  rfl

theorem tile_lp_eq {n : Nat} (h : 32 < n) : tileS n = EvmDsl.seqList ((List.range 32).flatMap (stepLP n)) := by
  unfold tileS
  rw [Nat.min_eq_left (by omega)]
  simp only [show n > 32 by omega, ↓reduceIte]
  rfl

theorem sel_lt' (ws : Nat → Nat) : ∀ n e, (∀ k, k < n → ws k < 2 ^ 256) → sel ws n e < 2 ^ 256
  | 0, _, _ => by simp [sel]
  | n + 1, e, h => by
    show sel ws n e ^^^ _ < _
    exact Nat.xor_lt_two_pow (sel_lt' ws n e fun k hk => h k (by omega)) (by split; exact h n (by omega); simp)

theorem pow_le128 {bit : Nat} (h : bit < 8) : 2 ^ bit ≤ 128 := by
  have : 2 ^ bit ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using this

/-! ## One row -/

section Row
variable (T : Nat) (G0 : Nat → UInt8) (a : Nat)

/-- Doubling row `a` for generator `bit`: `m` new entries written. -/
structure DblAt (G : Nat → UInt8) (bit m : Nat) : Prop where
  low : ∀ e, e < 2 ^ bit → val G (rowA T a e) = sel (colw a) bit e
  high : ∀ e, e < m → val G (rowA T a (2 ^ bit + e)) = sel (colw a) (bit + 1) (2 ^ bit + e)
  seeds : ∀ b, bit < b → b < 8 → val G (rowA T a (128 + b)) = colw a b
  frame : ∀ k, (k < rowA T a 0 ∨ rowA T a 256 ≤ k) → G k = G0 k
  hm : m ≤ 2 ^ bit
  hbit : bit < 8
  ha : a < 8
  fit : T < 2 ^ 64

/-- Row `a` holds its first `2 ^ bit` entries and the generators from `bit` on. -/
structure ExtAt (G : Nat → UInt8) (bit : Nat) : Prop where
  low : ∀ e, e < 2 ^ bit → val G (rowA T a e) = sel (colw a) bit e
  seeds : ∀ b, bit ≤ b → b < 8 → val G (rowA T a (128 + b)) = colw a b
  frame : ∀ k, (k < rowA T a 0 ∨ rowA T a 256 ≤ k) → G k = G0 k
  hbit : bit ≤ 8
  ha : a < 8
  fit : T < 2 ^ 64

theorem DblAt.next {G : Nat → UInt8} {bit m : Nat} (h : DblAt T G0 a G bit m) (hm : m < 2 ^ bit) :
    DblAt T G0 a (upd G (rowA T a (2 ^ bit + m)) (word (colw a bit ^^^ val G (rowA T a m)))) bit (m + 1) := by
  have hp := pow_le128 h.hbit
  have hb := h.hbit
  have ha := h.ha
  have hv : colw a bit ^^^ val G (rowA T a m) = sel (colw a) (bit + 1) (2 ^ bit + m) := by
    rw [h.low m hm, P3OrdinaryNibble.sel_high _ _ hm]
  have hlt : colw a bit ^^^ val G (rowA T a m) < 2 ^ 256 := Nat.xor_lt_two_pow (colw_lt ha hb) (val_lt _ _)
  have ap (e : Nat) (he : e ≠ 2 ^ bit + m) :
      val (upd G (rowA T a (2 ^ bit + m)) (word (colw a bit ^^^ val G (rowA T a m)))) (rowA T a e) = val G (rowA T a e) :=
    val_upd_apart _ _ (word_length _) (by unfold rowA; omega)
  refine ⟨fun e he => ?_, fun e he => ?_, fun b h1 h2 => ?_, fun k hk => ?_, by omega, hb, ha, h.fit⟩
  · rw [ap e (by omega)]; exact h.low e he
  · by_cases em : e = m
    · subst em; rw [val_upd_same _ _ hlt, hv]
    · rw [ap _ (by omega)]; exact h.high e (by omega)
  · have : 2 ^ bit + m < 128 := by
      by_cases b7 : bit = 7
      · omega
      · have : 2 ^ bit ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
        simp at this; omega
    rw [ap _ (by omega)]; exact h.seeds b h1 h2
  · rw [P3OrdinaryNibble.up_apart _ _ _ _ (by unfold rowA at *; omega)]; exact h.frame k hk

theorem DblAt.close {G : Nat → UInt8} {bit : Nat} (h : DblAt T G0 a G bit (2 ^ bit)) : ExtAt T G0 a G (bit + 1) := by
  have := h.hbit
  refine ⟨fun e he => ?_, fun b h1 h2 => h.seeds b (by omega) h2, h.frame, by omega, h.ha, h.fit⟩
  by_cases hl : e < 2 ^ bit
  · rw [h.low e hl, P3OrdinaryNibble.sel_low _ _ hl]
  · have he' : e < 2 ^ bit * 2 := by rw [← Nat.pow_succ]; exact he
    have := h.high (e - 2 ^ bit) (by omega)
    rwa [show 2 ^ bit + (e - 2 ^ bit) = e by omega] at this

theorem ExtAt.start {G : Nat → UInt8} {bit : Nat} (h : ExtAt T G0 a G bit) (hb : bit < 8) : DblAt T G0 a G bit 0 :=
  ⟨h.low, fun e he => absurd he (Nat.not_lt_zero e), fun b h1 h2 => h.seeds b (by omega) h2, h.frame,
    Nat.zero_le _, hb, h.ha, h.fit⟩

theorem tile_nl (cd : Bytes) {bit : Nat} (hb : bit ≤ 5) : ∀ m, m ≤ 2 ^ bit → ∀ G, DblAt T G0 a G bit 0 →
    ∃ G', ((List.range m).flatMap (stepNL (2 ^ bit))).foldlM (fun σ s => prun cd s σ) (G, [colw a bit, rowA T a 0]) =
      some (G', [colw a bit, rowA T a 0]) ∧ DblAt T G0 a G' bit m
  | 0, _, G, h => ⟨G, rfl, h⟩
  | m + 1, hm, G, h => by
    obtain ⟨G1, e1, h1⟩ := tile_nl cd hb m (by omega) G h
    have hp := pow_le128 h1.hbit
    have hf := h1.fit
    have ha := h1.ha
    refine ⟨_, ?_, h1.next T G0 a (by omega)⟩
    rw [List.range_succ, List.flatMap_append, foldlM_append_opt, e1, Option.bind_some,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, stepNL, step_nl_run _ _ _ _ _ _ (by omega)]
    rw [show (32 * (2 ^ bit + m) + rowA T a 0) % 2 ^ 256 = rowA T a (2 ^ bit + m) by
        unfold rowA; rw [Nat.mod_eq_of_lt (by omega)]; omega,
      show (32 * m + rowA T a 0) % 2 ^ 256 = rowA T a m by unfold rowA; rw [Nat.mod_eq_of_lt (by omega)]; omega]

theorem tile_lp (cd : Bytes) {bit t : Nat} (hb : 5 < bit) (en base : Nat) : ∀ m, m ≤ 32 → 32 * t + m ≤ 2 ^ bit →
    ∀ G, DblAt T G0 a G bit (32 * t) →
    ∃ G', ((List.range m).flatMap (stepLP (2 ^ bit))).foldlM (fun σ s => prun cd s σ)
        (G, [rowA T a (32 * t), en, colw a bit, base]) =
      some (G', [rowA T a (32 * t), en, colw a bit, base]) ∧ DblAt T G0 a G' bit (32 * t + m)
  | 0, _, _, G, h => ⟨G, rfl, h⟩
  | m + 1, hm, ht, G, h => by
    obtain ⟨G1, e1, h1⟩ := tile_lp cd hb en base m (by omega) (by omega) G h
    have hp := pow_le128 h1.hbit
    have hf := h1.fit
    have ha := h1.ha
    refine ⟨_, ?_, h1.next T G0 a (by omega)⟩
    rw [List.range_succ, List.flatMap_append, foldlM_append_opt, e1, Option.bind_some,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, stepLP, step_lp_run _ _ _ _ _ _ _ _ (by omega)]
    rw [show (32 * (2 ^ bit + m) + rowA T a (32 * t)) % 2 ^ 256 = rowA T a (2 ^ bit + (32 * t + m)) by
        unfold rowA; rw [Nat.mod_eq_of_lt (by omega)]; omega,
      show (32 * m + rowA T a (32 * t)) % 2 ^ 256 = rowA T a (32 * t + m) by
        unfold rowA; rw [Nat.mod_eq_of_lt (by omega)]; omega]

end Row

/-! ## Hoare steps over a stack -/

section Steps
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem hp (hR : HaltOk R) {a b : EvmStmt} {F F' : Nat → UInt8} {st st' : List Nat} {Q : Frame.State → Prop}
    (e : prun ctx.calldata a (F, st) = some (F', st'))
    (h : EvmHoare fns ctx rank hidden (Line w F' st') Q R b) :
    EvmHoare fns ctx rank hidden (Line w F st) Q R (.seq a b) :=
  hoare_seq (prun_sound hR a e) h

theorem hq (hR : HaltOk R) {a : EvmStmt} {F F' : Nat → UInt8} {st st' : List Nat} {Q : Frame.State → Prop}
    (e : prun ctx.calldata a (F, st) = some (F', st')) (hQ : ∀ s, Line w F' st' s → Q s) :
    EvmHoare fns ctx rank hidden (Line w F st) Q R a :=
  Tactics.hoare_weaken (fun _ h => h) hQ (fun _ h => h) (prun_sound hR a e)

theorem branch_st {F : Nat → UInt8} {c : Nat} {st : List Nat} {Ib Q : Frame.State → Prop}
    (hb : c ≠ 0 → ∀ t, Line w F st t → Ib t) (hq : c = 0 → ∀ t, Line w F st t → Q t)
    {s : Frame.State} (hs : Line w F (c :: st) s) : Branch Ib Q s := by
  obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
  refine ⟨x, rest, hl, fun t k e => ⟨fun hc => hb ?_ t ?_, fun hc => hq ?_ t ?_⟩⟩
  · intro h0; apply hc; apply U256.toNat_inj; rw [hx, h0]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e, hr]⟩
  · rw [← hx, hc]; rfl
  · exact ⟨k.1.trans hs.1, k.2.trans hs.2.1, by rw [e, hr]⟩

theorem cond_st (hR : HaltOk R) {F : Nat → UInt8} {c : Nat} {st : List Nat} {Ib Q : Frame.State → Prop}
    {cond : EvmStmt} (e : prun ctx.calldata cond (F, st) = some (F, c :: st))
    (hb : c ≠ 0 → ∀ t, Line w F st t → Ib t) (hq : c = 0 → ∀ t, Line w F st t → Q t) :
    EvmHoare fns ctx rank hidden (Line w F st) (Branch Ib Q) R cond :=
  Tactics.hoare_weaken (fun _ h => h) (fun _ h => branch_st hb hq h) (fun _ h => h) (prun_sound hR _ e)

end Steps

/-! ## Extending a row by one generator -/

section Extend
variable (T : Nat) (G0 : Nat → UInt8) (a : Nat)

theorem seed_addr (hT : T < 2 ^ 64) (bit : Nat) (ha : a < 8) (hb : bit < 8) :
    ((4096 + 32 * bit) % 2 ^ 256 + rowA T a 0) % 2 ^ 256 = rowA T a (128 + bit) := by
  unfold rowA; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem extend_nl_run (cd : Bytes) {bit : Nat} (hb : bit ≤ 5) {G : Nat → UInt8} (h : ExtAt T G0 a G bit) :
    ∃ G', prun cd (extendS bit) (G, [rowA T a 0]) = some (G', [rowA T a 0]) ∧ ExtAt T G0 a G' (bit + 1) := by
  have hp5 : 2 ^ bit ≤ 32 := by
    have : 2 ^ bit ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hb
    simpa using this
  obtain ⟨G', e', h'⟩ := tile_nl T G0 a cd hb (2 ^ bit) (Nat.le_refl _) G (h.start T G0 a (by omega))
  refine ⟨G', ?_, h'.close T G0 a⟩
  have hg : val G (((4096 + 32 * bit) % 2 ^ 256 + rowA T a 0) % 2 ^ 256) = colw a bit := by
    rw [seed_addr T a h.fit bit h.ha (by omega)]; exact h.seeds bit (Nat.le_refl _) (by omega)
  unfold extendS
  simp only [show ¬ (2 ^ bit > 32) by omega, ↓reduceIte, prun_seqList, List.foldlM_cons, List.foldlM_nil,
    dup1_run, push_run, add_run, mload_run, bind_some', hg]
  rw [tile_nl_eq hp5, prun_seqList, e']
  rfl

theorem cond_lp_run (cd : Bytes) (G : Nat → UInt8) (cur en g base : Nat) :
    prun cd (EvmDsl.seqList [dupS 2, dupS 2, opS 0x10]) (G, [cur, en, g, base]) =
      some (G, [if cur < en then 1 else 0, cur, en, g, base]) := by
  simp only [prun_seqList, List.foldlM_cons, List.foldlM_nil, dup2_run, lt_run', bind_some']; rfl

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem extend_lp (hR : HaltOk R) (hE : ∀ e, R (.error e)) {bit : Nat} (hb5 : 5 < bit) {G : Nat → UInt8}
    (h : ExtAt T G0 a G bit) (hb8 : bit < 8) :
    EvmHoare fns ctx rank hidden (Line w G [rowA T a 0])
      (fun s => ∃ G', Line w G' [rowA T a 0] s ∧ ExtAt T G0 a G' (bit + 1)) R (extendS bit) := by
  have ha := h.ha
  have hpw := pow_le128 hb8
  have hf := h.fit
  have h64 : 2 ^ 6 ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.reducePow] at h64
  have h32 : 2 ^ bit = 2 ^ (bit - 5) * 32 := by
    rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega : 5 ≤ bit)]
  have hg : val G (((4096 + 32 * bit) % 2 ^ 256 + rowA T a 0) % 2 ^ 256) = colw a bit := by
    rw [seed_addr T a h.fit bit ha hb8]; exact h.seeds bit (Nat.le_refl _) hb8
  unfold extendS
  simp only [show 2 ^ bit > 32 by omega, ↓reduceIte, EvmDsl.seqList, EvmDsl.whileDo]
  refine hp hR (dup1_run _ _ _ _) (hp hR (push_run _ _ _ _) (hp hR (add_run _ _ _ _ _) (hp hR (mload_run _ _ _ _) ?_)))
  rw [hg]
  refine hoare_seq (M := fun s => ∃ G', Line w G' [colw a bit, rowA T a 0] s ∧ ExtAt T G0 a G' (bit + 1))
    (hp hR (dup2_run _ _ _ _ _) (hp hR (push_run _ _ _ _) (hp hR (add_run _ _ _ _ _)
    (hp hR (dup3_run _ _ _ _ _ _) ?_)))) (fun s ⟨G', hs, h'⟩ => hq hR (pop_run _ _ _ _) (fun t ht => ⟨G', ht, h'⟩) s hs)
  have een : (32 * 2 ^ bit % 2 ^ 256 + rowA T a 0) % 2 ^ 256 = rowA T a (2 ^ bit) := by
    unfold rowA; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [een]
  let st (t : Nat) : List Nat := [rowA T a (32 * t), rowA T a (2 ^ bit), colw a bit, rowA T a 0]
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ G t, Line w G (st t) s ∧ DblAt T G0 a G bit (32 * t))
      (fun s => ∃ G, Line w G (st (2 ^ (bit - 5))) s ∧ DblAt T G0 a G bit (2 ^ bit)) R
      (.whileNz (.seq (dupS 2) (.seq (dupS 2) (opS 0x10))) (.seq (tileS (2 ^ bit)) (.seq (cS 1024) (opS 1)))) := by
    refine hoare_while hR hE (Ib := fun s => ∃ G t, Line w G (st t) s ∧ DblAt T G0 a G bit (32 * t) ∧ 32 * t < 2 ^ bit)
      (fun s t' ⟨G, t, hs, ha⟩ k e => ⟨G, t, line_stable w G _ s t' hs k e, ha⟩) ?_ ?_
    · refine hoare_ex fun G => hoare_ex fun t => ?_
      intro s ⟨hs, hd⟩
      have hm := hd.hm
      refine cond_st hR (cond_lp_run ctx.calldata G _ _ _ _) (fun hc t' ht => ⟨G, t, ht, hd, ?_⟩)
        (fun hc t' ht => ⟨G, ?_, ?_⟩) s hs
      · exact Classical.byContradiction fun hn => hc (by rw [if_neg (by unfold rowA; omega)])
      · have : 32 * t = 2 ^ bit := Classical.byContradiction fun hn => by
          rw [if_pos (by unfold rowA; omega)] at hc; exact absurd hc (by decide)
        have e2 : t = 2 ^ (bit - 5) := by omega
        subst e2; exact ht
      · have : 32 * t = 2 ^ bit := Classical.byContradiction fun hn => by
          rw [if_pos (by unfold rowA; omega)] at hc; exact absurd hc (by decide)
        rwa [this] at hd
    · refine hoare_ex fun G => hoare_ex fun t => ?_
      intro s ⟨hs, hd, ht⟩
      obtain ⟨G', e', h'⟩ := tile_lp T G0 a ctx.calldata (t := t) hb5 (rowA T a (2 ^ bit)) (rowA T a 0) 32 (Nat.le_refl _)
        (by omega) G hd
      refine hp hR (a := tileS (2 ^ bit)) (F' := G') (st' := st t) ?_ (hp hR (push_run _ _ _ _)
        (hq hR (add_run _ _ _ _ _) fun u hu => ⟨G', t + 1, ?_, by rw [show 32 * (t + 1) = 32 * t + 32 by omega]; exact h'⟩)) s hs
      · rw [tile_lp_eq (by omega), prun_seqList]; exact e'
      · have : (1024 % 2 ^ 256 + rowA T a (32 * t)) % 2 ^ 256 = rowA T a (32 * (t + 1)) := by
          unfold rowA; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [this] at hu; exact hu
  refine hoare_seq (Tactics.hoare_weaken (fun s hs => ⟨G, 0, hs, h.start T G0 a hb8⟩) (fun _ h => h) (fun _ h => h) loop) ?_
  refine hoare_ex fun G' => ?_
  intro s ⟨hs, hd⟩
  exact hp hR (pop_run _ _ _ _) (hq hR (pop_run _ _ _ _) fun t ht => ⟨G', ht, hd.close T G0 a⟩) s hs

end Extend

/-! ## The eight rows -/

section Init
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem ext_step (hR : HaltOk R) (hE : ∀ e, R (.error e)) (G0 : Nat → UInt8) (a bit : Nat) (hb : bit < 8) :
    EvmHoare fns ctx rank hidden (fun s => ∃ G, Line w G [rowA T a 0] s ∧ ExtAt T G0 a G bit)
      (fun s => ∃ G, Line w G [rowA T a 0] s ∧ ExtAt T G0 a G (bit + 1)) R (extendS bit) := by
  refine hoare_ex fun G => ?_
  intro s ⟨hs, h⟩
  by_cases h5 : bit ≤ 5
  · obtain ⟨G', e, h'⟩ := extend_nl_run T G0 a ctx.calldata h5 h
    exact hq hR e (fun t ht => ⟨G', ht, h'⟩) s hs
  · exact extend_lp T G0 a hR hE (by omega) h hb s hs

theorem extends_eq : EvmDsl.seqList ((List.range 8).map extendS) =
    .seq (extendS 0) (.seq (extendS 1) (.seq (extendS 2) (.seq (extendS 3)
      (.seq (extendS 4) (.seq (extendS 5) (.seq (extendS 6) (extendS 7))))))) := rfl

/-- Rows below `a` built, the generators of the rows from `a` on in place. -/
structure RowsAt (T : Nat) (F1 G : Nat → UInt8) (a : Nat) : Prop where
  done : ∀ a' e, a' < a → e < 256 → val G (rowA T a' e) = sel (colw a') 8 e
  seeds : ∀ a' b, a ≤ a' → a' < 8 → b < 8 → val G (rowA T a' (128 + b)) = colw a' b
  frame : ∀ k, (k < T ∨ T + 65536 ≤ k) → G k = F1 k
  ha : a ≤ 8
  fit : T < 2 ^ 64

theorem row_body (hR : HaltOk R) (hE : ∀ e, R (.error e)) (F1 : Nat → UInt8) (a : Nat) (ha : a < 8)
    {G : Nat → UInt8} (h : RowsAt T F1 G a) :
    EvmHoare fns ctx rank hidden (Line w G [rowA T a 0])
      (fun s => ∃ G', Line w G' [rowA T (a + 1) 0] s ∧ RowsAt T F1 G' (a + 1)) R
      (EvmDsl.seqList [cS 0, dupS 2, opS 0x52, EvmDsl.seqList ((List.range 8).map extendS), cS 8192, opS 1]) := by
  have e0 : prun ctx.calldata (EvmDsl.seqList [cS 0, dupS 2, opS 0x52]) (G, [rowA T a 0]) =
      some (upd G (rowA T a 0) (word 0), [rowA T a 0]) := by
    simp only [prun_seqList, List.foldlM_cons, List.foldlM_nil, push_run, dup2_run, mstore_run, bind_some']; rfl
  have x0 : ExtAt T G a (upd G (rowA T a 0) (word 0)) 0 := by
    refine ⟨fun e he => ?_, fun b _ hb => ?_, fun k hk => ?_, by omega, ha, h.fit⟩
    · obtain rfl : e = 0 := by simpa using he
      rw [val_upd_same _ _ (by decide)]; rfl
    · rw [val_upd_apart _ _ (word_length _) (by unfold rowA; omega)]; exact h.seeds a b (Nat.le_refl _) ha hb
    · exact P3OrdinaryNibble.up_apart _ _ _ _ (by unfold rowA at *; omega)
  have exts := hoare_seq (ext_step (T := T) (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w) hR hE G a 0 (by decide))
    (hoare_seq (ext_step (T := T) hR hE G a 1 (by decide)) (hoare_seq (ext_step (T := T) hR hE G a 2 (by decide))
    (hoare_seq (ext_step (T := T) hR hE G a 3 (by decide)) (hoare_seq (ext_step (T := T) hR hE G a 4 (by decide))
    (hoare_seq (ext_step (T := T) hR hE G a 5 (by decide)) (hoare_seq (ext_step (T := T) hR hE G a 6 (by decide))
    (ext_step (T := T) hR hE G a 7 (by decide))))))))
  rw [← extends_eq] at exts
  show EvmHoare _ _ _ _ _ _ _ (.seq (cS 0) (.seq (dupS 2) (.seq (opS 0x52) (.seq _ (.seq (cS 8192) (opS 1))))))
  refine hp hR (push_run _ _ _ _) (hp hR (dup2_run _ _ _ _ _) (hp hR (mstore_run _ _ _ _ _) ?_))
  refine hoare_seq (Tactics.hoare_weaken (fun s hs => ⟨_, hs, x0⟩) (fun _ h => h) (fun _ h => h) exts) ?_
  refine hoare_ex fun G8 => ?_
  intro s ⟨hs, h8⟩
  have hf := h.fit
  refine hp hR (push_run _ _ _ _) (hq hR (add_run _ _ _ _ _) fun t ht => ⟨G8, ?_, ?_⟩) s hs
  · have : (8192 % 2 ^ 256 + rowA T a 0) % 2 ^ 256 = rowA T (a + 1) 0 := by
      unfold rowA; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rwa [this] at ht
  · have fr : ∀ k, (k < rowA T a 0 ∨ rowA T a 256 ≤ k) → G8 k = G k := h8.frame
    refine ⟨fun a' e ha' he => ?_, fun a' b h1 h2 hb => ?_, fun k hk => ?_, by omega, hf⟩
    · by_cases ea : a' = a
      · subst ea; exact h8.low e (by simpa using he)
      · rw [val_congr (G := G8) (F := G) fun k k1 k2 => fr k (by unfold rowA at *; omega)]
        exact h.done a' e (by omega) he
    · rw [val_congr (G := G8) (F := G) fun k k1 k2 => fr k (by unfold rowA at *; omega)]
      exact h.seeds a' b (by omega) h2 hb
    · rw [fr k (by unfold rowA; omega)]; exact h.frame k hk

/-- The 64 KiB of byte tables at `T`: entry `e` of row `a` is the XOR of the generators of
the bits set in `e`. -/
def Rows (T : Nat) (G : Nat → UInt8) : Prop := ∀ a e, a < 8 → e < 256 → val G (rowA T a e) = sel (colw a) 8 e

/-- **`P3Wide.init T`** writes the eight byte tables and no byte outside `T ..< T + 65536`. -/
theorem init_spec (hT : T < 2 ^ 64) (hR : HaltOk R) (hE : ∀ e, R (.error e)) (F : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => ∃ G, Line w G [] s ∧ Rows T G ∧ ∀ k, (k < T ∨ T + 65536 ≤ k) → G k = F k) R
      (P3Wide.init T) := by
  obtain ⟨F1, e1, hs1, hf1⟩ := seeds_run hT ctx.calldata F []
  rw [init_eq]
  refine hp hR e1 (hp hR (push_run _ _ _ _) ?_)
  have rows0 : RowsAt T F1 F1 0 := ⟨fun a' e h => absurd h (by omega), fun a' b _ h1 h2 => hs1 a' b h1 h2,
    fun _ _ => rfl, by omega, hT⟩
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ G a, Line w G [rowA T a 0] s ∧ RowsAt T F1 G a)
      (fun s => ∃ G, Line w G [rowA T 8 0] s ∧ RowsAt T F1 G 8) R
      (.whileNz (EvmDsl.seqList [cS (T + 65536), dupS 2, opS 0x10])
        (EvmDsl.seqList [cS 0, dupS 2, opS 0x52, EvmDsl.seqList ((List.range 8).map extendS), cS 8192, opS 1])) := by
    refine hoare_while hR hE (Ib := fun s => ∃ G a, Line w G [rowA T a 0] s ∧ RowsAt T F1 G a ∧ a < 8)
      (fun s t' ⟨G, a, hs, ha⟩ k e => ⟨G, a, line_stable w G _ s t' hs k e, ha⟩) ?_ ?_
    · refine hoare_ex fun G => hoare_ex fun a => ?_
      intro s ⟨hs, hr⟩
      have := hr.ha
      have ec : prun ctx.calldata (EvmDsl.seqList [cS (T + 65536), dupS 2, opS 0x10]) (G, [rowA T a 0]) =
          some (G, [if rowA T a 0 < T + 65536 then 1 else 0, rowA T a 0]) := by
        simp only [prun_seqList, List.foldlM_cons, List.foldlM_nil, push_run, dup2_run, lt_run', bind_some',
          Nat.mod_eq_of_lt (show T + 65536 < 2 ^ 256 by omega)]; rfl
      refine cond_st hR ec (fun hc t ht => ⟨G, a, ht, hr, ?_⟩) (fun hc t ht => ⟨G, ?_⟩) s hs
      · exact Classical.byContradiction fun hn => hc (by rw [if_neg (by unfold rowA; omega)])
      · have : a = 8 := Classical.byContradiction fun hn => by
          rw [if_pos (by unfold rowA; omega)] at hc; exact absurd hc (by decide)
        subst this; exact ⟨ht, hr⟩
    · refine hoare_ex fun G => hoare_ex fun a => ?_
      intro s ⟨hs, hr, ha⟩
      exact Tactics.hoare_weaken (fun _ h => h) (fun t ⟨G', ht, h'⟩ => ⟨G', a + 1, ht, h'⟩) (fun _ h => h)
        (row_body hR hE F1 a ha hr) s hs
  have e5 : T % 2 ^ 256 = rowA T 0 0 := by unfold rowA; rw [Nat.mod_eq_of_lt (by omega)]; rfl
  refine hoare_seq (Tactics.hoare_weaken (fun s hs => ⟨F1, 0, by rwa [e5] at hs, rows0⟩) (fun _ h => h)
    (fun _ h => h) loop) ?_
  refine hoare_ex fun G => ?_
  intro s ⟨hs, hr⟩
  exact hq hR (pop_run _ _ _ _) (fun t ht => ⟨G, ht, fun a e ha he => hr.done a e ha he,
    fun k hk => (hr.frame k hk).trans (hf1 k hk)⟩) s hs

end Init

section Read

def byteL (T k j depth : Nat) : List EvmStmt :=
  [dupS depth, cS (187 + 8 * j - 64 * k), opS 0x1c, cS 8160, opS 0x16, cS (T + 8192 * j), opS 1, opS 0x51]

def chunkL (T k : Nat) : List EvmStmt :=
  let depth := if k == 0 then 1 else 2
  byteL T k 0 depth ++ ((List.range 7).flatMap fun j => byteL T k (j + 1) (depth + 1) ++ [opS 0x18]) ++
    (if k == 0 then [] else [cS (2 * k), opS 0x1b, opS 0x18])

theorem readF_eq (src : EvmStmt) : P3Wide.readF T src =
    EvmDsl.seqList ([EvmDsl.eCalldataLoad src] ++ (List.range 3).flatMap (chunkL T) ++ [opS 0x90, opS 0x50]) := rfl

theorem dup_run (cd : Bytes) (G : Nat → UInt8) {d : Nat} (h1 : 1 ≤ d) (h16 : d ≤ 16) {st : List Nat} {v : Nat}
    (h : st[d - 1]? = some v) : prun cd (dupS d) (G, st) = some (G, v :: st) := by
  simp only [dupS, opS, prun, pstep, pcore, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show 0x7f + d < 2 ^ 8 by omega)]
  rw [if_pos (by omega), show 0x7f + d - 0x80 = d - 1 by omega, h]; rfl


theorem shr_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 0x1c) (G, a :: b :: r) = some (G, (b >>> a) :: r) := rfl
theorem and_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 0x16) (G, a :: b :: r) = some (G, (a &&& b) :: r) := rfl
theorem shl_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 0x1b) (G, a :: b :: r) = some (G, (b <<< a) % 2 ^ 256 :: r) := rfl
theorem swap1_run (cd : Bytes) (G : Nat → UInt8) (a b : Nat) (r : List Nat) :
    prun cd (opS 0x90) (G, a :: b :: r) = some (G, b :: a :: r) := rfl

/-- The table word byte `j` of limb `k` of the call-data word `x` selects. -/
def byteV (T : Nat) (G : Nat → UInt8) (x k j : Nat) : Nat :=
  val G ((T + 8192 * j + (8160 &&& (x >>> (187 + 8 * j - 64 * k)))) % 2 ^ 256)

def limbV (T : Nat) (G : Nat → UInt8) (x k : Nat) : Nat :=
  (List.range 7).foldl (fun acc j => byteV T G x k (j + 1) ^^^ acc) (byteV T G x k 0)

def readV (T : Nat) (G : Nat → UInt8) (x : Nat) : Nat :=
  (limbV T G x 2 <<< 4) % 2 ^ 256 ^^^ ((limbV T G x 1 <<< 2) % 2 ^ 256 ^^^ limbV T G x 0)

theorem byte_run (hT : T < 2 ^ 64) (cd : Bytes) (G : Nat → UInt8) (x k j d : Nat) (hk : k < 3) (hj : j < 8) (h1 : 1 ≤ d) (h16 : d ≤ 16)
    (st : List Nat) (h : st[d - 1]? = some x) :
    (byteL T k j d).foldlM (fun σ s => prun cd s σ) (G, st) = some (G, byteV T G x k j :: st) := by
  simp only [byteL, List.foldlM_cons, List.foldlM_nil, dup_run cd G h1 h16 h, bind_some', push_run, shr_run,
    and_run, add_run, mload_run, Nat.mod_eq_of_lt (show 187 + 8 * j - 64 * k < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show T + 8192 * j < 2 ^ 256 by omega)]
  rfl

theorem bytes_run (hT : T < 2 ^ 64) (cd : Bytes) (G : Nat → UInt8) (x k d : Nat) (hk : k < 3) (h1 : 1 ≤ d) (h16 : d < 16)
    (r : List Nat) (h : r[d - 1]? = some x) : ∀ m acc, m ≤ 7 →
    ((List.range m).flatMap fun j => byteL T k (j + 1) (d + 1) ++ [opS 0x18]).foldlM (fun σ s => prun cd s σ)
      (G, acc :: r) = some (G, (List.range m).foldl (fun acc j => byteV T G x k (j + 1) ^^^ acc) acc :: r)
  | 0, acc, _ => rfl
  | m + 1, acc, hm => by
    rw [List.range_succ, List.flatMap_append, foldlM_append_opt, bytes_run hT cd G x k d hk h1 h16 r h m acc (by omega),
      Option.bind_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, foldlM_append_opt,
      byte_run hT cd G x k (m + 1) (d + 1) hk (by omega) (by omega) (by omega) _
        (by rw [Nat.add_sub_cancel, show d = (d - 1) + 1 by omega, List.getElem?_cons_succ]; exact h), Option.bind_some,
      List.foldl_append]
    simp only [List.foldlM_cons, List.foldlM_nil, xor_run, bind_some', List.foldl_cons, List.foldl_nil]
    rfl

theorem chunk0_run (hT : T < 2 ^ 64) (cd : Bytes) (G : Nat → UInt8) (x : Nat) :
    (chunkL T 0).foldlM (fun σ s => prun cd s σ) (G, [x]) = some (G, [limbV T G x 0, x]) := by
  simp only [chunkL, show ((0 : Nat) == 0) = true from rfl, ↓reduceIte, List.append_nil]
  rw [foldlM_append_opt, byte_run hT cd G x 0 0 1 (by decide) (by decide) le_rfl (by decide) [x] rfl, Option.bind_some,
    bytes_run hT cd G x 0 1 (by decide) le_rfl (by decide) [x] rfl 7 _ le_rfl]
  rfl

theorem chunk_run (hT : T < 2 ^ 64) (cd : Bytes) (G : Nat → UInt8) (x k t : Nat) (hk : 0 < k) (hk3 : k < 3) :
    (chunkL T k).foldlM (fun σ s => prun cd s σ) (G, [t, x]) =
      some (G, [(limbV T G x k <<< (2 * k)) % 2 ^ 256 ^^^ t, x]) := by
  simp only [chunkL, show (k == 0) = false from by simp; omega, Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_append_opt, foldlM_append_opt, byte_run hT cd G x k 0 2 hk3 (by decide) (by decide) (by decide) [t, x] rfl,
    Option.bind_some, bytes_run hT cd G x k 2 hk3 (by decide) (by decide) [t, x] rfl 7 _ le_rfl, Option.bind_some]
  simp only [List.foldlM_cons, List.foldlM_nil, push_run, shl_run, xor_run, bind_some',
    Nat.mod_eq_of_lt (show 2 * k < 2 ^ 256 by omega)]
  rfl

theorem cdl_run (cd : Bytes) (G : Nat → UInt8) {p : Nat} (hp : p < 2 ^ 256) :
    prun cd (EvmDsl.eCalldataLoad (EvmDsl.eMload (EvmDsl.pushNat p))) (G, []) =
      some (G, [P3OrdinaryPublic.cdw cd (val G p)]) := by
  have e : ∀ a : Nat, pstep cd (.coreOp 0x35) (G, [a]) = some (G, [P3OrdinaryPublic.cdw cd a]) := fun _ => rfl
  simp only [EvmDsl.eCalldataLoad, EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some,
    Nat.mod_eq_of_lt hp, P3OrdinaryProg.pstep_mload, e]

theorem fold_app {f : PS → EvmStmt → Option PS} {l1 l2 : List EvmStmt} {b b1 : PS} {r : Option PS}
    (h1 : l1.foldlM f b = some b1) (h2 : l2.foldlM f b1 = r) : (l1 ++ l2).foldlM f b = r := by
  rw [foldlM_append_opt, h1]; exact h2

/-- **`readF`** at the tables `T`, reading the call-data position held at `p`. -/
theorem readF_run (hT : T < 2 ^ 64) (cd : Bytes) (G : Nat → UInt8) {p : Nat} (hp : p < 2 ^ 256) :
    prun cd (P3Wide.readF T (EvmDsl.eMload (EvmDsl.pushNat p))) (G, []) =
      some (G, [readV T G (P3OrdinaryPublic.cdw cd (val G p))]) := by
  have c0 := fun x => chunk0_run hT cd G x
  have c1 := fun x t => chunk_run hT cd G x 1 t (by decide) (by decide)
  have c2 := fun x t => chunk_run hT cd G x 2 t (by decide) (by decide)
  rw [readF_eq, prun_seqList, show (List.range 3).flatMap (chunkL T) = chunkL T 0 ++ (chunkL T 1 ++ chunkL T 2) by
    simp [List.range_succ]]
  -- The chunks stay opaque: their words hold `T + 8192 j`, which the kernel must not evaluate.
  generalize chunkL T 0 = C0 at c0 ⊢
  generalize chunkL T 1 = C1 at c1 ⊢
  generalize chunkL T 2 = C2 at c2 ⊢
  have hc : [EvmDsl.eCalldataLoad (EvmDsl.eMload (EvmDsl.pushNat p))].foldlM (fun σ s => prun cd s σ) (G, []) =
      some (G, [P3OrdinaryPublic.cdw cd (val G p)]) := by
    show (prun cd _ (G, [])).bind (fun b => some b) = _
    rw [cdl_run cd G hp]; rfl
  refine fold_app (fold_app hc (fold_app (c0 _) (fold_app (c1 _ _) (c2 _ _)))) ?_
  simp only [List.foldlM_cons, List.foldlM_nil, swap1_run, pop_run, bind_some', Option.pure_def, readV,
    Nat.reduceMul]

/-! ## The value `readF` reads -/

open Dreggference.Evm.P3OrdinaryPublic (cdw Le8 sel_split testBit_toNat sliceD_get)
open Dreggference.Evm.P3GateField (F limbs)
open Dreggference.Evm.P3WideField (rep rep_pack64 rep_lt coeff)

theorem testBit_8160 (i : Nat) : Nat.testBit 8160 i = decide (5 ≤ i ∧ i < 13) := by
  by_cases h : i < 13
  · have key : ∀ k : Fin 13, Nat.testBit 8160 k.val = decide (5 ≤ k.val ∧ k.val < 13) := by decide
    exact key ⟨i, h⟩
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (8160 : Nat) < 2 ^ 13)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp; omega

theorem and_8160 (x s : Nat) : 8160 &&& (x >>> s) = 32 * ((x >>> (s + 5)) % 256) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_8160, Nat.mul_comm, show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mul_two_pow,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases h1 : 5 ≤ i
  · rw [show s + 5 + (i - 5) = s + i by omega]
    by_cases h2 : i < 13
    · simp [h1, h2, show i - 5 < 8 by omega]
    · simp [h1, h2, show ¬ i - 5 < 8 by omega]
  · simp [h1]

/-- Byte `7 - j` of limb `k`, at bit `192 + 8 j - 64 k` of the call-data word. -/
theorem cdw_byte {cd : Bytes} {a L k j : Nat} (h : Le8 cd (a + 8 * k) L) (hk : k < 3) (hj : j < 8) :
    (cdw cd a >>> (192 + 8 * j - 64 * k)) % 256 = (L >>> (8 * (7 - j))) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    unfold cdw
    have hl : (cd.sliceD a 32 0).length = 32 := by simp [List.sliceD]
    rw [testBit_toNat, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hl]; omega), hl,
      sliceD_get cd 32 a _ (by omega), Option.getD_some,
      show a + (32 - 1 - (192 + 8 * j - 64 * k + i) / 8) = a + 8 * k + (7 - j) by omega, h _ (by omega),
      UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (by omega),
      Bool.true_and]
    congr 1; omega
  · simp [hi]

theorem colw_eq (j : Nat) : colw j = fun b => P3Wide.columns[8 * (7 - j) + b]! := rfl

theorem sel_mod8 (ws : Nat → Nat) (x : Nat) : sel ws 8 (x % 256) = sel ws 8 x :=
  P3OrdinaryNibble.sel_congr ws 8 fun k hk => by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]; simp [hk]

theorem byteV_eq (hT : T < 2 ^ 64) {G : Nat → UInt8} (hG : Rows T G) {cd : Bytes} {a L k j : Nat} (h : Le8 cd (a + 8 * k) L)
    (hk : k < 3) (hj : j < 8) : byteV T G (cdw cd a) k j = sel (colw j) 8 (L >>> (8 * (7 - j))) := by
  have hb := Nat.mod_lt (cdw cd a >>> (192 + 8 * j - 64 * k)) (show 256 > 0 by decide)
  have haddr : (T + 8192 * j + 32 * ((cdw cd a >>> (192 + 8 * j - 64 * k)) % 256)) % 2 ^ 256 =
      rowA T j ((cdw cd a >>> (192 + 8 * j - 64 * k)) % 256) := by
    unfold rowA; rw [Nat.mod_eq_of_lt (by omega)]
  unfold byteV
  rw [and_8160, show 187 + 8 * j - 64 * k + 5 = 192 + 8 * j - 64 * k by omega, haddr, hG j _ hj hb,
    cdw_byte h hk hj, sel_mod8]

theorem limbV_eq (hT : T < 2 ^ 64) {G : Nat → UInt8} (hG : Rows T G) {cd : Bytes} {a L k : Nat} (h : Le8 cd (a + 8 * k) L)
    (hk : k < 3) : limbV T G (cdw cd a) k = sel (fun b => P3Wide.columns[b]!) 64 L := by
  have key : ∀ J, J ≤ 7 → (List.range J).foldl (fun acc j => byteV T G (cdw cd a) k (j + 1) ^^^ acc)
      (byteV T G (cdw cd a) k 0) =
        sel (fun b => P3Wide.columns[8 * (7 - J) + b]!) (8 * (J + 1)) (L >>> (8 * (7 - J))) := by
    intro J
    induction J with
    | zero => intro _; rw [List.range_zero, List.foldl_nil, byteV_eq hT hG h hk (by decide), colw_eq]
    | succ J ih =>
      intro hJ
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        byteV_eq hT hG h hk (by omega), show 8 * (J + 1 + 1) = 8 + 8 * (J + 1) by omega, sel_split, colw_eq,
        ← Nat.shiftRight_add, show 8 * (7 - (J + 1)) + 8 = 8 * (7 - J) by omega]
      refine congrArg (fun t : Nat => sel (fun b => P3Wide.columns[8 * (7 - (J + 1)) + b]!) 8 (L >>> (8 * (7 - (J + 1)))) ^^^ t) ?_
      congr 1
      funext b
      show P3Wide.columns[_]! = P3Wide.columns[_]!
      congr 1
      omega
  unfold limbV
  rw [key 7 (by decide)]
  simp

theorem pack64_sel (x : Nat) : P3Wide.pack64 x = sel (fun b => P3Wide.columns[b]!) 64 x := by
  have key : ∀ n, (List.range n).foldl (fun a i => if x.testBit i then a ^^^ P3Wide.columns[i]! else a) 0 =
      sel (fun b => P3Wide.columns[b]!) n x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      show _ = sel _ n x ^^^ _
      split <;> simp_all
  exact key 64

theorem pack64_zero : P3Wide.pack64 (Dsig.Piop.CommRingOps.zero : Dsig.BinField.GF2_64).val = 0 := by decide

theorem shl2 (b : Dsig.BinField.GF2_64) : (P3Wide.pack64 b.val <<< 2) % 2 ^ 256 = P3Wide.pack64 b.val <<< 2 := by
  have := rep_pack64 Dsig.Piop.CommRingOps.zero b Dsig.Piop.CommRingOps.zero
  rw [pack64_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.zero_xor] at this
  rw [← this]; exact Nat.mod_eq_of_lt (rep_lt _)

theorem shl4 (b : Dsig.BinField.GF2_64) : (P3Wide.pack64 b.val <<< 4) % 2 ^ 256 = P3Wide.pack64 b.val <<< 4 := by
  have := rep_pack64 Dsig.Piop.CommRingOps.zero Dsig.Piop.CommRingOps.zero b
  rw [pack64_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.zero_xor] at this
  rw [← this]; exact Nat.mod_eq_of_lt (rep_lt _)

/-- The three limbs of `x`, little-endian eight bytes each, from call-data byte `a` on. -/
def Limbs (cd : Bytes) (a : Nat) (x : F) : Prop := ∀ k, k < 3 → Le8 cd (a + 8 * k) (coeff x k).val

/-- **`readF` reads a field element**: over the byte tables, the word `readPacked` assembles from the
call-data word at `a` is the packed word of the element whose limbs the call data holds there. -/
theorem readV_eq (hT : T < 2 ^ 64) {G : Nat → UInt8} (hG : Rows T G) {cd : Bytes} {a : Nat} {x : F} (h : Limbs cd a x) :
    readV T G (cdw cd a) = rep x := by
  have e : rep x = rep (limbs (coeff x 0) (coeff x 1) (coeff x 2)) := rfl
  unfold readV
  rw [limbV_eq hT hG (h 0 (by decide)) (by decide), limbV_eq hT hG (h 1 (by decide)) (by decide),
    limbV_eq hT hG (h 2 (by decide)) (by decide), ← pack64_sel, ← pack64_sel, ← pack64_sel, shl2, shl4, e,
    rep_pack64, Nat.xor_comm _ (P3Wide.pack64 (coeff x 0).val), Nat.xor_comm, Nat.xor_assoc]

end Read

#assert_std_axioms init_spec readF_run readV_eq

end Dreggference.Evm.P3WideRead
