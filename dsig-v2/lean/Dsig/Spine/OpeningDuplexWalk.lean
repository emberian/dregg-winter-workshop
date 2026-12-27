-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningChainCore
import Dsig.Spine.OpeningScheduleBudget

/-!
# Walking the duplex permutation chain and decomposing the opening tape

1. `bytesToWords` / `decodeDuplexBlock` invert `wordsBytes` / `padBlock`.
2. `walkChain l x` walks backwards through `l.reverse` by capacity matching to recover the exact
   chronological `(block, some output)` chain leading to `x` under `Lazy.hit (badTest db) = false`.
3. `compilePart` decomposes `Schedule.tape r out` into its six exact segments (statement+align,
   lanes+round 0, fold stages, final+tail 0, tail rounds 1.., nonce), fixing every block length
   and mark position.
4. `detectRound` uniquely recovers the round index `i < openRounds r` from the block lengths of
   the reversed chain alone.
-/

namespace Dsig.Spine.OpeningFs.Query.Unrecovered

open Dsig.Emit Dsig.Emit.Duplex Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.OpeningFs Dsig.Spine.OpeningFs.Query
open Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Spine.OpeningExtract (capacity zeroCapacity xorBytes)
open Dsig.Spine.OpeningExtractHonest
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Word/byte inversion for duplex blocks -/

/-- Decode little-endian 8-byte chunks back to `UInt64` words. -/
def bytesToWords (bs : Bytes) : List UInt64 :=
  (chunks 8 bs).map fun w => UInt64.ofNat (leNat w)

/-- Decode a `0x30`-padded 136-byte duplex block back to its `List UInt64` payload. -/
def decodeDuplexBlock (bs : Bytes) : Option (List UInt64) :=
  (duplexPayloadBytes bs).map bytesToWords

theorem wordBytes_eq_le64 (w : UInt64) : wordBytes w = le64 w.toNat := by
  have hbyte (k : Nat) (hk : k < 8) :
      (w >>> (8 * k).toUInt64).toUInt8 = ((w.toNat >>> (8 * k)) % 256).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat']
    have hsh : ((8 * k).toUInt64).toNat % 64 = 8 * k := by rw [UInt64.toNat_ofNat']; omega
    rw [hsh, Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  unfold wordBytes le64
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; simp [UInt64.toNat_toUInt8, Nat.toUInt8, UInt8.toNat_ofNat']
  · simpa using hbyte 1 (by decide)
  · simpa using hbyte 2 (by decide)
  · simpa using hbyte 3 (by decide)
  · simpa using hbyte 4 (by decide)
  · simpa using hbyte 5 (by decide)
  · simpa using hbyte 6 (by decide)
  · simpa using hbyte 7 (by decide)

theorem leNat_wordBytes (w : UInt64) : UInt64.ofNat (leNat (wordBytes w)) = w := by
  rw [wordBytes_eq_le64, leNat_le64, Nat.mod_eq_of_lt w.toNat_lt]
  exact UInt64.ofNat_toNat

theorem chunks_go_wordsBytes : ∀ (ws : List UInt64) (fuel : Nat),
    (wordsBytes ws).length ≤ fuel → chunks.go 8 fuel (wordsBytes ws) = ws.map wordBytes
  | [], fuel, _ => by cases fuel <;> rfl
  | w :: ws, fuel, h => by
    have h8 : (wordBytes w).length = 8 := by simp [wordBytes]
    simp only [wordsBytes, List.length_append, h8] at h ⊢
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨b, bs, hb⟩ : ∃ b bs, wordBytes w ++ wordsBytes ws = b :: bs := by
      cases hc : wordBytes w ++ wordsBytes ws with
      | nil => have := congrArg List.length hc; simp [h8] at this
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb]
    simp only [chunks.go, List.map_cons]
    rw [← hb, List.take_left' h8, List.drop_left' h8]
    exact congrArg (_ :: ·) (chunks_go_wordsBytes ws f (by omega))

theorem bytesToWords_wordsBytes (ws : List UInt64) : bytesToWords (wordsBytes ws) = ws := by
  unfold bytesToWords chunks
  rw [chunks_go_wordsBytes ws _ (Nat.le_refl _), List.map_map]
  conv => rhs; rw [← List.map_id ws]
  exact List.map_congr_left fun w _ => leNat_wordBytes w

theorem decodeDuplexBlock_padBlock (sigma : List UInt64) (hs : sigma.length ≤ blockWords) :
    decodeDuplexBlock (padBlock sigma) = some sigma := by
  unfold decodeDuplexBlock
  rw [duplexPayloadBytes_padBlock sigma hs, Option.map_some, bytesToWords_wordsBytes]

/-! ## Walking the duplex chain backwards from `(l, x)` -/

/-- Walk backwards from `x` through chronological `lRev`, collecting `(block, optOutput)` pairs
from the `zeroCapacity` root up to `(b_cur, y?)`. -/
def walkChainAux (lRev : Lazy.Log) : Nat → S → Option S → Option (List (Block × Option S))
  | 0, _, _ => none
  | fuel + 1, x, y? =>
    if capacity x == zeroCapacity then
      (decodeDuplexBlock (output x)).map fun b => [(b, y?)]
    else
      match lRev.find? (fun e => capacity e.2 == capacity x) with
      | none => none
      | some (x', y') =>
        match decodeDuplexBlock (xorBytes (output x) (output y')) with
        | none => none
        | some b =>
          (walkChainAux lRev fuel x' (some y')).map fun rest => rest ++ [(b, y?)]

/-- Walk the duplex chain leading to `x` using prior log `l` (most-recent-first). -/
def walkChain (l : Lazy.Log) (x : S) : Option (List (Block × Option S)) :=
  walkChainAux l.reverse (l.length + 1) x none

/-- Helper: extract the `m`-th state and edge of a duplex tape starting from `s`. -/
def tapeStates (p : S → S) : Tape → S → List (Block × S × S)
  | [], _ => []
  | (_, b) :: bs, s =>
    let x := argument s b
    (b, x, p x) :: tapeStates p bs (p x)

theorem tapeStates_length (p : S → S) (bs : Tape) (s : S) :
    (tapeStates p bs s).length = bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons a bs ih => obtain ⟨_, _⟩ := a; simp [tapeStates, ih]

/-- Clean direct relation between `tapeStates` and `Schedule.edges` (definitionally equal to
`Schedule.edges`). -/
def tapeEdges (p : S → S) : Tape → S → Lazy.Log
  | [], _ => []
  | (_, b) :: bs, s =>
    let x := argument s b
    (x, p x) :: tapeEdges p bs (p x)

theorem tapeEdges_eq_map (p : S → S) (bs : Tape) (s : S) :
    tapeEdges p bs s = (tapeStates p bs s).map fun t => (t.2.1, t.2.2) := by
  induction bs generalizing s with
  | nil => rfl
  | cons a bs ih => obtain ⟨_, _⟩ := a; simp [tapeEdges, tapeStates, ih]

theorem tapeStates_blocks (p : S → S) (bs : Tape) (s : S) :
    (tapeStates p bs s).map Prod.fst = bs.map Prod.snd := by
  induction bs generalizing s with
  | nil => rfl
  | cons a bs ih => obtain ⟨_, _⟩ := a; simp [tapeStates, ih]

theorem tapeStates_getElem_arg (p : S → S) :
    ∀ (bs : Tape) (s : S) (m : Nat) (hm : m < bs.length),
      let ts := tapeStates p bs s
      have hm' : m < ts.length := by rw [tapeStates_length]; exact hm
      (ts[m]'hm').1 = (bs[m]'hm).2 ∧
      (ts[m]'hm').2.2 = p (ts[m]'hm').2.1 ∧
      (m = 0 → (ts[m]'hm').2.1 = argument s (bs[m]'hm).2) ∧
      (∀ m' (hm'lt : m' + 1 = m),
        have hm'' : m' < ts.length := by omega
        (ts[m]'hm').2.1 = argument (ts[m']'hm'').2.2 (bs[m]'hm).2)
  | [], _, _, hm => by simp at hm
  | (mark, b) :: bs, s, 0, _ => ⟨rfl, rfl, fun _ => rfl, fun _ h => by omega⟩
  | (mark, b) :: bs, s, m + 1, hm => by
    have hm1 : m < bs.length := by simp at hm; omega
    have ih := tapeStates_getElem_arg p bs (p (argument s b)) m hm1
    simp only [tapeStates, List.getElem_cons_succ]
    refine ⟨ih.1, ih.2.1, fun h => by omega, fun m' hm' => ?_⟩
    cases m' with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact ih.2.2.1 rfl
    | succ m' =>
      exact ih.2.2.2 m' (by omega)

/-- Every block along a short duplex tape starting from `{}` is forward-born in strictly increasing
chronological birth order under `Lazy.hit (badTest db) = false`. -/
theorem tapeStates_chronological {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    (bs : Tape) (hshort : ∀ a ∈ bs, a.2.length ≤ blockWords)
    (hsub : ∀ e ∈ tapeEdges p bs {}, e ∈ (B.run p pinv).2) :
    let L := (B.run p pinv).2
    let ts := tapeStates p bs {}
    (∀ m (hm : m < ts.length),
      ∃ e ∈ L, e.1 = (ts[m]'hm).2.1) ∧
    (∀ m (hm : m < ts.length) (hborn : ∃ e ∈ L, e.1 = (ts[m]'hm).2.1),
      ((steps p pinv B)[birth L (ts[m]'hm).2.1]'(by rw [steps_length]; exact birth_lt hborn)).1 = false) ∧
    (∀ m (hm : m + 1 < ts.length),
      birth L (ts[m]'(by omega)).2.1 < birth L (ts[m + 1]'hm).2.1) := by
  intro L ts
  have hborn_all : ∀ m (hm : m < ts.length), ∃ e ∈ L, e.1 = (ts[m]'hm).2.1 := by
    intro m hm
    have hmem : ((ts[m]'hm).2.1, (ts[m]'hm).2.2) ∈ tapeEdges p bs {} := by
      rw [tapeEdges_eq_map]; exact List.mem_map.mpr ⟨ts[m]'hm, List.getElem_mem hm, rfl⟩
    exact ⟨_, hsub _ hmem, rfl⟩
  have hfwd_step : ∀ m (hm : m < ts.length),
      ((steps p pinv B)[birth L (ts[m]'hm).2.1]'(by rw [steps_length]; exact birth_lt (hborn_all m hm))).1 = false ∧
      ∀ m' (hm' : m' + 1 = m),
        birth L (ts[m']'(by omega)).2.1 < birth L (ts[m]'hm).2.1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hm_bs : 0 < bs.length := by rw [← tapeStates_length p bs {}]; exact hm
      have harg := (tapeStates_getElem_arg p bs {} 0 hm_bs).2.2.1 rfl
      have hcap : capacity (ts[0]'hm).2.1 = zeroCapacity := by
        rw [harg, argument, capacity_duplex_input {} _ (hshort _ (List.getElem_mem hm_bs)), capacity_empty]
      exact ⟨zeroCap_fwd_born db p pinv B hleft hright hnobad (hborn_all 0 hm) hcap, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      have hm_prev : m < ts.length := by omega
      have hprev_fwd := (ih hm_prev).1
      have hm_bs : m + 1 < bs.length := by rw [← tapeStates_length p bs {}]; exact hm
      have harg := (tapeStates_getElem_arg p bs {} (m + 1) hm_bs).2.2.2 m rfl
      have hprev_snd := (tapeStates_getElem_arg p bs {} m (by omega)).2.1
      have hcap : capacity (ts[m + 1]'hm).2.1 = capacity (p (ts[m]'hm_prev).2.1) := by
        rw [harg, argument, capacity_duplex_input _ _ (hshort _ (List.getElem_mem hm_bs)), hprev_snd]
      obtain ⟨hlt, hfwd⟩ := chain_step_fwd db p pinv B hleft hright hnobad
        (hborn_all m hm_prev) (hborn_all (m + 1) hm) hprev_fwd hcap
      refine ⟨hfwd, fun m' hm' => ?_⟩
      have heq : m' = m := by omega
      subst heq
      exact hlt
  exact ⟨hborn_all, fun m hm _ => (hfwd_step m hm).1, fun m hm => (hfwd_step (m + 1) hm).2 m rfl⟩

/-- **`walkChain` recovers the exact duplex prefix:** at any step `m < bs.length` of a short duplex
tape in `L`, walking backwards from `x_m` through `L.take n` (for any `n ≥ birth L x_m`, in
particular `n = birth L x_m` i.e. `prior L x_m`) recovers `[(b_0, some y_0), ..., (b_{m-1}, some y_{m-1}), (b_m, y?)]`! -/
theorem walkChainAux_tape {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    (bs : Tape) (hshort : ∀ a ∈ bs, a.2.length ≤ blockWords)
    (hsub : ∀ e ∈ tapeEdges p bs {}, e ∈ (B.run p pinv).2) :
    let L := (B.run p pinv).2
    let ts := tapeStates p bs {}
    ∀ (m : Nat) (hm : m < ts.length) (n fuel : Nat) (y? : Option S),
      birth L (ts[m]'hm).2.1 ≤ n → m < fuel →
      walkChainAux (L.take n) fuel (ts[m]'hm).2.1 y? =
        some ((ts.take m).map (fun t => (t.1, some t.2.2)) ++ [((ts[m]'hm).1, y?)]) := by
  intro L ts
  obtain ⟨hborn, hfwd, hord⟩ := tapeStates_chronological db p pinv B hleft hright hnobad bs hshort hsub
  intro m
  induction m with
  | zero =>
    intro hm n fuel y? _ hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hm_bs : 0 < bs.length := by rw [← tapeStates_length p bs {}]; exact hm
      have harg := (tapeStates_getElem_arg p bs {} 0 hm_bs)
      have hsb : (bs[0]'hm_bs).2.length ≤ blockWords := hshort _ (List.getElem_mem hm_bs)
      have hcap : capacity (ts[0]'hm).2.1 = zeroCapacity := by
        rw [harg.2.2.1 rfl, argument, capacity_duplex_input {} _ hsb, capacity_empty]
      have hout : output (ts[0]'hm).2.1 = padBlock (bs[0]'hm_bs).2 := by
        rw [harg.2.2.1 rfl, argument, output_duplex_input {} _ hsb, output_empty]
        have hlen : (padBlock (bs[0]'hm_bs).2).length = 136 := by
          unfold padBlock; simp [wordsBytes_length, keccakRate]; unfold blockWords at hsb; omega
        rw [← hlen, zipWith_zero_xor]
      unfold walkChainAux
      simp only [hcap, beq_self_eq_true, ↓reduceIte, hout, decodeDuplexBlock_padBlock _ hsb, Option.map_some,
        List.take_zero, List.map_nil, List.nil_append]
      exact congrArg (fun a => some [(a, y?)]) harg.1.symm
  | succ m ih =>
    intro hm n fuel y? hbn hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hm_prev : m < ts.length := by omega
      have hm_bs : m + 1 < bs.length := by rw [← tapeStates_length p bs {}]; exact hm
      have harg := tapeStates_getElem_arg p bs {} (m + 1) hm_bs
      have harg_prev := tapeStates_getElem_arg p bs {} m (by omega)
      have hsb : (bs[m + 1]'hm_bs).2.length ≤ blockWords := hshort _ (List.getElem_mem hm_bs)
      have hcap : capacity (ts[m + 1]'hm).2.1 = capacity (p (ts[m]'hm_prev).2.1) := by
        rw [harg.2.2.2 m rfl, argument, capacity_duplex_input _ _ hsb, harg_prev.2.1]
      have hne0 : capacity (ts[m + 1]'hm).2.1 ≠ zeroCapacity := by
        rw [hcap]; exact fwd_output_cap_ne_zero db p pinv B hleft hright hnobad (hborn m hm_prev)
          (hfwd m hm_prev (hborn m hm_prev))
      have hlt : birth L (ts[m]'hm_prev).2.1 < birth L (ts[m + 1]'hm).2.1 := hord m hm
      have hfind := find?_cap_prefix db p pinv B hleft hright hnobad (hborn m hm_prev)
        (hfwd m hm_prev (hborn m hm_prev)) n (Nat.lt_of_lt_of_le hlt hbn)
      have hxor : xorBytes (output (ts[m + 1]'hm).2.1) (output (p (ts[m]'hm_prev).2.1)) =
          padBlock (bs[m + 1]'hm_bs).2 := by
        rw [harg.2.2.2 m rfl, argument, harg_prev.2.1, xorBytes_duplex_input _ _ hsb]
      have hne0' : (capacity (p (ts[m]'hm_prev).2.1) == zeroCapacity) = false :=
        beq_eq_false_iff_ne.mpr (hcap ▸ hne0)
      change (L.take n).find? (fun e => capacity e.2 == capacity (p (ts[m]'hm_prev).2.1)) =
        some ((ts[m]'hm_prev).2.1, p (ts[m]'hm_prev).2.1) at hfind
      unfold walkChainAux
      rw [hcap]
      simp only [hne0', Bool.false_eq_true, ↓reduceIte]
      rw [hfind]
      dsimp only
      rw [hxor, decodeDuplexBlock_padBlock _ hsb]
      dsimp only
      rw [ih hm_prev n fuel (some (p (ts[m]'hm_prev).2.1)) (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hbn)) (by omega),
        Option.map_some]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem hm_prev, Option.toList_some, List.map_append,
        List.map_singleton, harg.1, harg_prev.2.1, List.append_assoc]

theorem walkChain_tape {α : Type} (db : Nat) (p pinv : S → S) (B : Strategy α)
    (hleft : ∀ x, pinv (p x) = x) (hright : ∀ y, p (pinv y) = y)
    (hnobad : Lazy.hit (badTest db) p pinv B [] = false)
    (bs : Tape) (hshort : ∀ a ∈ bs, a.2.length ≤ blockWords)
    (hsub : ∀ e ∈ tapeEdges p bs {}, e ∈ (B.run p pinv).2)
    (m : Nat) (hm : m < (tapeStates p bs {}).length) :
    let L := (B.run p pinv).2
    let ts := tapeStates p bs {}
    let x := (ts[m]'hm).2.1
    walkChain (L.take (birth L x)).reverse x =
      some ((ts.take m).map (fun t => (t.1, some t.2.2)) ++ [((ts[m]'hm).1, none)]) := by
  intro L ts x
  obtain ⟨hborn, _, hord⟩ := tapeStates_chronological db p pinv B hleft hright hnobad bs hshort hsub
  have hm_le : ∀ j (hj : j < ts.length), j ≤ birth L (ts[j]'hj).2.1 := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : birth L (ts[j]'(by omega)).2.1 < birth L (ts[j + 1]'hj).2.1 := hord j hj
      omega
  have hm_le' : m ≤ birth L x := hm_le m hm
  have hlen : (L.take (birth L x)).reverse.length = birth L x := by
    rw [List.length_reverse, List.length_take, Nat.min_eq_left (Nat.le_of_lt (birth_lt (hborn m hm)))]
  unfold walkChain
  rw [List.reverse_reverse, hlen]
  exact walkChainAux_tape db p pinv B hleft hright hnobad bs hshort hsub m hm
    (birth L x) (birth L x + 1) none (Nat.le_refl _) (by omega)

/-! ## Exact block-segment decomposition of `Schedule.tape r out` -/

/-- Partial command compiler returning `(emittedBlocks, remainingPending)` BEFORE the terminal flush. -/
def compilePart : List Cmd → Block → Tape × Block
  | [], b => ([], b)
  | .word w :: xs, b =>
    if b.length = blockWords then
      let r := compilePart xs [UInt64.ofNat w]
      ((false, b) :: r.1, r.2)
    else compilePart xs (b ++ [UInt64.ofNat w])
  | .align :: xs, b =>
    if b.isEmpty then compilePart xs []
    else
      let r := compilePart xs []
      ((false, b) :: r.1, r.2)
  | .field _ :: xs, b =>
    let r := compilePart xs []
    ((true, b) :: r.1, r.2)

theorem compilePart_append (xs ys : List Cmd) (b : Block) :
    compilePart (xs ++ ys) b =
      let r1 := compilePart xs b
      let r2 := compilePart ys r1.2
      (r1.1 ++ r2.1, r2.2) := by
  induction xs generalizing b with
  | nil => simp [compilePart]
  | cons c xs ih =>
    cases c with
    | word w =>
      simp only [List.cons_append, compilePart]
      split
      · rw [ih]; rfl
      · exact ih _
    | align =>
      simp only [List.cons_append, compilePart]
      split
      · exact ih []
      · rw [ih]; rfl
    | field two =>
      simp only [List.cons_append, compilePart, ih]

theorem compile_eq_compilePart (xs : List Cmd) (b : Block) :
    compile xs b = (compilePart xs b).1 ++ [(true, (compilePart xs b).2)] := by
  induction xs generalizing b with
  | nil => rfl
  | cons c xs ih =>
    cases c with
    | word w =>
      simp only [compile, compilePart]
      split
      · rw [ih]; rfl
      · exact ih _
    | align =>
      simp only [compile, compilePart]
      split
      · exact ih []
      · rw [ih]; rfl
    | field two =>
      simp only [compile, compilePart, ih, List.cons_append]

theorem compilePart_put_words (ws : List Nat) (b : Block) (hb : b.length ≤ blockWords) :
    let r := compilePart (put ws) b
    (r.1.map Prod.snd).flatten ++ r.2 = b ++ ws.map UInt64.ofNat ∧
    (∀ e ∈ r.1, e.1 = false ∧ e.2.length = blockWords) ∧
    r.2.length ≤ blockWords ∧
    (0 < b.length ∨ 0 < ws.length → 0 < r.2.length) := by
  induction ws generalizing b with
  | nil =>
    simp only [put, List.map_nil, compilePart, List.map_nil, List.flatten_nil, List.nil_append,
      List.append_nil, List.not_mem_nil, false_implies, implies_true, true_and, hb]
    intro h; rcases h with h | h
    · exact h
    · exact absurd h (by simp)
  | cons w ws ih =>
    simp only [put, List.map_cons, compilePart]
    split
    · rename_i hfull
      have hrec := ih [UInt64.ofNat w] (by simp [blockWords])
      unfold put at hrec
      refine ⟨?_, ?_, hrec.2.2.1, fun _ => hrec.2.2.2 (.inl (by simp))⟩
      · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
        rw [hrec.1]
        simp
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl, hfull⟩
        · exact hrec.2.1 e he
    · rename_i hnot
      have hle : (b ++ [UInt64.ofNat w]).length ≤ blockWords := by
        rw [List.length_append, List.length_singleton]; unfold blockWords at hb hnot ⊢; omega
      have hrec := ih (b ++ [UInt64.ofNat w]) hle
      unfold put at hrec
      refine ⟨?_, hrec.2.1, hrec.2.2.1, fun _ => hrec.2.2.2 (.inl (by simp))⟩
      rw [hrec.1]; simp [List.append_assoc]

/-- Compiling `put ws ++ [.field two]` from `b = []` when `ws` has `16 * q + r` words (`1 ≤ r ≤ 16`):
emits `q` unmarked blocks of length 16 followed by 1 marked block of length `r`! -/
theorem compilePart_put_exact16 (q : Nat) :
    ∀ (ws : List Nat), ws.length = 16 * q →
      let r := compilePart (put ws) []
      r.1.length = (if q = 0 then 0 else q - 1) ∧
      (∀ e ∈ r.1, e.1 = false ∧ e.2.length = 16) ∧
      r.2.length = (if q = 0 then 0 else 16) ∧
      (r.1.map Prod.snd).flatten ++ r.2 = ws.map UInt64.ofNat := by
  intro ws hlen
  have h := compilePart_put_words ws [] (by decide)
  have htot : ((compilePart (put ws) []).1.map Prod.snd).flatten.length + (compilePart (put ws) []).2.length =
      16 * q := by
    rw [← List.length_append, h.1, List.nil_append, List.length_map, hlen]
  have hflat : ((compilePart (put ws) []).1.map Prod.snd).flatten.length =
      16 * (compilePart (put ws) []).1.length := by
    have aux : ∀ xs : Tape, (∀ e ∈ xs, e.2.length = 16) → (xs.map Prod.snd).flatten.length = 16 * xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons a xs ih =>
        intro hall
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem _ he))]
        omega
    exact aux _ (fun e he => (h.2.1 e he).2)
  rw [hflat] at htot
  have hr2_le : (compilePart (put ws) []).2.length ≤ 16 := h.2.2.1
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte]
    exact ⟨by omega, h.2.1, by omega, by simpa using h.1⟩
  · have hpos : 0 < (compilePart (put ws) []).2.length := h.2.2.2 (.inr (by omega))
    simp only [hq, ↓reduceIte]
    exact ⟨by omega, h.2.1, by omega, by simpa using h.1⟩

/-- Compiling `put ws` from `[]` when `ws.length = 16 * q + rem` with `1 ≤ rem ≤ 16`:
emits `q` unmarked 16-word blocks and leaves `rem` words pending. -/
theorem compilePart_put_rem (q rem : Nat) (h1 : 1 ≤ rem) (h2 : rem ≤ 16)
    (ws : List Nat) (hlen : ws.length = 16 * q + rem) :
    let r := compilePart (put ws) []
    r.1.length = q ∧
    (∀ e ∈ r.1, e.1 = false ∧ e.2.length = 16) ∧
    r.2.length = rem ∧
    (r.1.map Prod.snd).flatten ++ r.2 = ws.map UInt64.ofNat := by
  have h := compilePart_put_words ws [] (by decide)
  have htot : ((compilePart (put ws) []).1.map Prod.snd).flatten.length + (compilePart (put ws) []).2.length =
      16 * q + rem := by
    rw [← List.length_append, h.1, List.nil_append, List.length_map, hlen]
  have hflat : ((compilePart (put ws) []).1.map Prod.snd).flatten.length =
      16 * (compilePart (put ws) []).1.length := by
    have aux : ∀ xs : Tape, (∀ e ∈ xs, e.2.length = 16) → (xs.map Prod.snd).flatten.length = 16 * xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons a xs ih =>
        intro hall
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem _ he))]
        omega
    exact aux _ (fun e he => (h.2.1 e he).2)
  rw [hflat] at htot
  have hr2_le : (compilePart (put ws) []).2.length ≤ 16 := h.2.2.1
  have hpos : 0 < (compilePart (put ws) []).2.length := h.2.2.2 (.inr (by omega))
  refine ⟨by omega, h.2.1, by omega, by simpa using h.1⟩

/-- Unambiguous round index detector from block lengths of a duplex chain prefix. -/
def countTail10 : List Nat → Option Nat
  | 15 :: _ => some 0
  | 10 :: rest => (countTail10 rest).map (· + 1)
  | _ => none

def countFoldPairs (db : Nat) : List Nat → Option Nat
  | [] => none
  | len :: rest =>
    if len = 16 then some 0
    else match rest with
      | 16 :: rest' =>
        if len = 4 ∨ len = 4 + db / 8 then (countFoldPairs db rest').map (· + 1) else none
      | _ => none

def detectRound (r : Row) (bs : List Block) : Option Nat :=
  let db := r.target.digestBytes
  match bs.reverse.map List.length with
  | 1 :: _ => some (1 + wordVars r)
  | 15 :: _ => some (1 + totalFolds r)
  | 16 :: _ => some 0
  | 10 :: 16 :: rest =>
    if db = 48 then countFoldPairs db (10 :: 16 :: rest) else none
  | 10 :: rest =>
    (countTail10 rest).map fun t => 2 + totalFolds r + t
  | len :: 16 :: rest =>
    if len = 4 ∨ len = 4 + db / 8 then countFoldPairs db (len :: 16 :: rest) else none
  | _ => none

/-- Exact number of blocks emitted AFTER round `0`'s marked block up to round `i`'s marked block. -/
def afterRound0Blocks (r : Row) (i : Nat) : Nat :=
  if i ≤ totalFolds r then 2 * i
  else if i ≤ wordVars r then
    2 * totalFolds r + (5 * (2 ^ r.finalVars / 16) + 1) + (i - (1 + totalFolds r))
  else
    2 * totalFolds r + (5 * (2 ^ r.finalVars / 16) + 1) + (r.finalVars - 1) + 1

theorem countTail10_replicate (t : Nat) (rest : List Nat) :
    countTail10 (List.replicate t 10 ++ 15 :: rest) = some t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, countTail10, ih]

theorem countFoldPairs_pairs (db : Nat) (hdb : db ≤ 48) :
    ∀ (lens : List Nat) (rest : List Nat),
      (∀ l ∈ lens, l = 4 ∨ l = 4 + db / 8) →
      countFoldPairs db (lens.flatMap (fun l => [l, 16]) ++ 16 :: rest) = some lens.length
  | [], rest, _ => rfl
  | l :: lens, rest, hall => by
    have hl := hall l List.mem_cons_self
    have hne16 : l ≠ 16 := by omega
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [countFoldPairs, ite_eq_right hne16, ite_eq_left hl,
      countFoldPairs_pairs db hdb lens rest (fun l' h => hall l' (List.mem_cons_of_mem _ h))]
    rfl

#assert_std_axioms wordBytes_eq_le64 leNat_wordBytes bytesToWords_wordsBytes
  decodeDuplexBlock_padBlock tapeStates_chronological walkChainAux_tape walkChain_tape
  compilePart_append compile_eq_compilePart compilePart_put_words compilePart_put_exact16
  compilePart_put_rem countTail10_replicate countFoldPairs_pairs
end Dsig.Spine.OpeningFs.Query.Unrecovered
