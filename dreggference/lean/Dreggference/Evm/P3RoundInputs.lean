-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3WideLineSpec
import Dreggference.Evm.P3WideEqs

/-!
# The round evaluators' inputs

`P3EqTable.readPoints table n u gamma` is how both round evaluators (`P3NativeRegular` with
`0x3800 46`, `P3ExitRegular` with `0x4000 41`) read their points: it builds the byte tables at
`table`, decodes the first `n` call-data field elements into the words from `u` on and squares the
last one, `gamma`, into the next word.

`readPoints_spec`: when the call data holds the limbs of `xs i` at byte `24 i` for every `i < n`
(`Limbs`, the layout of `P3OrdinaryEvm.Calldata`), `readPoints` leaves `rep (xs i)` at `u + 32 i`,
`rep (γ²)` at `u + 32 n` with `γ = xs (n - 1)`, and every byte from 96 on outside the points, the
loop slots `0xc00 ..< 0xc40` and the tables unchanged; or halts exceptionally.
-/

namespace Dreggference.Evm.P3RoundInputs
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken)
open Dreggference.Evm.P3WideTimes (word word_length)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_lt)
open Dreggference.Evm.P3OrdinaryNibble (putS ldS incS incS_run bump up_apart ltN_run)
open Dreggference.Evm.P3WideRead (Rows Limbs readV readF_run readV_eq init_spec hp hq)
open Dreggference.Evm.P3OrdinaryPublic (cdw)
open Dreggference.Evm.P3OrdinaryFront (ap32)
open Dreggference.Evm.P3WideLine
open Dsig.Piop CommRingOps
set_option autoImplicit false

/-- Where `readPoints` may put its words: the points and their square below the loop slots, the
tables above them. -/
structure Room (table n u : Nat) : Prop where
  pos : 0 < n
  low : 96 ≤ u
  al : u % 32 = 0
  pts : u + 32 * n + 32 ≤ 0xc00
  tab : 0xc40 ≤ table
  fit : table < 2 ^ 64

variable (table n u : Nat) (xs : Nat → F) (F0 : Nat → UInt8)

/-- Bytes from 96 on outside the points, the loop slots and the tables. -/
def Outside (k : Nat) : Prop :=
  96 ≤ k ∧ (k < u ∨ u + 32 * n + 32 ≤ k) ∧ (k < 0xc00 ∨ 0xc40 ≤ k) ∧ (k < table ∨ table + 65536 ≤ k)

/-- The loop after `i` points. -/
structure PtAt (G : Nat → UInt8) (i : Nat) : Prop where
  rows : Rows table G
  pos : val G 0xc00 = 24 * i
  dst : val G 0xc20 = u + 32 * i
  done : ∀ j, j < i → val G (u + 32 * j) = rep (xs j)
  keep : ∀ k, Outside table n u k → G k = F0 k
  hi : i ≤ n

variable {table n u xs F0}

theorem store_read_run (hT : table < 2 ^ 64) (cd : Bytes) (G : Nat → UInt8) :
    prun cd (EvmDsl.mstore (ldS 0xc20) (P3Wide.readF table (ldS 0xc00))) (G, []) =
      some (upd G (val G 0xc20) (word (readV table G (cdw cd (val G 0xc00)))), []) := by
  simp only [EvmDsl.mstore, P3WideRead.prun_seqList, List.foldlM_cons, List.foldlM_nil, ldS,
    readF_run hT cd G (show 0xc00 < 2 ^ 256 by decide), P3WideRead.bind_some',
    P3OrdinaryPublic.ldS_run' cd G 0xc20]
  rfl

theorem PtAt.next (hr : Room table n u) {G : Nat → UInt8} {i : Nat} (h : PtAt table n u xs F0 G i) (hi : i < n) :
    PtAt table n u xs F0 (bump (bump (upd G (u + 32 * i) (word (rep (xs i)))) 0xc00 24) 0xc20 32) (i + 1) := by
  have := hr.pts; have := hr.tab; have := hr.low
  have g00 : val (upd G (u + 32 * i) (word (rep (xs i)))) 0xc00 = 24 * i := by
    rw [ap32 _ _ _ _ (by omega)]; exact h.pos
  have g20 : val (upd G (u + 32 * i) (word (rep (xs i)))) 0xc20 = u + 32 * i := by
    rw [ap32 _ _ _ _ (by omega)]; exact h.dst
  have fr (k : Nat) (hk : k < 0xc00 ∨ 0xc40 ≤ k) (hk' : k < u + 32 * i ∨ u + 32 * i + 32 ≤ k) :
      bump (bump (upd G (u + 32 * i) (word (rep (xs i)))) 0xc00 24) 0xc20 32 k = G k := by
    unfold bump
    rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega)]
  refine ⟨fun a e ha he => ?_, ?_, ?_, fun j hj => ?_, fun k hk => ?_, by omega⟩
  · unfold P3WideRead.rowA
    rw [val_congr fun k k1 k2 => fr k (by omega) (by omega)]
    exact h.rows a e ha he
  · unfold bump
    rw [ap32 _ _ _ _ (by omega), val_word _ _ (Nat.mod_lt _ (by decide)), g00, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold bump
    rw [val_word _ _ (Nat.mod_lt _ (by decide)), ap32 _ _ _ _ (by omega), g20, Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases ej : j = i
    · subst ej
      unfold bump
      rw [ap32 _ _ _ _ (by omega), ap32 _ _ _ _ (by omega)]
      exact val_word _ _ (rep_lt _)
    · rw [val_congr fun k k1 k2 => fr k (by omega) (by omega)]
      exact h.done j (by omega)
  · obtain ⟨k1, k2, k3, k4⟩ := hk
    rw [fr k k3 (by omega)]
    exact h.keep k ⟨k1, k2, k3, k4⟩

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem readPoints_eq (gamma : Nat) : P3EqTable.readPoints table n u gamma =
    .seq (P3Wide.init table) (.seq (putS 0xc00 (EvmDsl.pushNat 0)) (.seq (putS 0xc20 (EvmDsl.pushNat u))
      (.seq (.whileNz (EvmDsl.eLt (ldS 0xc00) (EvmDsl.pushNat (n * 24)))
          (.seq (EvmDsl.mstore (ldS 0xc20) (P3Wide.readF table (ldS 0xc00)))
            (.seq (incS 0xc00 24) (incS 0xc20 32))))
        (Ln.put (gamma + 32) (.mul (.ld gamma) (.ld gamma))).stmt))) := rfl

/-- **The points.** From any memory `F0`, with the limbs of `xs i` in the call data at `24 i` for
`i < n`, `readPoints` leaves `rep (xs i)` at `u + 32 i` for `i < n`, the square of `xs (n - 1)`
at `u + 32 n`, the byte tables at `table`, and every byte `Outside` unchanged. -/
theorem readPoints_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (hr : Room table n u) (hl : ∀ i, i < n → Limbs ctx.calldata (24 * i) (xs i)) :
    EvmHoare fns ctx rank hidden (Line w F0 [])
      (fun s => ∃ G, Line w G [] s ∧ (∀ i, i < n → val G (u + 32 * i) = rep (xs i)) ∧
        val G (u + 32 * n) = rep (mul (xs (n - 1)) (xs (n - 1))) ∧ Rows table G ∧
        ∀ k, Outside table n u k → G k = F0 k) R
      (P3EqTable.readPoints table n u (u + 32 * (n - 1))) := by
  have := hr.pts; have := hr.tab; have := hr.low; have := hr.pos; have := hr.al; have hT := hr.fit
  rw [readPoints_eq]
  refine hoare_seq (init_spec hT hR hE F0) ?_
  refine P3OrdinaryRun.hoare_ex fun G1 => ?_
  intro s ⟨hs, rows, fr1⟩
  refine (hp hR (P3OrdinaryProg.put_run _ _ _ _ _) (hp hR (P3OrdinaryProg.put_run _ _ _ _ _) ?_)) s hs
  rw [show (0xc00 : Nat) % 2 ^ 256 = 0xc00 from rfl, show (0xc20 : Nat) % 2 ^ 256 = 0xc20 from rfl,
    show (0 : Nat) % 2 ^ 256 = 0 from rfl, Nat.mod_eq_of_lt (show u < 2 ^ 256 by omega)]
  let G2 := upd (upd G1 0xc00 (word 0)) 0xc20 (word u)
  have p0 : PtAt table n u xs F0 G2 0 := by
    refine ⟨fun a e ha he => ?_, ?_, ?_, fun j hj => absurd hj (by omega), fun k hk => ?_, by omega⟩
    · rw [ap32 _ _ _ _ (by unfold P3WideRead.rowA; omega), ap32 _ _ _ _ (by unfold P3WideRead.rowA; omega)]
      exact rows a e ha he
    · show val (upd _ _ _) _ = _
      rw [ap32 _ _ _ _ (by omega), val_word _ _ (by decide)]
    · show val (upd _ _ _) _ = _
      rw [val_word _ _ (by omega)]; omega
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      show upd _ _ _ k = _
      rw [up_apart _ _ _ _ (by omega), up_apart _ _ _ _ (by omega), fr1 k k4]
  have loop : EvmHoare fns ctx rank hidden (fun s => ∃ G i, Line w G [] s ∧ PtAt table n u xs F0 G i)
      (fun s => ∃ G, Line w G [] s ∧ PtAt table n u xs F0 G n) R
      (.whileNz (EvmDsl.eLt (ldS 0xc00) (EvmDsl.pushNat (n * 24)))
        (.seq (EvmDsl.mstore (ldS 0xc20) (P3Wide.readF table (ldS 0xc00))) (.seq (incS 0xc00 24) (incS 0xc20 32)))) := by
    refine hoare_while hR hE (Ib := fun s => ∃ G i, Line w G [] s ∧ PtAt table n u xs F0 G i ∧ i < n)
      (fun s t' ⟨G, i, hs, ha⟩ k e => ⟨G, i, line_stable w G _ s t' hs k e, ha⟩) ?_ ?_
    · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun i => ?_
      intro s ⟨hs, hd⟩
      have := hd.hi
      refine P3OrdinaryNibble.cond_branch hR (ltN_run ctx.calldata G 0xc00 (n * 24) (by decide) (by omega))
        (fun hc t ht => ⟨G, i, ht, hd, ?_⟩) (fun hc t ht => ⟨G, ht, ?_⟩) s hs
      · rw [hd.pos] at hc
        exact Classical.byContradiction fun hn => hc (by rw [if_neg (by omega)])
      · rw [hd.pos] at hc
        have : i = n := Classical.byContradiction fun hn => by
          rw [if_pos (by omega)] at hc; exact absurd hc (by decide)
        subst this; exact hd
    · refine P3OrdinaryRun.hoare_ex fun G => P3OrdinaryRun.hoare_ex fun i => ?_
      intro s ⟨hs, hd, hi⟩
      have hv := readV_eq hT hd.rows (hl i hi)
      have e1 := store_read_run hT ctx.calldata G
      rw [hd.pos, hd.dst, hv] at e1
      exact hp hR e1 (hp hR (incS_run _ _ _ _ (by decide) []) (hq hR (incS_run _ _ _ _ (by decide) [])
        fun t ht => ⟨_, i + 1, ht, hd.next hr hi⟩)) s hs
  refine hoare_seq (hoare_weaken (fun t ht => ⟨G2, 0, ht, p0⟩) (fun _ h => h) (fun _ h => h) loop) ?_
  refine P3OrdinaryRun.hoare_ex fun G => ?_
  intro s ⟨hs, hd⟩
  -- the square of the last point
  have hS : ∀ a ∈ [u + 32 * (n - 1)], Good a = true := fun a ha => by
    rw [List.mem_singleton.1 ha]; exact good_iff.2 ⟨by omega, by omega, by omega⟩
  have hok : (Ln.put (u + 32 * (n - 1) + 32) (.mul (.ld (u + 32 * (n - 1))) (.ld (u + 32 * (n - 1))))).ok
      [u + 32 * (n - 1)] = true := by
    simp only [Ln.ok, Fx.reads, Fx.consts, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
      List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false, Bool.and_true, Bool.true_and]
    exact good_iff.2 ⟨by omega, by omega, by omega⟩
  have hA : Agree G (fun _ => xs (n - 1)) [u + 32 * (n - 1)] := fun a ha => by
    rw [List.mem_singleton.1 ha]; exact hd.done (n - 1) (by omega)
  refine hoare_weaken (fun _ h => h) (fun t ⟨G', ht, ha, hf⟩ => ⟨G', ht, fun i hi => ?_, ?_, ?_, fun k hk => ?_⟩)
    (fun _ h => h) (ln_spec hR hfn hrank _ _ hS hok hA (w := w) (fns := fns) (ctx := ctx) (hidden := hidden) (R := R)) s hs
  · rw [val_congr fun k k1 k2 => hf k (by omega) fun a ha => by
      rw [show Ln.writes _ = [u + 32 * (n - 1) + 32] from rfl, List.mem_singleton] at ha; subst ha; omega]
    exact hd.done i hi
  · have := ha (u + 32 * (n - 1) + 32) List.mem_cons_self
    rw [show u + 32 * (n - 1) + 32 = u + 32 * n by omega] at this
    rw [this]
    show rep (assign _ _ _ _) = _
    unfold assign; rw [if_pos (by omega)]; rfl
  · intro a e ha' he
    rw [val_congr fun k k1 k2 => hf k (by unfold P3WideRead.rowA at k1; omega) fun b hb => by
      rw [show Ln.writes _ = [u + 32 * (n - 1) + 32] from rfl, List.mem_singleton] at hb; subst hb
      unfold P3WideRead.rowA at k1; omega]
    exact hd.rows a e ha' he
  · obtain ⟨k1, k2, k3, k4⟩ := hk
    rw [hf k k1 fun b hb => by
      rw [show Ln.writes _ = [u + 32 * (n - 1) + 32] from rfl, List.mem_singleton] at hb; subst hb; omega]
    exact hd.keep k ⟨k1, k2, k3, k4⟩

#assert_std_axioms readPoints_spec

end Dreggference.Evm.P3RoundInputs
