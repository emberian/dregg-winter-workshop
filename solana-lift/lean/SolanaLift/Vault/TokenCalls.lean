-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Bounds

/-!
# Calls of the token program, on symbols

What a call of `TokenProgram` writes is `SystemDoes.token`: of the accounts that it is given to write their lamports and their data, and of no account its owner or its length. `tokenOf` finds those accounts on
symbols, and `sweep` goes through such a call and forgets them.

A handler that has token accounts written asks of each that its owner is somebody and not this program (`notOurs`). Then it was no record of this program's before the call, nor nobody's, and it is none after it.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Crossing

set_option autoImplicit false

/-! ## A call of it, on symbols -/

/-- The call as the texts above make it, with `n` accounts. -/
def tokenCall? (name : UInt32) (args : List E) : Option Nat :=
  match args with
  | [a, b, .lit n, c, _] => if name = sysInvoke ∧ a = lit ixAt ∧ b = lit infosAt ∧ c = lit signersAt ∧ n.toNat ≤ 4 then some n.toNat else none
  | _ => none

/-- Account `i` of the instruction that is laid out: what the call may write of it. -/
def tokenArg (U : List Nat) (s : Sym) (i : Nat) : Option (List Span) :=
  let look (p : Nat) := Sym.look .b8 0 (p - heap) s.cells
  match look (metasAt + 16 * i), look (infosAt + 56 * i + 16) with
  | some (.ptr r o), some v =>
    if (o = aKey ∧ r ∈ U ∧ 1 ≤ r ∧ r ≤ 32) ∧ (look (infosAt + 56 * i) = some (.ptr r aKey) ∧ look (infosAt + 56 * i + 8) = some (.ptr r aLamports) ∧ look (infosAt + 56 * i + 24) = some (.ptr r aData) ∧
        look (infosAt + 56 * i + 32) = some (.ptr r aOwner)) ∧ Sym.look .b8 r aLen s.cells = some v ∧ (v = .old .b8 r aLen ∨ (v.most s.facts 6).any (· ≤ growth) = true) then
      match Sym.look .b1 0 (metasAt + 16 * i + 8 - heap) s.cells with
      | some (.low .b1 (.lit w)) => if w = 0 then some [] else if w = 1 then some [⟨r, aLamports, some 8⟩, ⟨r, aData, none⟩] else none
      | _ => none
    else none
  | _, _ => none

/-- What a call of a token program with `n` accounts may write, when it is one of those above. -/
def tokenOf (U : List Nat) (s : Sym) (n : Nat) : Option (List Span) :=
  let look (p : Nat) := Sym.look .b8 0 (p - heap) s.cells
  match look ixAt, Sym.look .b1 0 (ixData - heap) s.cells with
  | some (.lit p), some (.low .b1 (.lit t)) =>
    if (0 ∈ U ∧ n ≤ 4 ∧ heap ≤ p.toNat ∧ p.toNat + 32 ≤ heap + 32768) ∧ (look (ixAt + 8) = some (.lit (.ofNat metasAt)) ∧ look (ixAt + 16) = some (.lit (.ofNat n)) ∧ look (ixAt + 24) = some (.lit (.ofNat ixData))) ∧
        t ∈ tokenTags ∧ (tokenKeys.any fun k => (List.range 4).all fun j => decide (look (p.toNat + 8 * j) = some (.lit (k.getD j 0)))) = true then
      ((List.range n).mapM (tokenArg U s)).map fun l => ⟨0, infosAt - heap, some (56 * n)⟩ :: l.flatten
    else none
  | _, _ => none

section
variable {S : Runtime} {ε : Env} {U : List Nat} {s : Sym} {g g' : GuestMem}

theorem tag_low {t : UInt64} (h : t ∈ tokenTags) : lowOf .b1 t = t := by
  simp only [tokenTags, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mapM_each {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, _, h => by cases h
  | x :: l, l', h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hs, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, hb, e⟩ := mapM_each hs a ha; exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

/-- What is laid out for account `i`, and that what is forgotten of it is what the call may write. -/
theorem tokenArg_ok (H : Holds ε U s g) (long : ε.Long U) (low : ∀ r ∈ U, 1 ≤ r → r ≤ 32 → input ≤ ε.base r) (h0 : 0 ∈ U) {i : Nat} (hi : i < 4) {out : List Span} (h : tokenArg U s i = some out) :
    ∃ x : Nat × Bool × Nat, Listed g metasAt infosAt i x.1 x.2.1 x.2.2 ∧ out.all (·.fits U) = true ∧
      ∀ y ∈ (if x.2.1 then [(x.1 + aLamports, 8), (x.1 + aData, x.2.2)] else []), ∃ z ∈ out, (z.range ε.base ε.ext).1 ≤ y.1 ∧ y.1 + y.2 ≤ (z.range ε.base ε.ext).1 + (z.range ε.base ε.ext).2 := by
  have b0 : ε.base 0 = heap := H.lay.heap
  have r0 : room 0 = 32768 := rfl
  have cH : heap = 12884901888 := rfl
  have cM : metasAt = 12884902440 := rfl
  have cinf : infosAt = 12884902504 := rfl
  have a1 : aLamports = 72 := rfl
  have a2 : aData = 88 := rfl
  have a3 : aLen = 80 := rfl
  have gr : growth = 10240 := rfl
  have sy : ∀ {w : MemWidth} {p : Nat} {v : V}, Sym.look w 0 (p - heap) s.cells = some v → heap ≤ p → p + size w ≤ heap + 32768 → Says g w p (v.val ε) := fun h h1 h2 =>
    H.says h0 (by rw [r0]; omega) h (by rw [b0]; omega)
  have s8 : size .b8 = 8 := rfl
  have s1 : size .b1 = 1 := rfl
  unfold tokenArg at h
  dsimp only at h
  split at h
  · rename_i r o v e1 e2
    split at h
    · rename_i c
      obtain ⟨⟨rfl, hr, r1, r2⟩, ⟨i1, i2, i3, i4⟩, ll, sz⟩ := c
      have rr : room r = 10328 := by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      have sm := H.lay.small r hr; have wd_ := H.lay.wide r hr; have lw := low r hr r1 r2
      have ln : (v.val ε).toNat ≤ ε.ext r - aData ∧ aData ≤ ε.ext r := by
        rcases sz with e | e
        · subst e
          have := long r hr r1 r2
          show ((ε.g0.load .b8 (ε.at_ r aLen)).getD 0).toNat ≤ _ ∧ _
          omega
        · cases q : v.most s.facts 6 with
          | none => rw [q] at e; cases e
          | some m =>
            rw [q] at e
            have := V.most_ok H.flat0 H.facts _ _ _ q
            have : m ≤ growth := by simpa using e
            omega
      have info : ∀ {w : Bool}, Says g .b1 (metasAt + 16 * i + 8) (if w then 1 else 0) → Listed g metasAt infosAt i (ε.base r) w (v.val ε).toNat := fun f =>
        ⟨⟨lw, by omega⟩, sy e1 (by omega) (by omega), f, ⟨sy i1 (by omega) (by omega), sy i2 (by omega) (by omega), sy i3 (by omega) (by omega), sy i4 (by omega) (by omega)⟩,
          by rw [UInt64.ofNat_toNat]; exact sy e2 (by omega) (by omega), by rw [UInt64.ofNat_toNat]; exact H.says hr (by rw [rr]; decide) ll rfl⟩
      split at h
      · rename_i w e3
        have f := sy (w := .b1) (p := metasAt + 16 * i + 8) e3 (by omega) (by omega)
        split at h
        · rename_i hw; subst hw; cases h
          exact ⟨(ε.base r, false, (v.val ε).toNat), info (by rwa [show (V.low .b1 (.lit 0)).val ε = 0 from (by decide +kernel : lowOf .b1 0 = 0)] at f), rfl, fun _ h => by cases h⟩
        · split at h
          · rename_i hw; subst hw; cases h
            refine ⟨(ε.base r, true, (v.val ε).toNat), info (by rwa [show (V.low .b1 (.lit 1)).val ε = 1 from (by decide +kernel : lowOf .b1 1 = 1)] at f), ?_, fun y hy => ?_⟩
            · simp [Span.fits, hr, r2, rr, a1, a2]
            · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl
              · exact ⟨_, List.mem_cons_self, by simp [Span.range, Span.cell, Cell.range]⟩
              · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
                simp only [Span.range, Span.cell, Cell.range]; omega
          · cases h
      · cases h
    · cases h
  · cases h

set_option maxHeartbeats 1000000 in
/-- **A call of a token program writes what `tokenOf` says**, and nothing else. -/
theorem token_ok (Y : SystemDoes S) (H : Holds ε U s g) (long : ε.Long U) (low : ∀ r ∈ U, 1 ≤ r → r ≤ 32 → input ≤ ε.base r) {name : UInt32} {args : List E} {n : Nat} (c : tokenCall? name args = some n)
    {outs : List Span} (h : tokenOf U s n = some outs) {vs : List UInt64} {m : GuestMem} (hv : vals g args = some vs) (hs : S name vs g = some (0, m)) :
    outs.all (·.fits U) = true ∧ Keeps (outs.map (·.range ε.base ε.ext)) g m := by
  have b0 : ε.base 0 = heap := H.lay.heap
  have r0 : room 0 = 32768 := rfl
  have cH : heap = 12884901888 := rfl
  have ci : input = 17179869184 := rfl
  have cX : ixAt = 12884902400 := rfl
  have cD : ixData = 12884902736 := rfl
  have cinf : infosAt = 12884902504 := rfl
  have s8 : size .b8 = 8 := rfl
  have s1 : size .b1 = 1 := rfl
  unfold tokenCall? at c
  split at c
  · rename_i a b n' c' k
    split at c
    · rename_i q
      obtain ⟨rfl, rfl, rfl, rfl, le⟩ := q
      cases c
      obtain ⟨z, rfl⟩ : ∃ z, vs = [.ofNat ixAt, .ofNat infosAt, n', .ofNat signersAt, z] := by
        change ((((((k.val g).bind fun v => (some []).map (v :: ·)).map (UInt64.ofNat signersAt :: ·)).map (n' :: ·)).map (UInt64.ofNat infosAt :: ·)).map (UInt64.ofNat ixAt :: ·)) = some vs at hv
        cases kv : k.val g with
        | none => rw [kv] at hv; cases hv
        | some z => rw [kv] at hv; exact ⟨z, (Option.some.inj hv).symm⟩
      unfold tokenOf at h
      dsimp only at h
      split at h
      · rename_i p t e1 e2
        split at h
        · rename_i q
          obtain ⟨⟨h0, -, p1, p2⟩, ⟨w1, w2, w3⟩, tg, ky⟩ := q
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨l, hl, rfl⟩ := h
          have sy : ∀ {w : MemWidth} {p : Nat} {v : V}, Sym.look w 0 (p - heap) s.cells = some v → heap ≤ p → p + size w ≤ heap + 32768 → Says g w p (v.val ε) := fun h h1 h2 =>
            H.says h0 (by rw [r0]; omega) h (by rw [b0]; omega)
          obtain ⟨key, hk, ky⟩ := List.any_eq_true.1 ky
          have each : ∀ i, ∃ x : Nat × Bool × Nat, i < n'.toNat → Listed g metasAt infosAt i x.1 x.2.1 x.2.2 ∧
              ∀ y ∈ (if x.2.1 then [(x.1 + aLamports, 8), (x.1 + aData, x.2.2)] else []), ∃ z ∈ l.flatten, (z.range ε.base ε.ext).1 ≤ y.1 ∧ y.1 + y.2 ≤ (z.range ε.base ε.ext).1 + (z.range ε.base ε.ext).2 := fun i => by
            by_cases hi : i < n'.toNat
            · obtain ⟨out, ho, e⟩ := mapM_each hl i (List.mem_range.2 hi)
              obtain ⟨x, a, -, b⟩ := tokenArg_ok H long low h0 (by omega) e
              exact ⟨x, fun _ => ⟨a, fun y hy => by obtain ⟨z, hz, r⟩ := b y hy; exact ⟨z, List.mem_flatten.2 ⟨_, ho, hz⟩, r⟩⟩⟩
            · exact ⟨(0, false, 0), fun h => absurd h hi⟩
          obtain ⟨f, hf⟩ := Classical.axiomOfChoice each
          have tv : (V.low .b1 (.lit t)).val ε = t := tag_low tg
          have ft := sy (p := ixData) e2 (by omega) (by omega)
          rw [tv] at ft
          have en : UInt64.ofNat n'.toNat = n' := UInt64.ofNat_toNat
          have K := Y.token (n := n'.toNat) (a := fun i => (f i).1) (w := fun i => (f i).2.1) (L := fun i => (f i).2.2) H.flat (by omega) hk
            ⟨p.toNat, by rw [UInt64.ofNat_toNat]; exact sy (p := ixAt) e1 (by omega) (by omega), fun j hj => sy (of_decide_eq_true (List.all_eq_true.mp ky j (List.mem_range.2 hj))) (by omega) (by omega)⟩
            (sy w1 (by omega) (by omega)) (sy w2 (by omega) (by omega)) (sy w3 (by omega) (by omega)) ft tg (fun i hi => (hf i hi).1) (by rw [en]; exact hs)
          refine ⟨?_, K.widen fun w hw => ?_⟩
          · rw [List.all_cons, Bool.and_eq_true]
            refine ⟨by simp [Span.fits, h0, r0, cinf, cH]; omega, List.all_eq_true.mpr fun x hx => ?_⟩
            obtain ⟨out, ho, hx⟩ := List.mem_flatten.1 hx
            obtain ⟨i, hi, e⟩ := mapM_mem hl out ho
            obtain ⟨_, -, a, -⟩ := tokenArg_ok H long low h0 (by have := List.mem_range.1 hi; omega) e
            exact List.all_eq_true.mp a x hx
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact ⟨_, List.mem_cons_self, by simp only [Span.range, Span.cell, Cell.range, b0]; omega⟩
            · obtain ⟨i, hi, hw⟩ := List.mem_flatMap.1 hw
              obtain ⟨z, hz, r⟩ := (hf i (List.mem_range.1 hi)).2 w hw
              exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, hz, rfl⟩), r⟩
        · cases h
      · cases h
    · cases c
  · cases c
end

#assert_std_axioms token_ok
end SolanaLift.Vault
