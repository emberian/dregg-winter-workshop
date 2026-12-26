import Dsig.Verifier.BinPcsCChecks

/-! # What `decodeProof` gives the compiled verifier

The theorems about the compiled `BinPcs` verifier (`BinPcsCCoins`, `BinPcsCChecks`) assume of the
parsed proof only that its lists fit what the compiled instance reads exactly: 64 values per lane
list, and every count and the grinding nonce below `2^64` (most below `2^24`). `decodeProof_fits`
proves that every proof `BinPcsVerify.decodeProof db` returns has them (`Fits`), so the one
hypothesis about the prover's bytes those theorems keep is the parse precondition: the proof the
compiled verifier reads is the one `decodeProof` returns on its bytes, which
`BinPcsBytesCSound.parse_iff` and `parse_reads` prove of the compiled parser that gives it. `coinsAfter_model_of_decode`,
`shapeOk_model_of_decode` and `powOk_model_of_decode` are the earlier theorems in that form. -/

namespace Dsig.Verifier.BinPcsCFits

set_option autoImplicit false

open Dsig.Spine.BinPcsVerify
open Dsig.Verifier.BinPcsC Dsig.Verifier.BinPcsCModel
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- The bounds of a parsed proof (`BinPcsProof::from_bytes`'s limits). -/
structure Fits (pf : Proof) : Prop where
  lanes64 : ∀ l ∈ pf.lanes, l.length = 64
  lanes : pf.lanes.length ≤ 1024
  sumcheck : pf.sumcheck.length ≤ 64
  terms : pf.terms.length ≤ 64
  roots : pf.roots.length ≤ 64
  final : pf.final.length ≤ 4097
  openings : pf.openings.length ≤ 64
  nonce : pf.nonce < 2 ^ 64
  canopies : pf.canopies.length ≤ 64
  /-- Every opening sends at most `2^20` base symbols, extension symbols and siblings. -/
  opens : ∀ o ∈ pf.openings, o.base.length ≤ 2 ^ 20 ∧ o.ext.length ≤ 2 ^ 20 ∧ o.sibs.length ≤ 2 ^ 20

theorem bnd_some {α β : Type} {p : Dec α} {f : α → Dec β} {s : Bytes} {b : β} {s'' : Bytes}
    (h : Dec.bnd p f s = some (b, s'')) : ∃ a s', p s = some (a, s') ∧ f a s' = some (b, s'') := by
  unfold Dec.bnd at h
  split at h
  · exact ⟨_, _, by assumption, h⟩
  · cases h

theorem fmap_some {α β : Type} {f : α → β} {p : Dec α} {s : Bytes} {b : β} {s' : Bytes}
    (h : Dec.fmap f p s = some (b, s')) : ∃ a, p s = some (a, s') ∧ b = f a := by
  obtain ⟨a, s₁, hp, hr⟩ := bnd_some h
  simp only [Dec.ret, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨a, hp, rfl⟩

theorem many_some {α : Type} {p : Dec α} (P : α → Prop)
    (hp : ∀ s a s', p s = some (a, s') → P a) :
    ∀ (n : Nat) (s : Bytes) (l : List α) (s' : Bytes), Dec.many p n s = some (l, s') →
      l.length = n ∧ ∀ a ∈ l, P a
  | 0, s, l, s', h => by
    simp only [Dec.many, Dec.ret, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, s, l, s', h => by
    simp only [Dec.many] at h
    obtain ⟨a, s₁, ha, hr⟩ := bnd_some h
    obtain ⟨l', hl', rfl⟩ := fmap_some hr
    obtain ⟨hlen, hall⟩ := many_some P hp n s₁ l' s' hl'
    refine ⟨by simp [hlen], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hp _ _ _ ha
    · exact hall x hx

theorem count_le {limit item : Nat} {s : Bytes} {n : Nat} {s' : Bytes}
    (h : Dec.count limit item s = some (n, s')) : n ≤ limit := by
  unfold Dec.count at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hc.1
    · cases h
  · cases h

theorem vec_some {α : Type} {limit item : Nat} {p : Dec α} (P : α → Prop)
    (hp : ∀ s a s', p s = some (a, s') → P a) {s : Bytes} {l : List α} {s' : Bytes}
    (h : Dec.vec limit item p s = some (l, s')) : l.length ≤ limit ∧ ∀ a ∈ l, P a := by
  obtain ⟨n, s₁, hn, hl⟩ := bnd_some h
  obtain ⟨hlen, hall⟩ := many_some P hp n s₁ l s' hl
  exact ⟨hlen ▸ count_le hn, hall⟩

theorem leNat_lt : ∀ bs : Bytes, leNat bs < 256 ^ bs.length
  | [] => by simp [leNat]
  | b :: bs => by
    have ih := leNat_lt bs
    have hb := b.toNat_lt
    show b.toNat + 256 * leNat bs < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    omega

theorem word_lt {s : Bytes} {w : Nat} {s' : Bytes} (h : Dec.word s = some (w, s')) : w < 2 ^ 64 := by
  obtain ⟨bs, hbs, rfl⟩ := fmap_some h
  unfold Dec.take at hbs
  dsimp only at hbs
  split at hbs
  · rename_i hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hbs
    obtain ⟨rfl, -⟩ := hbs
    have := leNat_lt (s.take 8)
    rw [hl] at this
    exact Nat.lt_of_lt_of_le this (by decide)
  · cases hbs

/-- An opening `Dec.opening` parses sends at most `2^20` of each list. -/
theorem opening_fits {db : Nat} {s : Bytes} {o : Opening} {s' : Bytes} (h : Dec.opening db s = some (o, s')) :
    o.base.length ≤ 2 ^ 20 ∧ o.ext.length ≤ 2 ^ 20 ∧ o.sibs.length ≤ 2 ^ 20 := by
  have T : ∀ {α : Type} {p : Dec α}, ∀ s a s', p s = some (a, s') → True := fun _ _ _ _ => trivial
  obtain ⟨base, s₁, hb, h₁⟩ := bnd_some h
  obtain ⟨ext, s₂, he, h₂⟩ := bnd_some h₁
  obtain ⟨sibs, hs, rfl⟩ := fmap_some h₂
  exact ⟨(vec_some _ T hb).1, (vec_some _ T he).1, (vec_some _ T hs).1⟩

/-- **Every proof `decodeProof` returns fits the compiled verifier**: 64 values per lane list,
at most 1,024 lane lists, 64 sum-check rounds, fold terms, inner roots, openings and canopies,
4,097 final coefficients, a grinding nonce below `2^64`, and per opening at most `2^20` base
symbols, extension symbols and siblings. -/
theorem decodeProof_fits (db : Nat) (bytes : Bytes) (pf : Proof) (h : decodeProof db bytes = some pf) :
    Fits pf := by
  unfold decodeProof at h
  dsimp only at h
  split at h
  · rename_i pf' hb
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨lanes, s₁, hl, h₁⟩ := bnd_some hb
    obtain ⟨sumcheck, s₂, hs, h₂⟩ := bnd_some h₁
    obtain ⟨terms, s₃, ht, h₃⟩ := bnd_some h₂
    obtain ⟨roots, s₄, hro, h₄⟩ := bnd_some h₃
    obtain ⟨final, s₅, hf, h₅⟩ := bnd_some h₄
    obtain ⟨openings, s₆, ho, h₆⟩ := bnd_some h₅
    obtain ⟨nonce, s₇, hn, h₇⟩ := bnd_some h₆
    obtain ⟨canopies, hc, rfl⟩ := fmap_some h₇
    have T : ∀ {α : Type} {p : Dec α}, ∀ s a s', p s = some (a, s') → True := fun _ _ _ _ => trivial
    obtain ⟨hlL, hl64⟩ := vec_some (fun l : List E => l.length = 64)
      (fun s a s' ha => (many_some (fun _ => True) T 64 s a s' ha).1) hl
    exact ⟨hl64, hlL, (vec_some _ T hs).1, (vec_some _ T ht).1, (vec_some _ T hro).1,
      (vec_some _ T hf).1, (vec_some _ T ho).1, word_lt hn, (vec_some _ T hc).1,
      (vec_some _ (fun s a s' ha => opening_fits ha) ho).2⟩
  · cases h

theorem Fits.lengthM_lt {pf : Proof} (h : Fits pf) : ∀ i, lengthM pf i < 2 ^ 64
  | 0 => by have := h.lanes; show pf.lanes.length < _; omega
  | 1 => by have := h.sumcheck; show pf.sumcheck.length < _; omega
  | 2 => by have := h.terms; show pf.terms.length < _; omega
  | 3 => by have := h.roots; show pf.roots.length < _; omega
  | 4 => by have := h.final; show pf.final.length < _; omega
  | 5 => by have := h.openings; show pf.openings.length < _; omega
  | 6 => by have := h.canopies; show pf.canopies.length < _; omega
  | _ + 7 => by show 0 < _; decide

section decode

variable [Permutation] (ms : MerkleSuite) (r : Row) (hr : rowOk r = true) (claims : List (List E × E)) {Xw : List Nat}
  (db : Nat) (bytes : Bytes) (pf : Proof) (hdec : decodeProof db bytes = some pf)
include hr hdec

/-- `BinPcsCCoins.coinsAfter_model` on a parsed proof. -/
theorem coinsAfter_model_of_decode (hdb : ms.db ∈ digestWidths) (tk : Tok) :
    let c := Spine.BinPcsVerify.coinsFrom ms r pf tk.tr
    let tk' := BinPcsC.coinsAfter (H := V (descriptorWords ms r ++ Xw) pf claims) tk
    tk'.s = tk.s ++ c.eta :: c.alpha :: BinPcsCCoins.pairsFlat c.rs ∧
      tk'.ws = tk.ws ++ (c.powWord :: c.qIdx).map UInt64.ofNat ∧ tk'.ok = tk.ok ∧ tk'.ds = tk.ds :=
  have hf := decodeProof_fits db bytes pf hdec
  BinPcsCCoins.coinsAfter_model (Xw := Xw) (pf := pf) (claims := claims) ms r hr hdb hf.lanes64 (by have := hf.lanes; omega)
    (by have := hf.final; omega) tk

/-- `BinPcsCChecks.shapeOk_model` on a parsed proof. -/
theorem shapeOk_model_of_decode (hK : claims.length < 2 ^ 64) :
    shapeOk (V (descriptorWords ms r ++ Xw) pf claims) = !shapeBad r claims pf :=
  BinPcsCChecks.shapeOk_model (Xw := Xw) ms r hr pf claims hK (decodeProof_fits db bytes pf hdec).lengthM_lt

/-- `BinPcsCChecks.powOk_model` on a parsed proof. -/
theorem powOk_model_of_decode (w : UInt64) :
    powOk (V (descriptorWords ms r ++ Xw) pf claims) w =
      (decide (r.powBits ≠ 0 ∨ pf.nonce = 0) && decide (w.toNat % 2 ^ r.powBits = 0) && pf.canopies.isEmpty) :=
  have hf := decodeProof_fits db bytes pf hdec
  BinPcsCChecks.powOk_model (Xw := Xw) ms r pf claims hr hf.nonce (by have := hf.canopies; omega) w

end decode

#assert_std_axioms opening_fits decodeProof_fits Fits.lengthM_lt coinsAfter_model_of_decode shapeOk_model_of_decode
  powOk_model_of_decode

end Dsig.Verifier.BinPcsCFits
