-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningCallTape

/-!
# Call and round budgets of the opening transcript

The decoder fixes the inner lengths of lanes and sibling digests.
The structured verifier's shape check alone only fixes outer lengths.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningIop Dsig.Piop
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

def WellFormed (r : Row) (o : Output) : Prop :=
  (∀ a ∈ o.pf.lanes, a.length = 64) ∧
    ∀ op ∈ o.pf.openings, ∀ s ∈ op.sibs, s.length = r.target.digestBytes

section Decoder
variable {α β : Type} {bs tail : Bytes}

private theorem bind_inv {p : Dec α} {f : α → Dec β} {v : β}
    (h : Dec.bnd p f bs = some (v,tail)) :
    ∃ x mid, p bs = some (x,mid) ∧ f x mid = some (v,tail) := by
  unfold Dec.bnd at h
  split at h
  · exact ⟨_,_,by assumption,h⟩
  · contradiction

private theorem map_inv {p : Dec α} {f : α → β} {v : β}
    (h : Dec.fmap f p bs = some (v,tail)) :
    ∃ x, p bs = some (x,tail) ∧ v = f x := by
  obtain ⟨x,mid,hx,he⟩ := bind_inv h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨x,hx,rfl⟩

private theorem many_inv {p : Dec α} {n : Nat} {xs : List α}
    (h : Dec.many p n bs = some (xs,tail)) :
    xs.length = n ∧ ∀ x ∈ xs, ∃ a b, p a = some (x,b) := by
  induction n generalizing bs xs with
  | zero =>
    have e : ([],bs) = (xs,tail) := Option.some.inj h
    rw [← (Prod.mk.inj e).1]
    simp
  | succ n ih =>
    rw [Dec.many] at h
    obtain ⟨x,mid,hx,hrest⟩ := bind_inv h
    obtain ⟨ys,hy,rfl⟩ := map_inv hrest
    obtain ⟨len,mem⟩ := ih hy
    refine ⟨by simp [len], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_,_,hx⟩
    · exact mem _ hv

private theorem vec_mem {p : Dec α} {n i : Nat} {xs : List α}
    (h : Dec.vec n i p bs = some (xs,tail)) :
    ∀ x ∈ xs, ∃ a b, p a = some (x,b) := by
  obtain ⟨_,_,_,hm⟩ := bind_inv h
  exact (many_inv hm).2

theorem leNat_width (xs : Bytes) : leNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change x.toNat + 256 * leNat xs < 256 ^ (xs.length + 1)
    rw [Nat.pow_succ]
    have := x.toNat_lt
    omega

private theorem decoded_fields {db : Nat} {proof : Proof}
    (h : decodeProof db bs = some proof) :
    proof.nonce < 2 ^ 64 ∧ (∀ a ∈ proof.lanes, a.length = 64) ∧
      ∀ op ∈ proof.openings, ∀ s ∈ op.sibs, s.length = db := by
  unfold decodeProof at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i pf hp
  have e : pf = proof := Option.some.inj h
  rw [← e]
  obtain ⟨_,_,hl,h1⟩ := bind_inv hp
  obtain ⟨_,_,_,h2⟩ := bind_inv h1
  obtain ⟨_,_,_,h3⟩ := bind_inv h2
  obtain ⟨_,_,_,h4⟩ := bind_inv h3
  obtain ⟨_,_,_,h5⟩ := bind_inv h4
  obtain ⟨_,_,ho,h6⟩ := bind_inv h5
  obtain ⟨n,_,hw,h7⟩ := bind_inv h6
  obtain ⟨_,_,rfl⟩ := map_inv h7
  refine ⟨?_,?_,?_⟩
  · change n < 2 ^ 64
    obtain ⟨xs,ht,rfl⟩ := map_inv hw
    have len : xs.length = 8 := by
      unfold Dec.take at ht
      dsimp only at ht
      split at ht
      · rw [← (Prod.mk.inj (Option.some.inj ht)).1]
        assumption
      · contradiction
    have hlt := leNat_width xs
    rw [len] at hlt
    exact hlt
  · intro a ha
    obtain ⟨_,_,hm⟩ := vec_mem hl a ha
    exact (many_inv hm).1
  · intro op hop
    obtain ⟨_,_,hopen⟩ := vec_mem ho op hop
    obtain ⟨_,_,_,h8⟩ := bind_inv hopen
    obtain ⟨_,_,_,h9⟩ := bind_inv h8
    obtain ⟨_,hs,rfl⟩ := map_inv h9
    intro s hmem
    obtain ⟨_,_,ht⟩ := vec_mem hs s hmem
    unfold Dec.take at ht
    dsimp only at ht
    split at ht
    · rw [← (Prod.mk.inj (Option.some.inj ht)).1]
      assumption
    · contradiction

theorem decoded (r : Row) (out : Output)
    (h : decodeProof r.target.digestBytes bs = some out.pf) : WellFormed r out :=
  (decoded_fields h).2

/-- A decoded nonce is recoverable from the single absorbed word. -/
theorem decodeProof_nonce_lt {db : Nat} {pf : Proof}
    (h : decodeProof db bs = some pf) : pf.nonce < 2 ^ 64 :=
  (decoded_fields h).1

theorem decodeProof_nonce_word {db : Nat} {pf : Proof}
    (h : decodeProof db bs = some pf) : (UInt64.ofNat pf.nonce).toNat = pf.nonce := by
  exact Nat.mod_eq_of_lt (decodeProof_nonce_lt h)

end Decoder

theorem kinds_append (xs ys : List Cmd) : kinds (xs ++ ys) = kinds xs ++ kinds ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [kinds, ih]

theorem kinds_put (ws : List Nat) : kinds (put ws) = [] := by
  induction ws <;> simp [put, kinds, *] at *

theorem kinds_rounds (pf : Proof) (two : Bool) (i n : Nat) :
    kinds (rounds pf two i n) = List.replicate n two := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rounds, kinds_append, kinds_put, kinds, ih, List.replicate_succ]

theorem kinds_stages (db : Nat) (pf : Proof) (n : Nat) (ks : List Nat) (s i : Nat) :
    kinds (stages db pf n ks s i) = List.replicate ks.sum true := by
  induction ks generalizing s i with
  | nil => rfl
  | cons k ks ih =>
    simp only [stages, kinds_append, kinds_put, kinds_rounds, List.append_nil, ih,
      List.sum_cons, List.replicate_append_replicate]

theorem kinds_commands (r : Row) (o : Output) :
    kinds (commands r o) =
      List.replicate (r.folds.sum + 1) true ++ List.replicate r.finalVars false := by
  simp [commands, outer, kinds_append, kinds_put, kinds_stages, kinds_rounds,
    kinds, List.replicate_succ]

theorem tape_paid (r : Row) (hr : r.shapeOk = true) (o : Output) :
    paid (tape r o) = openRounds r := by
  rw [tape, paid_eq, kinds_commands, List.length_append, List.length_replicate,
    List.length_replicate, openRounds]
  have := (shape_facts r hr).1
  omega

theorem ext_length (xs : List F) : (extWords xs).length = 5 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (limbWords x ++ extWords xs).length = _
    have he : (limbWords x).length = 5 := by rw [limbWords,List.length_map]; exact x.2
    rw [List.length_append, he, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem round_length (pf : Proof) (two : Bool) (i : Nat) :
    (roundWords pf two i).length = if two then 20 else 10 := by
  cases two <;> simp [roundWords, ext_length]

private theorem ready_put (ws : List Nat) (xs : List Cmd)
    (h : ∀ b, ready xs b) : ∀ b, ready (put ws ++ xs) b := by
  induction ws with
  | nil => exact h
  | cons _ _ ih => exact fun _ => ih false

private theorem ready_rounds (pf : Proof) (two : Bool) (i n : Nat) (xs : List Cmd)
    (h : ∀ b, ready xs b) : ∀ b, ready (rounds pf two i n ++ xs) b := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih =>
    have ne : roundWords pf two i ≠ [] := by
      intro e
      have := round_length pf two i
      rw [e, List.length_nil] at this
      split at this <;> omega
    rw [rounds, List.append_assoc]
    cases he : roundWords pf two i with
    | nil => contradiction
    | cons x ws =>
      intro b
      have tail : ready (.field two :: (rounds pf two (i+1) n ++ xs)) false :=
        ⟨rfl, ih _ true⟩
      have put0 (ys : List Nat) (zs : List Cmd) (hz : ready zs false) :
          ready (put ys ++ zs) false := by
        induction ys with
        | nil => exact hz
        | cons _ _ ih => exact ih
      exact put0 ws _ tail

private theorem ready_stages (db : Nat) (pf : Proof) (n : Nat) (ks : List Nat)
    (s i : Nat) (xs : List Cmd) (h : ∀ b, ready xs b) :
    ∀ b, ready (stages db pf n ks s i ++ xs) b := by
  induction ks generalizing s i with
  | nil => exact h
  | cons k ks ih =>
    rw [stages, List.append_assoc, List.append_assoc]
    apply ready_rounds
    exact ready_put _ _ (ih _ _)

theorem commands_ready (r : Row) (out : Output) : ready (commands r out) false := by
  have front (a b : List Nat) (xs : List Cmd) (h : ∀ x, ready xs x) :
      ready ((put a ++ [.align] ++ put b ++ [.field true]) ++ xs) false := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    apply ready_put
    intro _
    change ready (put b ++ .field true :: xs) false
    suffices ht : ∀ ys : List Nat, ready (put ys ++ .field true :: xs) false from ht b
    intro ys
    induction ys with
    | nil => exact ⟨rfl,h true⟩
    | cons _ _ ih => exact ih
  unfold commands outer
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  apply front
  exact ready_stages _ _ _ _ _ _ _ (ready_put _ _ (ready_rounds _ _ _ _ _ (fun _ => rfl)))

private theorem cost_put (ws : List Nat) (xs : List Cmd) (b : Block)
    (hb : 0 < b.length) (hle : b.length ≤ 16) :
    (compile (put ws ++ xs) b).length ≤ (ws.length + b.length - 1) / 16 + xs.length + 1 := by
  induction ws generalizing b with
  | nil => exact Nat.le_trans (compile_bound xs b) (by omega)
  | cons w ws ih =>
    rw [put, List.map_cons, List.cons_append, compile, List.length_cons]
    split
    · rename_i he
      unfold blockWords at he
      have h := ih [UInt64.ofNat w] (by simp) (by simp)
      rw [List.length_singleton] at h
      rw [List.length_cons]
      unfold put at h
      omega
    · rename_i hne
      unfold blockWords at hne
      have h := ih (b ++ [UInt64.ofNat w]) (by simp) (by simp; omega)
      rw [List.length_append, List.length_singleton] at h
      unfold put at h
      omega

private theorem cost_rounds (pf : Proof) (two : Bool) (i n : Nat) :
    (rounds pf two i n).length ≤ 21*n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [rounds, List.length_append, List.length_cons, put, List.length_map, round_length]
    have := ih (i+1)
    split <;> omega

private theorem cost_stages (db : Nat) (hd : db ≤ 48) (pf : Proof) (n : Nat)
    (ks : List Nat) (s i : Nat) :
    (stages db pf n ks s i).length ≤ 21*ks.sum + 6*ks.length := by
  induction ks generalizing s i with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [stages, List.length_append, List.length_append, put, List.length_map,
      List.sum_cons, List.length_cons]
    have hh : (rootWords db pf n s).length ≤ 6 := by
      unfold rootWords
      split
      · rw [digWords, List.length_map, List.length_range]; omega
      · exact Nat.zero_le _
    have := cost_rounds pf true i k
    have := ih (s+1) (i+k)
    omega

private theorem cost_concat {α : Type} (xs : List α) (f : α → List Nat) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))) (h x List.mem_cons_self)

/-- One call per non-prefix command suffices, even if every round
closes a partially filled block. The prefix is priced per full block.
This includes the first terminal input, before the empty refills. -/
theorem tape_cost (r : Row) (o : Output) (hr : r.shapeOk = true) (hw : WellFormed r o)
    (hcl : claimsBad r o.claims = false) (hpf : shapeBad r o.claims o.pf = false) :
    (tape r o).length ≤ 800000 + prefixBlocks o.pre := by
  have hf := (shape_facts r hr).1
  have hd : r.target.digestBytes ≤ 48 := by cases r.target <;> decide
  have wv : wordVars r = r.bitVars - 6 := rfl
  unfold Row.shapeOk at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  simp only [claimsBad, Bool.or_eq_false_iff, List.any_eq_false,
    decide_eq_false_iff_not] at hcl
  simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hpf
  have hcs : (o.claims.flatMap claimWords).length ≤ 335 * o.claims.length := by
    apply cost_concat
    intro c hc
    have len : (limbWords c.2).length = 5 := by rw [limbWords, List.length_map]; exact c.2.2
    have he : c.1.length = r.bitVars := by simpa using hcl.2 c hc
    rw [claimWords, List.length_append, ext_length, len]
    omega
  have lanes : (o.pf.lanes.flatMap extWords).length ≤ 320 * o.pf.lanes.length :=
    cost_concat _ _ _ fun a ha => by rw [ext_length, hw.1 a ha]; exact Nat.le_refl _
  have desc : (descriptorWords (.turboShake r.target.digestBytes) r).length =
      10 + r.folds.length := by rw [descriptorWords, List.length_append]; rfl
  have stmt : (statement r o).length ≤ 344000 := by
    simp only [statement, List.length_append, desc, List.length_singleton, digWords,
      List.length_map, List.length_range]
    change 10 + r.folds.length + 1 + _ + r.target.digestBytes / 8 ≤ _
    omega
  have last : o.pf.final.length ≤ 4097 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show r.finalVars ≤ 12 by omega)
    omega
  have fs := cost_stages _ hd o.pf r.folds.length r.folds 0 0
  have ts := cost_rounds o.pf false (totalFolds r) r.finalVars
  unfold tape commands outer
  rw [show put (o.pre ++ statement r o) = put o.pre ++ put (statement r o) by
    simp only [put, List.map_append]]
  simp only [List.append_assoc]
  apply Nat.le_trans (cost_put o.pre _ initial (by decide) (by decide))
  simp only [List.length_append, List.length_cons, List.length_nil, put, List.length_map,
    ext_length, show initial.length = 2 by rfl, prefixBlocks, blockWords]
  omega

/-- A full pending block is charged on the next word, exactly once. -/
theorem prefix_call_boundary :
    (compile (put (List.replicate 14 0)) initial).length = 1 ∧
    (compile (put (List.replicate 15 0)) initial).length = 2 := by decide +kernel

#assert_std_axioms leNat_width decodeProof_nonce_lt decodeProof_nonce_word
#assert_std_axioms decoded tape_paid commands_ready tape_cost prefix_call_boundary
end Dsig.Spine.OpeningFs.Query.Schedule
