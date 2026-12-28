-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredKvLeg
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-!
# Proof rules shared by the RV64IMC Merkle-KV verifier books

`KvLegSound` and `PortfolioKvLegSound` verify two state checks of the same entry region. Here are the
rules both need: loops over a range or a list, the packed words and sibling paths of the heap, the reader
of packed words, the commitment and the packed output list, and the digest comparison.
-/

namespace PanZk.Zkvm.SolanaSquared.KvLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.MosaicLeg (Wire commitGo packOuts packOutsGo mosaicStateRoot)
open PanZk.Zkvm.SolanaSquared.RvCfgLeg (readWords)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Packed 64-bit word `j` starting at cell `base` (2 words per cons cell). -/
def wordAt (mem : Heap) (base : Word) (j : Nat) : Word :=
  let c := mem (base + BitVec.ofNat 64 (j / 2))
  if j % 2 = 0 then c.1 else c.2

/-- Four consecutive packed words starting at word offset `j` from cell `base`. -/
def dgWordAt (mem : Heap) (base : Word) (j : Nat) : Dg :=
  ⟨wordAt mem base j, wordAt mem base (j + 1), wordAt mem base (j + 2), wordAt mem base (j + 3)⟩

/-- `d` consecutive sibling digests laid out at 2 cells per sibling starting at `p`. -/
def siblingsAt (mem : Heap) (p : Word) : Nat → List Dg
  | 0 => []
  | d + 1 =>
    ⟨(mem p).1, (mem p).2, (mem (p + 1#64)).1, (mem (p + 1#64)).2⟩ ::
      siblingsAt mem (p + 2#64) d

theorem siblingsAt_length (mem : Heap) (p : Word) (d : Nat) :
    (siblingsAt mem p d).length = d := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => simp [siblingsAt, ih]

section BwpHelpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem chainIn_append {H : Comp} {Q : Asked} :
    ∀ {l₁ l₂ : List Dg} {x : Dg},
      ChainIn H Q x l₁ → ChainIn H Q (chainFrom H x l₁) l₂ → ChainIn H Q x (l₁ ++ l₂)
  | [], _, _, _, h2 => h2
  | _ :: _, _, _, ⟨hq, h1⟩, h2 => ⟨hq, chainIn_append h1 h2⟩

theorem bwp_forIn_range' {α : Type} (a k : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I a init n)
    (hbody : ∀ i acc n' es', a ≤ i → i < a + k → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn (List.range' a k 1) init f)
      (fun acc' n' _ => n ≤ n' ∧ I (a + k) acc' n') := by
  induction k generalizing a init n es with
  | zero =>
    rw [List.range'_zero, List.forIn_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by simpa using hinit⟩
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    refine (hbody a init n es (Nat.le_refl _) (by omega) hinit).step ?_
    intro s n₁ es₁ l₁ ⟨_, hs⟩
    cases s with
    | done _ => exact False.elim hs
    | yield acc₁ =>
      dsimp only
      refine (ih (a + 1) acc₁ hs (fun i acc n' es' h1 h2 hI =>
        hbody i acc n' es' (by omega) (by omega) hI)).weaken ?_
      intro acc' n₂ _ _ ⟨l₂, hI'⟩
      exact ⟨Nat.le_trans l₁ l₂, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hI'⟩

theorem bwp_forIn_range {α : Type} (a b : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I a init n)
    (hbody : ∀ i acc n' es', a ≤ i → i < b → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn ([a:b] : Std.Legacy.Range) init f)
      (fun acc' n' _ => n ≤ n' ∧ I (max a b) acc' n') := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hst : ([a:b] : Std.Legacy.Range).start = a := rfl
  have hsp : ([a:b] : Std.Legacy.Range).step = 1 := rfl
  have hsz : ([a:b] : Std.Legacy.Range).size = b - a := by simp [Std.Legacy.Range.size]
  rw [hst, hsp, hsz]
  refine (bwp_forIn_range' a (b - a) init f I hinit
    (fun i acc n' es' h1 h2 hI => hbody i acc n' es' h1 (by omega) hI)).weaken ?_
  intro acc' n' _ _ ⟨l, hI⟩
  have hmax : a + (b - a) = max a b := by omega
  rw [hmax] at hI
  exact ⟨l, hI⟩

theorem bwp_forIn_range0 {α : Type} (b : Nat) (init : α)
    (f : Nat → α → SemM (ForInStep α)) (I : Nat → α → Nat → Prop)
    (hinit : I 0 init n)
    (hbody : ∀ i acc n' es', i < b → I i acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f i acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (i + 1) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn ([:b] : Std.Legacy.Range) init f)
      (fun acc' n' _ => n ≤ n' ∧ I b acc' n') := by
  refine (bwp_forIn_range 0 b init f I hinit (fun i acc n' es' _ hilt hI => hbody i acc n' es' hilt hI)).weaken ?_
  intro acc' n' _ _ ⟨l, hI⟩
  simpa using ⟨l, hI⟩

theorem bwp_forIn_list {α β : Type} (l : List α) (f : α → β → SemM (ForInStep β))
    (I : List α → β → Nat → Prop) (done : List α) (init : β)
    (hinit : I done init n)
    (hbody : ∀ pre x post acc n' es', done ++ l = pre ++ x :: post → I pre acc n' →
      SemBWP mem sponge CallOk V g gVal n' es' (f x acc) (fun s n'' _ =>
        n' ≤ n'' ∧ match s with | .yield acc' => I (pre ++ [x]) acc' n'' | .done _ => False)) :
    SemBWP mem sponge CallOk V g gVal n es (forIn l init f)
      (fun acc' n' _ => n ≤ n' ∧ I (done ++ l) acc' n') := by
  induction l generalizing done init n es with
  | nil =>
    rw [List.forIn_nil, List.append_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hinit⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hbody done x xs init n es rfl hinit).step ?_
    intro s n₁ es₁ l₁ ⟨_, hs⟩
    cases s with
    | done _ => exact False.elim hs
    | yield acc₁ =>
      dsimp only
      refine (ih (done ++ [x]) acc₁ hs (fun pre y post acc n' es' heq hI =>
        hbody pre y post acc n' es' (by simpa [List.append_assoc] using heq) hI)).weaken ?_
      intro acc' n₂ _ _ ⟨l₂, hI'⟩
      exact ⟨Nat.le_trans l₁ l₂, by simpa [List.append_assoc] using hI'⟩

theorem array_push_two {α : Type} (arr : Array α) (x y : α) {t : Nat}
    (ht : t < ((arr.push x).push y).size) :
    ((arr.push x).push y)[t]'ht =
      if h1 : t < arr.size then arr[t]'h1
      else if t = arr.size then x else y := by
  by_cases h1 : t < arr.size
  · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt h1, dite_eq_left h1]
  · by_cases h2 : t = arr.size
    · subst h2
      rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq, dite_eq_right h1, ite_eq_left rfl]
    · simp only [Array.size_push] at ht
      have h3 : t = arr.size + 1 := by omega
      subst h3
      simp only [dite_eq_right h1, ite_eq_right h2]
      have h := Array.getElem_push_eq (xs := arr.push x) (x := y)
      simpa only [Array.size_push] using h

theorem array_push_one {α : Type} (arr : Array α) (x : α) {t : Nat}
    (ht : t < (arr.push x).size) :
    (arr.push x)[t]'ht = if h1 : t < arr.size then arr[t]'h1 else x := by
  by_cases h1 : t < arr.size
  · simp [Array.getElem_push, h1]
  · simp only [Array.size_push] at ht
    have h2 : t = arr.size := by omega
    subst h2; simp [Array.getElem_push]

theorem bwp_readWords_loop {ptr : Wire} (count : Nat) (hptr : ptr.id < n) :
    SemBWP mem sponge CallOk V g true n es (readWords ptr count) (fun ws n' _ =>
      n ≤ n' ∧ ws.length = count ∧
      (∀ w ∈ ws, w.id < n') ∧
      (∀ j (hj : j < ws.length), V (ws[j]'hj).id = wordAt mem (V ptr.id) j)) := by
  unfold readWords
  let m := (count + 1) / 2
  let I : Nat → Array Wire → Nat → Prop := fun i arr k =>
    n ≤ k ∧
    arr.size = min (2 * i) count ∧
    (∀ t (ht : t < arr.size), (arr[t]'ht).id < k ∧ V (arr[t]'ht).id = wordAt mem (V ptr.id) t)
  have hinit : I 0 #[] n := ⟨Nat.le_refl _, by simp, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  refine (bwp_forIn_range 0 m (#[] : Array Wire) _ I hinit ?_).step ?_
  · intro i arr n₁ es₁ _ hilt ⟨hn₁, hsz, harr⟩
    have h2i : 2 * i < count := by omega
    have hsz_eq : arr.size = 2 * i := by omega
    dsimp only
    bstep p hp
    bstep lh hlh
    by_cases hodd : 2 * i + 1 < count
    · simp only [hodd, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, ?_⟩
      · simp [Array.size_push, hsz_eq]; omega
      · intro t ht
        rw [array_push_two arr lh.1 lh.2 ht]
        by_cases ht1 : t < arr.size
        · rw [dite_eq_left ht1]
          exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
        · by_cases ht2 : t = arr.size
          · rw [dite_eq_right ht1, ite_eq_left ht2]
            refine ⟨by wlt, ?_⟩
            simp only [wordAt, ht2, hsz_eq, show (2 * i) % 2 = 0 by omega,
              show (2 * i) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
          · rw [dite_eq_right ht1, ite_eq_right ht2]
            have ht3 : t = 2 * i + 1 := by simp [Array.size_push, hsz_eq] at ht; omega
            refine ⟨by wlt, ?_⟩
            simp only [wordAt, ht3, show (2 * i + 1) % 2 = 1 by omega,
              show (2 * i + 1) / 2 = i by omega, show (1 = 0) ↔ False by decide,
              ↓reduceIte, hlh.2, W.toConsPtr, hp]
    · simp only [hodd, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨by omega, by omega, ?_, ?_⟩
      · simp [Array.size_push, hsz_eq]; omega
      · intro t ht
        rw [array_push_one arr lh.1 ht]
        by_cases ht1 : t < arr.size
        · rw [dite_eq_left ht1]
          exact ⟨Nat.lt_of_lt_of_le (harr t ht1).1 (by omega), (harr t ht1).2⟩
        · rw [dite_eq_right ht1]
          have ht2 : t = 2 * i := by simp [Array.size_push, hsz_eq] at ht; omega
          refine ⟨by wlt, ?_⟩
          simp only [wordAt, ht2, show (2 * i) % 2 = 0 by omega,
            show (2 * i) / 2 = i by omega, ↓reduceIte, hlh.1, W.toConsPtr, hp]
  · intro arr n₁ _ l₁ ⟨_, hn₁, hsz, harr⟩
    have hm : min (2 * max 0 m) count = count := by omega
    rw [hm] at hsz
    refine .pure fun _ _ _ => ⟨l₁, ?_, ?_, ?_⟩
    · simp [List.length_take, hsz]
    · intro w hw
      have hw' : w ∈ arr.toList := List.mem_of_mem_take hw
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (harr t (by simpa using ht)).1
    · intro j hj
      have hj' : j < arr.size := by simp [List.length_take, hsz] at hj; omega
      have heq : (arr.toList.take count)[j]'hj = arr[j]'hj' := by
        simp [List.getElem_take]
      rw [heq]
      exact (harr j hj').2

theorem commitGo_bwp (hs : IsComp H Q sponge) {w : Nat → Wire}
    (hw : ∀ j, (w j).id < n) :
    ∀ (is : List Nat) {d : DW} {n' : Nat} {es' : ESt}, n ≤ n' → d.Lt n' →
      SemBWP mem sponge CallOk V g true n' es' (commitGo w d is) (fun o m _ =>
        n' ≤ m ∧ o.Lt m ∧
        o.v V = chainFrom H (d.v V) (is.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩) ∧
        ChainIn H Q (d.v V) (is.map fun i =>
          ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id, V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩))
  | [], d, n', es', _, hd =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, hd, rfl, trivial⟩
  | i :: is, d, n', es', hle, hd => by
    unfold commitGo
    have hblk : (⟨w (4 * i), w (4 * i + 1), w (4 * i + 2), w (4 * i + 3)⟩ : DW).Lt n' :=
      ⟨Nat.lt_of_lt_of_le (hw _) hle, Nat.lt_of_lt_of_le (hw _) hle,
       Nat.lt_of_lt_of_le (hw _) hle, Nat.lt_of_lt_of_le (hw _) hle⟩
    bfrag hashD_bwp hs hd hblk with d' hd'
    refine (commitGo_bwp hs hw is (by omega) (by dlt)).weaken ?_
    intro o m _ _ ⟨l₂, ho, heq, hin⟩
    have hstep_eq : H (d.v V) ⟨V (w (4 * i)).id, V (w (4 * i + 1)).id,
        V (w (4 * i + 2)).id, V (w (4 * i + 3)).id⟩ = d'.v V := hd'.1.symm
    refine ⟨by omega, ho, ?_, ?_⟩
    · simp only [List.map_cons, chainFrom, List.foldl_cons] at heq ⊢
      rw [hstep_eq]; exact heq
    · simp only [List.map_cons, ChainIn] at hin ⊢
      exact ⟨hd'.2, by rw [hstep_eq]; exact hin⟩

theorem commit_bwp (hs : IsComp H Q sponge) {words : List Wire} {zero : Wire}
    (hw : ∀ x ∈ words, x.id < n) (hz : zero.id < n) (hz0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (MosaicLeg.commit words zero) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧
      o.v V = mosaicStateRoot H (words.map fun x => V x.id) ∧
      ChainIn H Q ⟨w64 words.length, 0#64, 0#64, 0#64⟩
        ((List.range ((words.length + 3) / 4)).map fun i =>
          let f := fun k => (words.map fun x => V x.id).getD k 0#64
          ⟨f (4 * i), f (4 * i + 1), f (4 * i + 2), f (4 * i + 3)⟩)) := by
  unfold MosaicLeg.commit
  bstep len hlen
  let a := words.toArray
  let wf : Nat → Wire := fun i => a[i]?.getD zero
  have ha_get : ∀ j : Nat, a[j]? = words[j]? := fun j => by simp [a]
  have hwf_lt : ∀ j, (wf j).id < n := by
    intro j
    dsimp only [wf]
    rw [ha_get]
    cases h : words[j]? with
    | none => exact hz
    | some x => exact hw x (List.mem_of_getElem? h)
  have hwf_val : ∀ j, V (wf j).id = (words.map fun x => V x.id).getD j 0#64 := by
    intro j
    dsimp only [wf]
    rw [ha_get, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases words[j]? with
    | none => exact hz0
    | some x => rfl
  refine (commitGo_bwp hs hwf_lt (List.range ((words.length + 3) / 4))
    (d := ⟨len, zero, zero, zero⟩) (by omega) ⟨by wlt, by wlt, by wlt, by wlt⟩).weaken ?_
  intro o m _ _ ⟨l₂, ho, heq, hin⟩
  have hd_eq : DW.v V ⟨len, zero, zero, zero⟩ = ⟨w64 words.length, 0#64, 0#64, 0#64⟩ := by
    simp [DW.v, hlen, hz0, w64]
  have hmap : ((List.range ((words.length + 3) / 4)).map fun i =>
      (⟨V (wf (4 * i)).id, V (wf (4 * i + 1)).id, V (wf (4 * i + 2)).id, V (wf (4 * i + 3)).id⟩ : Dg)) =
      ((List.range ((words.length + 3) / 4)).map fun i =>
        let f := fun k => (words.map fun x => V x.id).getD k 0#64
        ⟨f (4 * i), f (4 * i + 1), f (4 * i + 2), f (4 * i + 3)⟩) := by
    apply List.map_congr_left
    intro i _; simp only [hwf_val]
  rw [hd_eq, hmap] at heq hin
  refine ⟨by omega, ho, ?_, hin⟩
  simpa [mosaicStateRoot, List.length_map] using heq

theorem packOutsGo_bwp : ∀ (xs : List Wire) (acc : List Word) {tail : Wire} {n' : Nat} {es' : ESt},
    tail.id < n' → (∀ x ∈ xs, x.id < n') →
    (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
    SemBWP mem sponge CallOk V g true n' es' (packOutsGo tail xs) (fun o m _ =>
      n' ≤ m ∧ o.id < m ∧
      (List.range (xs.length + acc.length)).map (spineWord mem (V o.id)) =
        xs.reverse.map (fun x => V x.id) ++ acc)
  | [], acc, tail, n', es', ht, _, hacc =>
    .pure fun _ _ _ => ⟨Nat.le_refl _, ht, by simpa using hacc⟩
  | x :: xs, acc, tail, n', es', ht, hxs, hacc => by
    unfold packOutsGo
    refine (bwp_consAllocW (hxs x List.mem_cons_self) ht).step ?_
    intro c _ _ _ ⟨_, _, hc, _⟩; replace hc := hc rfl
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) =
        V x.id :: acc := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [spineWord, spinePtr, W.fromConsPtr, hc]
      · rw [← hacc]
        simp only [List.length_map, List.length_range]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, spineWord]
        have hstep : spinePtr mem (V c.fromConsPtr.id) (j + 1) = spinePtr mem (V tail.id) j := by
          have : ∀ k p, spinePtr mem p (k + 1) = spinePtr mem (mem p).2 k := by
            intro k; induction k with
            | zero => intro p; rfl
            | succ k ih => intro p; exact congrArg (fun q => (mem q).2) (ih p)
          rw [this, W.fromConsPtr, hc]
        rw [hstep]
    refine (packOutsGo_bwp xs (V x.id :: acc) (by wlt)
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) (by omega)) hacc').weaken ?_
    intro o m _ _ ⟨l₂, ho, hmap⟩
    refine ⟨by omega, ho, ?_⟩
    have hlen : xs.length + (V x.id :: acc).length = (x :: xs).length + acc.length := by simp; omega
    rw [hlen] at hmap
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hmap

theorem packOuts_bwp {post : DW} {outs : List Wire} {zero : Wire}
    (hp : post.Lt n) (ho : ∀ x ∈ outs, x.id < n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g true n es (packOuts post outs zero) (fun r m _ =>
      n ≤ m ∧ r.id < m ∧
      recAt mem (mem (V r.id)).1 = post.v V ∧
      (List.range outs.length).map (spineWord mem (mem (V r.id)).2) = outs.map (fun x => V x.id)) := by
  unfold packOuts
  bfrag allocD_bwp hp with root hroot
  have hrev : ∀ x ∈ outs.reverse, x.id < _ := fun x hx =>
    Nat.lt_of_lt_of_le (ho x (List.mem_reverse.mp hx)) (by omega)
  refine (packOutsGo_bwp outs.reverse [] (tail := zero) (by omega) hrev rfl).step ?_
  intro tail n₂ _ _ ⟨_, htail, hmap⟩
  bstep ret hret
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_, ?_⟩
  · simp only [W.fromConsPtr, hret, W.fromHashPtr]
    exact hroot
  · simp only [W.fromConsPtr, hret]
    simpa [List.length_reverse, List.reverse_reverse] using hmap

/-- Any `SemM` preserves monotonicity of wire indices, discharging inactive `whenW` branches cleanly. -/
theorem bwp_mono_any {α : Type} (m : SemM α) :
    SemBWP mem sponge CallOk V g gVal n es m (fun _ n' _ => n ≤ n') := ⟨by
  intro _ _ _ _ _ _
  exact ((m g).wf n 0 []).2.2.2.2.1⟩

/-- Discharge an ignored `whenW` block while retaining wire-index monotonicity cleanly. -/
theorem bwp_whenW_ignore {cond : W .mask} {body : SemM Unit} (hcond : cond.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (whenW cond body) (fun _ m _ => n ≤ m) :=
  bwp_whenW_tail hcond fun _ _ _ hn _ =>
    (bwp_mono_any body).weaken fun _ _ _ _ hm => Nat.le_trans (Nat.le_of_lt hn) hm
theorem equal_bwp {a b : DW} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (equal a b) (fun o m _ =>
      n ≤ m ∧ o.id < m ∧ V o.id = maskOf (decide (a.v V = b.v V))) := by
  obtain ⟨_, _, _, _⟩ := ha
  obtain ⟨_, _, _, _⟩ := hb
  unfold equal
  bstep e0 h0
  bstep e1 h1
  bstep ab hab
  bstep e2 h2
  bstep e3 h3
  bstep cd hcd
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro o m _ _ ⟨_, ho, _, hv⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hv, hab, hcd, h0, h1, h2, h3]
  have hand : ∀ p q : Bool, maskOf p &&& maskOf q = maskOf (p && q) := by
    intro p q; cases p <;> cases q <;> rfl
  have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q], (decide p && decide q) = decide (p ∧ q) := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [hand, hand, hand, hdec, hdec, hdec]
  congr 1
  simp only [DW.v, Dg.mk.injEq, and_assoc]

end BwpHelpers

end PanZk.Zkvm.SolanaSquared.KvLeg
