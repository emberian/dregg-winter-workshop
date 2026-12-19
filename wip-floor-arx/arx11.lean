
section packLists
open Dsig.Compiler.SlabCall

theorem unpackList_length (ws : List (BitVec 64)) : (unpackList ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x ws ih => simp [unpackList] at ih ⊢; omega

theorem unpackList_getD : ∀ (ws : List (BitVec 64)) (i : Nat), i < 2 * ws.length →
    (unpackList ws).getD i 0 = ((ws.getD (i / 2) 0) >>> (32 * (i % 2))).setWidth 32
  | [], i, h => by simp at h
  | x :: ws, i, h => by
    have e : unpackList (x :: ws) = x.setWidth 32 :: (x >>> 32).setWidth 32 :: unpackList ws := by
      simp [unpackList]
    rw [e]
    match i, h with
    | 0, _ => simp
    | 1, _ => simp
    | i + 2, h =>
      simp only [List.getD_cons_succ]
      rw [unpackList_getD ws i (by simp at h; omega)]
      congr 2 <;> simp [show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega]

theorem packList_length : ∀ vs : List (BitVec 32), vs.length % 2 = 0 → (packList vs).length = vs.length / 2
  | [], _ => rfl
  | [_], h => by simp at h
  | _ :: _ :: vs, h => by simp [packList] at h ⊢; rw [packList_length vs (by omega)]; omega

theorem packList_getD : ∀ (vs : List (BitVec 32)) (k : Nat), vs.length % 2 = 0 → 2 * k + 1 < vs.length →
    (packList vs).getD k 0 = pack2 (vs.getD (2 * k) 0) (vs.getD (2 * k + 1) 0)
  | [], _, _, h => by simp at h
  | [_], _, h, _ => by simp at h
  | a :: b :: vs, k, h, hk => by
    cases k with
    | zero => simp [packList]
    | succ k =>
      simp only [packList, List.getD_cons_succ]
      rw [packList_getD vs k (by simp at h; omega) (by simp at hk; omega)]
      congr 1 <;> simp [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega]

theorem ext_getD {α : Type} (d : α) : ∀ (l1 l2 : List α), l1.length = l2.length →
    (∀ k, k < l1.length → l1.getD k d = l2.getD k d) → l1 = l2 := by
  intro l1 l2 hl h
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

end packLists
