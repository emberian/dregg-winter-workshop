import PanZk.Solana.TermComplete

/-!
# Filling in add-rotate-xor instances by their run order

A list of instances, each reading some words and writing others through a function `F` of the
low 32 bits of what it reads, can be satisfied by running it in order (`fillRun`), provided the
order closes (`Order`): every output lies in the region `[lo, hi)` the run fills, no word is
written twice, and inside the region an instance reads only words an earlier instance wrote.
`fill_sat`: then every instance holds on every trace that agrees with the run inside the region
and with the starting trace, in the low 32 bits, on the words read outside it.

`treeFill_of_order` applies this to one image's BLAKE3 compressions below the root:
`TermComplete.TreeFill` holds once `termInsts` closes in that sense for every length and the root
output names only words in the base or the region (`TreeOrder`), a statement about the layout
alone that `treeOrderB` checks for any one length and base.
-/

namespace PanZk.Solana.ArxFill

open Dsig.Compiler.SlabArx (low)
open PanZk.Passkey.Sha256Slab (u u_ofNat)
open PanZk.Solana.LatticeSlab
open PanZk.Solana.Blake3Arx (InstSat)
open PanZk.Solana.TermComplete
open PanZk.Solana.ShaComplete (ofU u_ofU)

set_option autoImplicit false

abbrev Inst := List Nat × List Nat

/-- Word `k` set to the `idxOf`-th value when it is an output. -/
def put (w : Nat → BitVec 64) (outs : List Nat) (vals : List (BitVec 32)) (k : Nat) : BitVec 64 :=
  if k ∈ outs then (vals.getD (outs.idxOf k) 0).setWidth 64 else w k

/-- Run the instances in order from `w`. -/
def fillRun (F : List (BitVec 32) → List (BitVec 32)) : List Inst → (Nat → BitVec 64) → Nat → BitVec 64
  | [], w => w
  | x :: xs, w => fillRun F xs (put w x.2 (F (x.1.map (low 32 w))))

/-- The order closes: outputs in `[lo, hi)`, each written once and not among `done`, and inside
`[lo, hi)` each instance reads only `done` or what an earlier instance wrote. -/
def Order (lo hi : Nat) : List Nat → List Inst → Prop
  | _, [] => True
  | done, x :: xs => x.2.Nodup ∧ (∀ o ∈ x.2, lo ≤ o ∧ o < hi ∧ o ∉ done ∧ ∀ y ∈ xs, o ∉ y.2) ∧
      (∀ r ∈ x.1, lo ≤ r → r < hi → r ∈ done) ∧ Order lo hi (done ++ x.2) xs

theorem fillRun_other (F : List (BitVec 32) → List (BitVec 32)) :
    ∀ (xs : List Inst) (w : Nat → BitVec 64) (k : Nat), (∀ y ∈ xs, k ∉ y.2) → fillRun F xs w k = w k
  | [], _, _, _ => rfl
  | x :: xs, w, k, h => by
    rw [fillRun, fillRun_other F xs _ k fun y hy => h y (List.mem_cons_of_mem _ hy), put,
      if_neg (h x List.mem_cons_self)]

theorem order_out (lo hi : Nat) : ∀ (done : List Nat) (xs : List Inst), Order lo hi done xs →
    ∀ y ∈ xs, ∀ o ∈ y.2, o ∉ done ∧ lo ≤ o ∧ o < hi
  | _, [], _ => fun _ h => nomatch h
  | done, x :: xs, ⟨_, ho, _, rest⟩ => by
    intro y hy o hoy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨(ho o hoy).2.2.1, (ho o hoy).1, (ho o hoy).2.1⟩
    · obtain ⟨n, h1, h2⟩ := order_out lo hi _ xs rest y hy o hoy
      exact ⟨fun m => n (List.mem_append_left _ m), h1, h2⟩

theorem low_setWidth (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt v.isLt]

/-- **The run satisfies every instance.** -/
theorem fill_sat (F : List (BitVec 32) → List (BitVec 32)) (m : Nat) (hF : ∀ v, (F v).length = m)
    (lo hi : Nat) : ∀ (xs : List Inst) (done : List Nat) (w0 w : Nat → BitVec 64),
    Order lo hi done xs → (∀ x ∈ xs, x.2.length = m) →
    (∀ k, lo ≤ k → k < hi → w k = fillRun F xs w0 k) →
    (∀ x ∈ xs, ∀ r ∈ x.1, (r < lo ∨ hi ≤ r) → low 32 w r = low 32 w0 r) →
    ∀ x ∈ xs, x.2.map (low 32 w) = F (x.1.map (low 32 w))
  | [], _, _, _, _, _, _, _ => fun _ h => nomatch h
  | x :: xs, done, w0, w, ord, hm, hw, hbase => by
    obtain ⟨nd, ho, hr, rest⟩ := ord
    let w1 := put w0 x.2 (F (x.1.map (low 32 w0)))
    have later := order_out lo hi _ xs rest
    have ins : x.1.map (low 32 w) = x.1.map (low 32 w0) := by
      apply List.map_congr_left
      intro r hrx
      by_cases inside : lo ≤ r ∧ r < hi
      · have rd := hr r hrx inside.1 inside.2
        rw [low, low, hw r inside.1 inside.2, fillRun, fillRun_other F xs w1 r
          fun y hy hry => (later y hy r hry).1 (List.mem_append_left _ rd)]
        have : r ∉ x.2 := fun m => (ho r m).2.2.1 rd
        simp only [w1, put, if_neg this]
      · exact hbase x List.mem_cons_self r hrx (by omega)
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [ins]
      apply List.ext_getElem (by rw [List.length_map, hm y List.mem_cons_self, hF])
      intro j h1 h2
      have hj : j < y.2.length := by simpa using h1
      have o := ho (y.2[j]) (List.getElem_mem hj)
      rw [List.getElem_map, low, hw _ o.1 o.2.1, fillRun, fillRun_other F xs w1 _ o.2.2.2]
      simp only [w1, put, if_pos (List.getElem_mem hj), List.Nodup.idxOf_getElem nd j hj]
      rw [low_setWidth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    · refine fill_sat F m hF lo hi xs (done ++ x.2) w1 w ?_ (fun z hz => hm z (List.mem_cons_of_mem _ hz))
        (fun k h1 h2 => by rw [hw k h1 h2]; rfl) ?_ y hy
      · exact rest
      · intro z hz r hrz out
        rw [hbase z (List.mem_cons_of_mem _ hz) r hrz out, low, low]
        have : r ∉ x.2 := fun mm => by have := (ho r mm); omega
        simp only [w1, put, if_neg this]

/-! ## One image's compressions -/

/-- **The run order of every image's compressions closes**: they write from `levelBase` to
`accBase`, each word once, each reading there only what an earlier one wrote, and elsewhere only
constants (at a base `cb` before the term), image words and chunk counters; and the root output
names only such words. A statement about `termInsts` and `termOut` alone. -/
def TreeOrder : Prop :=
  ∀ len cb b : Nat, 0 < len → len ≤ 2 ^ 32 → cb + constWords ≤ b →
    (Order (levelBase len b) (accBase len b) [] (termInsts len cb b) ∧
      ∀ x ∈ termInsts len cb b, ∀ r ∈ x.1, (r < levelBase len b ∨ accBase len b ≤ r) → InBase len cb b r) ∧
    ∀ k ∈ outLocs (termOut len cb b), InBase len cb b k ∨ (levelBase len b ≤ k ∧ k < accBase len b)

theorem prog_length (v : List (BitVec 32)) : (PanZk.Solana.Blake3Arx.prog.eval v).length = 16 := by
  simp [Dsig.Compiler.Arx.Prog.eval, PanZk.Solana.Blake3Arx.prog]

/-- The run's values: every compression of the image run in order from its base words. -/
def fill0 (len cb b : Nat) (img : List UInt8) : Nat → BitVec 64 :=
  fillRun PanZk.Solana.Blake3Arx.prog.eval (termInsts len cb b) (baseVal len cb b img)

/-- **One image's compressions hold on the run** when their order closes at that length and base. -/
theorem insts_of_order (len cb b : Nat) (img : List UInt8) (hcb : cb + constWords ≤ b)
    (h : Order (levelBase len b) (accBase len b) [] (termInsts len cb b) ∧
      ∀ x ∈ termInsts len cb b, ∀ r ∈ x.1, (r < levelBase len b ∨ accBase len b ≤ r) → InBase len cb b r)
    (w : Nat → BitVec 64) (base : TermBase len w cb b img)
    (agree : ∀ k, levelBase len b ≤ k → k < accBase len b → w k = fill0 len cb b img k) :
    ∀ x ∈ termInsts len cb b, InstSat w x := by
  obtain ⟨ord, inb⟩ := h
  have lay : imageBase b = b ∧ imageBase b + len / 4 + 2 ≤ levelBase len b ∧
      levelBase len b ≤ accBase len b ∧ accBase len b + 768 = xconstBase len b := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [imageBase, packBase, rootBase, levelBase, chunkBase, accBase, xconstBase, imageWords,
        compWords] <;> omega
  have cc : constCount = 80 := rfl
  have cw : constWords = 88 := rfl
  intro x hx
  refine fill_sat _ 16 prog_length _ _ (termInsts len cb b) [] (baseVal len cb b img) w ord
    (fun y hy => (termInsts_isInst len cb b y hy).shape.2) agree ?_ x hx
  intro y hy r hry out
  rw [low, low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  show (u (w r)).toNat = (u (baseVal len cb b img r)).toNat
  congr 1
  rcases inb y hy r hry out with c | c | c
  · rw [baseVal]
    by_cases s : r < cb + constCount
    · have e := base.consts.small (r - cb) (by omega)
      rw [show cb + (r - cb) = r by omega] at e
      rw [if_pos ⟨c.1, s⟩, u_ofNat, e]
    · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, u_ofNat, UInt32.ofNat_toNat]
      have := base.consts.ivFull ⟨r - (cb + constCount), by omega⟩
      rw [show cb + constCount + (r - (cb + constCount)) = r by omega] at this
      rw [this, getElem!_pos PanZk.Solana.Blake3.iv (r - (cb + constCount)) (by omega)]
      rfl
  · rw [baseVal, if_neg (by omega), if_neg (by omega), if_pos c, u_ofU]
    have := base.image (r - imageBase b) c.2
    rwa [Nat.add_sub_cancel' c.1] at this
  · rw [baseVal, if_neg (by omega), if_neg (by omega), if_neg (by omega), u_ofNat]
    have := base.ctr (r - xconstBase len b) (by omega)
    rwa [Nat.add_sub_cancel' c.1] at this

/-- **`TreeFill` from the run order.** -/
theorem treeFill_of_order (h : TreeOrder) : TreeFill :=
  ⟨fun len cb b img => fill0 len cb b img, fun len cb b img hl hl' _ hcb =>
    ⟨fun w base agree => insts_of_order len cb b img hcb (h len cb b hl hl' hcb).1 w base agree,
     (h len cb b hl hl' hcb).2⟩⟩

/-! ## The order as a check -/

/-- `Order` as a Boolean. -/
def orderB (lo hi : Nat) : List Nat → List Inst → Bool
  | _, [] => true
  | done, x :: xs =>
    x.2.Nodup && x.2.all (fun o => lo ≤ o && o < hi && !done.contains o && xs.all fun y => !y.2.contains o) &&
      x.1.all (fun r => !(lo ≤ r && r < hi) || done.contains r) && orderB lo hi (done ++ x.2) xs

theorem order_of_orderB (lo hi : Nat) : ∀ (done : List Nat) (xs : List Inst),
    orderB lo hi done xs = true → Order lo hi done xs
  | _, [], _ => trivial
  | done, x :: xs, h => by
    simp only [orderB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨⟨⟨nd, ho⟩, hr⟩, rest⟩ := h
    refine ⟨nd, fun o mo => ?_, fun r mr h1 h2 => ?_, order_of_orderB lo hi _ xs rest⟩
    · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := ho o mo
      exact ⟨a, b, by simpa using c, fun y hy => by simpa using d y hy⟩
    · rcases hr r mr with e | e
      · simp_all
      · simpa using e

def inBaseB (len cb b r : Nat) : Bool :=
  (cb ≤ r && r < cb + constWords) || (imageBase b ≤ r && 4 * (r - imageBase b) < len) ||
    (xconstBase len b ≤ r && r < xconstBase len b + chunkCount len)

theorem inBase_of (len cb b r : Nat) (h : inBaseB len cb b r = true) : InBase len cb b r := by
  simp only [inBaseB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (e | e) | e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr e)

/-- `TreeOrder` at one length, constant base and term base, as a check. -/
def treeOrderB (len cb b : Nat) : Bool :=
  decide (cb + constWords ≤ b) &&
  orderB (levelBase len b) (accBase len b) [] (termInsts len cb b) &&
    (termInsts len cb b).all (fun x => x.1.all fun r =>
      !(r < levelBase len b || accBase len b ≤ r) || inBaseB len cb b r) &&
    (outLocs (termOut len cb b)).all fun k => inBaseB len cb b k || (levelBase len b ≤ k && k < accBase len b)

theorem treeOrder_of_check (len cb b : Nat) (h : treeOrderB len cb b = true) :
    cb + constWords ≤ b ∧
    (Order (levelBase len b) (accBase len b) [] (termInsts len cb b) ∧
      ∀ x ∈ termInsts len cb b, ∀ r ∈ x.1, (r < levelBase len b ∨ accBase len b ≤ r) → InBase len cb b r) ∧
    ∀ k ∈ outLocs (termOut len cb b), InBase len cb b k ∨ (levelBase len b ≤ k ∧ k < accBase len b) := by
  simp only [treeOrderB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hcb, ho⟩, hr⟩, hl⟩ := h
  refine ⟨hcb, ⟨order_of_orderB _ _ _ _ ho, fun x hx r hr' out => ?_⟩, fun k hk => ?_⟩
  · have := hr x hx r hr'
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      Nat.not_lt] at this
    rcases this with ⟨a, b'⟩ | e
    · omega
    · exact inBase_of _ _ _ _ e
  · have := hl k hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with e | e
    · exact .inl (inBase_of _ _ _ _ e)
    · exact .inr e

-- The order closes on these lengths, at two term bases after the constants.
#guard [73, 74, 76, 174, 1023, 1024, 1025, 2048, 2049, 3000, 3073, 4097, 9000].all fun len =>
  treeOrderB len 0 constWords && treeOrderB len 7 1000

#assert_std_axioms fill_sat treeFill_of_order order_of_orderB treeOrder_of_check

end PanZk.Solana.ArxFill
