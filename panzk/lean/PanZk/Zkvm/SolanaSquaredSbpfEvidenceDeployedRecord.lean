-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.SolanaSquaredBook.RegionsTree
import PanZk.Zkvm.SolanaSquaredBook.RegionsClimb
import PanZk.Zkvm.SolanaSquaredBook.OnSolana
import PanZk.Zkvm.SbpfChipletSound.CallCommon
import PanZk.Zkvm.DeployedPrograms

/-! # The record of a deployed program, and what the lanes that find it establish -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (bwp_branch)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-! ## The record -/

/-- The six blocks of a deployed program's account: at `P`, with the count `n`, the name `name` and the port `port`. -/
def programRecord (P : Dg) (n : Word) (name port : Dg) : List Dg := [P, deployedKey, ⟨5#64, n, 0#64, 0#64⟩, Dg.zero, name, port]

/-- Among the accounts with the root `accounts` the address `P` has the record of a program with the name `name`. -/
def InAccounts (H : Comp) (Q : Asked) (accounts P name : Dg) : Prop :=
  ∃ (n : Word) (port : Dg), ChainIn H Q Dg.zero (programRecord P n name port) ∧ FoundIn H Q (slotOf P) (chain H (programRecord P n name port)) accounts

/-- What the root of a ledger's state is of. -/
structure Top where
  accounts : Dg
  done : Dg
  registry : Dg
  fees : Word
  inbox : Word
  vault : Word
  slot : Word
  bond : Word

def Top.low (t : Top) : List Dg := [t.accounts, t.done, ⟨t.fees, t.inbox, 0#64, 0#64⟩]
def Top.high (H : Comp) (t : Top) : List Dg := [chain H t.low, t.registry, ⟨t.vault, t.slot, t.bond, 0#64⟩]

/-- **What the record means**: in a state of the ledger whose root is of accounts that have it, the address has the account of a deployed program with that name. -/
theorem InAccounts.named (nb : ¬ Book.Broken H Q) {s : L2State} (good : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) {t : Top} (c₁ : ChainIn H Q Dg.zero t.low)
    (c₂ : ChainIn H Q Dg.zero (t.high H)) (e : rootOf H s = chain H (t.high H)) {P name : Dg} (h : InAccounts H Q t.accounts P name) :
    DeployedPrograms.Named s.accounts (wide P) (wide deployedKey) (wide name) := by
  obtain ⟨n, port, hR, found⟩ := h
  have r : rootOf H s = chain H [nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry), ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    simp only [rootOf, headerRoot, header, commit, nar_wide]
  have e₁ := chain_eq nb ri.2 c₂ (r.symm.trans e)
  have a₁ : nar (header (commit H) s).accountTreeRoot = chain H t.low := (List.cons.inj e₁).1
  have a₂ : nar (header (commit H) s).accountTreeRoot =
      chain H [mapRoot H (accLeaf H s.accounts), mapRoot H (setLeaf H s.done), ⟨w64 s.fees, w64 s.inbox, 0#64, 0#64⟩] := nar_wide _
  have a₃ : t.accounts = mapRoot H (accLeaf H s.accounts) := (List.cons.inj (chain_eq nb c₁ ri.1 (a₁.symm.trans a₂))).1
  have leaf := found_opens nb (val_of rfl (by simp [programRecord]) hR) found w.ledger.tree a₃
  obtain ⟨a, g, enc_⟩ := get_of_leaf nb hR rfl good.ledger.keys w.ledger.records leaf
  have m := mem_of_get_at g
  have ga := good.ledger.accounts _ m
  cases a with
  | svm l tok x => cases tok with
    | none => simp [enc, programRecord] at enc_
    | some tok => obtain ⟨_, _⟩ := tok; simp [enc, programRecord] at enc_
  | mint => simp [enc, programRecord] at enc_
  | vk v =>
    cases ga with
    | vk _ gv =>
    simp only [enc, programRecord, List.cons.injEq, Dg.mk.injEq, and_true] at enc_
    obtain ⟨_, k, ⟨tag, _⟩, _, c, _⟩ := enc_
    refine ⟨v, g, by rw [gv.vk, k], ?_, by rw [gv.commitment, c]⟩
    cases f : v.floor with
    | none => rfl
    | some x => simp [f, tagFloor] at tag

/-! ## The contracts -/

/-- The words of `k` cells. -/
def cellWords (mem : Heap) (p : Word) : Nat → List Word
  | 0 => []
  | k + 1 => (mem p).1 :: (mem p).2 :: cellWords mem (p + 1#64) k

/-- Where deployed program `j` is described, by cell 15. -/
def laterImage (mem : Heap) (j : Word) : Word := (mem ((mem 15#64).2 + j <<< 2)).1

/-- The address of the program that is described at `image`. -/
def laterKey (mem : Heap) (image : Word) : Dg := headDgOf (cellWords mem image 2)

/-- The name of the program that is described there, with zeros for its address. -/
def laterName (mem : Heap) (image : Word) : Dg := headDgOf (programNameSpec (List.replicate 4 0#64 ++ (cellWords mem image 9).drop 4))

/-- What the lanes of a tree's path establish: `4 a1` levels. -/
def Climbed (H : Comp) (Q : Asked) : RegionContract := fun mem _ a1 cs ret => a1 ≠ 0#64 →
  ∃ sibs : List Dg, sibs.length = 4 * a1.toNat ∧ Path H Q sibs (cs.getD 0 0#64).toNat (dgAt cs 1) (recAt mem ret)

/-- What the lanes of an address's trees establish, from the tree by the digit `a1` up. -/
def Rooted (H : Comp) (Q : Asked) : RegionContract := fun mem _ a1 cs ret => ∀ (i : Nat) (x : Dg),
  (dgAt cs 0).nat = placeOf H i → Found H Q i x (a1.toNat + 1) (dgAt cs 4) → FoundIn H Q i x (recAt mem ret)

/-- What the lanes of the deployed programs establish: from number `a0` on they are in the accounts. -/
def Recorded (H : Comp) (Q : Asked) : RegionContract := fun mem a0 _ cs _ => ∀ j : Word, a0.toNat ≤ j.toNat → j.toNat < (mem 15#64).1.toNat →
  InAccounts H Q (dgAt cs 0) (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))

/-- What an address is told to be, where the advice says that it is a deployed program: one of those of cell 15. -/
def Asked34 : RegionContract := fun mem _ a1 cs ret => a1 ≠ 0#64 →
  ∃ j : Word, j.toNat < (mem 15#64).1.toNat ∧ ret = laterImage mem j ∧ laterKey mem ret = dgAt cs 0

def laterContracts (H : Comp) (Q : Asked) : BookContracts sbpfEvidenceBook := fun k =>
  if k = 43 then Climbed H Q else if k = 42 then Rooted H Q else if k = 41 then Recorded H Q else if k = 34 then Asked34 else fun _ _ _ _ _ => True

/-- What is known of a call in a run of the book: that it meets the contract of its region. -/
abbrev Meets (H : Comp) (Q : Asked) (mem : Heap) (c : SRec) : Prop := ContractCallOk (laterContracts H Q) mem c

theorem Meets.climbed {mem : Heap} {c : SRec} (h : Meets H Q mem c) (r : c.region = 43#64) (s : c.status = 0#64) : Climbed H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h s; rw [r] at h; exact h

theorem Meets.rooted {mem : Heap} {c : SRec} (h : Meets H Q mem c) (r : c.region = 42#64) (s : c.status = 0#64) : Rooted H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h s; rw [r] at h; exact h

theorem Meets.recorded {mem : Heap} {c : SRec} (h : Meets H Q mem c) (r : c.region = 41#64) (s : c.status = 0#64) : Recorded H Q mem c.arg0 c.arg1 c.carry c.ret := by
  have h := h s; rw [r] at h; exact h

section
variable {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {CallOk : SRec → Prop}

theorem cellsM_words : ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sponge CallOk V g gVal n es (cellsM p k) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 2 * k ∧ (gVal = true → vs V o = cellWords mem (V p.id) k))
  | 0, _, _, _, _ => by
    unfold cellsM cellWords
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl, fun _ => rfl⟩
  | k + 1, p, n, es, hp => by
    unfold cellsM cellWords
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro ⟨a, b⟩ n1 _ l1 ⟨_, ha, hb, hr, _⟩
    dsimp only at ha hb hr ⊢
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro q n2 _ l2 ⟨_, hq, _, vq⟩
    refine (cellsM_words k hq).step ?_
    intro r n3 _ l3 ⟨_, br, lr, vr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr]; omega, fun t => ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · exact br w hw
    · show V a.id :: V b.id :: vs V r = _
      obtain ⟨va, vb⟩ := hr t
      rw [va, vb, vr t, vq]; rfl

theorem headD_lt {l : List (W .u64)} (hl : Below l n) (h0 : 0 < n) : (headD l).Lt n :=
  ⟨idx_lt hl h0 0, idx_lt hl h0 1, idx_lt hl h0 2, idx_lt hl h0 3⟩

theorem headD_v {l : List (W .u64)} (h4 : 4 ≤ l.length) : (headD l).v V = headDgOf (vs V l) :=
  Dg.ext (idx_v l (by omega)) (idx_v l (by omega)) (idx_v l (by omega)) (idx_v l (by omega))

theorem below_drop {l : List (W .u64)} (h : Below l n) (k : Nat) : Below (l.drop k) n := fun w hw => h w (List.mem_of_mem_drop hw)

theorem vs_drop (l : List (W .u64)) (k : Nat) : vs V (l.drop k) = (vs V l).drop k := by simp [vs]

/-- Where deployed program `i` is, and that there is one of this number. -/
theorem laterAt_bwp {i : W .u64} (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (laterAt i) (fun o n' _ => n ≤ n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
      (gVal = true → (V i.id).toNat < (mem 15#64).1.toNat ∧ V o.2.id = laterImage mem (V i.id) ∧ V o.1.id = (mem 15#64).2 + V i.id <<< 2)) := by
  unfold laterAt k
  bstep c15 h1
  refine (bwp_consReadW (p := c15.toConsPtr) (by wlt)).step ?_
  intro ⟨m, table⟩ _ _ _ ⟨_, lm, lt_, h2, _⟩
  dsimp only at lm lt_ ⊢
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h3⟩
  bstep a h4
  bstep b h5
  refine (bwp_consReadW (p := b.toConsPtr) (by wlt)).step ?_
  intro ⟨image, x⟩ _ _ _ ⟨_, li, _, h6, _⟩
  dsimp only at li ⊢
  bstep a' h7
  refine (SemBWP.of_semWP (wp_addW (by wlt) (by wlt))).step ?_
  intro b' _ _ _ ⟨_, _, _, h8⟩
  refine .pure fun _ _ _ => ⟨by omega, by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), fun t => ?_⟩
  obtain ⟨m₁, m₂⟩ := h2 t
  have at15 : V c15.toConsPtr.id = 15#64 := h1
  rw [at15] at m₁ m₂
  have lt := h3 t
  rw [m₁] at lt
  have e : V b.toConsPtr.id = (mem 15#64).2 + V i.id <<< 2 := by show V b.id = _; rw [h5, h4, m₂]; rfl
  exact ⟨lt, by rw [(h6 t).1, e]; rfl, by rw [h8, h7, m₂]; rfl⟩

theorem constD_bwp (x : Dg) : SemBWP mem sponge CallOk V g gVal n es (constD x) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = x) := by
  unfold constD
  bstep a h1
  bstep b h2
  bstep c h3
  bstep d h4
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, Dg.ext h1 h2 h3 h4⟩

/-- The name in the book is the one of the words that are described. -/
theorem programName_bwp (hp : MlDsaBook.IsPerm sponge) {image : Words} (hb : Below image n) (len : 18 ≤ image.length) :
    SemBWP mem sponge CallOk V g gVal n es (programName image) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 7 ∧ vs V o = programNameSpec (vs V image)) := by
  unfold programName programNameSpec
  refine (bwp_framed hp _ _ ?_).weaken ?_
  · intro p hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
      exact fun w hw => hb w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
      · intro w hw
        rw [List.mem_singleton.1 hw]
        exact hb _ (by simp only [idx]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _)
  · intro o _ _ _ ⟨l, b, seven, v⟩
    refine ⟨l, b, seven, ?_⟩
    rw [v]
    congr 1
    rw [List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun i _ => ?_
      simp [vs, Function.comp]
    · simp only [List.map_cons, List.map_nil, show ∀ w : Wire, vs V [w] = [V w.id] from fun _ => rfl]
      rw [idx_v (V := V) image (i := 16) (by omega), idx_v (V := V) image (i := 17) (by omega)]

end

#assert_std_axioms InAccounts.named cellsM_words laterAt_bwp programName_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
