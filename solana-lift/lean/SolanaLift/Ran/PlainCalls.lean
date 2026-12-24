-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.PlainMemory

/-!
# The specification answers a program as `runtimeOf` says

Eleven functions of the runtime that invoke nothing: the hash, the two derivations of an address, the clock, the rent, the copies, the filling and the comparison of bytes, the test of a point, and what a program tells who called it.
Whenever the specification's handler comes back from one of them, `runtimeOf` has the same result in the first register and the same memory (`plain_answers`), and nothing else has changed but the units, and what was told.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm Refine Cpi PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open Svm (SysState SysM)
open Cpi.Kept (ok_bind)

set_option autoImplicit false

/-! ## What a function leaves -/

/-- Only units went. -/
def Spent (σ σ' : SysState) : Prop := ∃ c, σ' = { σ with vm := { σ.vm with cu := c } }

theorem Spent.refl (σ : SysState) : Spent σ σ := ⟨σ.vm.cu, rfl⟩
theorem Spent.trans {a b c : SysState} (h : Spent a b) (h' : Spent b c) : Spent a c := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; exact ⟨_, rfl⟩

/-- **The function came back** with `x` in the first register and the memory `g`: of the rest nothing has changed but the units, and what is told to who called. -/
structure Ends (σ σ' : SysState) (x : UInt64) (g : Sbpf.GuestMem) : Prop where
  r0 : σ'.vm.getReg 0 = x
  mem : guest σ'.vm.mem = g
  one : One σ'.vm.mem
  resize : σ'.vm.mem.resizeDelta = σ.vm.mem.resizeDelta
  pc : σ'.vm.pc = σ.vm.pc
  frames : σ'.vm.frames = σ.vm.frames
  reg : ∀ r : Svm.Reg, r.val ≠ 0 → σ'.vm.getReg r = σ.vm.getReg r
  ctx : ∃ rd, σ'.ctx = { σ.ctx with txn := { σ.ctx.txn with returnData := rd } }

theorem Ends.of {σ σ' : SysState} {x : UInt64} (reg : σ'.vm.reg = σ.vm.reg.set 0 x) (one : One σ'.vm.mem) (resize : σ'.vm.mem.resizeDelta = σ.vm.mem.resizeDelta) (pc : σ'.vm.pc = σ.vm.pc) (frames : σ'.vm.frames = σ.vm.frames)
    (ctx : ∃ rd, σ'.ctx = { σ.ctx with txn := { σ.ctx.txn with returnData := rd } }) : Ends σ σ' x (guest σ'.vm.mem) where
  r0 := by simp [Svm.Machine.getReg, reg]
  mem := rfl
  one := one
  resize := resize
  pc := pc
  frames := frames
  reg r hr := by simp only [Svm.Machine.getReg, reg]; exact Vector.getElem_set_ne _ _ (Ne.symm hr)
  ctx := ctx

section
variable {σ σ' : SysState}

theorem charge_ok {n : Nat} {u : Unit} (h : exec (Svm.Sys.charge n) σ = (.ok u, σ')) : Spent σ σ' := by
  unfold Svm.Sys.charge at h
  step h with s₀ s₁ e1
  cases e1
  split at h
  · cases h
  · cases h; exact ⟨_, rfl⟩

/-- The slices that some words tell, as the specification reads them. -/
def desc (y : UInt64 × UInt64) : Svm.Sys.SliceDesc := { vaddr := y.1.toNat, len := y.2.toNat }

theorem descs_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n : UInt64} {mc : Option (Nat × Svm.SyscallErr)} {ds : Array Svm.Sys.SliceDesc}
    (h : exec (Svm.Sys.readSliceDescs p.toNat n.toNat mc) σ = (.ok ds, σ')) : σ' = σ ∧ ∃ ys, slicesAt (guest σ.vm.mem) p 0 n.toNat = some ys ∧ ds.toList = ys.map desc := by
  unfold Svm.Sys.readSliceDescs at h
  step h with q s₁ e1
  obtain ⟨rfl, r, big, b⟩ := slice_at o l e1
  have k : Svm.Sys.satMul n.toNat Svm.Sys.SliceDesc.size = n.toNat * 16 := by
    unfold Svm.Sys.longMax Svm.Sys.satMul Svm.Sys.SliceDesc.size Svm.Bytes.u64Max at *; omega
  rw [k] at r b
  have last : ∀ {ds : Array Svm.Sys.SliceDesc} {σ' : SysState}, exec (Svm.Sys.readSlice q (n.toNat * Svm.Sys.SliceDesc.size) >>= fun raw =>
      (Pure.pure ((Array.range n.toNat).map fun i => Svm.Sys.SliceDesc.codec.readAt Svm.Sys.SliceDesc.size raw (i * Svm.Sys.SliceDesc.size)) : SysM (Array Svm.Sys.SliceDesc))) s₁ = (.ok ds, σ') →
      σ' = s₁ ∧ ∃ ys, slicesAt (guest s₁.vm.mem) p 0 n.toNat = some ys ∧ ds.toList = ys.map desc := by
    intro ds σ' h
    step h with raw s₂ e2
    have e2 := (b s₁ rfl).symm.trans e2
    cases e2
    cases h
    refine ⟨rfl, (List.range n.toNat).map (fun i => (Svm.loadLE64 (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))) (i * 16) 8, Svm.loadLE64 (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))) (i * 16 + 8) 8)), ?_, ?_⟩
    · have get : ∀ i, i < n.toNat * 16 → (memOf (guest s₁.vm.mem)).byte (p + .ofNat i) = (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))).get! i := fun i hi => by
        simp [ba, ByteArray.get!, Vault.bytesAt, hi]
      have word : ∀ i, i + 8 ≤ n.toNat * 16 → (guest s₁.vm.mem).load .b8 (p + .ofNat i) = some (Svm.loadLE64 (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))) i 8) := fun i hi => by
        rw [load_word (guest_flat o) fun k hk => by rw [UInt64.add_assoc, ofNat_add]; exact r _ (by simp only [size] at hk; omega)]
        exact congrArg some (word_read _ _ _ _ fun k hk => by rw [UInt64.add_assoc, ofNat_add]; exact get _ (by omega)).symm
      have s := slicesAt_is (g := guest s₁.vm.mem) (p := p) ((List.range n.toNat).map fun i => (Svm.loadLE64 (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))) (i * 16) 8, Svm.loadLE64 (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))) (i * 16 + 8) 8)) 0 ?_
      · rwa [List.length_map, List.length_range] at s
      · intro j y hy
        obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hy
        rw [List.length_map, List.length_range] at hj
        rw [List.getElem_map, List.getElem_range] at e
        subst e
        rw [Nat.zero_add, Nat.mul_comm 16 j]
        exact ⟨word _ (by omega), word _ (by omega)⟩
    · rw [Array.toList_map, Array.toList_range, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have sz : (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))).size = n.toNat * 16 := by simp [ba, ByteArray.size, Vault.bytesAt]
      show Svm.Sys.SliceDesc.codec.readAt 16 (ba (Vault.bytesAt (guest s₁.vm.mem) p (n.toNat * 16))) (i * 16) = _
      rw [sliceDesc_readAt _ _ (by rw [sz]; omega)]
      simp only [Function.comp, desc, Svm.loadLE64_toNat _ _ 8 (Nat.le_refl 8)]
  split at h
  · past h with few
    exact last h
  · exact last h

/-- **A loop that gathers**: each round adds to what there is and spends units. -/
theorem gathers {γ δ β : Type} (f : γ → δ) (add : β → γ → β) (F : δ → β → SysM (ForInStep β)) (m : Svm.Memory) (c : Svm.MemCfg)
    (hF : ∀ y b (τ τ' : SysState) r, τ.vm.mem = m → τ.memCfg = c → exec (F (f y) b) τ = (.ok r, τ') → r = .yield (add b y) ∧ Spent τ τ') :
    ∀ (l : List γ) (b r : β) (τ τ' : SysState), τ.vm.mem = m → τ.memCfg = c → exec (forIn (l.map f) b F) τ = (.ok r, τ') → r = l.foldl add b ∧ Spent τ τ'
  | [], b, r, τ, τ', _, _, h => by cases h; exact ⟨rfl, .refl _⟩
  | y :: l, b, r, τ, τ', hm, hc, h => by
    rw [List.map_cons, List.forIn_cons] at h
    step h with q s₁ e1
    obtain ⟨rfl, sp⟩ := hF y b τ s₁ q hm hc e1
    obtain ⟨k, rfl⟩ := sp
    obtain ⟨e, sp⟩ := gathers f add F m c hF l (add b y) r { τ with vm := { τ.vm with cu := k } } τ' hm hc h
    exact ⟨e, Spent.trans ⟨k, rfl⟩ sp⟩

/-! ## The functions -/

theorem keccak_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n out : UInt64} {v w : Nat} (h : exec (Svm.Sys.keccak256 p.toNat n.toNat out.toNat v w) σ = (.ok (), σ')) :
    ∃ x g, doKeccak [p, n, out] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.keccak256 Svm.Sys.hashSyscall at h
  past h with many
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with ls s₂ e2
  obtain ⟨rfl, k, rfl, t⟩ := mutSlice_at (σ := { σ with vm := { σ.vm with cu := c } }) l (by decide) e2
  dsimp only at h
  step h with ds s₃ e3
  obtain ⟨rfl, ys, hy, hd⟩ := descs_at (σ := { σ with vm := { σ.vm with cu := c } }) o l e3
  step h with msg s₄ e4
  rw [← Array.forIn_toList, hd] at e4
  have G := fun hF => gathers desc (fun acc y => acc ++ ba (Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat)) _ σ.vm.mem σ.memCfg hF ys _ _ _ _ (by exact rfl) (by exact rfl) e4
  obtain ⟨e, c', rfl⟩ := G (fun y b τ τ' r hm hc h => by
    step h with q s₁ e1
    obtain ⟨rfl, -, -, rd⟩ := slice_at (σ := τ) (by rw [hm]; exact o) (by rw [hc]; exact l) e1
    step h with u s₂ e2
    obtain ⟨c, rfl⟩ := charge_ok e2
    step h with x s₃ e3
    have e3 := (rd _ (by exact rfl)).symm.trans e3
    cases e3
    cases h
    exact ⟨by rw [hm]; rfl, _, rfl⟩)
  have em : ∀ (ys : List (UInt64 × UInt64)) (acc : List UInt8), ys.foldl (fun acc y => acc ++ ba (Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat)) (ba acc) = ba (acc ++ ys.flatMap fun y => Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat) := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y ys ih => intro acc; rw [List.foldl_cons, ba_append, ih, List.flatMap_cons, List.append_assoc]
  have e : msg = ba (ys.flatMap fun y => Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat) := by rw [e]; exact em ys []
  subst e
  cases h
  obtain ⟨w, o', -⟩ := write_at o l t (Layout.Alike.keccak_size _) (by decide)
  refine ⟨0, _, ?_, Ends.of (x := 0) rfl o' (setBytes_resize _ _ _) rfl rfl ⟨_, rfl⟩⟩
  simp only [doKeccak, hy, Option.bind_some]
  rw [show digestB (keccak _) = _ from digest_words (Layout.Alike.keccak_size _), w]
  rfl

theorem inputs_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n q : UInt64} {x : Array ByteArray × ByteArray} (h : exec (Svm.Sys.translatePdaInputs p.toNat n.toNat q.toNat) σ = (.ok x, σ')) :
    Spent σ σ' ∧ ∃ ys, slicesAt (guest σ.vm.mem) p 0 n.toNat = some ys ∧ Readable (guest σ.vm.mem) q 32 ∧ x = (((ys.map fun y => Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat).map ba).toArray, ba (dgB (dgOf (guest σ.vm.mem) q))) := by
  unfold Svm.Sys.translatePdaInputs at h
  step h with ds s₁ e1
  obtain ⟨rfl, ys, hy, hd⟩ := descs_at o l e1
  step h with seeds s₂ e2
  rw [← Array.forIn_toList, hd] at e2
  have G := fun hF => gathers desc (fun (acc : Array ByteArray) y => acc.push (ba (Vault.bytesAt (guest s₁.vm.mem) y.1 y.2.toNat))) _ s₁.vm.mem s₁.memCfg hF ys _ _ _ _ (by exact rfl) (by exact rfl) e2
  obtain ⟨e, c, rfl⟩ := G (fun y b τ τ' r hm hc h => by
    past h with few
    step h with x s₂ e2
    unfold Svm.Sys.readDescBytes at e2
    step e2 with q s₁ e1
    obtain ⟨rfl, -, -, rd⟩ := slice_at (σ := τ) (by rw [hm]; exact o) (by rw [hc]; exact l) e1
    have e2 := (rd _ (by exact rfl)).symm.trans e2
    cases e2
    cases h
    exact ⟨by rw [hm]; rfl, .refl _⟩)
  have em : ∀ (ys : List (UInt64 × UInt64)) (acc : List ByteArray), ys.foldl (fun (acc : Array ByteArray) y => acc.push (ba (Vault.bytesAt (guest s₁.vm.mem) y.1 y.2.toNat))) acc.toArray =
      (acc ++ (ys.map fun y => Vault.bytesAt (guest s₁.vm.mem) y.1 y.2.toNat).map ba).toArray := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y ys ih => intro acc; rw [List.foldl_cons, List.push_toArray, ih, List.map_cons, List.map_cons, List.append_assoc]; rfl
  replace e := e.trans (em ys [])
  subst e
  step h with k s₃ e3
  obtain ⟨rfl, r, rd⟩ := ld_at (σ := { s₁ with vm := { s₁.vm with cu := c } }) o l (by decide) e3
  step h with b s₄ e4
  have e4 := (rd _ (by exact rfl)).symm.trans e4
  cases e4
  cases h
  exact ⟨⟨c, rfl⟩, ys, hy, r, by rw [bytes_dg]; rfl⟩

theorem derive_none {I : Dg} {seeds : List (List UInt8)} (h : Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray none = none) : derive I seeds = none := by unfold derive; rw [h]; rfl
theorem derive_some {I : Dg} {seeds : List (List UInt8)} {x : ByteArray} (h : Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray none = some x) : derive I seeds = some (dg4 (wordAt x)) := by unfold derive; rw [h]; rfl

theorem create_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n q out a : UInt64} (h : exec (Svm.Sys.createProgramAddress p.toNat n.toNat q.toNat out.toNat a.toNat) σ = (.ok (), σ')) :
    ∃ x g, doCreate [p, n, q, out] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.createProgramAddress at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with x s₂ e2
  obtain ⟨⟨c', rfl⟩, ys, hy, r, rfl⟩ := inputs_at (σ := { σ with vm := { σ.vm with cu := c } }) o l e2
  dsimp only at h hy r
  simp only [doCreate, hy, Option.bind_some, ite_eq_left r]
  split at h
  · rename_i no
    cases h
    exact ⟨1, _, by rw [derive_none no]; rfl, Ends.of (x := 1) rfl o rfl rfl rfl ⟨_, rfl⟩⟩
  · rename_i addr yes
    step h with ls s₃ e3
    obtain ⟨rfl, k, rfl, t⟩ := mutSlice_at (σ := { σ with vm := { σ.vm with cu := c' } }) l (by decide) e3
    cases h
    have sz := Layout.Alike.pda_size yes
    obtain ⟨w, o', -⟩ := write_at o l t sz (by decide)
    refine ⟨0, _, ?_, Ends.of (x := 0) rfl o' (setBytes_resize _ _ _) rfl rfl ⟨_, rfl⟩⟩
    rw [derive_some yes]
    dsimp only
    rw [dg4_words, digest_words sz, w]; rfl

/-- **The search**: rounds in which there is no address spend units, and the first one that has one ends it. -/
theorem searches {δ : Type} (find : Nat → Option δ) (F : Nat → Option Unit × Unit → SysM (ForInStep (Option Unit × Unit))) (m : Svm.Memory) (c : Svm.MemCfg) (Hit : δ → SysState → SysState → Prop)
    (hF : ∀ i (τ τ' : SysState) r, τ.vm.mem = m → τ.memCfg = c → exec (F i (none, ())) τ = (.ok r, τ') → (find i = none ∧ r = .yield (none, ()) ∧ Spent τ τ') ∨ ∃ x, find i = some x ∧ r = .done (some (), ()) ∧ Hit x τ τ') :
    ∀ (l : List Nat) (r : Option Unit × Unit) (τ τ' : SysState), τ.vm.mem = m → τ.memCfg = c → exec (forIn l (none, ()) F) τ = (.ok r, τ') →
      (l.findSome? find = none ∧ r = (none, ()) ∧ Spent τ τ') ∨ ∃ x τ₁, l.findSome? find = some x ∧ r = (some (), ()) ∧ Spent τ τ₁ ∧ Hit x τ₁ τ'
  | [], r, τ, τ', _, _, h => by cases h; exact .inl ⟨rfl, rfl, .refl _⟩
  | i :: l, r, τ, τ', hm, hc, h => by
    rw [List.forIn_cons] at h
    step h with q s₁ e1
    rcases hF i τ s₁ q hm hc e1 with ⟨no, rfl, sp⟩ | ⟨x, yes, rfl, hit⟩
    · obtain ⟨k, rfl⟩ := sp
      rw [List.findSome?_cons_of_isNone (by rw [no]; rfl)]
      rcases searches find F m c Hit hF l r { τ with vm := { τ.vm with cu := k } } τ' hm hc h with ⟨a, b, sp⟩ | ⟨x, τ₁, a, b, sp, hit⟩
      · exact .inl ⟨a, b, Spent.trans ⟨k, rfl⟩ sp⟩
      · exact .inr ⟨x, τ₁, a, b, Spent.trans ⟨k, rfl⟩ sp, hit⟩
    · cases h
      exact .inr ⟨x, τ, by rw [List.findSome?_cons, yes], rfl, .refl _, hit⟩

theorem find_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n q out bump : UInt64} (h : exec (Svm.Sys.tryFindProgramAddress p.toNat n.toNat q.toNat out.toNat bump.toNat) σ = (.ok (), σ')) :
    ∃ x g, doFind [p, n, q, out, bump] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.tryFindProgramAddress at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with x s₂ e2
  obtain ⟨⟨c', rfl⟩, ys, hy, r, rfl⟩ := inputs_at (σ := { σ with vm := { σ.vm with cu := c } }) o l e2
  dsimp only at h hy r
  simp only [doFind, hy, Option.bind_some, ite_eq_left r]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range255_size, range255_step] at h
  step h with z s₃ e3
  have S := fun hF => searches (fun i => (derive (dgOf (guest σ.vm.mem) q) ((ys.map fun y => Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat) ++ [[.ofNat (255 - i)]])).map (·, UInt8.ofNat (255 - i))) _ σ.vm.mem σ.memCfg
    (fun x τ τ' => ∃ g, (write (dgB x.1) out (guest τ.vm.mem)).bind (write [x.2] bump) = some g ∧ Ends τ τ' 0 g) hF _ _ _ _ (by exact rfl) (by exact rfl) e3
  replace S := S (fun i τ τ' r hm hc h => by
      split at h
      · rename_i addr yes
        step h with ls s₃ e3
        obtain ⟨rfl, j, k, rfl, tb, ta⟩ := mutTwo_at (σ := τ) (by rw [hc]; exact l) e3
        have sz := Layout.Alike.pda_size yes
        obtain ⟨w, o', same⟩ := write_at (by rw [hm]; exact o) (by rw [hc]; exact l) ta sz (by decide)
        rw [← same] at tb
        obtain ⟨w', o'', -⟩ := write_at (b := ⟨#[UInt8.ofNat (255 - i)]⟩) o' (by rw [hc]; exact l) tb rfl (by decide)
        cases h
        refine .inr ⟨(dg4 (wordAt addr), .ofNat (255 - i)), by rw [derive_bump, yes]; rfl, rfl, _, ?_, Ends.of (x := 0) rfl o'' ((setBytes_resize _ _ _).trans (setBytes_resize _ _ _)) rfl rfl ⟨_, rfl⟩⟩
        rw [dg4_words, digest_words sz, w]
        exact w'
      · rename_i no
        step h with u s₁ e1
        have sp := charge_ok e1
        cases h
        exact .inl ⟨by rw [derive_bump, no]; rfl, rfl, sp⟩)
  rw [← List.range_eq_range'] at S
  rcases S with ⟨no, rfl, ⟨c, rfl⟩⟩ | ⟨x, τ, yes, rfl, ⟨c, rfl⟩, g, w, E⟩
  · cases h
    have no : search _ _ = none := no
    exact ⟨1, _, by rw [no]; rfl, Ends.of (x := 1) rfl o rfl rfl rfl ⟨_, rfl⟩⟩
  · cases h
    have yes : search _ _ = some x := yes
    refine ⟨0, g, by rw [yes]; dsimp only; rw [w]; rfl, ⟨E.r0, E.mem, E.one, E.resize, E.pc, E.frames, E.reg, E.ctx⟩⟩

theorem out_at (l : Lower σ.memCfg) {a : UInt64} {al n cost : Nat} {q : Option Svm.Loc} (h : exec (Svm.Sys.sysvarOut a.toNat al n cost) σ = (.ok q, σ')) :
    Spent σ σ' ∧ ∃ k, q = some k ∧ σ.vm.mem.translate σ.memCfg a n true = some k := by
  unfold Svm.Sys.sysvarOut at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with x s₂ e2
  cases e2
  past h with a1
  past h with a2
  step h with ls s₃ e3
  obtain ⟨rfl, k, rfl, t⟩ := mutOne_at (σ := { σ with vm := { σ.vm with cu := c } }) l e3
  cases h
  exact ⟨⟨c, rfl⟩, k, rfl, t⟩

theorem clock_at {clock : Svm.ClockSysvar} (hc : σ.ctx.sysvars.clock = some clock) (o : One σ.vm.mem) (l : Lower σ.memCfg) {a : UInt64} {v w x y : Nat} (h : exec (Svm.Sys.getClock a.toNat v w x y) σ = (.ok (), σ')) :
    ∃ x g, doClock clock [a] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.getClock at h
  step h with q s₁ e1
  obtain ⟨⟨c, rfl⟩, k, rfl, t⟩ := out_at l e1
  step h with e s₂ e2
  cases e2
  dsimp only at h
  rw [hc] at h
  cases h
  have b := clock_bytes clock
  have n : clock.encode.size = 40 := by rw [b]; simp [ba, ByteArray.size, leB_length, stampOf_length]
  obtain ⟨w, o', -⟩ := write_at o l t n (by decide)
  refine ⟨0, _, ?_, Ends.of (x := 0) rfl o' (setBytes_resize _ _ _) rfl rfl ⟨_, rfl⟩⟩
  rw [doClock, show leB 8 (.ofNat clock.slot) ++ stampOf clock = clock.encode.data.toList by rw [b]; rfl, w]; rfl

theorem rent_at {rent : Svm.RentSysvar} (hc : σ.ctx.sysvars.rent = some rent) (o : One σ.vm.mem) (l : Lower σ.memCfg) {a : UInt64} {v w x y : Nat} (h : exec (Svm.Sys.getRent a.toNat v w x y) σ = (.ok (), σ')) :
    ∃ x g, doRent rent [a] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.getRent at h
  step h with q s₁ e1
  obtain ⟨⟨c, rfl⟩, k, rfl, t⟩ := out_at l e1
  step h with e s₂ e2
  cases e2
  dsimp only at h
  rw [hc] at h
  cases h
  have b := rent_bytes rent
  have n : (rent.encode ++ Svm.Bytes.zeros 7).size = 24 := by rw [b]; simp [ba, ByteArray.size, leB_length]
  obtain ⟨w, o', -⟩ := write_at o l t n (by decide)
  refine ⟨0, _, ?_, Ends.of (x := 0) rfl o' (setBytes_resize _ _ _) rfl rfl ⟨_, rfl⟩⟩
  rw [doRent, show leB 8 (.ofNat rent.lamportsPerByteYear) ++ (leB 8 (.ofNat rent.exemptionThresholdBits) ++ leB 8 rent.burnPercent.toUInt64) = (rent.encode ++ Svm.Bytes.zeros 7).data.toList by rw [b]; rfl, w]; rfl

theorem write_nil (a : UInt64) (g : Sbpf.GuestMem) : write [] a g = some g := by unfold write; rw [ite_eq_left (.inl rfl)]; rfl

/-- What a copy moves, and that nothing but the memory changes. -/
theorem core_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n : UInt64} (h : exec (Svm.Sys.memmoveCore a.toNat b.toNat n.toNat) σ = (.ok (), σ')) :
    Readable (guest σ.vm.mem) b n.toNat ∧ ∃ m, σ' = { σ with vm := { σ.vm with mem := m } } ∧ write (Vault.bytesAt (guest σ.vm.mem) b n.toNat) a (guest σ.vm.mem) = some (guest m) ∧ One m ∧ m.resizeDelta = σ.vm.mem.resizeDelta := by
  unfold Svm.Sys.memmoveCore at h
  split at h
  · rename_i z
    cases h
    rw [z]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), σ.vm.mem, rfl, write_nil _ _, o, rfl⟩
  · rename_i z
    step h with ls s₁ e1
    obtain ⟨rfl, k, rfl, t⟩ := mutSlice_at l z e1
    dsimp only at h
    step h with q s₂ e2
    obtain ⟨rfl, r, rd⟩ := ld_at o l (by omega) e2
    step h with x s₃ e3
    have e3 := (rd _ (by exact rfl)).symm.trans e3
    cases e3
    cases h
    obtain ⟨w, o', -⟩ := write_at (b := ba (Vault.bytesAt (guest s₂.vm.mem) b n.toNat)) o l t (by simp [ba, ByteArray.size, Vault.bytesAt]) (by omega)
    exact ⟨r, _, rfl, w, o', setBytes_resize _ _ _⟩

theorem move_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n : UInt64} {v w : Nat} (h : exec (Svm.Sys.memmove a.toNat b.toNat n.toNat v w) σ = (.ok (), σ')) :
    ∃ x g, doMove [a, b, n] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.memmove at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with u s₂ e2
  cases e2
  obtain ⟨r, m, rfl, w, o', d⟩ := core_at (by exact o) (by exact l) h
  exact ⟨0, _, by rw [doMove, ite_eq_left (by exact r)]; exact congrArg (Option.map ((0 : UInt64), ·)) w, Ends.of (x := 0) rfl o' d rfl rfl ⟨_, rfl⟩⟩

theorem copy_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n : UInt64} {v w : Nat} (h : exec (Svm.Sys.memcpy a.toNat b.toNat n.toNat v w) σ = (.ok (), σ')) :
    ∃ x g, doCopy [a, b, n] (guest σ.vm.mem) = some (x, g) ∧ Ends σ σ' x g := by
  unfold Svm.Sys.memcpy at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  step h with u s₂ e2
  cases e2
  past h with ap
  obtain ⟨r, m, rfl, w, o', d⟩ := core_at (by exact o) (by exact l) h
  have ap : a.toNat + n.toNat ≤ b.toNat ∨ b.toNat + n.toNat ≤ a.toNat := by
    simp only [Svm.Sys.overlaps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ap; omega
  exact ⟨0, _, by rw [doCopy, ite_eq_left ⟨by exact r, ap⟩]; exact congrArg (Option.map ((0 : UInt64), ·)) w, Ends.of (x := 0) rfl o' d rfl rfl ⟨_, rfl⟩⟩

theorem set_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a x n : UInt64} {v w : Nat} (h : exec (Svm.Sys.memset a.toNat x.toNat n.toNat v w) σ = (.ok (), σ')) :
    ∃ y g, doSet [a, x, n] (guest σ.vm.mem) = some (y, g) ∧ Ends σ σ' y g := by
  unfold Svm.Sys.memset at h
  step h with u s₁ e1
  cases e1
  step h with u s₂ e2
  obtain ⟨c, rfl⟩ := charge_ok e2
  split at h
  · rename_i z
    cases h
    refine ⟨0, _, ?_, Ends.of (x := 0) rfl o rfl rfl rfl ⟨_, rfl⟩⟩
    rw [doSet, z, List.replicate_zero, write_nil]; rfl
  · rename_i z
    step h with ls s₁ e1
    obtain ⟨rfl, k, rfl, t⟩ := mutSlice_at (by exact l) z e1
    cases h
    obtain ⟨w, o', -⟩ := write_at (b := ⟨Array.replicate n.toNat (UInt8.ofNat (x.toNat % 256))⟩) (by exact o) (by exact l) t (by simp [ByteArray.size]) (by omega)
    refine ⟨0, _, ?_, Ends.of (x := 0) rfl o' (setBytes_resize _ _ _) rfl rfl ⟨_, rfl⟩⟩
    have e : UInt8.ofNat (x.toNat % 256) = x.toUInt8 := by apply UInt8.toNat_inj.mp; rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8]; omega
    rw [doSet, show List.replicate n.toNat x.toUInt8 = (ByteArray.mk (Array.replicate n.toNat (UInt8.ofNat (x.toNat % 256)))).data.toList by rw [e]; simp]
    exact congrArg (Option.map ((0 : UInt64), ·)) w

theorem differ_same : ∀ x : List UInt8, differ x x = 0
  | [] => rfl
  | a :: x => by rw [differ, ite_eq_left rfl, differ_same x]

/-- The specification's comparison looks for the first place where the bytes differ. -/
theorem differ_find : ∀ (x y : List UInt8), x.length = y.length →
    (match (List.range x.length).find? (fun i => (ba x).get! i ≠ (ba y).get! i) with
      | some i => (((ba x).get! i).toNat : Int) - (((ba y).get! i).toNat : Int)
      | none => 0) = differ x y
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    have ih := differ_find x y (by simpa using h)
    have z : ∀ (a : UInt8) (x : List UInt8), (ba (a :: x)).get! 0 = a := fun _ _ => rfl
    have s : ∀ (a : UInt8) (x : List UInt8) (i : Nat), (ba (a :: x)).get! (i + 1) = (ba x).get! i := fun a x i => by simp [ba, ByteArray.get!]
    rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, z, z, differ]
    by_cases e : a = b
    · rw [ite_eq_left e, ← ih]
      simp only [e, ne_eq, not_true_eq_false, decide_false, List.find?_map, Function.comp_def, Nat.succ_eq_add_one, s]
      cases List.find? _ (List.range x.length) with
      | none => rfl
      | some i => simp only [Option.map_some, s]
    · rw [ite_eq_right e]
      simp only [ne_eq, e, not_false_eq_true, decide_true, z]

theorem compare_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {a b n out : UInt64} {v : Nat} (h : exec (Svm.Sys.memcmp a.toNat b.toNat n.toNat out.toNat v) σ = (.ok (), σ')) :
    ∃ y g, doCompare [a, b, n, out] (guest σ.vm.mem) = some (y, g) ∧ Ends σ σ' y g := by
  unfold Svm.Sys.memcmp at h
  step h with u s₁ e1
  cases e1
  step h with u s₂ e2
  obtain ⟨c, rfl⟩ := charge_ok e2
  step h with p s₃ e3
  obtain ⟨rfl, ra, -, da⟩ := slice_at (by exact o) (by exact l) e3
  step h with q s₄ e4
  obtain ⟨rfl, rb, -, db⟩ := slice_at (by exact o) (by exact l) e4
  step h with ls s₁ e1
  obtain ⟨rfl, k, rfl, t⟩ := mutOne_at (by exact l) e1
  dsimp only at h
  step h with x s₂ e2
  have ex := (da _ (by exact rfl)).symm.trans e2
  cases ex
  step h with y s₂ e5
  have ey := (db _ (by exact rfl)).symm.trans e5
  cases ey
  have last : ∀ D : Int, D = differ (Vault.bytesAt (guest σ.vm.mem) a n.toNat) (Vault.bytesAt (guest σ.vm.mem) b n.toNat) →
      exec (Svm.Sys.writeBytes k (Svm.Bytes.le 4 (D % 2 ^ 32).toNat)) { σ with vm := { σ.vm with toMachine := σ.vm.toMachine.setReg 0 (UInt64.ofNat 0), cu := c } } = (.ok (), σ') →
      ∃ y g, doCompare [a, b, n, out] (guest σ.vm.mem) = some (y, g) ∧ Ends σ σ' y g := by
    intro D hD h
    cases h
    have sz : (Svm.Bytes.le 4 (D % 2 ^ 32).toNat).size = 4 := by rw [le_four]; simp [ba, ByteArray.size, leB_length]
    obtain ⟨w, o', -⟩ := write_at o l t sz (by decide)
    have e4 : leB 4 (UInt64.ofNat (D % 2 ^ 32).toNat) = (Svm.Bytes.le 4 (D % 2 ^ 32).toNat).data.toList := by rw [le_four]; rfl
    refine ⟨0, _, ?_, Ends.of (x := 0) rfl o' (setBytes_resize _ _ _) rfl rfl ⟨_, rfl⟩⟩
    rw [doCompare, ite_eq_left ⟨by exact ra, by exact rb⟩, ← hD, e4]
    exact congrArg (Option.map ((0 : UInt64), ·)) w
  refine last _ ?_ h
  split
  · rename_i e
    subst e
    have e := (da σ rfl).symm.trans (db σ rfl)
    have e := congrArg (fun x => match x.1 with | .ok b => b.data.toList | .error _ => []) e
    replace e : Vault.bytesAt (guest σ.vm.mem) a n.toNat = Vault.bytesAt (guest σ.vm.mem) b n.toNat := e
    rw [e, differ_same]
  · have := differ_find (Vault.bytesAt (guest σ.vm.mem) a n.toNat) (Vault.bytesAt (guest σ.vm.mem) b n.toNat) (by rw [bytesAt_length, bytesAt_length])
    rw [bytesAt_length] at this
    exact this

theorem return_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n : UInt64} {u v w : Nat} (h : exec (Svm.Sys.setReturnData p.toNat n.toNat u v w) σ = (.ok (), σ')) :
    ∃ y g, doReturn [p, n] (guest σ.vm.mem) = some (y, g) ∧ Ends σ σ' y g := by
  unfold Svm.Sys.setReturnData at h
  step h with u s₁ e1
  obtain ⟨c, rfl⟩ := charge_ok e1
  past h with few
  step h with q s₂ e2
  obtain ⟨rfl, r, -, d⟩ := slice_at (by exact o) (by exact l) e2
  step h with x s₂ e3
  have e3 := (d _ (by exact rfl)).symm.trans e3
  cases e3
  step h with x s₂ e4
  cases e4
  split at h
  · cases h
    exact ⟨0, _, by rw [doReturn, ite_eq_left ⟨by exact r, by unfold Svm.Sys.returnDataMax at few; omega⟩]; rfl, Ends.of (x := 0) rfl o rfl rfl rfl ⟨_, rfl⟩⟩
  · cases h

/-- The curve that a number names, wherever the specification takes it; a point has bytes. -/
theorem curve_at {id : Nat} {g : Svm.Sys.CurveGroup} (h : exec (Svm.Sys.curveGroup id) σ = (.ok g, σ')) : σ' = σ ∧ curveOf id = some g ∧ 0 < g.pointSize := by
  unfold curveOf
  unfold Svm.Sys.curveGroup at h ⊢
  cases hd : Svm.Sys.Curve.decode id with
  | none => rw [hd] at h; cases h
  | some curve =>
    rw [hd] at h
    cases curve with
    | secp256r1 be =>
      dsimp only at h ⊢
      step h with x s₁ e1
      cases e1
      past h with act
      cases h
      exact ⟨rfl, rfl, Nat.succ_pos _⟩
    | blsPairing be => cases h
    | _ => cases h; exact ⟨rfl, rfl, Nat.succ_pos _⟩

theorem point_at (o : One σ.vm.mem) (l : Lower σ.memCfg) {id p a : UInt64} {u v : Nat} (h : exec (Svm.Sys.curveValidatePoint id.toNat p.toNat a.toNat u v) σ = (.ok (), σ')) :
    ∃ y g, doPoint [id, p, a] (guest σ.vm.mem) = some (y, g) ∧ Ends σ σ' y g := by
  unfold Svm.Sys.curveValidatePoint at h
  step h with g s₁ e1
  obtain ⟨rfl, hg, pos⟩ := curve_at e1
  step h with u s₂ e2
  obtain ⟨c, rfl⟩ := charge_ok e2
  step h with b s₃ e3
  unfold Svm.Sys.readCurveBytes at e3
  step e3 with q s₂ e4
  obtain ⟨rfl, r, d⟩ := ld_at (by exact o) (by exact l) pos e4
  have e3 := (d _ (by exact rfl)).symm.trans e3
  cases e3
  cases h
  refine ⟨_, _, by rw [doPoint, hg, Option.bind_some, ite_eq_left (by exact r)], ?_⟩
  have bit : ∀ b : Bool, UInt64.ofNat (if b = true then 0 else 1) = if b = true then 0 else 1 := by decide
  exact Ends.of (congrArg (fun x => s₁.vm.reg.set 0 x) (bit _)) o rfl rfl rfl ⟨_, rfl⟩
end

/-! ## The handler -/

theorem handler_ok {f : Svm.FeatureSet} {memCfg : Svm.MemCfg} {invoke : Svm.Invoker} {key : UInt32} {name : String} {sc : Svm.Syscall} (hn : Svm.syscallByKey f false key = some name)
    (ht : Svm.Sys.byName? invoke name = some sc) {s s' : Svm.VmState} {e e' : Svm.InvokeCtx} (h : Svm.syscallHandler f memCfg invoke key s e = ⟨.ok (), s', e'⟩) :
    ∃ c, exec (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) { vm := s, ctx := e, memCfg } = (.ok (), { vm := s', ctx := e', memCfg := c }) := by
  unfold Svm.syscallHandler at h
  simp only [UInt32.ofNat_toNat, hn, ht] at h
  unfold Svm.Sys.invoke at h
  dsimp only at h
  generalize hx : (sc (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat).run.run { vm := s, ctx := e, memCfg } = x at h
  obtain ⟨r, σ⟩ := x
  injection h with h1 h2 h3
  subst h2 h3
  cases r with
  | error _ => cases h1
  | ok u => exact ⟨σ.memCfg, hx⟩

theorem key_keccak (f : Svm.FeatureSet) : Svm.syscallByKey f false sysKeccak = some "sol_keccak256" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;> cases f.active .enable_get_epoch_stake_syscall <;> cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem key_point (f : Svm.FeatureSet) : Svm.syscallByKey f false sysPoint = some "sol_curve_validate_point" := by
  unfold Svm.syscallByKey Svm.registeredSyscalls
  cases f.active .enable_sha512_syscall <;> cases f.active .get_sysvar_syscall_enabled <;> cases f.active .enable_get_epoch_stake_syscall <;> cases f.active .enable_big_mod_exp_syscall <;> decide +kernel

theorem arg_reg (s : Svm.VmState) (i : Nat) (h : i + 1 < 16) : s.reg[i + 1]?.getD 0 = s.getReg ⟨i + 1, h⟩ := by
  rw [Vector.getElem?_eq_getElem h]; rfl

theorem args_five (s : Svm.VmState) : argsOf s 5 = [s.getReg 1, s.getReg 2, s.getReg 3, s.getReg 4, s.getReg 5] := by
  show [s.reg[0 + 1]?.getD 0, s.reg[1 + 1]?.getD 0, s.reg[2 + 1]?.getD 0, s.reg[3 + 1]?.getD 0, s.reg[4 + 1]?.getD 0] = _
  rw [arg_reg s 0 (by decide), arg_reg s 1 (by decide), arg_reg s 2 (by decide), arg_reg s 3 (by decide), arg_reg s 4 (by decide)]; rfl

theorem args_take (s : Svm.VmState) {n : Nat} (h : n ≤ 5) : argsOf s n = [s.getReg 1, s.getReg 2, s.getReg 3, s.getReg 4, s.getReg 5].take n := by
  rw [← args_five]; unfold argsOf; rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-- **The specification answers as `runtimeOf` says**: when its handler comes back from one of the eleven functions, `runtimeOf`, asked with the same registers in the same memory, gives what is in the first register and the memory
that is left. The size that the accounts have grown by, the place in the program, the calls and the other registers are as they were, and of what the call sees only what is told to who called may be another. -/
theorem plain_answers {c : Course} (o : c.Older) {s s' : Svm.VmState} {e e' : Svm.InvokeCtx} {key : UInt32} {n : Nat} (ar : arity key = some n) (used : key ∈ plainKeys) {clock : Svm.ClockSysvar} {rent : Svm.RentSysvar}
    (inv : List UInt64 → Sbpf.GuestMem → Option (UInt64 × Sbpf.GuestMem)) (one : One s.mem) (hc : e.sysvars.clock = some clock) (hr : e.sysvars.rent = some rent) (h : c.handler key s e = ⟨.ok (), s', e'⟩) :
    runtimeOf clock rent inv key (argsOf s n) (guest s.mem) = some (s'.getReg 0, guest s'.mem) ∧ One s'.mem ∧ s'.mem.resizeDelta = s.mem.resizeDelta ∧ s'.pc = s.pc ∧ s'.frames = s.frames ∧
      (∀ r : Svm.Reg, r.val ≠ 0 → s'.getReg r = s.getReg r) ∧ ∃ rd, e' = { e with txn := { e.txn with returnData := rd } } := by
  have l : Lower c.rp.program.memCfg := o.lower
  have key_ne : key ≠ sysInvoke := fun h => absurd used (by rw [h]; decide)
  rw [runtime_goes key_ne (guest_flat one), args_take s (arity_few ar)]
  have done : ∀ {m : Svm.MemCfg} {vs : List UInt64} {f : List UInt64 → Sbpf.GuestMem → Option (UInt64 × Sbpf.GuestMem)}, (∃ x g, f vs (guest s.mem) = some (x, g) ∧ Ends { vm := s, ctx := e, memCfg := c.rp.program.memCfg } { vm := s', ctx := e', memCfg := m } x g) →
      f vs (guest s.mem) = some (s'.getReg 0, guest s'.mem) ∧ One s'.mem ∧ s'.mem.resizeDelta = s.mem.resizeDelta ∧ s'.pc = s.pc ∧ s'.frames = s.frames ∧
      (∀ r : Svm.Reg, r.val ≠ 0 → s'.getReg r = s.getReg r) ∧ ∃ rd, e' = { e with txn := { e.txn with returnData := rd } } := by
    rintro m vs f ⟨x, g, hf, E⟩
    exact ⟨by rw [hf, ← E.r0, ← E.mem], E.one, E.resize, E.pc, E.frames, E.reg, E.ctx⟩
  unfold Course.handler at h
  simp only [plainKeys, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases ar <;> simp only [List.take_succ_cons, List.take_zero]
  · obtain ⟨m, h⟩ := handler_ok (key_keccak _) rfl h
    rw [plain_keccak]; have E := keccak_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_find _) rfl h
    rw [plain_find]; have E := find_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_create _) rfl h
    rw [plain_create]; have E := create_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (a := s.getReg 5) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_clock _) rfl h
    rw [plain_clock]; have E := clock_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 2).toNat) (w := (s.getReg 3).toNat) (x := (s.getReg 4).toNat) (y := (s.getReg 5).toNat) hc one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_rent _) rfl h
    rw [plain_rent]; have E := rent_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 2).toNat) (w := (s.getReg 3).toNat) (x := (s.getReg 4).toNat) (y := (s.getReg 5).toNat) hr one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_memcpy _) rfl h
    rw [plain_copy]; have E := copy_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_memmove _) rfl h
    rw [plain_move]; have E := move_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_memset _) rfl h
    rw [plain_set]; have E := set_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_memcmp _) rfl h
    rw [plain_compare]; have E := compare_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (v := (s.getReg 5).toNat) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_point _) rfl h
    rw [plain_point]; have E := point_at (a := s.getReg 3) (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (u := (s.getReg 4).toNat) (v := (s.getReg 5).toNat) one l h; exact done E
  · obtain ⟨m, h⟩ := handler_ok (key_setReturnData _) rfl h
    rw [plain_return]; have E := return_at (σ := { vm := s, ctx := e, memCfg := c.rp.program.memCfg }) (u := (s.getReg 3).toNat) (v := (s.getReg 4).toNat) (w := (s.getReg 5).toNat) one l h; exact done E

/-- The eleven functions are all that a program of the vault's language may call, but for an invocation, SHA-256 and the reading of what was told. -/
theorem plain_or (key : UInt32) {n : Nat} (ar : arity key = some n) : key ∈ plainKeys ∨ key = sysInvoke ∨ key = 0x11f49d86 ∨ key = 0x5d2245e4 := by
  unfold arity at ar
  split at ar <;> first | cases ar; done | decide

#assert_std_axioms plain_answers plain_or
end SolanaLift.Ran
