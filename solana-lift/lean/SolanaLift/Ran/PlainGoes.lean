-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.PlainCalls
import SolanaLift.Refine.HashKey

/-!
# Where `runtimeOf` answers, the specification does

`plain_goes` (`Ran/PlainGoesCalls`) is the other direction of `plain_answers`: where `runtimeOf` has an answer, the specification's handler comes back, with that answer, if there are units for it (`costOf`, exactly what is charged) and it
refuses for none of its other reasons (`Within`: how many slices and seeds there may be and how long, that a list of slices, a sysvar and the result of a comparison are aligned, and where a sysvar may go).
Here are those two words, and the hash and the derivations of an address.
-/

namespace SolanaLift.Ran
open Trjitt SolanaLift.Asm Refine Refine.Sys Cpi PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt
open Svm (SysState SysM)

set_option autoImplicit false

/-! ## What is charged -/

/-- The slices that are told, none where they cannot be read. -/
def told (g : Sbpf.GuestMem) (p n : UInt64) : List (UInt64 × UInt64) := (slicesAt g p 0 n.toNat).getD []
def bytesOf (g : Sbpf.GuestMem) (ys : List (UInt64 × UInt64)) : List (List UInt8) := ys.map fun y => Vault.bytesAt g y.1 y.2.toNat

/-- How many bumps from 255 down have no address before the first that has one; 255 where none has. -/
def misses (I : Dg) (seeds : List (List UInt8)) : Nat := (List.range 255).findIdx fun i => (derive I (seeds ++ [[.ofNat (255 - i)]])).isSome

def costKeccak : List UInt64 → Sbpf.GuestMem → Nat
  | [p, n, _], g => 85 + ((told g p n).map fun y => max 10 (y.2.toNat / 2)).sum
  | _, _ => 0
def costFind : List UInt64 → Sbpf.GuestMem → Nat
  | [p, n, q, _, _], g => 1500 + 1500 * misses (dgOf g q) (bytesOf g (told g p n))
  | _, _ => 0
/-- Of a function that goes over `n` bytes. -/
def costBytes : List UInt64 → Nat
  | _ :: _ :: n :: _ => max 10 (n.toNat / 250)
  | _ => 0
def costPoint : List UInt64 → Nat
  | [id, _, _] => ((curveOf id.toNat).map (·.costs.validate)).getD 0
  | _ => 0
def costReturn : List UInt64 → Nat
  | [_, n] => 100 + n.toNat / 250
  | _ => 0

/-- **The units that the specification charges** for a function, by its registers and the memory. -/
def costOf (key : UInt32) (vs : List UInt64) (g : Sbpf.GuestMem) : Nat :=
  if key = sysKeccak then costKeccak vs g else if key = sysFindPda then costFind vs g else if key = sysCreatePda then 1500 else if key = sysClock then 140 else if key = sysRent then 124
  else if key = sysPoint then costPoint vs else if key = Vault.Calls.sysReturn then costReturn vs else costBytes vs

/-! ## What is refused beside -/

/-- A list of slices is aligned, unless it is empty, and what its slices say can be read. -/
structure Listed (g : Sbpf.GuestMem) (p n : UInt64) : Prop where
  aligned : n ≠ 0 → p.toNat % 8 = 0
  bytes : ∀ y ∈ told g p n, Readable g y.1 y.2.toNat

/-- Seeds: at most 16, of at most 32 bytes each. -/
structure Seeded (g : Sbpf.GuestMem) (p n : UInt64) : Prop extends Listed g p n where
  few : n.toNat ≤ 16
  short : ∀ y ∈ told g p n, y.2.toNat ≤ 32

def withinKeccak : List UInt64 → Sbpf.GuestMem → Prop
  | [p, n, _], g => n.toNat ≤ 20000 ∧ Listed g p n
  | _, _ => True
/-- Where an address is found, it and its bump go to places that do not meet. -/
def withinFind : List UInt64 → Sbpf.GuestMem → Prop
  | [p, n, q, out, bump], g => Seeded g p n ∧ ((search (dgOf g q) (bytesOf g (told g p n))).isSome → out.toNat + 32 ≤ bump.toNat ∨ bump.toNat + 1 ≤ out.toNat)
  | _, _ => True
def withinCreate : List UInt64 → Sbpf.GuestMem → Prop
  | [p, n, _, _], g => Seeded g p n
  | _, _ => True
/-- Where a sysvar goes: aligned, and below the input where the runtime restricts its parameters. -/
def withinSysvar (f : Svm.FeatureSet) : List UInt64 → Prop
  | [a] => a.toNat % 8 = 0 ∧ (f.active .syscall_parameter_address_restrictions = true → a.toNat < 0x400000000)
  | _ => True
def withinCompare : List UInt64 → Prop
  | [_, _, _, o] => o.toNat % 4 = 0
  | _ => True
/-- The one curve that waits for a feature has it. -/
def withinPoint (f : Svm.FeatureSet) : List UInt64 → Prop
  | [id, _, _] => ∀ be, Svm.Sys.Curve.decode id.toNat = some (.secp256r1 be) → f.active .secp256r1_syscall_enabled = true
  | _ => True

/-- **The specification does not refuse** a call that `runtimeOf` answers, as far as its registers and the memory say. A copy, a filling and what is told to who called have nothing beside. -/
def Within (f : Svm.FeatureSet) (key : UInt32) (vs : List UInt64) (g : Sbpf.GuestMem) : Prop :=
  if key = sysKeccak then withinKeccak vs g else if key = sysFindPda then withinFind vs g else if key = sysCreatePda then withinCreate vs g else if key = sysClock then withinSysvar f vs else if key = sysRent then withinSysvar f vs
  else if key = sysMemcmp then withinCompare vs else if key = sysPoint then withinPoint f vs else True

/-! ## Places -/

section
variable {m : Svm.Memory} {c : Svm.MemCfg}

/-- **What can be read is a place**, in one region: between two regions there is always something that cannot be read. -/
theorem whole_there (o : One m) (l : Lower c) {a : UInt64} {n : Nat} (r : Readable (guest m) a n) (pos : 0 < n) :
    ∃ q, m.translate c a n false = some q ∧ q.region ≠ .unmapped ∧ a.toNat = baseOf q.region + q.off ∧ m.hostAddr q = q.off ∧ (2 ^ 32 ≤ a.toNat → m.translate c a n true = some q) := by
  have low := readable_low (guest_flat o) r pos
  have s1 : m.rodata.size + 8 ≤ 2 ^ 32 := o.roSize
  have s2 : m.stack.size = 262144 := o.stackSize
  have s3 : m.heap.size + 8 ≤ 2 ^ 32 := o.heapSize
  have s4 : (inputOf_ m).size + 8 ≤ 2 ^ 32 := o.inputSize
  have pt : ∀ k, k < n → (0x200000000 ≤ a.toNat + k ∧ a.toNat + k < 0x200000000 + m.stack.size) ∨ (0x400000000 ≤ a.toNat + k ∧ a.toNat + k < 0x400000000 + (inputOf_ m).size) ∨
      (0x300000000 ≤ a.toNat + k ∧ a.toNat + k < 0x300000000 + m.heap.size) ∨ a.toNat + k < m.rodata.size := fun k hk => by
    have := r k hk
    simp only [memOf, inStack, inInput, inHeap, inRo] at this
    rw [add_small (by omega)] at this
    exact this
  obtain ⟨hi, lo⟩ := low_part a
  have p0 := pt 0 pos
  rw [Nat.add_zero] at p0
  rcases p0 with h | h | h | h
  · have fit : a.toNat + n ≤ 0x200000000 + m.stack.size := Classical.byContradiction fun no => by
      have := pt (0x200000000 + m.stack.size - a.toNat) (by omega); omega
    have t := fun wr => translate_stack c m wr (vaddr := a) (n := n) (o := a.toNat - 0x200000000) l.gaps (by rw [hi]; omega) (by rw [lo]; omega) (by omega)
    exact ⟨_, t false, nofun, by simp only [baseOf]; omega, rfl, fun _ => t true⟩
  · have fit : a.toNat + n ≤ 0x400000000 + (inputOf_ m).size := Classical.byContradiction fun no => by
      have := pt (0x400000000 + (inputOf_ m).size - a.toNat) (by omega); omega
    have e4 : (a >>> 32).toNat = 4 := by rw [hi]; omega
    have eo : (a &&& 0xffffffff).toNat = a.toNat - 0x400000000 := by rw [lo]; omega
    have g : m.input[0]? = some { vaddrOffset := 0, data := inputOf_ m, addressSpaceReserved := (inputOf_ m).size, writable := true } := by rw [o.region]; rfl
    have t : ∀ wr, m.translate c a n wr = some ⟨.input 0, a.toNat - 0x400000000⟩ := fun wr => by
      unfold Svm.Memory.translate
      simp only [e4, eo, inputIdx_one o, g, Nat.sub_zero, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      rw [ite_eq_right (by omega)]
    refine ⟨_, t false, nofun, by simp only [baseOf]; omega, ?_, fun _ => t true⟩
    simp only [Svm.Memory.hostAddr, g]
    exact Nat.zero_add _
  · have fit : a.toNat + n ≤ 0x300000000 + m.heap.size := Classical.byContradiction fun no => by
      have := pt (0x300000000 + m.heap.size - a.toNat) (by omega); omega
    have t := fun wr => translate_heap c m wr (vaddr := a) (n := n) (o := a.toNat - 0x300000000) (by rw [hi]; omega) (by rw [lo]; omega) (by omega)
    exact ⟨_, t false, nofun, by simp only [baseOf]; omega, rfl, fun _ => t true⟩
  · have fit : a.toNat + n ≤ m.rodata.size := Classical.byContradiction fun no => by
      have := pt (m.rodata.size - a.toNat) (by omega); omega
    have t := translate_rodata c m (vaddr := a) (n := n) (o := a.toNat) (by rw [hi, l.ro]; show _ = 0; omega) (by rw [lo]; omega) (by omega)
    exact ⟨_, t, nofun, by simp only [baseOf]; omega, rfl, fun h => by omega⟩

theorem store_high {g g' : Sbpf.GuestMem} (F : Flat g) {a v : UInt64} (h : g.store .b1 a v = some g') : 2 ^ 32 ≤ a.toNat := Classical.byContradiction fun no => by
  unfold Sbpf.GuestMem.store at h
  simp only [offsetOf_eq, F.stack, F.heap, F.input, F.ext, UInt64.reduceToNat] at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
  simp at h

/-- What was written had a place to go. -/
theorem wrote_there (o : One m) (l : Lower c) {a : UInt64} {b : List UInt8} {n : Nat} {g' : Sbpf.GuestMem} (h : write b a (guest m) = some g') (e : b.length = n) (pos : 0 < n) :
    ∃ q, m.translate c a n true = some q ∧ q.region ≠ .unmapped ∧ a.toNat = baseOf q.region + q.off ∧ m.hostAddr q = q.off := by
  subst e
  obtain ⟨h, s⟩ := write_fill h
  have r := (fill_ok b (guest_flat o) s h).2.1
  rw [UInt64.ofNat_toNat] at r
  obtain ⟨q, -, u, e, host, t⟩ := whole_there o l r pos
  refine ⟨q, t ?_, u, e, host⟩
  cases b with
  | nil => cases pos
  | cons x b =>
    obtain ⟨k, h1, -⟩ := Option.bind_eq_some_iff.1 h
    have := store_high (guest_flat o) h1
    rwa [UInt64.ofNat_toNat] at this

theorem base_even (r : Svm.RegionId) : baseOf r % 8 = 0 := by cases r <;> simp only [baseOf]
end

/-! ## Reads and loops that go through -/

section
variable {σ : SysState}

theorem spent_mem (τ : SysState) (c : Nat) : (withCu τ c).vm.mem = τ.vm.mem := rfl
theorem spent_cfg (τ : SysState) (c : Nat) : (withCu τ c).memCfg = τ.memCfg := rfl

theorem ld_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a : UInt64} {al n : Nat} (r : Readable (guest σ.vm.mem) a n) (pos : 0 < n) (h1 : al = 1) : ∃ q, Ret (Svm.Sys.ld a.toNat al n) σ q σ := by
  subst h1
  obtain ⟨q, t, u, -, -, -⟩ := whole_there o l r pos
  have := readable_low (guest_flat o) r pos
  exact ⟨q, Ret.ld (by unfold Svm.Sys.longMax; omega) (by rw [UInt64.ofNat_toNat]; exact t) u fun _ => Nat.mod_one _⟩

/-- A slice that can be read, and is aligned where that is asked. -/
theorem slice_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {a : UInt64} {al n : Nat} (r : Readable (guest σ.vm.mem) a n) (h : n ≠ 0 → al = 1 ∨ al = 8 ∧ a.toNat % 8 = 0) : ∃ q, Ret (Svm.Sys.sliceLd a.toNat al n) σ q σ := by
  by_cases z : n = 0
  · subst z; exact ⟨_, Ret.sliceLd_zero σ⟩
  · obtain ⟨q, t, u, e, host, -⟩ := whole_there o l r (by omega)
    have := readable_low (guest_flat o) r (by omega)
    refine ⟨_, Ret.sliceLd (l := q) (by unfold Svm.Sys.longMax; omega) z (by rw [UInt64.ofNat_toNat]; exact t) u fun _ => ?_⟩
    rw [host]
    have := base_even q.region
    rcases h z with rfl | ⟨rfl, h⟩
    · exact Nat.mod_one _
    · omega

theorem slices_read {g : Sbpf.GuestMem} (F : Flat g) {p : UInt64} : ∀ (n i : Nat) (ys : List (UInt64 × UInt64)), slicesAt g p i n = some ys → ∀ k, 16 * i ≤ k → k < 16 * (i + n) → (memOf g).rd (p + .ofNat k)
  | 0, i, _, _, k, h1, h2 => by omega
  | n + 1, i, ys, h, k, h1, h2 => by
    simp only [slicesAt] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, hz, -⟩ := Option.map_eq_some_iff.1 h
    by_cases c : k < 16 * i + 16
    · by_cases d : k < 16 * i + 8
      · have := (load_some F ha).1 (k - 16 * i) (by simp only [size]; omega)
        rwa [UInt64.add_assoc, ofNat_add, show 16 * i + (k - 16 * i) = k by omega] at this
      · have := (load_some F hb).1 (k - (16 * i + 8)) (by simp only [size]; omega)
        rwa [UInt64.add_assoc, ofNat_add, show 16 * i + 8 + (k - (16 * i + 8)) = k by omega] at this
    · exact slices_read F n (i + 1) zs hz k (by omega) (by omega)

theorem descs_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n : UInt64} {mc : Option (Nat × Svm.SyscallErr)} {ys : List (UInt64 × UInt64)} (hy : slicesAt (guest σ.vm.mem) p 0 n.toNat = some ys)
    (few : n.toNat ≤ 20000) (lim : ∀ k e, mc = some (k, e) → n.toNat ≤ k) (al : n ≠ 0 → p.toNat % 8 = 0) : ∃ ds, Ret (Svm.Sys.readSliceDescs p.toNat n.toNat mc) σ ds σ ∧ ds.toList = ys.map desc := by
  have k : Svm.Sys.satMul n.toNat Svm.Sys.SliceDesc.size = n.toNat * 16 := by unfold Svm.Sys.satMul Svm.Sys.SliceDesc.size Svm.Bytes.u64Max; omega
  have r : Readable (guest σ.vm.mem) p (n.toNat * 16) := fun j hj => slices_read (guest_flat o) n.toNat 0 ys hy j (by omega) (by omega)
  obtain ⟨q, hq⟩ := slice_goes o l (al := 8) r fun z => .inr ⟨rfl, al fun e => z (by rw [e]; rfl)⟩
  obtain ⟨-, -, -, rd⟩ := slice_at o l hq
  have done : ∃ ds, Ret (Svm.Sys.readSliceDescs p.toNat n.toNat mc) σ ds σ := by
    unfold Svm.Sys.readSliceDescs
    rw [k]
    rcases mc with _ | ⟨lm, e⟩
    · exact ⟨_, Ret.bind hq (Ret.bind (show Ret _ σ _ σ from rd σ rfl) (Ret.pure _ _))⟩
    · exact ⟨_, Ret.bind hq (Ret.ite_neg (by have := lim lm e rfl; omega) (Ret.bind (show Ret _ σ _ σ from rd σ rfl) (Ret.pure _ _)))⟩
  obtain ⟨ds, h⟩ := done
  obtain ⟨-, zs, hz, e⟩ := descs_at o l h
  cases hy.symm.trans hz
  exact ⟨ds, h, e⟩

/-- **A loop over slices goes through** where each round does, and spends what the rounds spend. -/
theorem rounds {γ δ β : Type} (f : γ → δ) (cost : γ → Nat) (F : δ → β → SysM (ForInStep β)) (m : Svm.Memory) (c : Svm.MemCfg) :
    ∀ (l : List γ) (b : β) (τ : SysState), τ.vm.mem = m → τ.memCfg = c → (∀ y ∈ l, ∀ (b : β) (τ : SysState), τ.vm.mem = m → τ.memCfg = c → cost y ≤ τ.vm.cu → ∃ b', Ret (F (f y) b) τ (.yield b') (withCu τ (cost y))) →
      (l.map cost).sum ≤ τ.vm.cu → ∃ r, Ret (forIn (l.map f) b F) τ r (withCu τ (l.map cost).sum)
  | [], b, τ, _, _, _, _ => ⟨b, by rw [List.map_nil, List.map_nil, List.sum_nil, withCu_zero]; exact Ret.pure _ _⟩
  | y :: l, b, τ, hm, hc, hF, u => by
    rw [List.map_cons, List.sum_cons] at u
    obtain ⟨b', h1⟩ := hF y (List.mem_cons_self) b τ hm hc (by omega)
    obtain ⟨r, h2⟩ := rounds f cost F m c l b' (withCu τ (cost y)) hm hc (fun z hz => hF z (List.mem_cons_of_mem _ hz)) (by show _ ≤ τ.vm.cu - _; omega)
    refine ⟨r, ?_⟩
    rw [List.map_cons, List.forIn_cons, List.map_cons, List.sum_cons, ← withCu_add]
    exact Ret.bind h1 h2

/-! ## The functions -/

/-- One step that goes through, before others that do. -/
theorem goes_bind {α β : Type} {x : SysM α} {f : α → SysM β} {σ₁ : SysState} {a : α} {b : β} {P : SysState → Prop} (h : Ret x σ a σ₁) (h' : ∃ σ', Ret (f a) σ₁ b σ' ∧ P σ') : ∃ σ', Ret (x >>= f) σ b σ' ∧ P σ' := by
  obtain ⟨σ', h', p⟩ := h'; exact ⟨σ', Ret.bind h h', p⟩

theorem keccak_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n out r : UInt64} {v w : Nat} {g' : Sbpf.GuestMem} (h : doKeccak [p, n, out] (guest σ.vm.mem) = some (r, g')) (lim : withinKeccak [p, n, out] (guest σ.vm.mem))
    (u : costKeccak [p, n, out] (guest σ.vm.mem) ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.keccak256 p.toNat n.toNat out.toNat v w) σ () σ' ∧ σ'.vm.cu + costKeccak [p, n, out] (guest σ.vm.mem) = σ.vm.cu := by
  obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨few, al, by_⟩ := lim
  have e : told (guest σ.vm.mem) p n = ys := by unfold told; rw [hy]; rfl
  simp only [costKeccak, e] at u ⊢
  rw [e] at by_
  obtain ⟨k, t, un, -, -⟩ := wrote_there o l (wrote h).2 (digestB_length _) (by decide)
  obtain ⟨ds, hd, dl⟩ := descs_goes (σ := withCu σ 85) o l (mc := none) hy few (fun _ _ h => by cases h) al
  have loop := fun hF => rounds desc (fun y => max 10 (y.2.toNat / 2)) (fun (d : Svm.Sys.SliceDesc) (msg : ByteArray) => do
        let l ← Svm.Sys.sliceLd d.vaddr 1 d.len
        Svm.Sys.charge (max Svm.Sys.memOpBaseCost (Svm.Sys.satMul Svm.Sys.hashByteCost (d.len / 2)))
        let x ← Svm.Sys.readSlice l d.len
        Pure.pure (ForInStep.yield (msg ++ x))) σ.vm.mem σ.memCfg ys ByteArray.empty (withCu σ 85) rfl rfl hF (by show _ ≤ σ.vm.cu - 85; omega)
  obtain ⟨msg, hl⟩ := loop fun y hy b τ hm hc hu => by
    obtain ⟨q, hq⟩ := slice_goes (σ := τ) (by rw [hm]; exact o) (by rw [hc]; exact l) (al := 1) (by rw [hm]; exact by_ y hy) fun _ => .inl rfl
    obtain ⟨-, -, -, rd⟩ := slice_at (σ := τ) (by rw [hm]; exact o) (by rw [hc]; exact l) hq
    have co : max Svm.Sys.memOpBaseCost (Svm.Sys.satMul Svm.Sys.hashByteCost ((desc y).len / 2)) = max 10 (y.2.toNat / 2) := by
      have := y.2.toNat_lt
      rw [satMul_one _ (by show y.2.toNat / 2 ≤ Svm.Bytes.u64Max; unfold Svm.Bytes.u64Max; omega)]; rfl
    refine ⟨_, Ret.bind hq (Ret.bind (by rw [co]; exact Ret.charge hu) (Ret.bind (show Ret _ (withCu τ _) _ (withCu τ _) from rd _ rfl) (Ret.pure _ _)))⟩
  replace hl := (show Ret (forIn ds _ _) _ _ _ by rw [← Array.forIn_toList, dl]; exact hl)
  unfold Svm.Sys.keccak256 Svm.Sys.hashSyscall
  rw [ite_eq_right (show ¬ n.toNat > Svm.Sys.hashMaxSlices by unfold Svm.Sys.hashMaxSlices; omega)]
  exact goes_bind (Ret.charge (by unfold Svm.Sys.hashBaseCost; omega)) (goes_bind (Ret.translateMut_slice (l := k) (by decide) (by decide) (by rw [UInt64.ofNat_toNat]; exact t) un)
    (goes_bind hd (goes_bind hl (goes_bind (Ret.writeBytes _ _ _) ⟨_, Ret.setR0 _ _, by show σ.vm.cu - 85 - _ + _ = _; omega⟩))))

theorem inputs_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n q : UInt64} {ys : List (UInt64 × UInt64)} (hy : slicesAt (guest σ.vm.mem) p 0 n.toNat = some ys) (lim : Seeded (guest σ.vm.mem) p n) (r : Readable (guest σ.vm.mem) q 32) :
    Ret (Svm.Sys.translatePdaInputs p.toNat n.toNat q.toNat) σ (((bytesOf (guest σ.vm.mem) ys).map ba).toArray, ba (dgB (dgOf (guest σ.vm.mem) q))) σ := by
  have e : told (guest σ.vm.mem) p n = ys := by unfold told; rw [hy]; rfl
  obtain ⟨⟨al, by_⟩, few, short⟩ := lim
  rw [e] at by_ short
  obtain ⟨ds, hd, dl⟩ := descs_goes o l (mc := some (Svm.pdaSeedsMax, .syscall)) hy (by omega) (fun k e h => by cases h; exact few) al
  have zero : (ys.map fun _ => 0).sum = 0 := by clear hy hd dl by_ short e; induction ys with | nil => rfl | cons _ _ ih => simpa using ih
  obtain ⟨seeds, hl⟩ := rounds desc (fun _ => 0) seedStep σ.vm.mem σ.memCfg ys #[] σ rfl rfl (fun y hy b τ hm hc _ => by
    obtain ⟨k, hk⟩ := slice_goes (σ := τ) (by rw [hm]; exact o) (by rw [hc]; exact l) (al := 1) (by rw [hm]; exact by_ y hy) fun _ => .inl rfl
    obtain ⟨-, -, -, rd⟩ := slice_at (σ := τ) (by rw [hm]; exact o) (by rw [hc]; exact l) hk
    rw [withCu_zero]
    unfold seedStep
    exact ⟨_, Ret.ite_neg (by have := short y hy; unfold Svm.pdaSeedMemMax; show ¬ y.2.toNat > 32; omega) (Ret.bind (show Ret (Svm.Sys.readDescBytes _) τ _ τ from Ret.bind hk (show Ret _ τ _ τ from rd _ rfl)) (Ret.pure _ _))⟩) (by rw [zero]; omega)
  rw [zero, withCu_zero] at hl
  obtain ⟨k, hk⟩ := ld_goes o l (al := 1) r (by decide) rfl
  have done : ∃ x, Ret (Svm.Sys.translatePdaInputs p.toNat n.toNat q.toNat) σ x σ := by
    replace hl := (show Ret (forIn ds _ _) _ _ _ by rw [← Array.forIn_toList, dl]; exact hl)
    unfold Svm.Sys.translatePdaInputs
    exact ⟨_, Ret.bind hd (Ret.bind hl (Ret.bind hk (Ret.bind (Ret.readBytes _ _ _) (Ret.pure _ _))))⟩
  obtain ⟨x, h⟩ := done
  obtain ⟨-, zs, hz, -, rfl⟩ := inputs_at o l h
  cases hy.symm.trans hz
  exact h

theorem create_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n q out r : UInt64} {v : Nat} {g' : Sbpf.GuestMem} (h : doCreate [p, n, q, out] (guest σ.vm.mem) = some (r, g')) (lim : Seeded (guest σ.vm.mem) p n)
    (u : 1500 ≤ σ.vm.cu) : ∃ σ', Ret (Svm.Sys.createProgramAddress p.toNat n.toNat q.toNat out.toNat v) σ () σ' ∧ σ'.vm.cu + 1500 = σ.vm.cu := by
  obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i rq
    have hi := (fun c => inputs_goes (σ := withCu σ c) o l hy lim rq) 1500
    unfold Svm.Sys.createProgramAddress
    cases hd : Svm.derivePda (ba (dgB (dgOf (guest σ.vm.mem) q))) ((bytesOf (guest σ.vm.mem) ys).map ba).toArray none with
    | none =>
      refine goes_bind (Ret.charge u) (goes_bind hi ?_)
      dsimp only [withCu]
      rw [hd]; exact ⟨_, Ret.setR0 _ _, by show σ.vm.cu - 1500 + 1500 = _; omega⟩
    | some x =>
      have hs : derive (dgOf (guest σ.vm.mem) q) (ys.map fun y => Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat) = some (dg4 (wordAt x)) := derive_some hd
      rw [hs] at h
      obtain ⟨k, t, un, -, -⟩ := wrote_there o l (wrote h).2 (dgB_length _) (by decide)
      refine goes_bind (Ret.charge u) (goes_bind hi ?_)
      dsimp only [withCu]
      rw [hd]
      exact goes_bind (Ret.translateMut_slice (l := k) (by decide) (by decide) (by rw [UInt64.ofNat_toNat]; exact t) un) (goes_bind (Ret.writeBytes _ _ _) ⟨_, Ret.setR0 _ _, by show σ.vm.cu - 1500 + 1500 = _; omega⟩)
  · cases h

/-- The search in which nothing is found, with the number of its rounds kept apart. -/
theorem none_goes {F : Nat → Option Unit × Unit → SysM (ForInStep (Option Unit × Unit))} {M : Nat → Prop} (hmiss : ∀ i (st : SysState), M i → 1500 ≤ st.vm.cu → Ret (F i (none, ())) st (.yield (none, ())) (withCu st 1500)) {n k : Nat} (e : k = n) (st : SysState)
    (h : ∀ i, i < k → M i) (u : 1500 * k ≤ st.vm.cu) : Ret (forIn (List.range' 0 n) (none, ()) F) st (none, ()) (withCu st (1500 * k)) := by
  subst e; exact Ret.findLoop_none hmiss k 0 st (fun i _ h2 => h i (by omega)) u

theorem find_goes (o : One σ.vm.mem) (l : Lower σ.memCfg) {p n q out bump r : UInt64} {g' : Sbpf.GuestMem} (h : doFind [p, n, q, out, bump] (guest σ.vm.mem) = some (r, g')) (lim : withinFind [p, n, q, out, bump] (guest σ.vm.mem))
    (u : costFind [p, n, q, out, bump] (guest σ.vm.mem) ≤ σ.vm.cu) :
    ∃ σ', Ret (Svm.Sys.tryFindProgramAddress p.toNat n.toNat q.toNat out.toNat bump.toNat) σ () σ' ∧ σ'.vm.cu + costFind [p, n, q, out, bump] (guest σ.vm.mem) = σ.vm.cu := by
  obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.1 h
  have e : told (guest σ.vm.mem) p n = ys := by unfold told; rw [hy]; rfl
  obtain ⟨lim, apart⟩ := lim
  simp only [costFind, e] at u ⊢
  rw [e] at apart
  split at h
  · rename_i rq
    have hi := (fun c => inputs_goes (σ := withCu σ c) o l hy lim rq) 1500
    have hi : Ret (Svm.Sys.translatePdaInputs p.toNat n.toNat q.toNat) (withCu σ 1500) (((bytesOf (guest σ.vm.mem) ys).map ba).toArray, ba (dgB (dgOf (guest σ.vm.mem) q))) (withCu σ 1500) := hi
    generalize hI : dgOf (guest σ.vm.mem) q = I at *
    have hS : (ys.map fun y => Vault.bytesAt (guest σ.vm.mem) y.1 y.2.toNat) = bytesOf (guest σ.vm.mem) ys := rfl
    rw [hS] at h
    generalize bytesOf (guest σ.vm.mem) ys = seeds at *
    let hit : Nat → Bool := fun i => (derive I (seeds ++ [[.ofNat (255 - i)]])).isSome
    have hk : misses I seeds = (List.range 255).findIdx hit := rfl
    generalize misses I seeds = k at *
    have none_of : ∀ i, hit i = false → Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray (some (.ofNat (255 - i))) = none := fun i hi => by
      simp only [hit, derive_bump, Option.isSome_map, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hi; exact hi
    have before : ∀ i, i < k → hit i = false := fun i hi => by
      have hi' : i < (List.range 255).findIdx hit := hk ▸ hi
      have := List.not_of_lt_findIdx hi'
      simpa using this
    unfold Svm.Sys.tryFindProgramAddress
    by_cases c : k < 255
    · have at_ : hit k = true := by
        have lt : (List.range 255).findIdx hit < (List.range 255).length := by rw [← hk]; simpa using c
        have := List.findIdx_getElem (w := lt)
        rw [List.getElem_range] at this
        rwa [hk]
      obtain ⟨a, ha⟩ : ∃ a, Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray (some (.ofNat (255 - k))) = some a := by
        simp only [hit, derive_bump, Option.isSome_map] at at_; exact Option.isSome_iff_exists.1 at_
      have found : (search I seeds).isSome := by
        cases hs : search I seeds with
        | some _ => rfl
        | none =>
          have := List.findSome?_eq_none_iff.1 hs k (List.mem_range.2 c)
          simp only [hit] at at_
          rw [Option.map_eq_none_iff.1 this] at at_; cases at_
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 found
      rw [hx] at h
      dsimp only at h
      obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨m, w1, w2⟩ := Option.bind_eq_some_iff.1 h
      have F := guest_flat o
      obtain ⟨lo, to, uo, eo, -⟩ := wrote_there o l w1 (dgB_length _) (by decide)
      have K := (write_ok F w1).1
      have rb : Readable (guest σ.vm.mem) bump 1 := by
        obtain ⟨w, s⟩ := write_fill w2
        have := (fill_ok [x.2] K.flat s w).2.1
        rw [UInt64.ofNat_toNat] at this
        intro j hj; rw [← K.rd]; exact this j hj
      have hb : 2 ^ 32 ≤ bump.toNat := by
        obtain ⟨_, h1, -⟩ := Option.bind_eq_some_iff.1 (write_fill w2).1
        have := store_high K.flat h1
        rwa [UInt64.ofNat_toNat] at this
      obtain ⟨lb, -, ub, eb, -, tb⟩ := whole_there o l rb (by decide)
      have ap : ¬ (lo.region = lb.region ∧ Svm.Sys.overlaps lo.off 32 lb.off 1 = true) := by
        rintro ⟨e, h⟩
        have := apart found
        rw [e] at eo
        simp only [Svm.Sys.overlaps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      refine goes_bind (Ret.charge (by unfold Svm.Sys.createProgramAddressUnits; omega)) (goes_bind hi ?_)
      dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range', range255_size, range255_step]
      have hm : ∀ (i : Nat) (st : SysState), Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray (some (.ofNat (255 - i))) = none → 1500 ≤ st.vm.cu → Ret (Svm.Sys.charge Svm.Sys.createProgramAddressUnits >>= fun _ =>
          (Pure.pure (ForInStep.yield (none, ())) : SysM (ForInStep (Option Unit × Unit)))) st (.yield (none, ())) (withCu st 1500) := fun i st _ hcs => Ret.bind (Ret.charge hcs) (Ret.pure _ _)
      have places : ∀ τ : SysState, τ.vm.mem = σ.vm.mem → τ.memCfg = σ.memCfg → Ret (Svm.Sys.translateMut [{ vaddr := bump.toNat, align := 1, sz := 1, isSlice := false }, { vaddr := out.toNat, align := 1, sz := 32, isSlice := true }]) τ [some lb, some lo] τ :=
        fun τ hm hc => Ret.translateMut_bumpOut (by rw [UInt64.ofNat_toNat, hm, hc]; exact tb hb) ub (by rw [UInt64.ofNat_toNat, hm, hc]; exact to) uo ap
      refine goes_bind (Ret.findLoop_some (M := fun i => Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray (some (.ofNat (255 - i))) = none) (fun i st h hcs => by simp only [h]; exact hm i st h hcs) (k := k)
        (st0 := withCu (withCu σ 1500) (1500 * k)) (stH := withR0 (withMem (withMem (withCu (withCu σ 1500) (1500 * k)) _) _) 0) 255 0 (withCu σ 1500) (Nat.zero_le _) (by omega) (fun i _ h2 => none_of i (before i h2)) (by show 1500 * (k - 0) ≤ σ.vm.cu - 1500; omega) (by rw [Nat.sub_zero])
        (by
          simp only [ha]
          exact Ret.bind (places (withCu (withCu σ 1500) (1500 * k)) (by rw [spent_mem, spent_mem]) (by rw [spent_cfg, spent_cfg]))
            (Ret.bind (Ret.writeBytes _ _ _) (Ret.bind (Ret.writeBytes _ _ _) (Ret.bind (Ret.setR0 _ _) (Ret.pure _ _)))))) ⟨_, Ret.pure _ _, by show σ.vm.cu - 1500 - 1500 * k + (1500 + 1500 * k) = _; omega⟩
    · have top : k ≤ 255 := by
        have := List.findIdx_le_length (p := hit) (xs := List.range 255)
        rw [← hk, List.length_range] at this; exact this
      have all : k = 255 := by omega
      refine goes_bind (Ret.charge (by unfold Svm.Sys.createProgramAddressUnits; omega)) (goes_bind hi ?_)
      dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range', range255_size, range255_step]
      exact goes_bind (none_goes (M := fun i => Svm.derivePda (ba (dgB I)) (seeds.map ba).toArray (some (.ofNat (255 - i))) = none) (fun i st h hcs => by simp only [h]; exact Ret.bind (Ret.charge hcs) (Ret.pure _ _)) all (withCu σ 1500)
        (fun i h2 => none_of i (before i h2)) (by show _ ≤ σ.vm.cu - 1500; omega)) ⟨_, Ret.setR0 _ _, by show σ.vm.cu - 1500 - 1500 * k + (1500 + 1500 * k) = _; omega⟩
  · cases h
end

#assert_std_axioms keccak_goes create_goes find_goes
end SolanaLift.Ran
