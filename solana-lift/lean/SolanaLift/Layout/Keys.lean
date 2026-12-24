-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Sim
import SolanaLift.Refine.PdaKeys
import Svm.Proof.Lib.Sysvars
import Svm.Spec.Syscall.Table

/-!
# Each syscall over the one buffer and over regions

`Alike sc`: from related states the syscall does the same under both layouts, or strays. Shown here of those that invoke no program: logs, memory, hashes, program addresses, sysvars, return data, the
allocator and the instructions before.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys
open Cpi (exec)

set_option autoImplicit false

def Alike (sc : Syscall) : Prop := ∀ (P : Plan) (a b c d e : Nat) (s t : SysState), Sim P s t (sc a b c d e) (sc a b c d e) Eqv

namespace Alike
open Sim

theorem abort : Alike Sys.abort := fun _ _ _ _ _ _ _ _ => fail _

theorem string {P : Plan} {s t : SysState} (va n : Nat) : Sim P s t (Sys.translateString va n) (Sys.translateString va n) Eqv := by
  unfold Sys.translateString
  refine bind (sliceLd _ _ _ ⟨8, rfl⟩) fun a b _ _ _ g => then_ (readSlice g) fun x _ _ _ => ?_
  exact Sim.ite (fun _ => fail_bind _ _ _) fun _ => same _

theorem panic : Alike Sys.panic := fun _ _ _ _ _ _ _ _ => then_ (charge _) fun _ _ _ _ => then_ (string _ _) fun _ _ _ _ => fail _
theorem log : Alike Sys.log := fun _ _ _ _ _ _ _ _ => then_ (charge _) fun _ _ _ _ => then_ (string _ _) fun _ _ _ _ => setR0 _
theorem log64 : Alike Sys.log64 := fun _ _ _ _ _ _ _ _ => then_ (charge _) fun _ _ _ _ => setR0 _
theorem logComputeUnits : Alike Sys.logComputeUnits := fun _ _ _ _ _ _ _ _ => then_ (charge _) fun _ _ _ _ => setR0 _
theorem logPubkey : Alike Sys.logPubkey := fun _ _ _ _ _ _ _ _ => then_ (charge _) fun _ _ _ _ => bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ _ => setR0 _

theorem logData : Alike Sys.logData := fun P a b c d e s t => by
  unfold Sys.logData
  refine then_ (charge _) fun _ _ _ _ => then_ (readSliceDescs _ _ _) fun ds _ _ _ => then_ (charge _) fun _ _ _ _ => ?_
  refine then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => then_ (charge _) fun _ _ _ _ => same _) fun _ _ _ _ => ?_
  exact then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => bind (sliceLd _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ _ => same _) fun _ _ _ _ => setR0 _

theorem allocFree : Alike Sys.allocFree := fun P sz fr c d e s t => by
  unfold Sys.allocFree
  refine then_ checkAlign fun al _ _ _ => Sim.ite (fun _ => setR0 _) fun _ => get_ fun r => ?_
  rw [r.ctx.heapSz, r.mem.heap]
  refine Sim.ite (fun _ => setR0 _) fun _ => bind (R := Eqv) ?_ fun _ _ _ _ _ _ => setR0 _
  exact change rfl rfl fun r => ⟨{ r with ctx := { r.ctx with heapSz := rfl } }, { Step.refl _ _ with sctx := ⟨_, _, rfl⟩, tctx := ⟨_, _, rfl⟩ }, rfl⟩

/-! ## Memory -/

theorem moveCore {P : Plan} {s t : SysState} (dst src n : Nat) : Sim P s t (Sys.memmoveCore dst src n) (Sys.memmoveCore dst src n) Eqv := by
  unfold Sys.memmoveCore
  refine Sim.ite (fun _ => same _) fun n0 => mut1 _ _ _ _ ⟨8, rfl⟩ (fun h => by cases h) fun a b s1 t1 _ g => ?_
  dsimp only
  refine bind (ld _ _ _ ⟨8, rfl⟩) fun u v s2 t2 st h => ?_
  obtain ⟨rfl, h, -⟩ := h
  refine bind (R := fun x y t' => x = y ∧ x.size ≤ n) ?_ fun x y s3 t3 st' k => ?_
  · exact change rfl rfl fun r => ⟨r, .refl _ _, r.mem.read h.fits, by simp only [ByteArray.size_extract]; omega⟩
  · obtain ⟨rfl, k⟩ := k
    exact writeSlice ((st.trans st').ato g) _ k

theorem memmove : Alike Sys.memmove := fun _ _ _ _ _ _ _ _ => then_ (chargeMemOp _) fun _ _ _ _ => then_ (setR0 _) fun _ _ _ _ => moveCore _ _ _
theorem memcpy : Alike Sys.memcpy := fun _ _ _ _ _ _ _ _ => then_ (chargeMemOp _) fun _ _ _ _ => then_ (setR0 _) fun _ _ _ _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => moveCore _ _ _

theorem memset : Alike Sys.memset := fun P dst c n d e s t => by
  unfold Sys.memset
  refine then_ (setR0 _) fun _ _ _ _ => then_ (chargeMemOp _) fun _ _ _ _ => Sim.ite (fun _ => same _) fun n0 => mut1 _ _ _ _ ⟨8, rfl⟩ (fun h => by cases h) fun a b s1 t1 _ g => ?_
  exact writeSlice g _ (by simp [Bytes.size_mk])

/-- The difference that `sol_memcmp_` says is that of the bytes, also where both are the same place. -/
theorem diff_same {a b a' b' : Option Loc} {M : Int} (h : a = b → M = 0) (h' : a' = b' → M = 0) : (if a = b then (0 : Int) else M) = if a' = b' then 0 else M := by
  split <;> split
  · rfl
  · exact (h ‹_›).symm
  · exact h' ‹_›
  · rfl

theorem no_diff {x y : ByteArray} (n : Nat) (h : x = y) :
    (match (List.range n).find? fun i => decide (x.get! i ≠ y.get! i) with | some i => ((x.get! i).toNat : Int) - ((y.get! i).toNat : Int) | none => 0) = 0 := by
  have : (List.range n).find? (fun i => decide (y.get! i ≠ y.get! i)) = none := by simp
  rw [h, this]

theorem le_size (n v : Nat) : (Bytes.le n v).size = n := by simp [Bytes.le, Path.zeros_size]

/-- The bytes of a slice. -/
def slice (m : Memory) (l : Option Loc) (n : Nat) : ByteArray := match l with | some l => (m.bytes l.region).extract l.off (l.off + n) | none => ByteArray.empty

theorem exec_slices {α : Type} (a b : Option Loc) (n : Nat) (s : SysState) (k : ByteArray → ByteArray → SysM α) :
    exec (Sys.readSlice a n >>= fun x => Sys.readSlice b n >>= k x) s = exec (k (slice s.vm.mem a n) (slice s.vm.mem b n)) s := by
  have one : ∀ (a : Option Loc), exec (Sys.readSlice a n) s = (.ok (slice s.vm.mem a n), s) := fun a => by cases a <;> rfl
  rw [Cpi.Sim.run_bind, one]
  dsimp only
  rw [Cpi.Sim.run_bind, one]

theorem slice_same {P : Plan} {s t : SysState} (r : Rel P s t) {w : Bool} {n : Nat} {a b : Option Loc} (g : AtO P w n a b t) : slice s.vm.mem a n = slice t.vm.mem b n := by
  obtain ⟨rfl, -, -, g⟩ := g
  cases b with
  | none => rfl
  | some l => exact r.mem.read (g l rfl).2.fits

theorem memcmp : Alike Sys.memcmp := fun P m0 m1 n out e s t => by
  unfold Sys.memcmp
  refine then_ (setR0 _) fun _ _ _ _ => then_ (chargeMemOp _) fun _ _ _ _ => ?_
  refine bind (sliceLd _ _ _ ⟨8, rfl⟩) fun a b s1 t1 st1 g => bind (sliceLd _ _ _ ⟨8, rfl⟩) fun a' b' s2 t2 st2 g' => ?_
  refine mut1 _ _ _ _ ⟨2, rfl⟩ (fun _ => by decide) fun u v s3 t3 st3 o => ?_
  obtain ⟨rfl, o1, -, o2⟩ := o
  cases v with
  | none => exact absurd (o1 rfl) (by decide)
  | some v =>
    dsimp only [Option.map_some]
    have g := (st2.trans st3).ato g
    have g' := st3.ato g'
    refine using_ fun r => ?_
    have x1 := slice_same r g
    have x2 := slice_same r g'
    refine Sim.of_exec (exec_slices _ _ _ _ _) (exec_slices _ _ _ _ _) ?_
    rw [x1, x2, diff_same (a' := b) (b' := b') ?_ ?_]
    · exact writeBytes (o2 v rfl).2 _ (Nat.le_of_eq (le_size _ _))
    · intro h; exact no_diff n (by rw [← x1, ← x2, h])
    · intro h; exact no_diff n (by rw [h])

/-! ## Hashes and program addresses -/

theorem hash {h : ByteArray → ByteArray} {out : Nat} (hs : ∀ m, (h m).size = out) : Alike (Sys.hashSyscall h out) := fun P va n res d e s t => by
  unfold Sys.hashSyscall
  refine Sim.ite (fun _ => fail_bind _ _ _) fun _ => then_ (charge _) fun _ _ _ _ => mut1 _ _ _ _ ⟨8, rfl⟩ (fun h => by cases h) fun a b s1 t1 _ g => ?_
  dsimp only
  refine then_ (readSliceDescs _ _ _) fun ds s2 t2 st2 => then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => ?_) fun m s3 t3 st3 => ?_
  · exact bind (sliceLd _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => then_ (charge _) fun _ _ _ st => then_ (readSlice (st.ato g)) fun _ _ _ _ => same _
  · exact then_ (writeSlice ((st2.trans st3).ato g) _ (Nat.le_of_eq (hs _))) fun _ _ _ _ => setR0 _

theorem push_size {α : Type} (g : α → UInt8) : ∀ (l : List α) (out : ByteArray), (l.foldl (fun o a => o.push (g a)) out).size = out.size + l.length
  | [], _ => rfl
  | a :: l, out => by rw [List.foldl_cons, push_size g l]; simp only [ByteArray.size_push, List.length_cons]; omega

theorem pushes_size {α : Type} (n : Nat) (g : α → Nat → UInt8) : ∀ (l : List α) (out : ByteArray), (l.foldl (fun b x => (List.range' 0 n).foldl (fun b a => b.push (g x a)) b) out).size = out.size + n * l.length
  | [], _ => rfl
  | a :: l, out => by rw [List.foldl_cons, pushes_size n g l, push_size]; simp only [List.length_range', List.length_cons, Nat.mul_add]; omega

theorem kept_size {α β : Type} {n : Nat} (f : Array β → α → Array β) (hf : ∀ s a, (f s a).size = n) : ∀ (l : List α) (s : Array β), s.size = n → (l.foldl f s).size = n
  | [], _, h => h
  | a :: l, s, _ => kept_size f hf l _ (hf s a)

theorem sha512_size (m : ByteArray) : (Crypto.Sha512.hash m).size = 64 := by
  unfold Crypto.Sha512.hash Crypto.Sha2.hash
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl, pure_bind, ← Array.foldl_toList]
  have h8 := kept_size (n := 8) (fun b a => Crypto.Sha2.compress Crypto.Sha512.params b (Crypto.Sha2.pad (Crypto.Sha2.Word.bytes UInt64) m) (16 * Crypto.Sha2.Word.bytes UInt64 * a)) (fun _ _ => rfl)
    (List.range' 0 [:(Crypto.Sha2.pad (Crypto.Sha2.Word.bytes UInt64) m).size / (16 * Crypto.Sha2.Word.bytes UInt64)].size) Crypto.Sha512.params.h0 rfl
  generalize List.foldl _ Crypto.Sha512.params.h0 _ = st at h8
  have := pushes_size 8 (fun x a => UInt8.ofNat (Crypto.Sha2.Word.toNat (W := UInt64) x >>> (8 * (Crypto.Sha2.Word.bytes UInt64 - 1 - a)))) st.toList ByteArray.empty
  rw [Array.length_toList, h8] at this
  exact this

theorem keccak_size (m : ByteArray) : (Crypto.Keccak256.hash m).size = 32 := by
  unfold Crypto.Keccak256.hash
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind]
  exact pushes_size 8 _ (List.range' 0 4) ByteArray.empty

theorem sha256 : Alike Sys.sha256 := hash Refine.sha256_size
theorem keccak256 : Alike Sys.keccak256 := hash keccak_size
theorem sha512 : Alike Sys.sha512 := hash sha512_size

theorem pdaInputs {P : Plan} {s t : SysState} (a b c : Nat) : Sim P s t (Sys.translatePdaInputs a b c) (Sys.translatePdaInputs a b c) Eqv := by
  unfold Sys.translatePdaInputs
  refine then_ (readSliceDescs _ _ _) fun ds _ _ _ => then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => ?_) fun _ _ _ _ => ?_
  · exact Sim.ite (fun _ => fail_bind _ _ _) fun _ => then_ (readDescBytes _) fun _ _ _ _ => same _
  · exact bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => by obtain ⟨rfl, g, -⟩ := g; exact then_ (readBytes g) fun _ _ _ _ => same _

theorem pda_size {pid : ByteArray} {seeds : Array ByteArray} {b : Option UInt8} {x : ByteArray} (h : derivePda pid seeds b = some x) : x.size = 32 := by
  unfold derivePda at h
  simp only [Option.ite_none_left_eq_some] at h
  rw [← Option.some.inj h.2.2]; exact Refine.sha256_size _

theorem createProgramAddress : Alike Sys.createProgramAddress := fun P a b c out e s t => by
  unfold Sys.createProgramAddress
  refine then_ (charge _) fun _ _ _ _ => then_ (pdaInputs _ _ _) fun x _ _ _ => ?_
  obtain ⟨seeds, pid⟩ := x
  dsimp only
  split
  · exact setR0 _
  · rename_i x h
    refine mut1 _ _ _ _ ⟨8, rfl⟩ (fun h => by cases h) fun a b s1 t1 _ g => ?_
    exact then_ (writeSlice g _ (Nat.le_of_eq (pda_size h))) fun _ _ _ _ => setR0 _

theorem tryFindProgramAddress : Alike Sys.tryFindProgramAddress := fun P a b c out bump s t => by
  unfold Sys.tryFindProgramAddress
  refine then_ (charge _) fun _ _ _ _ => then_ (pdaInputs _ _ _) fun x _ _ _ => ?_
  obtain ⟨seeds, pid⟩ := x
  dsimp only
  refine then_ (forIn_range _ _ _ _ fun i r _ _ _ => ?_) fun r _ _ _ => ?_
  · split
    · rename_i x h
      refine bind (translateMut _ (fun q m => by simp at m; rcases m with rfl | rfl <;> exact ⟨8, rfl⟩) (fun q m e => by simp at m; rcases m with rfl | rfl; exact Nat.one_pos; cases e)) fun a b s' t' _ o => ?_
      obtain ⟨u, v, a', b', rfl, rfl, g, o⟩ := outs_cons o
      obtain ⟨u', v', rfl, rfl, g'⟩ := outs_one o
      obtain ⟨rfl, h0, -, g⟩ := g
      cases v with
      | none => exact absurd (h0 rfl) (Nat.succ_ne_zero _)
      | some v =>
        dsimp only [Option.map_some]
        refine then_ (writeSlice g' _ (Nat.le_of_eq (pda_size h))) fun _ _ _ st => then_ (writeBytes (st.grown.good (g v rfl).2) _ (by simp [Bytes.size_mk])) fun _ _ _ _ => then_ (setR0 _) fun _ _ _ _ => same _
    · exact then_ (charge _) fun _ _ _ _ => same _
  · split
    · exact same _
    · exact setR0 _

/-! ## What the runtime tells -/

theorem sysvarOut {P : Plan} {s t : SysState} (out al n cost : Nat) (sl : Bool) (hal : al ∣ 8) (hn : sl = false → 0 < n) : Sim P s t (Sys.sysvarOut out al n cost sl) (Sys.sysvarOut out al n cost sl) (AtO P true n) := by
  unfold Sys.sysvarOut
  refine then_ (charge _) fun _ _ _ _ => getCtx_ fun r => ?_
  dsimp only
  rw [r.ctx.deprecated, r.ctx.features _ (by decide) (by decide)]
  refine Sim.ite (fun _ => fail_bind _ _ _) fun _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => mut1 _ _ _ _ hal hn fun a b s1 t1 _ g => pure g

theorem getClock : Alike Sys.getClock := fun P out b c d e s t => by
  unfold Sys.getClock
  refine bind (sysvarOut _ _ _ _ _ ⟨1, rfl⟩ fun _ => by decide) fun _ _ _ _ _ g => getCtx_ fun r => ?_
  rw [r.ctx.sysvars]
  split
  · exact then_ (writeSlice g _ (by simp only [ClockSysvar.encode_eq, ByteArray.size_append, le_size]; decide)) fun _ _ _ _ => setR0 _
  · exact fail _

theorem getEpochSchedule : Alike Sys.getEpochSchedule := fun P out b c d e s t => by
  unfold Sys.getEpochSchedule
  refine bind (sysvarOut _ _ _ _ _ ⟨1, rfl⟩ fun _ => by decide) fun _ _ _ _ _ g => getCtx_ fun r => ?_
  rw [r.ctx.sysvars]
  split
  · exact then_ (writeSlice g _ (by simp only [EpochSchedule.encodeVm_eq, ByteArray.size_append, le_size]; decide)) fun _ _ _ _ => setR0 _
  · exact fail _

theorem getRent : Alike Sys.getRent := fun P out b c d e s t => by
  unfold Sys.getRent
  refine bind (sysvarOut _ _ _ _ _ ⟨1, rfl⟩ fun _ => by decide) fun _ _ _ _ _ g => getCtx_ fun r => ?_
  rw [r.ctx.sysvars]
  split
  · exact then_ (writeSlice g _ (by simp only [RentSysvar.encode_eq, ByteArray.size_append, ByteArray.size_push, le_size, Path.zeros_size]; decide)) fun _ _ _ _ => setR0 _
  · exact fail _

theorem getLastRestartSlot : Alike Sys.getLastRestartSlot := fun P out b c d e s t => by
  unfold Sys.getLastRestartSlot
  refine bind (sysvarOut _ _ _ _ _ ⟨1, rfl⟩ fun _ => by decide) fun _ _ _ _ _ g => getCtx_ fun r => ?_
  rw [r.ctx.sysvars]
  split
  · exact then_ (writeSlice g _ (by simp only [LastRestartSlot.encode_eq, ByteArray.size_append, ByteArray.size_push, le_size, Path.zeros_size]; decide)) fun _ _ _ _ => setR0 _
  · exact fail _

theorem getSysvar : Alike Sys.getSysvar := fun P id out off n e s t => by
  unfold Sys.getSysvar
  refine bind (sysvarOut _ _ _ _ _ ⟨8, rfl⟩ fun h => by cases h) fun _ _ _ _ _ g => bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ st1 h => ?_
  obtain ⟨rfl, h, -⟩ := h
  refine then_ (readBytes h) fun _ _ _ st2 => Sim.ite (fun _ => fail_bind _ _ _) fun _ => getCtx_ fun r => ?_
  dsimp only
  rw [r.ctx.sysvars]
  split
  · exact setR0 _
  · exact Sim.ite (fun _ => setR0 _) fun _ => then_ (writeSlice ((st1.trans st2).ato g) _ (by simp only [ByteArray.size_extract]; omega)) fun _ _ _ _ => setR0 _

/-! ## Curves

What the rewards of an epoch are is told where there are 16 bytes' alignment (`sol_get_epoch_rewards_sysvar`), and the two layouts have the same place of a buffer up to 8 alone. -/

theorem curveGroup {P : Plan} {s t : SysState} (id : Nat) : Sim P s t (Sys.curveGroup id) (Sys.curveGroup id) Eqv := by
  unfold Sys.curveGroup
  cases Sys.Curve.decode id with
  | none => exact fail _
  | some curve =>
    dsimp only
    have last : ∀ {s t : SysState} {o : Option Sys.CurveGroup}, Sim P s t (match o with | some g => Pure.pure g | none => Sys.fail .syscall : SysM Sys.CurveGroup) (match o with | some g => Pure.pure g | none => Sys.fail .syscall) Eqv := fun {_ _ o} => by
      cases o with
      | none => exact fail _
      | some g => exact same _
    split
    · refine getCtx_ fun r => ?_
      rw [r.ctx.features _ (by decide) (by decide)]
      refine Sim.ite (fun _ => fail_bind _ _ _) fun _ => ?_
      split
      · exact same _
      · exact fail _
    · split
      · exact same _
      · exact fail _

theorem curveBytes {P : Plan} {s t : SysState} (a n : Nat) : Sim P s t (Sys.readCurveBytes a n) (Sys.readCurveBytes a n) Eqv := bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => by
  obtain ⟨rfl, g, -⟩ := g
  exact readBytes g

theorem curveValidatePoint : Alike Sys.curveValidatePoint := fun _ _ _ _ _ _ _ _ => then_ (curveGroup _) fun _ _ _ _ => then_ (charge _) fun _ _ _ _ => then_ (curveBytes _ _) fun _ _ _ _ => setR0 _

theorem be_size (n v : Nat) : (Bytes.be n v).size = n := by
  have := le_size n v
  simp only [Bytes.be, ByteArray.size, Array.size_reverse] at this ⊢; exact this

theorem recovered_size {h g k : ByteArray} {i : Nat} (e : Crypto.secp256k1Recover h g i = some k) : k.size = 64 := by
  unfold Crypto.secp256k1Recover at e
  dsimp only at e
  obtain ⟨r, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨s, -, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · cases e
  obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨qx, qy⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
  have e : Bytes.be 32 qx.val ++ Bytes.be 32 qy.val = k := Option.some.inj e
  rw [← e, ByteArray.size_append, be_size, be_size]

set_option maxRecDepth 10000 in
theorem secp256k1Recover : Alike Sys.secp256k1Recover := fun P h i g out e s t => by
  unfold Sys.secp256k1Recover
  refine then_ (charge _) fun _ _ _ _ => mut1 _ _ _ _ ⟨8, rfl⟩ (fun h => by cases h) fun a b _ _ _ o => ?_
  dsimp only
  refine bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ st1 g1 => ?_
  obtain ⟨rfl, g1, -⟩ := g1
  refine then_ (readBytes g1) fun _ _ _ st2 => bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ st3 g2 => ?_
  obtain ⟨rfl, g2, -⟩ := g2
  have last : ∀ {s' t' : SysState} (x : Option ByteArray), (∀ k, x = some k → k.size = 64) → AtO P true 64 a b t' → Sim P s' t' (match x with | some k => Sys.writeSlice a k >>= fun _ => Sys.setR0 0 | none => Sys.setR0 3) (match x with | some k => Sys.writeSlice b k >>= fun _ => Sys.setR0 0 | none => Sys.setR0 3) Eqv := fun x h o => by
    cases x with
    | none => exact setR0 _
    | some k => exact then_ (writeSlice o _ (by rw [h k rfl]; decide)) fun _ _ _ _ => setR0 _
  exact then_ (readBytes g2) fun _ _ _ st4 => Sim.ite (fun _ => setR0 _) fun _ => last _ (fun _ hk => recovered_size hk) (st4.ato (st3.ato (st2.ato (st1.ato o))))

set_option maxRecDepth 10000 in
theorem poseidon : Alike Sys.poseidon := fun P a b c n out s t => by
  unfold Sys.poseidon
  refine Sim.ite (fun _ => fail_bind _ _ _) fun _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => then_ (charge _) fun _ _ _ _ => mut1 _ _ _ _ ⟨8, rfl⟩ (fun h => by cases h) fun u v _ _ _ o => ?_
  dsimp only
  refine Sim.ite (fun _ => setR0 _) fun _ => then_ (readSliceDescs _ _ _) fun _ _ _ st1 => then_ (forIn_array _ _ _ _ fun _ _ _ _ _ => then_ (readDescBytes _) fun _ _ _ _ => same _) fun _ _ _ st2 => ?_
  have last : ∀ {s' t' : SysState} (x : Option (Crypto.Fp Crypto.Poseidon.q)), AtO P true 32 u v t' → Sim P s' t' (match x with | some h => Sys.writeSlice u (Sys.Bn.ofNat h.val (b = 0)) >>= fun _ => Sys.setR0 0 | none => Sys.setR0 1) (match x with | some h => Sys.writeSlice v (Sys.Bn.ofNat h.val (b = 0)) >>= fun _ => Sys.setR0 0 | none => Sys.setR0 1) Eqv := fun x o => by
    cases x with
    | none => exact setR0 _
    | some h => exact then_ (writeSlice o _ (by unfold Sys.Bn.ofNat Bytes.encodeNat; split <;> simp [be_size, le_size])) fun _ _ _ _ => setR0 _
  exact last _ (st2.ato (st1.ato o))

theorem getStackHeight : Alike Sys.getStackHeight := fun P a b c d e s t => by
  unfold Sys.getStackHeight
  refine then_ (charge _) fun _ _ _ _ => getCtx_ fun r => ?_
  unfold TxnCtx.stackHeight
  rw [r.ctx.stack]; exact setR0 _

theorem getEpochStake : Alike Sys.getEpochStake := fun P va b c d e s t => by
  unfold Sys.getEpochStake
  have jp : ∀ (k : Option Pubkey) (s t : SysState), Sim P s t (Sys.getCtx >>= fun c => match c.epochStakes.get? k with | some stake => Sys.setR0 stake | _ => throw (.gap .epochStake))
      (Sys.getCtx >>= fun c => match c.epochStakes.get? k with | some stake => Sys.setR0 stake | _ => throw (.gap .epochStake)) Eqv := fun k s t => getCtx_ fun r => by
    rw [r.ctx.stakes]
    split
    · exact setR0 _
    · exact Sim.throw _
  refine Sim.ite (fun _ => then_ (charge _) fun _ _ _ _ => then_ (same _) fun _ _ _ _ => jp _ _ _) fun _ => then_ (charge _) fun _ _ _ _ => bind (ld _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => ?_
  obtain ⟨rfl, g, -⟩ := g
  refine then_ (readBytes g) fun x _ _ _ => ?_
  split
  · exact then_ (same _) fun _ _ _ _ => jp _ _ _
  · exact fail_bind _ _ _

theorem getReturnData : Alike Sys.getReturnData := fun P va n pid d e s t => by
  unfold Sys.getReturnData
  refine then_ (charge _) fun _ _ _ _ => getCtx_ fun r => ?_
  dsimp only
  rw [r.ctx.returnData]
  refine Sim.ite (fun n0 => then_ (charge _) fun _ _ _ _ => ?_) fun _ => setR0 _
  refine bind (translateMut _ (fun q m => by simp at m; rcases m with rfl | rfl <;> exact ⟨8, rfl⟩) (fun q m e => by simp at m; rcases m with rfl | rfl; cases e; exact Nat.succ_pos _)) fun a b s' t' _ o => ?_
  obtain ⟨u, v, a', b', rfl, rfl, g, o⟩ := outs_cons o
  obtain ⟨u', v', rfl, rfl, g'⟩ := outs_one o
  obtain ⟨rfl, h0, -, g'⟩ := g'
  cases v' with
  | none => exact absurd (h0 rfl) (Nat.succ_ne_zero _)
  | some v' =>
    dsimp only [Option.map_some]
    exact then_ (writeSlice g _ (by simp only [ByteArray.size_extract]; omega)) fun _ _ _ st => then_ (writeBytes (st.grown.good (g' v' rfl).2) _ (Nat.le_of_eq (Pubkey.size_eq _))) fun _ _ _ _ => setR0 _

theorem setReturnData : Alike Sys.setReturnData := fun P src n c d e s t => by
  unfold Sys.setReturnData
  refine then_ (charge _) fun _ _ _ _ => Sim.ite (fun _ => fail_bind _ _ _) fun _ => bind (sliceLd _ _ _ ⟨8, rfl⟩) fun _ _ _ _ _ g => then_ (readSlice g) fun x s1 t1 _ => getCtx_ fun r => ?_
  have e : s1.ctx.txn.programKey? s1.ctx.instr = t1.ctx.txn.programKey? t1.ctx.instr := by unfold TxnCtx.programKey?; rw [r.ctx.keys, r.ctx.instr]
  rw [e]
  split
  · refine bind (R := Eqv) ?_ fun _ _ _ _ _ _ => setR0 _
    exact change rfl rfl fun r => ⟨{ r with ctx := { r.ctx with returnData := rfl } }, { Step.refl _ _ with sctx := ⟨_, _, rfl⟩, tctx := ⟨_, _, rfl⟩ }, rfl⟩
  · exact fail _

#assert_std_axioms memcmp hash createProgramAddress tryFindProgramAddress getSysvar getReturnData setReturnData getEpochStake
end Alike
end SolanaLift.Layout
