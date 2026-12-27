-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysCopy

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysDispatch`: lanes of `R_15` and `R_18`

`sys_lane`: what a lane of `sbpf_sys` that does not trap has checked, saved and called.
`ret_lane`: a lane of `sbpf_sys_ret` goes on at the saved slot with the saved registers.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open SysM

set_option autoImplicit false
set_option maxRecDepth 4000

/-- The run goes on at the decoded cell `next`: the region it names, on these registers. -/
def Arrives (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (next units : BitVec 64) (regs : Nat → BitVec 64)
    (frame opPtr cfg ret : BitVec 64) : Prop :=
  RunsTo b mem sponge K ((mem next).1 >>> 1 &&& 31#64) next units
    ((List.range 11).map regs ++ [frame, opPtr, cfg, (mem next).1, (mem next).2]) ret

theorem bwp_goW {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {next step frame opPtr cfg : W .u64} {regs : List (W .u64)}
    (hx : next.id < n) (hs : step.id < n) (hf : frame.id < n) (ho : opPtr.id < n) (hc : cfg.id < n)
    (hr : ∀ w ∈ regs, w.id < n) :
    SemBWP mem sponge (Enters b mem sponge K) V g true n es (goW next step regs frame opPtr cfg) (fun w _ _ =>
      RunsTo b mem sponge K ((mem (V next.id)).1 >>> 1 &&& 31#64) (V next.id) (V step.id)
        (regs.map (fun w => V w.id) ++ [V frame.id, V opPtr.id, V cfg.id, (mem (V next.id)).1, (mem (V next.id)).2])
        (V w.id)) := by
  unfold goW
  refine (bwp_consReadW (p := next.toConsPtr) hx).step ?_
  intro ⟨d, imm⟩ n1 e1 _ ⟨a1, b1, c1, h1, _⟩
  obtain ⟨v1, w1⟩ := h1 rfl
  dsimp only at b1 c1 v1 w1 ⊢
  refine (SemBWP.of_semWP (wp_extractFieldW b1 (by decide))).step ?_
  intro k n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (bwp_callW b2 (by omega) (by omega) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_trans (hr w h) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h <;> subst h <;> omega
  · intro w n3 e3 _ ⟨a3, b3, h3, _⟩
    have := RunsTo.of_call (h3 rfl)
    simp only [List.map_append, List.map_cons, List.map_nil] at this
    rw [v2, v1, w1] at this
    exact this

/-- **`R_18`.** -/
theorem ret_lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} (hb : IsRegion b sysRetSrc)
    {save units x0 x1 x2 x3 x4 op cfg r0 x8 x9 ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [x0, x1, x2, x3, x4, op, cfg, r0, x8, x9] ret) :
    let a := rec4 mem save
    let c := rec4 mem (save + 2#64)
    let d := rec4 mem (save + 4#64)
    RunsTo b mem sponge K ((mem d.2.2.2).1 >>> 1 &&& 31#64) d.2.2.2 units
      ([r0, a.1, a.2.1, a.2.2.1, a.2.2.2, c.1, c.2.1, c.2.2.1, c.2.2.2, d.1, d.2.1] ++
        [d.2.2.1, op, cfg, (mem d.2.2.2).1, (mem d.2.2.2).2]) ret := by
  refine RunsTo.lane (Q := fun ret => let a := rec4 mem save
    let c := rec4 mem (save + 2#64)
    let d := rec4 mem (save + 4#64)
    RunsTo b mem sponge K ((mem d.2.2.2).1 >>> 1 &&& 31#64) d.2.2.2 units
      ([r0, a.1, a.2.1, a.2.2.1, a.2.2.2, c.1, c.2.1, c.2.2.1, c.2.2.2, d.1, d.2.1] ++
        [d.2.2.1, op, cfg, (mem d.2.2.2).1, (mem d.2.2.2).2]) ret) hb h ?_
  intro _ V es h0 h1 hc
  have v7 : V 7 = op := hc 5 (by decide)
  have v8 : V 8 = cfg := hc 6 (by decide)
  have v9 : V 9 = r0 := hc 7 (by decide)
  show SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es sysRetProg _
  unfold sysRetProg arg0W arg1W carryInW
  simp only [sem_pure_bind, Nat.reduceAdd]
  refine (bwp_hashReadW (by show 0 < 13; omega)).step ?_
  intro ⟨r1, r2, r3, r4⟩ n1 e1 _ ⟨a1, p1, p2, p3, p4, pv, _⟩
  obtain ⟨u1, u2, u3, u4⟩ := pv rfl
  dsimp only at p1 p2 p3 p4 u1 u2 u3 u4 ⊢
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro s2 n2 e2 _ ⟨a2, b2, _, w2⟩
  refine (bwp_hashReadW (p := s2.toHashPtr) b2).step ?_
  intro ⟨r5, r6, r7, r8⟩ n3 e3 _ ⟨a3, q1, q2, q3, q4, qv, _⟩
  obtain ⟨u5, u6, u7, u8⟩ := qv rfl
  dsimp only at q1 q2 q3 q4 u5 u6 u7 u8 ⊢
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro s4 n4 e4 _ ⟨a4, b4, _, w4⟩
  refine (bwp_hashReadW (p := s4.toHashPtr) b4).step ?_
  intro ⟨r9, r10, fr, nx⟩ n5 e5 _ ⟨a5, t1, t2, t3, t4, tv, _⟩
  obtain ⟨u9, u10, u11, u12⟩ := tv rfl
  dsimp only at t1 t2 t3 t4 u9 u10 u11 u12 ⊢
  refine (bwp_goW t4 (by dsimp only; omega) t3 (by dsimp only; omega) (by dsimp only; omega) ?_).weaken ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
  · intro w _ _ _ hrun
    dsimp only at w2 w4 hrun
    have k0 : V (SemDsl.W.toHashPtr ⟨0⟩ : W .hashPtr).id = save := h0
    have k2 : V s2.toHashPtr.id = save + 2#64 := by rw [show V s2.toHashPtr.id = V 0 + 2#64 from w2, h0]
    have k4 : V s4.toHashPtr.id = save + 4#64 := by rw [show V s4.toHashPtr.id = V 0 + 4#64 from w4, h0]
    rw [k0] at u1 u2 u3 u4
    rw [k2] at u5 u6 u7 u8
    rw [k4] at u9 u10 u11 u12
    simp only [List.map_cons, List.map_nil] at hrun
    rw [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, v7, v8, v9, h1] at hrun
    exact hrun

/-! ## The dispatcher -/

/-- The syscalls `R_15` serves, by number. -/
def isLogN (h : BitVec 64) : Bool := decide (h = 0x5c2a3178#64) || decide (h = 0x52ba5096#64)
def isHeightN (h : BitVec 64) : Bool := decide (h = 0x85532d94#64)
def isCpyN (h : BitVec 64) : Bool := decide (h = 0x717cc4a3#64)
def isMoveN (h : BitVec 64) : Bool := isCpyN h || decide (h = 0x434371f8#64)
def isSetN (h : BitVec 64) : Bool := decide (h = 0x3770fb22#64)
def isCmpN (h : BitVec 64) : Bool := decide (h = 0x5fdcde31#64)
def isMemN (h : BitVec 64) : Bool := isMoveN h || isSetN h || isCmpN h

/-- An operand outside RAM lies in the read-only data: `len1 + 1` bytes from `va`. -/
def PlaceOk (roVaddr roLen va len1 : BitVec 64) : Prop :=
  (va - roVaddr).toNat ≤ (va - roVaddr + len1).toNat ∧ (va - roVaddr + len1).toNat < roLen.toNat

def isRam (va : BitVec 64) : Bool := decide (va >>> 33 ≠ 0#64)

/-- An operand's address, or its offset in the read-only data. -/
def placeAt (roVaddr va : BitVec 64) : BitVec 64 := if isRam va then va else va - roVaddr

def bitN (b : Bool) (k : Nat) : BitVec 64 := if b then BitVec.ofNat 64 (2 ^ k) else 0#64

/-- What a lane of the dispatcher has checked, and what it calls. -/
def SysLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (x : In) (ret : BitVec 64) : Prop :=
  let h := x.imm
  let r := x.regs
  let n := r 3
  let some_ := decide (n ≠ 0#64)
  let len1 := n - 1#64
  let recBase := (mem (x.cfg + 2#64)).2
  let roBase := (mem (x.cfg + 3#64)).1
  let roLen := (mem (x.cfg + 3#64)).2
  let roVaddr := (mem (x.cfg + 4#64)).1
  let fin := (mem (sbpfCfgCell + 2#64)).2 + 0x400000000#64
  let below := decide ((r 2).toNat < (r 1).toNat)
  let nil := isCmpN h && !some_
  let copy := (isMemN h && some_ && !isCmpN h) || nil
  ∃ q save : BitVec 64,
    (isMemN h = true → q >>> 56 = 0#64 ∧ (n - (q <<< 8 - q <<< 2 - q <<< 1)).toNat < 250) ∧
    (isMemN h || isLogN h || isHeightN h) = true ∧
    let cost := if isMemN h then (if q.toNat < 10 then 10#64 else q) else 100#64
    ((x.units &&& 0xFFFFFFFF#64) + 1#64 + cost).toNat ≤ (mem budgetCell).1.toNat ∧
    (isCpyN h = true → n.toNat ≤ (if below then r 1 - r 2 else r 2 - r 1).toNat) ∧
    ((isMoveN h || isCmpN h) = true → some_ = true → isRam (r 2) = false → PlaceOk roVaddr roLen (r 2) len1) ∧
    (isCmpN h = true → some_ = true → isRam (r 1) = false → PlaceOk roVaddr roLen (r 1) len1) ∧
    (isCmpN h = true → r 4 <<< 62 = 0#64) ∧
    rec4 mem save = (r 1, r 2, r 3, r 4) ∧ rec4 mem (save + 2#64) = (r 5, r 6, r 7, r 8) ∧
    rec4 mem (save + 4#64) = (r 9, r 10, x.frame, x.d >>> 32) ∧
    RunsTo b mem sponge K
      (if copy then BitVec.ofNat 64 rSysCopy else if isMemN h && some_ then BitVec.ofNat 64 rSysCmp else BitVec.ofNat 64 rSysRet)
      save (x.units + tick + cost)
      [if nil then r 4 else if isCmpN h then placeAt roVaddr (r 1) else r 1,
        placeAt roVaddr (r 2),
        if nil then 3#64 else len1,
        if some_ then (if isCmpN h then bitN (isRam (r 1)) 1 ^^^ bitN (isRam (r 2)) 3
          else if isMoveN h then bitN (below && isRam (r 2)) 0 ^^^ bitN (isRam (r 2)) 1 ^^^ bitN (!isRam (r 2)) 2 else 0#64)
          else 0#64,
        if some_ then (if isSetN h then SbpfWordSem.fillWord (r 2) else roBase) else 0#64,
        x.opPtr, x.cfg,
        if isHeightN h then (mem sysCfgCell).1 else if isCmpN h && some_ then r 4 else 0#64,
        recBase, fin] ret

/-- An invocation, a question about a sysvar or one for an address, by number: a recorded call. -/
def isRecordedN (h : BitVec 64) : Bool :=
  (decide (h = 0xa22b9c85#64) || decide (h = 0xd7449092#64)) ||
    ((decide (h = 0xbf7188f6#64) || decide (h = 0x13c1b505#64)) || (decide (h = 0x9377323c#64) || decide (h = 0x48504a38#64)))

/-- What a lane of the dispatcher that starts a recorded call has saved, and what it calls. -/
def InvokeLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (x : In) (ret : BitVec 64) : Prop :=
  let r := x.regs
  ∃ save x0 x1 x2 x3 x4 : BitVec 64, rec4 mem save = (r 1, r 2, r 3, r 4) ∧ rec4 mem (save + 2#64) = (r 5, r 6, r 7, r 8) ∧
    rec4 mem (save + 4#64) = (r 9, r 10, x.frame, x.d >>> 32) ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rRec) save (x.units + tick)
      [x0, x1, x2, x3, x4, x.opPtr, x.cfg, x.imm, (mem (x.cfg + 2#64)).2, (mem (sbpfCfgCell + 2#64)).2 + 0x400000000#64] ret

theorem recorded_not_served {h : BitVec 64} (hi : isRecordedN h = true) : (isMemN h || isLogN h || isHeightN h) = false := by
  simp only [isRecordedN, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with (e | e) | ((e | e) | (e | e)) <;> subst e <;> decide

section
variable {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- The bad bit for a read-only slice tests both unsigned wraparound
and the inclusive last byte against the end of the window. -/
theorem placeOk_of_bad_clear {base size va len1 : BitVec 64}
    (clear : (decide ((va - base + len1).toNat < (va - base).toNat) ||
      !decide ((va - base + len1).toNat < size.toNat)) = false) : PlaceOk base size va len1 := by
  rw [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at clear
  exact ⟨Nat.le_of_not_lt clear.1, clear.2⟩

theorem wp_placeW {roVaddr roLen va len1 : W .u64} (h1 : roVaddr.id < n) (h2 : roLen.id < n) (h3 : va.id < n)
    (h4 : len1.id < n) :
    SemWP V g gVal n es (placeW roVaddr roLen va len1) (fun p n' _ =>
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.id < n' ∧ V p.1.id = maskOf (isRam (V va.id)) ∧
      V p.2.1.id = placeAt (V roVaddr.id) (V va.id) ∧ ∃ t : Bool, V p.2.2.id = maskOf t ∧
        (t = false → PlaceOk (V roVaddr.id) (V roLen.id) (V va.id) (V len1.id))) := by
  unfold placeW
  refine (wp_shrW h3).step ?_
  intro s n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (wp_neZeroW b1).step ?_
  intro ram n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (wp_subW (by omega) (by omega)).step ?_
  intro off n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (wp_addW (by omega) (by omega)).step ?_
  intro last n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro at_ n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (wp_ltW (by omega) (by omega)).step ?_
  intro l1 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (wp_ltW (by omega) (by omega)).step ?_
  intro l2 n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (wp_notW (by omega)).step ?_
  intro l3 n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (wp_orW (by omega) (by omega)).step ?_
  intro bad n9 e9 _ ⟨a9, b9, _, v9⟩
  rw [v8, v7, v6, notM, orM] at v9
  have hr : V ram.id = maskOf (isRam (V va.id)) := by rw [v2, v1]; rfl
  refine SemWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hr, ?_, _, v9, ?_⟩
  · dsimp only; rw [v5, hr, maskOf_getLsbD_zero, v3]; rfl
  · intro ht
    rw [v4, v3] at ht
    exact placeOk_of_bad_clear ht

private theorem wp_is {h : W .u64} {c : BitVec 64} (hh : h.id < n) :
    SemWP V g gVal n es (do let k ← constW c; eqW h k) (fun w n' _ =>
      n < n' ∧ w.id < n' ∧ V w.id = maskOf (decide (V h.id = c))) := by
  refine (wp_constW _).step ?_
  intro k n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (wp_eqW (by omega) b1).weaken ?_
  intro w n2 e2 _ ⟨a2, b2, _, v2⟩
  exact ⟨by omega, b2, by rw [v2, v1]⟩

end

theorem fill_xor (w : BitVec 64) :
    let b := w &&& 0xFF#64
    let b2 := b ^^^ b <<< 8
    let b4 := b2 ^^^ b2 <<< 16
    b4 ^^^ b4 <<< 32 = SbpfWordSem.fillWord w := by
  have key : ∀ (x : BitVec 64) (k : Nat), x.toNat < 2 ^ k → x ^^^ x <<< k = x ||| x <<< k := by
    intro x k hx
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h : i < k
    · simp [h]
    · have : x.getLsbD i = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  have sz : ∀ (x : BitVec 64) (k : Nat), x.toNat < 2 ^ k → 2 * k ≤ 64 → (x ||| x <<< k).toNat < 2 ^ (2 * k) := by
    intro x k hx hk
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]
    refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    rw [Nat.shiftLeft_eq, show 2 * k = k + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))
  have h0 : (w &&& 0xFF#64).toNat < 2 ^ 8 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  intro b b2 b4
  have e2 : b2 = b ||| b <<< 8 := key _ _ h0
  have h2 : b2.toNat < 2 ^ 16 := e2 ▸ sz _ 8 h0 (by decide)
  have e4 : b4 = b2 ||| b2 <<< 16 := key _ _ h2
  have h4 : b4.toNat < 2 ^ 32 := e4 ▸ sz _ 16 h2 (by decide)
  rw [key _ _ h4, e4, e2]
  rfl

/-- The masks of a syscall number, bound below `n`. -/
structure KBelow (k : Kinds) (n : Nat) : Prop where
  log : k.log.id < n
  height : k.height.id < n
  cpy : k.cpy.id < n
  move : k.move.id < n
  set : k.set.id < n
  cmp : k.cmp.id < n
  mem : k.mem.id < n

theorem KBelow.mono {k : Kinds} {n n' : Nat} (h : KBelow k n) (hn : n ≤ n') : KBelow k n' :=
  ⟨Nat.lt_of_lt_of_le h.log hn, Nat.lt_of_lt_of_le h.height hn, Nat.lt_of_lt_of_le h.cpy hn, Nat.lt_of_lt_of_le h.move hn,
    Nat.lt_of_lt_of_le h.set hn, Nat.lt_of_lt_of_le h.cmp hn, Nat.lt_of_lt_of_le h.mem hn⟩

/-- The masks of a syscall number hold its kinds. -/
structure KOf (V : Nat → BitVec 64) (k : Kinds) (h : BitVec 64) : Prop where
  log : V k.log.id = maskOf (isLogN h)
  height : V k.height.id = maskOf (isHeightN h)
  cpy : V k.cpy.id = maskOf (isCpyN h)
  move : V k.move.id = maskOf (isMoveN h)
  set : V k.set.id = maskOf (isSetN h)
  cmp : V k.cmp.id = maskOf (isCmpN h)
  mem : V k.mem.id = maskOf (isMemN h)

theorem wp_kindsW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {h : W .u64} (hh : h.id < n) :
    SemWP V g gVal n es (kindsW h) (fun k n' _ => n < n' ∧ KBelow k n' ∧ KOf V k (V h.id)) := by
  unfold kindsW isW
  refine (wp_is (h := h) (c := 0x5c2a3178#64) (by omega)).step ?_
  intro l1 n1 e1 _ ⟨a1, b1, v1⟩
  refine (wp_is (h := h) (c := 0x52ba5096#64) (by omega)).step ?_
  intro l2 n2 e2 _ ⟨a2, b2, v2⟩
  refine (wp_orW (by omega) (by omega)).step ?_
  intro lg n3 e3 _ ⟨a3, b3, _, v3⟩
  replace v3 : V lg.id = maskOf (isLogN (V h.id)) := by rw [v3, v1, v2, SysM.orM]; rfl
  refine (wp_is (h := h) (c := 0x85532d94#64) (by omega)).step ?_
  intro hg n4 e4 _ ⟨a4, b4, v4⟩
  replace v4 : V hg.id = maskOf (isHeightN (V h.id)) := v4
  refine (wp_is (h := h) (c := 0x717cc4a3#64) (by omega)).step ?_
  intro cp n5 e5 _ ⟨a5, b5, v5⟩
  replace v5 : V cp.id = maskOf (isCpyN (V h.id)) := v5
  refine (wp_is (h := h) (c := 0x434371f8#64) (by omega)).step ?_
  intro l3 n6 e6 _ ⟨a6, b6, v6⟩
  refine (wp_orW (by omega) (by omega)).step ?_
  intro mv n7 e7 _ ⟨a7, b7, _, v7⟩
  replace v7 : V mv.id = maskOf (isMoveN (V h.id)) := by rw [v7, v5, v6, SysM.orM]; rfl
  refine (wp_is (h := h) (c := 0x3770fb22#64) (by omega)).step ?_
  intro st n8 e8 _ ⟨a8, b8, v8⟩
  replace v8 : V st.id = maskOf (isSetN (V h.id)) := v8
  refine (wp_is (h := h) (c := 0x5fdcde31#64) (by omega)).step ?_
  intro cm n9 e9 _ ⟨a9, b9, v9⟩
  replace v9 : V cm.id = maskOf (isCmpN (V h.id)) := v9
  refine (wp_orW (by omega) (by omega)).step ?_
  intro l4 n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (wp_orW (by omega) (by omega)).step ?_
  intro mm n11 e11 _ ⟨a11, b11, _, v11⟩
  replace v11 : V mm.id = maskOf (isMemN (V h.id)) := by rw [v11, v10, v7, v8, v9, SysM.orM, SysM.orM]; rfl
  exact SemWP.pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩, v3, v4, v5, v7, v8, v9, v11⟩

theorem bwp_chargeW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {isMem : W .mask} {tape step nn budget : W .u64} {m : Bool}
    (h1 : isMem.id < n) (h2 : tape.id < n) (h3 : step.id < n) (h4 : nn.id < n) (h5 : budget.id < n) (vm : V isMem.id = maskOf m) :
    SemBWP mem sponge CallOk V g gVal n es (chargeW isMem tape step nn budget) (fun p n' _ =>
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.id < n' ∧ ∃ q : BitVec 64,
        let cost := if m then (if q.toNat < 10 then 10#64 else q) else 100#64
        V p.1.id = V step.id + tick + cost ∧
        V p.2.1.id = maskOf ((decide (q >>> (56 : UInt8).toNat ≠ 0#64) ||
          !decide ((V nn.id - (q <<< 8 - q <<< 2 - q <<< 1)).toNat < (250#64 : BitVec 64).toNat)) && m) ∧
        V p.2.2.id = maskOf (decide ((V budget.id).toNat < ((V step.id &&& 0xFFFFFFFF#64) + 1#64 + cost).toNat))) := by
  unfold chargeW
  refine bwp_withGuard_bind h1 ?_
  intro g0 n0 e0 a0 _
  rw [vm, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro sh n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro pq n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (bwp_consReadW (p := pq.toConsPtr) (show pq.id < n2 by omega)).weaken ?_
  intro ⟨q, uq⟩ n3 e3 _ ⟨a3, b3, c3, _, _⟩
  dsimp only at b3 c3 ⊢
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro q1 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro q2 n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro q3 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro q4 n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro q5 n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro rem n9 e9 _ ⟨a9, b9, _, v9⟩
  replace v9 : V rem.id = V nn.id - (V q.id <<< 8 - V q.id <<< 2 - V q.id <<< 1) := by rw [v9, v8, v7, v6, v5, v4]; rfl
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro hq n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro hz n11 e11 _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k250 n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro lt n13 e13 _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nl n14 e14 _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_orW (a := ⟨hz.id⟩) (by dsimp only; omega) (by omega))).step ?_
  intro oq n15 e15 _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro badQ n16 e16 _ ⟨a16, b16, _, v16⟩
  dsimp only at v15
  rw [v15, v14, v13, v12, v11, v10, v9, vm, SysM.notM, SysM.orM, SysM.andM] at v16
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ten n17 e17 _ ⟨a17, b17, _, v17⟩
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro lq n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro mq n19 e19 _ ⟨a19, b19, _, v19⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro hun n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro cost n21 e21 _ ⟨a21, b21, _, v21⟩
  replace v21 : V cost.id = if m then (if (V q.id).toNat < 10 then 10#64 else V q.id) else 100#64 := by
    rw [v21, v20, v19, v18, v17, vm, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
    simp only [decide_eq_true_eq, show (10#64 : BitVec 64).toNat = 10 from rfl]
  refine (SemBWP.of_semWP (wp_addKW (a := step) (by omega))).step ?_
  intro un1 n22 e22 _ ⟨a22, b22, _, v22⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro units n23 e23 _ ⟨a23, b23, _, v23⟩
  rw [v22, v21] at v23
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m32 n24 e24 _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro lo n25 e25 _ ⟨a25, b25, _, v25⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro lo1 n26 e26 _ ⟨a26, b26, _, v26⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro used n27 e27 _ ⟨a27, b27, _, v27⟩
  rw [v26, v25, v24, v21] at v27
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step ?_
  intro badU n28 e28 _ ⟨a28, b28, _, v28⟩
  rw [v27] at v28
  exact SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, V q.id, v23, v16, v28⟩

structure OBelow (o : Operands) (n : Nat) : Prop where
  some_ : o.some_.id < n
  below : o.below.id < n
  ramA : o.ramA.id < n
  ramB : o.ramB.id < n
  len1 : o.len1.id < n
  a : o.a.id < n
  src : o.src.id < n
  bad : ∀ w ∈ o.bad, w.id < n

theorem OBelow.mono {o : Operands} {n n' : Nat} (h : OBelow o n) (hn : n ≤ n') : OBelow o n' :=
  ⟨Nat.lt_of_lt_of_le h.some_ hn, Nat.lt_of_lt_of_le h.below hn, Nat.lt_of_lt_of_le h.ramA hn, Nat.lt_of_lt_of_le h.ramB hn,
    Nat.lt_of_lt_of_le h.len1 hn, Nat.lt_of_lt_of_le h.a hn, Nat.lt_of_lt_of_le h.src hn,
    fun w hw => Nat.lt_of_lt_of_le (h.bad w hw) hn⟩

/-- The words `operandsW` computes from the registers. -/
structure OOf (V : Nat → BitVec 64) (o : Operands) (roVaddr r1 r2 r3 : BitVec 64) : Prop where
  some_ : V o.some_.id = maskOf (decide (r3 ≠ 0#64))
  below : V o.below.id = maskOf (decide (r2.toNat < r1.toNat))
  ramA : V o.ramA.id = maskOf (isRam r1)
  ramB : V o.ramB.id = maskOf (isRam r2)
  len1 : V o.len1.id = r3 - 1#64
  a : V o.a.id = placeAt roVaddr r1
  src : V o.src.id = placeAt roVaddr r2

theorem wp_operandsW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {k : Kinds} {rov rol r1 r2 r3 r4 : W .u64} {h : BitVec 64} (hk : KOf V k h) (bk : KBelow k n)
    (c1 : rov.id < n) (c2 : rol.id < n) (c3 : r1.id < n) (c4 : r2.id < n) (c5 : r3.id < n) (c6 : r4.id < n) :
    SemWP V g gVal n es (operandsW k rov rol r1 r2 r3 r4) (fun o n' _ =>
      n < n' ∧ OBelow o n' ∧ OOf V o (V rov.id) (V r1.id) (V r2.id) (V r3.id) ∧ ((∀ w ∈ o.bad, V w.id = 0#64) →
        (isCpyN h = true → (V r3.id).toNat ≤
          (if decide ((V r2.id).toNat < (V r1.id).toNat) then V r1.id - V r2.id else V r2.id - V r1.id).toNat) ∧
        ((isMoveN h || isCmpN h) = true → decide (V r3.id ≠ 0#64) = true → isRam (V r2.id) = false →
          PlaceOk (V rov.id) (V rol.id) (V r2.id) (V r3.id - 1#64)) ∧
        (isCmpN h = true → decide (V r3.id ≠ 0#64) = true → isRam (V r1.id) = false →
          PlaceOk (V rov.id) (V rol.id) (V r1.id) (V r3.id - 1#64)) ∧
        (isCmpN h = true → V r4.id <<< 62 = 0#64))) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := bk
  unfold operandsW
  refine (wp_neZeroW (by omega)).step ?_
  intro sm n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (wp_subKW (by omega)).step ?_
  intro len1 n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (wp_ltW (by omega) (by omega)).step ?_
  intro below n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (wp_subW (by omega) (by omega)).step ?_
  intro d1 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (wp_subW (by omega) (by omega)).step ?_
  intro d2 n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro dist n6 e6 _ ⟨a6, b6, _, v6⟩
  rw [v4, v5, v3, maskOf_getLsbD_zero] at v6
  refine (wp_ltW (by omega) (by omega)).step ?_
  intro ld n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (wp_andW (by omega) (by omega)).step ?_
  intro badO n8 e8 _ ⟨a8, b8, _, v8⟩
  rw [hk.cpy, v7, SysM.andM] at v8
  refine (wp_placeW (roVaddr := rov) (roLen := rol) (va := r2) (len1 := len1) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨ramB, src, roB⟩ n9 e9 _ ⟨a9, b9, c9, d9, v9, w9, t9, x9, y9⟩
  dsimp only at b9 c9 d9 v9 w9 x9 ⊢
  refine (wp_placeW (roVaddr := rov) (roLen := rol) (va := r1) (len1 := len1) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro ⟨ramA, aa, roA⟩ n10 e10 _ ⟨a10, b10, c10, d10, v10, w10, t10, x10, y10⟩
  dsimp only at b10 c10 d10 v10 w10 x10 ⊢
  refine (wp_orW (by omega) (by omega)).step ?_
  intro rr1 n11 e11 _ ⟨a11, b11, _, v11⟩
  rw [hk.move, hk.cmp, SysM.orM] at v11
  refine (wp_andW (by omega) (by omega)).step ?_
  intro rr2 n12 e12 _ ⟨a12, b12, _, v12⟩
  rw [v11, v1, SysM.andM] at v12
  refine (wp_notW (by omega)).step ?_
  intro rr3 n13 e13 _ ⟨a13, b13, _, v13⟩
  rw [v9, SysM.notM] at v13
  refine (wp_andW (by omega) (by omega)).step ?_
  intro readsB n14 e14 _ ⟨a14, b14, _, v14⟩
  rw [v12, v13, SysM.andM] at v14
  refine (wp_andW (by omega) (by omega)).step ?_
  intro rr5 n15 e15 _ ⟨a15, b15, _, v15⟩
  rw [hk.cmp, v1, SysM.andM] at v15
  refine (wp_notW (by omega)).step ?_
  intro rr6 n16 e16 _ ⟨a16, b16, _, v16⟩
  rw [v10, SysM.notM] at v16
  refine (wp_andW (by omega) (by omega)).step ?_
  intro readsA n17 e17 _ ⟨a17, b17, _, v17⟩
  rw [v15, v16, SysM.andM] at v17
  refine (wp_shlW (by omega)).step ?_
  intro o4 n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (wp_andW (a := o4) (b := ⟨k.cmp.id⟩) (by omega) (by dsimp only; omega)).step ?_
  intro badOut n19 e19 _ ⟨a19, b19, _, v19⟩
  dsimp only at v19
  rw [v18, hk.cmp, maskAnd] at v19
  refine (wp_andW (by omega) (by omega)).step ?_
  intro badB n20 e20 _ ⟨a20, b20, _, v20⟩
  rw [v14, x9, SysM.andM] at v20
  refine (wp_andW (by omega) (by omega)).step ?_
  intro badA n21 e21 _ ⟨a21, b21, _, v21⟩
  rw [v17, x10, SysM.andM] at v21
  refine SemWP.pure fun _ _ _ => ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩, ⟨v1, v3, v10, v9, v2, w10, w9⟩, fun hz => ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
  · have y4 : V badO.id = 0#64 := hz ⟨badO.id⟩ (by simp)
    have y5 : V badB.id = 0#64 := hz ⟨badB.id⟩ (by simp)
    have y6 : V badA.id = 0#64 := hz ⟨badA.id⟩ (by simp)
    have y7 : V badOut.id = 0#64 := hz badOut (by simp)
    rw [v8] at y4; rw [v20] at y5; rw [v21] at y6; rw [v19] at y7
    replace y4 := zeroM y4; replace y5 := zeroM y5; replace y6 := zeroM y6
    rw [v2] at y9 y10
    refine ⟨fun hc => ?_, fun hm hs hr => ?_, fun hm hs hr => ?_, fun hc => ?_⟩
    · rw [hc, Bool.true_and] at y4
      have := of_decide_eq_false y4
      rw [v6] at this
      omega
    · rw [hm, hs, hr] at y5
      exact y9 (by simpa using y5)
    · rw [hm, hs, hr] at y6
      exact y10 (by simpa using y6)
    · rw [hc] at y7; exact y7

theorem bwp_saveW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {r : Nat → W .u64} {frame next : W .u64}
    (c1 : (r 1).id < n) (c2 : (r 2).id < n) (c3 : (r 3).id < n) (c4 : (r 4).id < n) (c5 : (r 5).id < n) (c6 : (r 6).id < n)
    (c7 : (r 7).id < n) (c8 : (r 8).id < n) (c9 : (r 9).id < n) (c10 : (r 10).id < n) (cf : frame.id < n) (cn : next.id < n) :
    SemBWP mem sponge CallOk V g true n es (saveW r frame next) (fun s n' _ =>
      n < n' ∧ s.id < n' ∧ rec4 mem (V s.id) = (V (r 1).id, V (r 2).id, V (r 3).id, V (r 4).id) ∧
      rec4 mem (V s.id + 2#64) = (V (r 5).id, V (r 6).id, V (r 7).id, V (r 8).id) ∧
      rec4 mem (V s.id + 4#64) = (V (r 9).id, V (r 10).id, V frame.id, V next.id)) := by
  unfold saveW
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro s1 n1 e1 _ ⟨a1, b1, v1, _⟩
  obtain ⟨v1, w1⟩ := v1 rfl
  have hs1 : rec4 mem (V s1.id) = (V (r 1).id, V (r 2).id, V (r 3).id, V (r 4).id) := by unfold rec4; rw [v1, w1]
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro s2 n2 e2 _ ⟨a2, b2, v2, _⟩
  obtain ⟨v2, w2⟩ := v2 rfl
  have hs2 : rec4 mem (V s2.id) = (V (r 5).id, V (r 6).id, V (r 7).id, V (r 8).id) := by unfold rec4; rw [v2, w2]
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro s3 n3 e3 _ ⟨a3, b3, v3, _⟩
  obtain ⟨v3, w3⟩ := v3 rfl
  have hs3 : rec4 mem (V s3.id) = (V (r 9).id, V (r 10).id, V frame.id, V next.id) := by unfold rec4; rw [v3, w3]
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨s1.id⟩) (by dsimp only; omega))).step ?_
  intro e2 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_xorW (a := ⟨s2.id⟩) (by dsimp only; omega) (by omega))).step ?_
  intro m2 n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨s1.id⟩) (by dsimp only; omega))).step ?_
  intro e4 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_xorW (a := ⟨s3.id⟩) (by dsimp only; omega) (by omega))).step ?_
  intro m4 n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e <;> subst e <;> omega
  intro _ nz ez _ ⟨az, _, hz⟩
  have hz := hz rfl
  have g2 := hz m2 (by simp)
  have g4 := hz m4 (by simp)
  dsimp only at v4 v5 v6 v7
  rw [v5, BitVec.xor_eq_zero_iff, v4] at g2
  rw [v7, BitVec.xor_eq_zero_iff, v6] at g4
  rw [g2] at hs2
  rw [g4] at hs3
  exact SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, hs1, hs2, hs3⟩

theorem wp_modeW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {k : Kinds} {o : Operands} {h rov r1' r2' r3' : BitVec 64} (hk : KOf V k h) (bk : KBelow k n) (ho : OOf V o rov r1' r2' r3') (bo : OBelow o n) :
    SemWP V g gVal n es (modeW k o) (fun w n' _ => n < n' ∧ w.id < n' ∧ V w.id =
      if decide (r3' ≠ 0#64) then (if isCmpN h then bitN (isRam r1') 1 ^^^ bitN (isRam r2') 3
        else if isMoveN h then bitN (decide (r2'.toNat < r1'.toNat) && isRam r2') 0 ^^^ bitN (isRam r2') 1 ^^^ bitN (!isRam r2') 2
        else 0#64) else 0#64) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := bk
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := bo
  unfold modeW
  refine (wp_andW (by omega) (by omega)).step ?_
  intro mm1 n1 e1 _ ⟨a1, b1, _, v1⟩
  rw [ho.below, ho.ramB, SysM.andM] at v1
  refine (wp_bitW (k := 0) (by decide) (by omega) v1).step ?_
  intro mm2 n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (wp_bitW (k := 1) (by decide) (by omega) ho.ramB).step ?_
  intro mm3 n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro mm4 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (wp_notW (by omega)).step ?_
  intro mm5 n5 e5 _ ⟨a5, b5, _, v5⟩
  rw [ho.ramB, SysM.notM] at v5
  refine (wp_bitW (k := 2) (by decide) (by omega) v5).step ?_
  intro mm6 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro mm7 n7 e7 _ ⟨a7, b7, _, v7⟩
  rw [v4, v2, v3, v6] at v7
  refine (wp_bitW (k := 1) (by decide) (by omega) ho.ramA).step ?_
  intro mm8 n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (wp_bitW (k := 3) (by decide) (by omega) ho.ramB).step ?_
  intro mm9 n9 e9 _ ⟨a9, b9, _, v9⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro mm10 n10 e10 _ ⟨a10, b10, _, v10⟩
  rw [v8, v9] at v10
  refine (wp_andW (b := ⟨k.move.id⟩) (by omega) (by dsimp only; omega)).step ?_
  intro mm11 n11 e11 _ ⟨a11, b11, _, v11⟩
  dsimp only at v11
  rw [v7, hk.move, maskAnd] at v11
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro mode0 n12 e12 _ ⟨a12, b12, _, v12⟩
  rw [hk.cmp, maskOf_getLsbD_zero, v10, v11] at v12
  refine (wp_andW (b := ⟨o.some_.id⟩) (by omega) (by dsimp only; omega)).weaken ?_
  intro w nw _ _ ⟨aw, bw, _, vw⟩
  dsimp only at vw
  rw [v12, ho.some_, maskAnd] at vw
  exact ⟨by omega, bw, vw⟩

theorem wp_auxW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {k : Kinds} {o : Operands} {h rov r1' r2' r3' : BitVec 64} (hk : KOf V k h) (bk : KBelow k n) (ho : OOf V o rov r1' r2' r3') (bo : OBelow o n)
    {r2 rob : W .u64} (c1 : r2.id < n) (c2 : rob.id < n) :
    SemWP V g gVal n es (auxW k o r2 rob) (fun w n' _ => n < n' ∧ w.id < n' ∧ V w.id =
      if decide (r3' ≠ 0#64) then (if isSetN h then SbpfWordSem.fillWord (V r2.id) else V rob.id) else 0#64) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := bk
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := bo
  unfold auxW
  refine (wp_constW _).step ?_
  intro ff n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (wp_andW (by omega) (by omega)).step ?_
  intro byte n2 e2 _ ⟨a2, b2, _, v2⟩
  rw [v1] at v2
  refine (wp_shlW (by omega)).step ?_
  intro f3 n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro b2 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (wp_shlW (by omega)).step ?_
  intro f5 n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro b4 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (wp_shlW (by omega)).step ?_
  intro f7 n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro fill n8 e8 _ ⟨a8, b8, _, v8⟩
  replace v8 : V fill.id = SbpfWordSem.fillWord (V r2.id) := by
    rw [v8, v7, v6, v5, v4, v3, v2]; exact fill_xor _
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro aux0 n9 e9 _ ⟨a9, b9, _, v9⟩
  rw [hk.set, maskOf_getLsbD_zero, v8] at v9
  refine (wp_andW (b := ⟨o.some_.id⟩) (by omega) (by dsimp only; omega)).weaken ?_
  intro w nw _ _ ⟨aw, bw, _, vw⟩
  dsimp only at vw
  rw [v9, ho.some_, maskAnd] at vw
  exact ⟨by omega, bw, vw⟩

theorem wp_calleeW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {k : Kinds} {o : Operands} {h rov r1' r2' r3' : BitVec 64} (hk : KOf V k h) (bk : KBelow k n) (ho : OOf V o rov r1' r2' r3') (bo : OBelow o n)
    {r1 r4 ht : W .u64} (c1 : r1.id < n) (c2 : r4.id < n) (c3 : ht.id < n) :
    SemWP V g gVal n es (calleeW k o r1 r4 ht) (fun p n' _ =>
      let sm := decide (r3' ≠ 0#64)
      let nil := isCmpN h && !sm
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.1.id < n' ∧ p.2.2.2.id < n' ∧
      V p.1.id = (if (isMemN h && sm && !isCmpN h) || nil then BitVec.ofNat 64 rSysCopy
        else if isMemN h && sm then BitVec.ofNat 64 rSysCmp else BitVec.ofNat 64 rSysRet) ∧
      V p.2.1.id = (if nil then V r4.id else if isCmpN h then placeAt rov r1' else V r1.id) ∧
      V p.2.2.1.id = (if nil then 3#64 else r3' - 1#64) ∧
      V p.2.2.2.id = (if isHeightN h then V ht.id else if isCmpN h && sm then V r4.id else 0#64)) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := bk
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, _⟩ := bo
  unfold calleeW regionW
  refine (wp_notW (by omega)).step ?_
  intro nsome n1 e1 _ ⟨a1, b1, _, v1⟩
  rw [ho.some_, SysM.notM] at v1
  refine (wp_andW (by omega) (by omega)).step ?_
  intro nl n2 e2 _ ⟨a2, b2, _, v2⟩
  rw [hk.cmp, v1, SysM.andM] at v2
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro dst0 n3 e3 _ ⟨a3, b3, _, v3⟩
  rw [hk.cmp, maskOf_getLsbD_zero, ho.a] at v3
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro dst n4 e4 _ ⟨a4, b4, _, v4⟩
  rw [v2, maskOf_getLsbD_zero, v3] at v4
  refine (wp_constW _).step ?_
  intro three n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro len n6 e6 _ ⟨a6, b6, _, v6⟩
  rw [v2, maskOf_getLsbD_zero, v5, ho.len1] at v6
  refine (wp_andW (by omega) (by omega)).step ?_
  intro work n7 e7 _ ⟨a7, b7, _, v7⟩
  rw [hk.mem, ho.some_, SysM.andM] at v7
  refine (wp_notW (by omega)).step ?_
  intro ncmp n8 e8 _ ⟨a8, b8, _, v8⟩
  rw [hk.cmp, SysM.notM] at v8
  refine (wp_andW (by omega) (by omega)).step ?_
  intro cw n9 e9 _ ⟨a9, b9, _, v9⟩
  rw [v7, v8, SysM.andM] at v9
  refine (wp_orW (by omega) (by omega)).step ?_
  intro copy n10 e10 _ ⟨a10, b10, _, v10⟩
  rw [v9, v2, SysM.orM] at v10
  refine (wp_andW (by omega) (by omega)).step ?_
  intro cs n11 e11 _ ⟨a11, b11, _, v11⟩
  rw [hk.cmp, ho.some_, SysM.andM] at v11
  refine (wp_constW _).step ?_
  intro z n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro r00 n13 e13 _ ⟨a13, b13, _, v13⟩
  rw [v11, maskOf_getLsbD_zero, v12] at v13
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro r0 n14 e14 _ ⟨a14, b14, _, v14⟩
  rw [hk.height, maskOf_getLsbD_zero, v13] at v14
  refine (wp_constW _).step ?_
  intro cc n15 e15 _ ⟨a15, b15, _, v15⟩
  refine (wp_constW _).step ?_
  intro ck n16 e16 _ ⟨a16, b16, _, v16⟩
  refine (wp_constW _).step ?_
  intro cr n17 e17 _ ⟨a17, b17, _, v17⟩
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro c1 n18 e18 _ ⟨a18, b18, _, v18⟩
  rw [v7, maskOf_getLsbD_zero, v16, v17] at v18
  refine (wp_muxW (by omega) (by omega) (by omega)).step ?_
  intro callee n19 e19 _ ⟨a19, b19, _, v19⟩
  rw [v10, maskOf_getLsbD_zero, v15, v18] at v19
  exact SemWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    v19, v4, v6, v14⟩

theorem wp_recordedW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {h : W .u64} (hh : h.id < n) :
    SemWP V g gVal n es (recordedW h) (fun m n' _ => n < n' ∧ m.id < n' ∧ V m.id = maskOf (isRecordedN (V h.id))) := by
  unfold recordedW
  refine (wp_is hh).step ?_
  intro a n1 e1 _ ⟨a1, b1, v1⟩
  refine (wp_is (h := h) (by omega)).step ?_
  intro c n2 e2 _ ⟨a2, b2, v2⟩
  refine (wp_orW (by omega) b2).step ?_
  intro ac n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (wp_is (h := h) (by omega)).step ?_
  intro d n4 e4 _ ⟨a4, b4, v4⟩
  refine (wp_is (h := h) (by omega)).step ?_
  intro e n5 e5 _ ⟨a5, b5, v5⟩
  refine (wp_orW (by omega) b5).step ?_
  intro de n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (wp_is (h := h) (by omega)).step ?_
  intro f n7 e7 _ ⟨a7, b7, v7⟩
  refine (wp_is (h := h) (by omega)).step ?_
  intro i n8 e8 _ ⟨a8, b8, v8⟩
  refine (wp_orW (by omega) b8).step ?_
  intro fi n9 e9 _ ⟨a9, b9, _, v9⟩
  refine (wp_orW (by omega) b9).step ?_
  intro q n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (wp_orW (by omega) b10).weaken ?_
  intro m n11 e11 _ ⟨a11, b11, _, v11⟩
  exact ⟨by omega, b11, by
    rw [v11, v3, v10, v6, v9, v1, v2, v4, v5, v7, v8, SysM.orM, SysM.orM, SysM.orM, SysM.orM, SysM.orM]; rfl⟩

theorem wp_routeRecW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {inv : W .mask}
    {step number callee units r0 : W .u64} {i : Bool} (h1 : inv.id < n) (h2 : step.id < n) (h3 : number.id < n)
    (h4 : callee.id < n) (h5 : units.id < n) (h6 : r0.id < n) (hv : V inv.id = maskOf i) :
    SemWP V g gVal n es (routeRecW inv step number callee units r0) (fun p n' _ =>
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.id < n' ∧
      V p.1.id = (if i then BitVec.ofNat 64 rRec else V callee.id) ∧
      V p.2.1.id = (if i then V step.id + tick else V units.id) ∧
      V p.2.2.id = (if i then V number.id else V r0.id)) := by
  unfold routeRecW regionW
  refine (wp_constW _).step ?_
  intro k n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (wp_muxW (c := inv) (by omega) b1 (by omega)).step ?_
  intro c n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (wp_addKW (a := step) (by omega)).step ?_
  intro s n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (wp_muxW (c := inv) (by omega) b3 (by omega)).step ?_
  intro u n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (wp_muxW (c := inv) (t := number) (f := r0) (by omega) (by omega) (by omega)).step ?_
  intro r n5 e5 _ ⟨a5, b5, _, v5⟩
  rw [hv, maskOf_getLsbD_zero] at v2 v4 v5
  rw [v1] at v2
  rw [v3] at v4
  exact SemWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, v2, v4, v5⟩

theorem sys_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {es : ESt} {x : In} (h : Holds V x) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨18⟩ true 19 es sysProg (fun w _ _ =>
      if isRecordedN x.imm then InvokeLane b mem sponge K x (V w.id) else SysLane b mem sponge K x (V w.id)) := by
  unfold sysProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have himm : V st₀.imm.id = x.imm := h.imm
  have hcfg : V st₀.cfg.id = x.cfg := h.cfg
  have hfrm : V st₀.frame.id = x.frame := h.frame
  have hopp : V st₀.opPtr.id = x.opPtr := h.opPtr
  have hstp : V st₀.step.id = x.units := h.units
  have hreg : ∀ i < 11, V (st₀.regs.getD i st₀.imm).id = x.regs i := fun i hi => by
    rw [← h.regs i hi]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  have bd : st₀.d.id < 18 := by decide
  have bi : st₀.imm.id < 18 := by decide
  have bc : st₀.cfg.id < 18 := by decide
  have bf : st₀.frame.id < 18 := by decide
  have bo : st₀.opPtr.id < 18 := by decide
  have bs : st₀.step.id < 18 := by decide
  have br1 : (st₀.regs.getD 1 st₀.imm).id < 18 := by decide
  have br2 : (st₀.regs.getD 2 st₀.imm).id < 18 := by decide
  have br3 : (st₀.regs.getD 3 st₀.imm).id < 18 := by decide
  have br4 : (st₀.regs.getD 4 st₀.imm).id < 18 := by decide
  have br5 : (st₀.regs.getD 5 st₀.imm).id < 18 := by decide
  have br6 : (st₀.regs.getD 6 st₀.imm).id < 18 := by decide
  have br7 : (st₀.regs.getD 7 st₀.imm).id < 18 := by decide
  have br8 : (st₀.regs.getD 8 st₀.imm).id < 18 := by decide
  have br9 : (st₀.regs.getD 9 st₀.imm).id < 18 := by decide
  have br10 : (st₀.regs.getD 10 st₀.imm).id < 18 := by decide
  dsimp only
  refine (SemBWP.of_semWP (wp_kindsW (by omega))).step ?_
  intro k n1 e1 _ ⟨a1, bk, hk⟩
  rw [himm] at hk
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id bk
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p2 n2 e2 _ ⟨a2, b2, _, v2⟩
  rw [hcfg] at v2
  refine (bwp_consReadW (p := p2.toConsPtr) (show p2.id < n2 by omega)).step ?_
  intro ⟨tape, rb⟩ n3 e3 _ ⟨a3, b3, c3, v3, _⟩
  obtain ⟨v3, w3⟩ := v3 rfl
  rw [show V p2.toConsPtr.id = x.cfg + 2#64 from v2] at v3 w3
  dsimp only at b3 c3 v3 w3 ⊢
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p3 n4 e4 _ ⟨a4, b4, _, v4⟩
  rw [hcfg] at v4
  refine (bwp_consReadW (p := p3.toConsPtr) (show p3.id < n4 by omega)).step ?_
  intro ⟨rob, rol⟩ n5 e5 _ ⟨a5, b5, c5, v5, _⟩
  obtain ⟨v5, w5⟩ := v5 rfl
  rw [show V p3.toConsPtr.id = x.cfg + 3#64 from v4] at v5 w5
  dsimp only at b5 c5 v5 w5 ⊢
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro p4 n6 e6 _ ⟨a6, b6, _, v6⟩
  rw [hcfg] at v6
  refine (bwp_consReadW (p := p4.toConsPtr) (show p4.id < n6 by omega)).step ?_
  intro ⟨rov, u4⟩ n7 e7 _ ⟨a7, b7, c7, v7, _⟩
  obtain ⟨v7, w7⟩ := v7 rfl
  rw [show V p4.toConsPtr.id = x.cfg + 4#64 from v6] at v7 w7
  dsimp only at b7 c7 v7 w7 ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pb n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (bwp_consReadW (p := pb.toConsPtr) (show pb.id < n8 by omega)).step ?_
  intro ⟨budget, ub⟩ n9 e9 _ ⟨a9, b9, c9, v9, _⟩
  obtain ⟨v9, w9⟩ := v9 rfl
  rw [show V pb.toConsPtr.id = budgetCell from v8] at v9 w9
  dsimp only at b9 c9 v9 w9 ⊢
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pi n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (bwp_consReadW (p := pi.toConsPtr) (show pi.id < n10 by omega)).step ?_
  intro ⟨ui, ilen⟩ n11 e11 _ ⟨a11, b11, c11, v11, _⟩
  obtain ⟨v11, w11⟩ := v11 rfl
  rw [show V pi.toConsPtr.id = sbpfCfgCell + 2#64 from v10] at v11 w11
  dsimp only at b11 c11 v11 w11 ⊢
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro fin n12 e12 _ ⟨a12, b12, _, v12⟩
  rw [w11] at v12
  refine bwp_withGuard_bind (by omega) ?_
  intro g0 m0 e0 z0 _
  rw [hk.height, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ph n13 e13 _ ⟨a13, b13, _, v13⟩
  refine (bwp_consReadW (p := ph.toConsPtr) (show ph.id < n13 by omega)).weaken ?_
  intro ⟨ht, uh⟩ n14 e14 _ ⟨a14, b14, c14, v14, _⟩
  dsimp only at b14 c14 v14 ⊢
  have hht : isHeightN x.imm = true → V ht.id = (mem sysCfgCell).1 := fun h => by
    rw [(v14 (by rw [h]; rfl)).1, show V ph.toConsPtr.id = sysCfgCell from v13]
  refine (bwp_chargeW (by omega) (by omega) (by omega) (by omega) (by omega) hk.mem).step ?_
  intro ⟨units, badQ, badU⟩ n15 e15 _ ⟨a15, b15, c15, d15, q, v15, w15, x15⟩
  dsimp only at b15 c15 d15 v15 w15 x15 ⊢
  rw [hstp] at v15 x15
  rw [hreg 3 (by decide)] at w15
  rw [v9] at x15
  refine (SemBWP.of_semWP (wp_operandsW hk (bk.mono (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).step ?_
  intro o n16 e16 _ ⟨a16, bo, ho, hop⟩
  rw [hreg 1 (by decide), hreg 2 (by decide), hreg 3 (by decide), v7] at ho hop
  rw [w5, hreg 4 (by decide)] at hop
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := id bo
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro zz1 n17 e17 _ ⟨a17, b17, _, v17⟩
  rw [hk.mem, hk.log, SysM.orM] at v17
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro zz2 n18 e18 _ ⟨a18, b18, _, v18⟩
  rw [v17, hk.height, SysM.orM] at v18
  refine (SemBWP.of_semWP (wp_recordedW (h := st₀.imm) (by omega))).step ?_
  intro inv m1 _ _ ⟨i1, j1, vinv⟩
  rw [himm] at vinv
  refine (SemBWP.of_semWP (wp_orW (a := zz2) (b := inv) (by omega) (by omega))).step ?_
  intro zz3 m2 _ _ ⟨i2, j2, _, v18'⟩
  rw [v18, vinv, SysM.orM] at v18'
  refine (SemBWP.of_semWP (wp_notW (a := zz3) (by omega))).step ?_
  intro un m3 _ _ ⟨i3, j3, _, v19⟩
  rw [v18', SysM.notM] at v19
  refine (SemBWP.of_semWP (wp_andW (a := badU) (b := zz2) (by omega) (by omega))).step ?_
  intro ov n19 e19 _ ⟨a19, b19, _, vov⟩
  rw [x15, v18, SysM.andM] at vov
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e <;> subst e <;> (try dsimp only) <;> omega
    · exact Nat.lt_trans (o8 w hw) (by omega)
  intro _ nz ez _ ⟨az, _, hz⟩
  have hz := hz rfl
  have y1 : V un.id = 0#64 := hz ⟨un.id⟩ (by simp)
  have y2 : V badQ.id = 0#64 := hz ⟨badQ.id⟩ (by simp)
  have y3 : V ov.id = 0#64 := hz ⟨ov.id⟩ (by simp)
  obtain ⟨y4, y5, y6, y7⟩ := hop fun w hw => hz w (List.mem_append_right _ hw)
  rw [v19] at y1; rw [w15] at y2; rw [vov] at y3
  replace y1 := zeroM y1; replace y2 := zeroM y2; replace y3 := zeroM y3
  rw [Bool.not_eq_false'] at y1
  unfold succW
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro nx n20 e20 _ ⟨a20, b20, _, v20⟩
  rw [hdid] at v20
  refine (bwp_saveW (r := fun i => st₀.regs.getD i st₀.imm) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro save n21 e21 _ ⟨a21, b21, sv1, sv2, sv3⟩
  rw [hreg 1 (by decide), hreg 2 (by decide), hreg 3 (by decide), hreg 4 (by decide)] at sv1
  rw [hreg 5 (by decide), hreg 6 (by decide), hreg 7 (by decide), hreg 8 (by decide)] at sv2
  rw [hreg 9 (by decide), hreg 10 (by decide), hfrm, v20] at sv3
  refine (SemBWP.of_semWP (wp_modeW hk (bk.mono (by omega)) ho (bo.mono (by omega)))).step ?_
  intro mode n22 e22 _ ⟨a22, b22, v22⟩
  refine (SemBWP.of_semWP (wp_auxW hk (bk.mono (by omega)) ho (bo.mono (by omega)) (by omega) (by omega))).step ?_
  intro aux n23 e23 _ ⟨a23, b23, v23⟩
  rw [hreg 2 (by decide), v5] at v23
  refine (SemBWP.of_semWP (wp_calleeW hk (bk.mono (by omega)) ho (bo.mono (by omega)) (by omega) (by omega) (by omega))).step ?_
  intro ⟨callee, dst, len, r0⟩ n24 e24 _ ⟨a24, b24, c24, d24, f24, v24, w24, x24, y24⟩
  dsimp only at b24 c24 d24 f24 v24 w24 x24 y24 ⊢
  rw [hreg 4 (by decide), hreg 1 (by decide)] at w24
  rw [hreg 4 (by decide)] at y24
  refine (SemBWP.of_semWP (wp_routeRecW (step := st₀.step) (number := st₀.imm) (callee := callee) (units := units) (r0 := r0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) vinv)).step ?_
  intro ⟨callee', units', r0'⟩ n25 e25 _ ⟨a25, b25, c25, d25, v25, w25, x25⟩
  dsimp only at b25 c25 d25 v25 w25 x25 ⊢
  rw [hstp] at w25
  rw [himm] at x25
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e | e | e | e | e | e <;> subst e <;> omega
  intro w _ _ _ ⟨_, _, hrun, _⟩
  have hrun := RunsTo.of_call (hrun rfl)
  simp only [List.map_cons, List.map_nil] at hrun
  by_cases hi : isRecordedN x.imm = true
  · rw [ite_eq_left hi] at v25 w25 x25 ⊢
    rw [v25, w25, x25, hopp, hcfg, w3, v12] at hrun
    exact ⟨V save.id, _, _, _, _, _, sv1, sv2, sv3, hrun⟩
  rw [ite_eq_right hi] at v25 w25 x25 ⊢
  rw [Bool.eq_false_iff.2 hi, Bool.or_false] at y1
  rw [y1, Bool.and_true] at y3
  replace y3 := of_decide_eq_false y3
  rw [v25, w25, x25] at hrun
  have hr0 : V r0.id = if isHeightN x.imm then (mem sysCfgCell).1 else if isCmpN x.imm && decide (x.regs 3 ≠ 0#64) then x.regs 4 else 0#64 := by
    rw [y24]
    cases hh : isHeightN x.imm
    · rfl
    · simp only [↓reduceIte]; exact hht hh
  rw [v24, v15, w24, x24, v22, v23, hopp, hcfg, hr0, w3, v12, ho.src] at hrun
  refine ⟨q, V save.id, fun hm => ?_, y1, by omega, y4, y5, y6, y7, sv1, sv2, sv3, hrun⟩
  rw [hm] at y2
  simpa [show (56 : UInt8).toNat = 56 from rfl] using y2

/-- **`R_15`.** -/
theorem sys_lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} (hb : IsRegion b sysSrc) {x : In} {ret : BitVec 64}
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rSys) x.cell x.units x.carry ret) :
    if isRecordedN x.imm then InvokeLane b mem sponge K x ret else SysLane b mem sponge K x ret :=
  RunsTo.lane1 (Q := fun ret => if isRecordedN x.imm then InvokeLane b mem sponge K x ret else SysLane b mem sponge K x ret) hb h fun _ _ _ h0 h1 hc => sys_wp (holds_of_carry h0 h1 hc)

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.ret_lane
  PanZk.Zkvm.SbpfChipletSound.sys_lane
