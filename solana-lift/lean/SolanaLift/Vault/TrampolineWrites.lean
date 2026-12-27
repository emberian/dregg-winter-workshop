-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanClosedWorld
import SolanaLift.Vault.TrampolineSweep
import SolanaLift.Vault.AbsorbSound
import SolanaLift.Ran.Invoke
import SolanaLift.Ran.Plain
import SolanaLift.Ran.World

/-!
# Scratch memory of the two-call trampoline

A prefix is checked one executed instruction at a time. The hash block position
bounds the dynamic write during padding. The account number bounds the metadata
and info arrays. The checked length survives the first CPI and bounds the copy
and optional trailer for the second call.
-/

namespace SolanaLift.Vault.CleanClosedWorld
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Trampoline

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace Writes
variable {S : Runtime} {g m v : GuestMem} {n d : Nat}
  {W U : List (Nat × Nat)} {a b : List Stm} {s : Stm}

/-- Each statement frames the same ranges, for every successful prefix. -/
inductive Framed (S : Runtime) (W : List (Nat × Nat)) : List Stm → GuestMem → Prop where
  | nil (g : GuestMem) : Flat g → Framed S W [] g
  | cons {g : GuestMem} {s : Stm} {l : List Stm} :
    (∀ {n d v}, Stm.eval S Trampoline.statements (n + 1) d s g = .ok v → Keeps W g v) →
    (∀ {n d v}, Stm.eval S Trampoline.statements (n + 1) d s g = .ok v → Framed S W l v) →
    Framed S W (s :: l) g

theorem Framed.keeps (h : Framed S W a g) (r : Runs S Trampoline.statements a g m) :
    Keeps W g m := by
  induction h with
  | nil _ F => cases r; exact .refl F
  | cons step _ ih =>
    obtain ⟨_, _, v, e, rest⟩ := r.cons
    exact (step e).trans (ih e rest)

theorem Framed.append (h : Framed S W a g)
    (k : ∀ {v}, Runs S Trampoline.statements a g v → Framed S W b v) :
    Framed S W (a ++ b) g := by
  induction h with
  | nil => exact k rfl
  | cons step _ ih =>
    exact .cons step fun {n d v} e => ih e fun r => k ⟨n+1, d, v, e, r⟩

def Contains (U W : List (Nat × Nat)) : Prop :=
  ∀ w ∈ W, ∃ u ∈ U, u.1 ≤ w.1 ∧ w.1 + w.2 ≤ u.1 + u.2

instance (U W : List (Nat × Nat)) : Decidable (Contains U W) :=
  inferInstanceAs (Decidable (∀ w ∈ W, ∃ u ∈ U, u.1 ≤ w.1 ∧ w.1 + w.2 ≤ u.1 + u.2))

theorem Framed.widen (h : Framed S W a g) (sub : Contains U W) : Framed S U a g := by
  induction h with
  | nil _ F => exact .nil _ F
  | cons step _ ih => exact .cons (fun e => (step e).widen sub) (fun e => ih e)

theorem Framed.dynamic (h : Framed S (scratch input) a g) : DynamicWrites S a g := by
  induction h with
  | nil => exact dynamic_nil _ _
  | cons step _ ih =>
    apply dynamic_cons
    · exact fun _ _ _ _ _ e => ⟨scratch input, step e, by decide⟩
    · intro v r
      obtain ⟨_, _, _, e, r⟩ := r.cons
      cases r
      exact ih e

def fixed (W : List (Nat × Nat)) (s : Stm) : Bool :=
  match s.foot with
  | some ws => decide (Contains W ws)
  | none => false

theorem fixed_step (T : Tidy S) (F : Flat g) (check : fixed W s = true)
    (e : s.eval S Trampoline.statements (n + 1) d g = .ok m) : Keeps W g m := by
  unfold fixed at check
  split at check
  · rename_i ws h
    exact (foot_keeps T _ _ _ _ h _ _ F e).widen (of_decide_eq_true check)
  · cases check

theorem fixed_steps (T : Tidy S) (F : Flat g) (check : a.all (fixed W) = true) :
    Framed S W a g := by
  induction a generalizing g with
  | nil => exact .nil _ F
  | cons s l ih =>
    rw [List.all_cons, Bool.and_eq_true] at check
    exact .cons (fun e => fixed_step T F check.1 e)
      (fun e => ih (fixed_step T F check.1 e).flat check.2)

/-- The two parts of scratch on either side of the checked length word. -/
def side := [(walkP, vLen - walkP), (vLen + 8, input - (vLen + 8))]

def posSafe := [(walkP, sPos - walkP), (sPos + 8, vLen - (sPos + 8))]

def HashPos (g : GuestMem) := ∃ p, wd g sPos = some p ∧ p.toNat < 136

def hashStep (s : Stm) : Bool :=
  fixed posSafe s || decide (s = .call fAbsorb) || decide (s = .call fPermute) ||
    match s with
    | .st .b1 a 0 _ => decide (a = Absorb.here)
    | _ => false

theorem hash_step (T : Tidy S) (F : Flat g) (p : HashPos g) (ok : hashStep s = true)
    (e : s.eval S Trampoline.statements (n + 1) d g = .ok m) :
    Keeps side g m ∧ HashPos m := by
  obtain ⟨q, pos, lt⟩ := p
  have hr : Trampoline.statements[fRound]? = some roundF := rfl
  have hp : Trampoline.statements[fPermute]? = some (permuteF fRound) := rfl
  have ha : Trampoline.statements[fAbsorb]? = some (absorbF fPermute) := rfl
  have still : Keeps posSafe g m → Keeps side g m ∧ HashPos m := fun K =>
    ⟨K.widen (by decide), q, (K.wd F (by decide) (by decide)).trans pos, lt⟩
  simp only [hashStep, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with ((static | rfl) | rfl) | pad
  · exact still (fixed_step T F static e)
  · obtain ⟨K, valid⟩ := Absorb.absorb_foot hr hp F pos lt (called_ok ha e)
    exact ⟨K.widen (by decide), valid⟩
  · exact still ((permute_ok hr F (called_ok hp e)).2.widen (by decide))
  · split at pad
    · rename_i addr val
      have addrEq : addr = Absorb.here := of_decide_eq_true pad
      subst addr
      have h := Res.of_ok e
      have p' : wd g sPos = some (.ofNat q.toNat) := by simpa using pos
      simp only [Absorb.here_val p', Option.bind_some, Option.bind_eq_some_iff,
        off_zero, UInt64.add_zero] at h
      obtain ⟨_, -, store⟩ := h
      apply still
      have K := store_keeps F store
      rw [lit_toNat (by unfold lanes shared heap; omega)] at K
      apply K.widen
      intro w hw
      cases List.mem_singleton.mp hw
      refine ⟨(walkP, sPos - walkP), List.mem_cons_self, ?_⟩
      change walkP ≤ lanes + q.toNat ∧ lanes + q.toNat + 1 ≤ walkP + (sPos - walkP)
      have lo : walkP ≤ lanes := by decide
      have hi : lanes + 136 ≤ walkP + (sPos - walkP) := by decide
      omega
    · cases pad

theorem hash_steps (T : Tidy S) (F : Flat g) (pos : HashPos g)
    (check : a.all hashStep = true) : Framed S side a g := by
  induction a generalizing g with
  | nil => exact .nil _ F
  | cons s l ih =>
    rw [List.all_cons, Bool.and_eq_true] at check
    refine .cons (fun e => (hash_step T F pos check.1 e).1) fun e => ?_
    obtain ⟨K, p⟩ := hash_step T F pos check.1 e
    exact ih K.flat p check.2

def checks := beforeClaim.take 13
def auth := beforeClaim.drop 13
def reset := auth.idxOf (put sPos 0)

theorem auth_frame (T : Tidy S) (F : Flat g) : Framed S side auth g := by
  have split_ : auth = auth.take reset ++ put sPos 0 :: auth.drop (reset + 1) := by decide +kernel
  have pre := fixed_steps (a := auth.take reset) (W := side) T F (by decide +kernel)
  rw [split_]
  refine pre.append fun r => ?_
  have F' := (pre.keeps r).flat
  refine .cons (fun e => fixed_step T F' (by decide) e) fun e => ?_
  obtain ⟨_, z, pos, K⟩ := put_word (by decide) F' e
  cases z
  exact hash_steps T K.flat ⟨0, pos, by decide⟩ (by decide +kernel)

/-- The pre-claim dynamic stores are confined for *every* starting flat heap. -/
theorem before_claim (T : Tidy S) (F : Flat g) : DynamicWrites S beforeClaim g := by
  have p := fixed_steps (a := checks) (W := scratch input) T F (by decide +kernel)
  have shape : beforeClaim = checks ++ auth := (List.take_append_drop _ _).symm
  rw [shape]
  exact (p.append (fun r => (auth_frame T (p.keeps r).flat).widen (by decide))).dynamic

/-- The original count byte stays readable after writes to the heap and the
mutable parts of accounts. Both ranges end before the instruction bytes. -/
structure CountOK (g : GuestMem) (D : Nat) : Prop where
  data : wd g dataAt = some (.ofNat D)
  lo : input ≤ D
  hi : D < 2 ^ 40
  count : ∃ x, Trampoline.count.val g = some x ∧ x.toNat ≤ 16

variable {D c l : Nat} {A L : Nat → Nat}

theorem CountOK.keeps (C : CountOK g D) (F : Flat g) (K : Keeps W g m)
    (bounds : ∀ w ∈ W, walkP ≤ w.1 ∧ w.1 + w.2 ≤ D) : CountOK m D := by
  have lo := C.lo
  have hi := C.hi
  have e := (K.wd F (p := dataAt) (by decide) (fun w hw =>
    .inl (Nat.le_trans (by decide : dataAt + 8 ≤ walkP) (bounds w hw).1))).trans C.data
  obtain ⟨x, read, lim⟩ := C.count
  refine ⟨e, lo, hi, x, ?_, lim⟩
  rw [Trampoline.count, w1, ixd, ld_at e, K.load F]
  · rwa [Trampoline.count, w1, ixd, ld_at C.data] at read
  · rw [ofNat_off _ (by decide), lit_toNat (by have : iCount = 546 := rfl; omega)]
    exact fun w hw => .inr (Nat.le_trans (bounds w hw).2 (Nat.le_add_right _ _))

theorem CountOK.scratch (C : CountOK g D) (F : Flat g) (K : Keeps (scratch input) g m) :
    CountOK m D :=
  C.keeps F K fun w hw => by
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨Nat.le_refl _, Nat.le_trans (by decide : walkP + (input - walkP) ≤ input) C.lo⟩

def Short (g : GuestMem) : Prop := ∃ x, wd g vLen = some x ∧ x.toNat ≤ 512

theorem Short.keeps (H : Short g) (F : Flat g) (K : Keeps side g m) : Short m := by
  obtain ⟨x, hx, b⟩ := H
  exact ⟨x, (K.wd F (by decide) (by decide)).trans hx, b⟩

def layoutCheck := must 876 (le (lit Trampoline.before) (at_ countAt))
def limits := must 875 (le (at_ vLen) (lit maxCallData))

theorem checked (T : Tidy S) (F : Flat g) (w : Walked g c A L D l)
    (r : Runs S Trampoline.statements checks g m) :
    6 < c ∧ 481 ≤ l ∧ CountOK m D ∧ Short m ∧ Flat m := by
  have shape : checks = checks.take 4 ++ must 874 (le (lit iAccounts) ixl) ::
      must 875 (le (w1 ixd iTold) 2) :: must 875 (le Trampoline.count (lit maxCallAccounts)) ::
      ((checks.drop 7).take 4 ++ [limits, layoutCheck]) := by decide +kernel
  have pre := fixed_steps (a := checks.take 4) (W := scratch input) T F (by decide +kernel)
  rw [shape] at r
  obtain ⟨u, r0, r⟩ := Runs.cut r
  have K := pre.keeps r0
  obtain ⟨_, _, u1, test1, rest1⟩ := r.cons
  obtain ⟨h1, same1⟩ := must_ok test1
  subst u1
  obtain ⟨_, _, hx, hy, bound⟩ := le_held h1
  cases hx
  rw [ixl, at_val, K.wd F (by decide) (by decide), w.long] at hy
  cases hy
  have high := w.high
  rw [lit_toNat (by decide), lit_toNat (by omega)] at bound
  have len : 481 ≤ l := Nat.le_trans (by decide : 481 ≤ iAccounts) bound
  obtain ⟨_, _, u2, test2, rest2⟩ := rest1.cons
  obtain ⟨-, same2⟩ := must_ok test2
  subst u2
  obtain ⟨_, _, u3, test3, rest3⟩ := rest2.cons
  obtain ⟨h3, same3⟩ := must_ok test3
  subst u3
  obtain ⟨x, _, read, rhs, small⟩ := le_held h3
  cases rhs
  change x.toNat ≤ 16 at small
  have count : CountOK u D := ⟨(K.wd F (by decide) (by decide)).trans w.data,
    (by have := w.low; omega), by omega, x, read, small⟩
  obtain ⟨v, mid, rest4⟩ := Runs.cut rest3
  have K' := (fixed_steps (a := (checks.drop 7).take 4) (W := scratch input) T K.flat (by decide +kernel)).keeps mid
  have cv := count.scratch K.flat K'
  obtain ⟨_, _, v1, test4, rest5⟩ := rest4.cons
  obtain ⟨h4, same4⟩ := must_ok (r := 875) (t := le (at_ vLen) (lit maxCallData)) test4
  subst v1
  obtain ⟨z, _, hz, limit, lim⟩ := le_held h4
  cases limit
  rw [at_val] at hz
  obtain ⟨_, _, v2, test5, last⟩ := rest5.cons
  obtain ⟨h5, same5⟩ := must_ok (r := 876) (t := le (lit Trampoline.before) (at_ countAt)) test5
  change m = v2 at last
  rw [same5] at last
  subst m
  refine ⟨?_, len, cv, ⟨z, hz, lim⟩, K'.flat⟩
  obtain ⟨_, _, lit7, hcnt, many⟩ := le_held h5
  cases lit7
  rw [at_val, (K.trans K').wd F (by decide) (by decide), w.count] at hcnt
  cases hcnt
  have few := w.few
  change 7 ≤ (UInt64.ofNat c).toNat at many
  rw [lit_toNat (by omega)] at many
  exact many

theorem copy_frame (T : Tidy' S) (F : Flat g) {src len : E} {dest : Nat}
    (h : ∀ x : UInt64, len.val g = some x → dest + x.toNat ≤ input) (lo : vLen + 8 ≤ dest)
    (e : (copyN (lit dest) src len).eval S Trampoline.statements (n + 1) d g = .ok m) :
    Keeps side g m := by
  have r : Runs S Trampoline.statements [.sys sysMemcpy [lit dest, src, len]] g m := Runs.one e
  obtain ⟨vs, _, args, call, last⟩ := r.sys
  cases last
  simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at args
  obtain ⟨a, ha, _, ⟨b, -, _, ⟨x, hx, _, hnil, rfl⟩, rfl⟩, rfl⟩ := args
  cases ha
  cases hnil
  have hi := h x hx
  have K := T.moves _ _ _ _ _ _ _ (.inr rfl) F call
  rw [lit_toNat (by have : input < 2^64 := (by decide); omega)] at K
  apply K.widen
  intro w hw
  cases List.mem_singleton.mp hw
  exact ⟨(vLen + 8, input - (vLen + 8)), by decide, lo, by dsimp only; omega⟩

theorem first_bounds (T : Tidy' S) (F : Flat g) (w : Walked g c A L D l)
    (r : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m) :
    6 < c ∧ 481 ≤ l ∧ CountOK m D ∧ Short m ∧ Flat m ∧ Keeps (scratch input) g m := by
  rw [claim_text.1, show beforeClaim = checks ++ auth from (List.take_append_drop _ _).symm,
    List.append_assoc] at r
  obtain ⟨u, pre, r⟩ := Runs.cut r
  obtain ⟨many, len, ct, short, Fu⟩ := checked T.tidy F w pre
  obtain ⟨a, aRun, r⟩ := Runs.cut r
  have Ka := (auth_frame T.tidy Fu).keeps aRun
  obtain ⟨_, _, b, e, r⟩ := r.cons
  have Kb := fixed_step (W := side) T.tidy Ka.flat (by decide) e
  obtain ⟨_, _, z, e, r⟩ := r.cons
  have Kz := copy_frame (dest := vClaimBuf+1) (src := ixd + 1) (len := lit 480) T Kb.flat
    (fun _ h => by cases h; decide) (by decide) e
  have Km := (fixed_steps (a := claimMetas) (W := side) T.tidy Kz.flat (by decide +kernel)).keeps r
  have K := ((Ka.trans Kb).trans Kz).trans Km
  have first := (fixed_steps (a := checks) (W := scratch input) T.tidy F (by decide +kernel)).keeps pre
  exact ⟨many, len, ct.scratch Fu (K.widen (by decide)), short.keeps Fu K, Km.flat,
    first.trans (K.widen (by decide))⟩

/-! ## Computed addresses of the account arrays and optional trailer -/

/-- Words for the current account, and both arrays through the last byte of
the 64-byte trailer. Neither the loop index nor the length word is in here. -/
def buffers := [(vI + 8, vLen - (vI + 8)), (vMetas, vClaimBuf - vMetas)]

def inBuffers (allows : E → Nat → Bool) (s : Stm) : Bool :=
  fixed buffers s || match s with
    | .st w a o _ => decide (o < 32768) && allows a (o + size w)
    | _ => false

def Extent (x : UInt64) (n : Nat) := vMetas ≤ x.toNat ∧ x.toNat + n ≤ vClaimBuf

theorem buffer_steps {p : Nat} {x : UInt64} {allows : E → Nat → Bool}
    (T : Tidy S) (F : Flat g) (read : wd g p = some x)
    (hp : p = vI ∨ p = vLen)
    (ok : ∀ u, wd u p = some x → ∀ a n y, allows a n = true → E.val u a = some y → Extent y n)
    (check : a.all (inBuffers allows) = true) (r : Runs S Trampoline.statements a g m) :
    Keeps buffers g m := by
  induction a generalizing g with
  | nil => cases r; exact .refl F
  | cons s l ih =>
    rw [List.all_cons, Bool.and_eq_true] at check
    obtain ⟨_, _, v, e, r⟩ := r.cons
    have K : Keeps buffers g v := by
      have head := check.1
      unfold inBuffers at head
      rw [Bool.or_eq_true] at head
      rcases head with fixed_ | dynamic
      · exact fixed_step T F fixed_ e
      · split at dynamic
        · rename_i w a o value
          rw [Bool.and_eq_true] at dynamic
          obtain ⟨small, address⟩ := dynamic
          have h := Res.of_ok e
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨y, hy, _, -, store⟩ := h
          obtain ⟨lo, hi⟩ := ok g read a _ y address hy
          have top : vClaimBuf < 2 ^ 64 := by decide
          have K := store_keeps F store
          rw [off_nat (of_decide_eq_true small), add_toNat (by omega)] at K
          apply K.widen
          intro u hu
          cases List.mem_singleton.mp hu
          exact ⟨(vMetas, vClaimBuf - vMetas), by decide, by dsimp only; omega⟩
        · cases dynamic
    exact K.trans (ih K.flat ((K.wd F (p := p) (by rcases hp with rfl | rfl <;> decide)
      (by rcases hp with rfl | rfl <;> decide)).trans read) check.2 r)

def metaPtr := lit vMetas + E.bin .lsh (at_ vI) 4
def infoPtr := lit vInfos + at_ vI * 56
def trailerPtr := lit vSay + at_ vLen
def inSlot (a : E) (n : Nat) := decide ((a = metaPtr ∧ n ≤ 16) ∨ (a = infoPtr ∧ n ≤ 56))
def inTrailer (a : E) (n : Nat) := decide (a = trailerPtr ∧ n ≤ 64)

theorem slot_extent {x : UInt64} (small : x.toNat < 16) (u : GuestMem) (read : wd u vI = some x)
    (a : E) (n : Nat) (y : UInt64) (ok : inSlot a n = true) (val : a.val u = some y) :
    Extent y n := by
  have fits : ∀ i : Fin 16,
      Extent (.ofNat vMetas + Bop.val .lsh (.ofNat i.val) 4) 16 ∧
      Extent (.ofNat vInfos + Bop.val .mul (.ofNat i.val) 56) 56 := by
    unfold Extent
    decide +kernel
  have fit := fits ⟨x.toNat, small⟩
  simp only [UInt64.ofNat_toNat] at fit
  rcases of_decide_eq_true ok with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · have addr : metaPtr.val u = some (.ofNat vMetas + Bop.val .lsh x 4) := by
      change (E.bin .add (lit vMetas) (.bin .lsh (at_ vI) 4)).val u = _
      rw [E.bin_val (by decide), E.bin_val (by decide), at_val, read]; rfl
    rw [addr] at val
    cases val
    exact ⟨fit.1.1, Nat.le_trans (Nat.add_le_add_left hn _) fit.1.2⟩
  · have addr : infoPtr.val u = some (.ofNat vInfos + Bop.val .mul x 56) := by
      change (E.bin .add (lit vInfos) (.bin .mul (at_ vI) 56)).val u = _
      rw [E.bin_val (by decide), E.bin_val (by decide), at_val, read]; rfl
    rw [addr] at val
    cases val
    exact ⟨fit.2.1, Nat.le_trans (Nat.add_le_add_left hn _) fit.2.2⟩

theorem trailer_extent {x : UInt64} (small : x.toNat ≤ 512) (u : GuestMem)
    (read : wd u vLen = some x) (a : E) (n : Nat) (y : UInt64)
    (ok : inTrailer a n = true) (val : a.val u = some y) : Extent y n := by
  obtain ⟨rfl, hn⟩ := of_decide_eq_true ok
  have addr : trailerPtr.val u = some (.ofNat vSay + x) := by
    show ((at_ vLen).val u).map (fun z => .ofNat vSay + z) = _
    rw [at_val, read]; rfl
  rw [addr] at val
  cases val
  have lo : vMetas ≤ vSay := by decide
  have hi : vSay + 512 + 64 = vClaimBuf := rfl
  have top : vClaimBuf < 2 ^ 64 := by decide
  unfold Extent
  rw [UInt64.toNat_add, lit_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def setupEnd := betweenCalls.idxOf (put vI 0)
def setup := betweenCalls.take setupEnd
def rowBody : Stm :=
  match betweenCalls.getD (setupEnd + 1) .skip with
  | .unless _ (.loop b _) => b
  | _ => .skip
def trailer : Stm :=
  match betweenCalls.getD (setupEnd + 3) .skip with
  | .unless _ b => b
  | _ => .skip
def finalWords := betweenCalls.drop (setupEnd + 4)
def rows := Stm.loop rowBody (lt (at_ vI) Trampoline.count)

theorem run_flat {s : Stm} (e : s.eval S Trampoline.statements n d g = .ok m) :
    Runs S Trampoline.statements s.flat g m := by
  have h := Runs.flat (Runs.one e)
  rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h

theorem one_row {x : UInt64} (T : Tidy S) (F : Flat g) (read : wd g vI = some x)
    (small : x.toNat < 16) (e : rowBody.eval S Trampoline.statements (n + 1) d g = .ok m) :
    Keeps side g m := by
  have h := run_flat e
  have shape : rowBody.flat = rowBody.flat.dropLast ++ [put vI (at_ vI + 1)] := by decide +kernel
  rw [shape] at h
  obtain ⟨u, r, last⟩ := Runs.cut h
  have K := buffer_steps (allows := inSlot) (a := rowBody.flat.dropLast)
    T F read (.inl rfl) (slot_extent small) (by decide +kernel) r
  have tail := (fixed_steps (a := [put vI (at_ vI + 1)]) (W := side) T K.flat (by decide)).keeps last
  exact (K.widen (W' := side) (by decide)).trans tail

theorem row_loop (T : Tidy S) : ∀ (n : Nat) {g m : GuestMem} {x : UInt64},
    Flat g → CountOK g D → wd g vI = some x → x.toNat < 16 →
    rows.eval S Trampoline.statements n d g = .ok m → Keeps side g m
  | 0, _, _, _, _, _, _, _, e => by cases e
  | k+1, g, m, x, F, C, read, small, e => by
    unfold rows at e
    obtain ⟨v, step, again⟩ := Res.bind_ok e
    have K := one_row T F read small step
    split at again
    · cases again
    · rename_i loopTest
      have cv := C.scratch F (K.widen (by decide))
      obtain ⟨t, readT, lim⟩ := cv.count
      obtain ⟨i, y, hi, hy, lt⟩ := lt_held loopTest
      rw [readT] at hy
      cases hy
      rw [at_val] at hi
      exact K.trans (row_loop T k K.flat cv hi (by omega) again)
    · cases again; exact K

theorem trailer_frame (T : Tidy S) (F : Flat g) (L : Short g)
    (e : trailer.eval S Trampoline.statements (n + 1) d g = .ok m) :
    Keeps (scratch input) g m := by
  obtain ⟨x, read, bound⟩ := L
  have h := run_flat e
  have shape : trailer.flat = trailer.flat.dropLast ++ [put vLen (at_ vLen + 64)] := by decide +kernel
  rw [shape] at h
  obtain ⟨u, r, last⟩ := Runs.cut h
  have K := buffer_steps (allows := inTrailer) (a := trailer.flat.dropLast)
    T F read (.inr rfl) (trailer_extent bound) (by decide +kernel) r
  have tail := (fixed_steps (a := [put vLen (at_ vLen + 64)]) (W := scratch input)
    T K.flat (by decide)).keeps last
  exact (K.widen (W' := scratch input) (by decide)).trans tail

theorem between_framed (T : Tidy' S) (F : Flat g) (C : CountOK g D) (H : Short g) :
    Framed S (scratch input) betweenCalls g := by
  have shape : betweenCalls = setup ++ put vI 0 :: Stm.unless (eq Trampoline.count 0) rows ::
      copyN (lit vSay) (at_ vData) (at_ vLen) ::
      Stm.unless (ne (w1 ixd iTold) 1) trailer :: finalWords := by decide +kernel
  have pre := fixed_steps (a := setup) (W := side) T.tidy F (by decide +kernel)
  rw [shape]
  refine (pre.widen (U := scratch input) (by decide)).append fun r => ?_
  have K := pre.keeps r
  refine .cons (fun e => fixed_step T.tidy K.flat (by decide) e) fun {_ _ u1} e => ?_
  obtain ⟨_, z, init, step⟩ := put_word (by decide) K.flat e
  cases z
  have K1 := K.trans (step.widen (by decide))
  have ct := C.scratch F (K1.widen (by decide))
  have loop : ∀ {n d v}, (Stm.unless (eq Trampoline.count 0) rows).eval S Trampoline.statements
      (n + 1) d u1 = .ok v → Keeps side u1 v := by
    intro n d v h
    rcases unless_ok h with ⟨-, rfl⟩ | ⟨-, go⟩
    · exact .refl K1.flat
    · exact row_loop T.tidy _ K1.flat ct init (by decide) go
  refine .cons (fun h => (loop h).widen (by decide)) fun {_ _ u2} h => ?_
  have K2 := K1.trans (loop h)
  obtain ⟨x, read, len⟩ := H.keeps F K2
  have copy : ∀ {n d v}, (copyN (lit vSay) (at_ vData) (at_ vLen)).eval S Trampoline.statements
      (n + 1) d u2 = .ok v → Keeps side u2 v := by
    intro n d v h
    refine copy_frame T K2.flat ?_ (by decide) h
    intro y hy
    rw [at_val, read] at hy
    cases hy
    exact Nat.le_trans (Nat.add_le_add_left len _) (by decide)
  refine .cons (fun h => (copy h).widen (by decide)) fun {_ _ u3} h => ?_
  have K3 := K2.trans (copy h)
  have extra : ∀ {n d v}, (Stm.unless (ne (w1 ixd iTold) 1) trailer).eval S Trampoline.statements
      (n + 1) d u3 = .ok v → Keeps (scratch input) u3 v := by
    intro n d v h
    rcases unless_ok h with ⟨-, rfl⟩ | ⟨-, go⟩
    · exact .refl K3.flat
    · exact trailer_frame T.tidy K3.flat (H.keeps F K3) go
  exact .cons (fun h => extra h) (fun h => fixed_steps T.tidy (extra h).flat (by decide +kernel))

theorem between_frame (T : Tidy' S) (F : Flat g) (C : CountOK g D) (H : Short g) :
    DynamicWrites S betweenCalls g := (between_framed T F C H).dynamic

/-! ## Returning CPI accounts

The runtime brings back the owner, balance, data length and data of each
account. A resize can also change the length in SolAccountInfo. Both are
covered by the same frame as the SVM write-back in `Ran.InvokeBack`.
-/

def refreshed (c : Nat) (A L : Nat → Nat) :=
  (vInfos, 56 * maxCallAccounts) ::
    (List.range c).map fun i => (A i + aOwner, span (L i) - aOwner)

def AccountReturn (S : Runtime) : Prop :=
  ∀ {g m v : GuestMem} {c D l : Nat} {A L : Nat → Nat} {args : List UInt64},
    Flat g → Walked g c A L D l → Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m →
    S sysInvoke (.ofNat ixAt :: args) m = some (0, v) → Keeps (refreshed c A L) m v

/-- A callee supplies account images, indexed by the caller's slot and the
corresponding SolAccountInfo. The caller derives all write addresses. -/
structure Update where
  slot : Nat
  info : Fin maxCallAccounts
  image : Svm.Account

def Update.payload (u : Update) (old : Nat) :=
  (Ran.headed u.image).drop aOwner ++ List.replicate (old - u.image.data.size) (0 : UInt8)

/-- Publish the mutable suffix of an account, zeroing the old tail on shrink,
and report its returned size. Resolve every slot against the pre-call memory,
so a repeated slot cannot build a new growth allowance from the first write. -/
def publish (initial : GuestMem) (u : Update) (current : GuestMem) : Option GuestMem :=
  (wd initial countAt).bind fun n =>
    if u.slot < n.toNat then
      (wd initial (table + 8 * u.slot)).bind fun p =>
        (wd initial (p.toNat + aLen)).bind fun old =>
          -- Do not let an unwalked pointer select the heap, wrap around or overwrite the instruction on a later resize.
          if u.image.data.size ≤ old.toNat + growth ∧ input ≤ p.toNat ∧ p.toNat + aOwner < 2^64 ∧
              p.toNat + aOwner + (u.payload old.toNat).length ≤ ((wd initial dataAt).getD 0).toNat ∧
              wd initial (vInfos + 56 * u.info.val) = some (p + .ofNat aKey) ∧
              initial.load .b1 (.ofNat (vMetas + 16 * u.info.val + 8)) = some 1 then
            (Vault.write (u.payload old.toNat) (.ofNat (p.toNat + aOwner)) current).bind fun next =>
              next.store .b8 (.ofNat (vInfos + 56 * u.info.val + 16)) (.ofNat u.image.data.size)
          else none
    else none

theorem publish_keeps {initial : GuestMem} {u : Update}
    (w : Walked initial c A L D l) (F : Flat m) (put : publish initial u m = some v) :
    Keeps (refreshed c A L) m v ∧
    wd v (vInfos + 56 * u.info.val + 16) = some (.ofNat u.image.data.size) := by
  have few := w.few
  unfold publish at put
  rw [w.count, Option.bind_some, lit_toNat (by omega)] at put
  split at put
  · rename_i hi
    have bound := w.walk.top u.slot hi
    have hd := w.high
    have less : A u.slot + aOwner < 2 ^ 64 := by
      simp only [span, aData, aOwner] at bound ⊢
      omega
    have len := w.walk.most u.slot hi
    have l64 : L u.slot < 2^64 := Nat.lt_of_le_of_lt len (by decide)
    rw [w.walk.table u.slot hi, Option.bind_some, lit_toNat (by omega),
      w.walk.len u.slot hi, Option.bind_some, lit_toNat l64] at put
    split at put
    · rename_i ok
      obtain ⟨z, body, sizeWrite⟩ := Option.bind_eq_some_iff.mp put
      have K := (write_ok F body).1
      rw [lit_toNat less] at K
      have payload : Keeps (refreshed c A L) m z := by
        apply K.widen
        intro a ha
        cases List.mem_singleton.mp ha
        refine ⟨(A u.slot + aOwner, span (L u.slot) - aOwner),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u.slot, List.mem_range.mpr hi, rfl⟩), Nat.le_refl _, ?_⟩
        have cap := ok.1
        simp only [Update.payload, List.length_append, List.length_drop, List.length_replicate,
          Ran.headed_length, span, aOwner, aData]
        omega
      refine ⟨payload.trans ?_, store_load K.flat sizeWrite⟩
      have H := store_keeps K.flat sizeWrite
      have max := u.info.isLt
      have top : vInfos + 56 * maxCallAccounts < 2^64 := by decide
      rw [lit_toNat (by omega)] at H
      apply H.widen
      intro a ha
      cases List.mem_singleton.mp ha
      refine ⟨_, List.mem_cons_self, ?_⟩
      change vInfos ≤ vInfos + 56 * u.info.val + 16 ∧
        vInfos + 56 * u.info.val + 16 + 8 ≤ vInfos + 56 * maxCallAccounts
      omega
    · cases put
  · cases put

def publishAll (initial : GuestMem) : List Update → GuestMem → Option GuestMem
  | [], m => some m
  | u :: us, m => (publish initial u m).bind (publishAll initial us)

theorem publish_all_keeps {initial : GuestMem} (w : Walked initial c A L D l)
    {us : List Update} (F : Flat m) (out : publishAll initial us m = some v) :
    Keeps (refreshed c A L) m v := by
  induction us generalizing m with
  | nil => cases out; exact .refl F
  | cons u us ih =>
    obtain ⟨z, one, rest⟩ := Option.bind_eq_some_iff.mp out
    have K := (publish_keeps w F one).1
    exact K.trans (ih K.flat rest)

/-- Use the SVM runtime's plain syscalls with account-image answers for CPI. -/
def accountInvoke (answer : List UInt64 → GuestMem → Option (List Update))
    (vs : List UInt64) (m : GuestMem) : Option (UInt64 × GuestMem) :=
  (answer vs m).bind fun us => (publishAll m us m).map (0, ·)

theorem account_return (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update)) :
    AccountReturn (Ran.runtimeOf clock rent (accountInvoke answer)) := by
  intro g m v c D l A L args F w pre call
  obtain ⟨-, -, -, -, -, K⟩ := first_bounds Ran.runtime_tidy F w pre
  have wm := w.keeps F K (by decide)
  rw [Ran.runtime_invoke] at call
  obtain ⟨us, -, writes⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_, out, same⟩ := Option.map_eq_some_iff.mp writes
  cases same
  exact publish_all_keeps wm K.flat out

/-- Even between invocations, without another walk, a successful write
targets the input region and the bounded length field in the info array.
Neither range includes any of the five balances and counters. -/
theorem publish_stable {initial : GuestMem} {u : Update}
    (F : Flat m) (put : publish initial u m = some v) : Stable m v := by
  unfold publish at put
  obtain ⟨count, -, ok⟩ := Option.bind_eq_some_iff.mp put
  split at ok
  · obtain ⟨p, -, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨old, -, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i fits
      obtain ⟨mid, body, len⟩ := Option.bind_eq_some_iff.mp ok
      have K := (write_ok F body).1
      have H := store_keeps K.flat len
      have low := fits.2.1
      have high := fits.2.2.1
      rw [lit_toNat high] at K
      have max := u.info.isLt
      have top : vInfos + 56 * maxCallAccounts ≤ sInput := by decide
      have cap : sInput < 2^64 := by decide
      rw [lit_toNat (by omega)] at H
      have keep (q : Nat) (lo : sInput ≤ q) (hi : q + 8 ≤ input) : wd v q = wd m q := by
        have small : input < 2^64 := by decide
        refine (H.wd K.flat (by omega) ?_).trans (K.wd F (by omega) ?_)
        · intro x hx
          cases List.mem_singleton.mp hx
          right
          change vInfos + 56 * u.info.val + 16 + 8 ≤ q
          omega
        · intro x hx
          cases List.mem_singleton.mp hx
          left
          exact Nat.le_trans hi (Nat.le_trans low (Nat.le_add_right _ _))
      exact ⟨H.flat, keep _ (by decide) (by decide), keep _ (by decide) (by decide),
        keep _ (by decide) (by decide), keep _ (by decide) (by decide), keep _ (by decide) (by decide)⟩
    · cases ok
  · cases ok

theorem publish_all_stable {initial : GuestMem} {us : List Update}
    (F : Flat m) (out : publishAll initial us m = some v) : Stable m v := by
  induction us generalizing m with
  | nil => cases out; exact ⟨F, rfl, rfl, rfl, rfl, rfl⟩
  | cons u us ih =>
    obtain ⟨z, one, rest⟩ := Option.bind_eq_some_iff.mp out
    obtain ⟨Fz, a1, a2, a3, a4, a5⟩ := publish_stable F one
    obtain ⟨Fv, b1, b2, b3, b4, b5⟩ := ih Fz rest
    exact ⟨Fv, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

/-- Account images returned by any callee preserve the measurements.
This holds for all invocation arities and repeated updates to one slot. -/
theorem account_invocation_frame (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update)) :
    InvocationFrame (Ran.runtimeOf clock rent (accountInvoke answer)) := by
  intro vs a b F call
  rw [Ran.runtime_invoke] at call
  obtain ⟨us, -, writes⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_, out, same⟩ := Option.map_eq_some_iff.mp writes
  cases same
  exact publish_all_stable F out

theorem account_measured_records (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update)) (F : Flat g)
    {a : Nat} (whereOut : wd g (table + 8 * (Trampoline.before + 1)) = some (.ofNat a))
    (lo : input ≤ a) (hi : a < 2^40)
    (e : Trampoline.sweep.eval (Ran.runtimeOf clock rent (accountInvoke answer)) Trampoline.statements (n+1) d g = .ok m) :
    Trampoline.Recorded m ∧ wd m sActual = Trampoline.actual.val g ∧ wd m sChange = Trampoline.unspent.val g ∧
    wd m sSeq = wd g sSeq ∧ wd m sInput = wd g sInput ∧ wd m sOutput = wd g sOutput :=
  measured_records Ran.runtime_tidy.tidy (account_invocation_frame clock rent answer) F whereOut lo hi e

/-- A returned image whose growth would invade another account is rejected,
including on later updates to the same slot. -/
#tooth tooth_return_growth : ∀ {initial current : GuestMem} {c D l : Nat} {A L : Nat → Nat}
    {u : Update}, Walked initial c A L D l → L u.slot + growth < u.image.data.size →
    publish initial u current = none := by
  intro initial current c D l A L u w big
  have few := w.few
  unfold publish
  rw [w.count, Option.bind_some, lit_toNat (by omega)]
  split
  · rename_i hi
    have bound := w.walk.top u.slot hi
    have hd := w.high
    have l64 : L u.slot < 2^64 := Nat.lt_of_le_of_lt (w.walk.most _ hi) (by decide)
    rw [w.walk.table u.slot hi, Option.bind_some, lit_toNat (by omega),
      w.walk.len u.slot hi, Option.bind_some, lit_toNat l64]
    exact if_neg (fun h => Nat.not_le_of_lt big h.1)
  · rfl

open Svm Svm.Sys in
/-- For the SVM's own successful five-account invocation, the write-back
theorem gives the same frame when both versions fit their allocated slots.
The capacity includes the runtime's growth reserve. The info count remains
five even when two slots refer to the same account. -/
theorem svm_return {course : Ran.Course} {writable : Nat → Bool} {ci : CpiInstr}
    {callee : InstrInfo} {U V : TxnCtx} {I : Nat → Nat} {old new : Memory}
    (r : Ran.Ready course m v ixAt vInfos 5 A writable ci callee U V I old new)
    (many : 5 ≤ c)
    (fit : ∀ i, i < 5 → ∀ a b, U.accounts[I i]? = some a → V.accounts[I i]? = some b →
      max a.data.size b.data.size ≤ L i + growth) :
    Keeps (refreshed c A L) m v := by
  obtain ⟨_, after, -⟩ := r.out
  have back := (r.back (refreshed c A L) fun i hi _ a ha _ _ => by
    have live : I i < V.accounts.size := by
      rw [after, Ran.as_many]
      exact (Array.getElem?_eq_some_iff.mp ha).1
    have hb := Array.getElem?_eq_getElem live
    have cap := fit i hi a _ ha hb
    have cell : Ran.Cov (refreshed c A L) (A i + 40) (48 + L i + 10240) := by
      refine ⟨(A i + aOwner, span (L i) - aOwner),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩),
        Nat.le_refl _, ?_⟩
      simp only [span, aOwner, aData, growth]
      omega
    have infos : Ran.Cov (refreshed c A L) vInfos (56 * 5) :=
      ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.add_le_add_left (by decide : 56*5 ≤ 56*maxCallAccounts) _⟩
    unfold growth at cap
    exact ⟨_, hb, .inl (cell.less (by omega) (by omega)),
      .inl (cell.less (by omega) (by omega)), .inl (cell.less (by omega) (by omega)),
      .inr ⟨infos, cell.less (by omega) (by omega)⟩⟩).1
  rw [r.before, r.now]
  exact back.keeps

open Svm Svm.Sys in
/-- For the SVM's own successful CPI of any arity up to `maxCallAccounts`
(including the 8-account SPL and 4-account native `OP_ENQUEUE` calls in
`Trampoline.deposit`), write-back touches only `vInfos` (below `sInput`) and
account regions in `[input, 2^64)`, preserving all five saved sweep words. -/
theorem svm_invocation_stable {course : Ran.Course} {k : Nat} {writable : Nat → Bool}
    {ci : CpiInstr} {callee : InstrInfo} {U V : TxnCtx} {I : Nat → Nat} {old new : Memory}
    (F : Flat m) (r : Ran.Ready course m v ixAt vInfos k A writable ci callee U V I old new)
    (arity : k ≤ maxCallAccounts)
    (inRegion : ∀ i, i < k → input ≤ A i)
    (fit : ∀ i, i < k → ∀ a b, U.accounts[I i]? = some a → V.accounts[I i]? = some b →
      max a.data.size b.data.size ≤ L i + growth) :
    Trampoline.Stable m v := by
  obtain ⟨_, after, -⟩ := r.out
  have back := (r.back (refreshed k A L) fun i hi _ a ha _ _ => by
    have live : I i < V.accounts.size := by
      rw [after, Ran.as_many]
      exact (Array.getElem?_eq_some_iff.mp ha).1
    have hb := Array.getElem?_eq_getElem live
    have cap := fit i hi a _ ha hb
    have cell : Ran.Cov (refreshed k A L) (A i + 40) (48 + L i + 10240) := by
      refine ⟨(A i + aOwner, span (L i) - aOwner),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
        Nat.le_refl _, ?_⟩
      simp only [span, aOwner, aData, growth]
      omega
    have infos : Ran.Cov (refreshed k A L) vInfos (56 * k) :=
      ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.add_le_add_left (Nat.mul_le_mul_left 56 arity) _⟩
    unfold growth at cap
    exact ⟨_, hb, .inl (cell.less (by omega) (by omega)),
      .inl (cell.less (by omega) (by omega)), .inl (cell.less (by omega) (by omega)),
      .inr ⟨infos, cell.less (by omega) (by omega)⟩⟩).1
  have K : Keeps (refreshed k A L) m v := by
    rw [r.before, r.now]
    exact back.keeps
  have top : vInfos + 56 * maxCallAccounts ≤ sInput := by decide
  have keep (q : Nat) (lo : sInput ≤ q) (hi : q + 8 ≤ input) : wd v q = wd m q := by
    have small : input < 2^64 := by decide
    apply K.wd F (by omega)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · right; omega
    · obtain ⟨i, hi_i, rfl⟩ := List.mem_map.mp hw
      left
      exact Nat.le_trans hi (Nat.le_trans (inRegion i (List.mem_range.mp hi_i)) (Nat.le_add_right _ _))
  exact ⟨K.flat, keep _ (by decide) (by decide), keep _ (by decide) (by decide),
    keep _ (by decide) (by decide), keep _ (by decide) (by decide), keep _ (by decide) (by decide)⟩

theorem first_return (T : Tidy' S) (F : Flat g) (w : Walked g c A L D l)
    (frame : AccountReturn S) {args : List UInt64}
    (r : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m)
    (call : S sysInvoke (.ofNat ixAt :: args) m = some (0, v)) :
    Keeps (mutableRanges c A L) m v ∧ CountOK v D ∧ Short v := by
  obtain ⟨-, -, ct, short, Fm, -⟩ := first_bounds T F w r
  have K := frame F w r call
  have range : ∀ z ∈ refreshed c A L, vLen + 8 ≤ z.1 ∧ z.1 + z.2 ≤ D := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by decide, Nat.le_trans (by decide : vInfos + 56 * maxCallAccounts ≤ input) ct.lo⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      have low := w.walk.low i (List.mem_range.mp hi)
      have high := w.walk.top i (List.mem_range.mp hi)
      have lt : vLen + 8 ≤ input := by decide
      simp only [span, aOwner, aData] at high ⊢
      omega
  refine ⟨K.widen ?_, ct.keeps Fm K (fun z hz => ⟨Nat.le_trans
    (by decide : walkP ≤ vLen + 8) (range z hz).1, (range z hz).2⟩), ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨(walkP, input - walkP), List.mem_cons_self, by decide⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨x, read, small⟩ := short
    exact ⟨x, (K.wd Fm (by decide) (fun z hz => .inl (range z hz).1)).trans read, small⟩

theorem between_calls (T : Tidy' S) (F : Flat g) (w : Walked g c A L D l)
    (frame : AccountReturn S) {args : List UInt64}
    (r : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m)
    (call : S sysInvoke (.ofNat ixAt :: args) m = some (0, v)) :
    Keeps (mutableRanges c A L) m v ∧ DynamicWrites S betweenCalls v := by
  obtain ⟨K, ct, short⟩ := first_return T F w frame r call
  exact ⟨K, between_frame T K.flat ct short⟩

/-- An inflated copy length after returning from the vault refutes the
claimed execution, even when the target invocation has not yet started. -/
#tooth tooth_oversize_after_claim : ∀ {S : Runtime} {g m v : GuestMem}
    {c D l : Nat} {A L : Nat → Nat} {args : List UInt64} {x : UInt64},
    Tidy' S → Flat g → Walked g c A L D l → AccountReturn S →
    Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m →
    S sysInvoke (.ofNat ixAt :: args) m = some (0, v) → 512 < x.toNat → wd v vLen ≠ some x := by
  intro S g m v c D l A L args x T F w frame r call big wrong
  obtain ⟨-, -, y, read, small⟩ := first_return T F w frame r call
  rw [wrong] at read
  cases read
  omega

theorem input_key {i : Nat} {g0 : GuestMem} (F : Flat g0) (K : Keeps own_ g0 g)
    (w : Walked g c A L D l) (hi : i < c) (target : OriginalTarget g m i (A i)) :
    DecodedKey g0 m (A i + aKey) ∧
    bytesAt m (.ofNat (A i + aKey)) 32 = bytesAt g0 (.ofNat (A i + aKey)) 32 := by
  have lo := w.walk.low i hi
  have high := w.walk.top i hi
  have lim := w.high
  have beforeInput : heap + 1200 ≤ input := by decide
  have small : A i + aKey + 32 < 2 ^ 64 := by
    simp only [span, aData, aKey] at high ⊢
    omega
  have eq : ∀ p, A i ≤ p → p < 2^64 → wd g p = wd g0 p := fun p lower upper =>
    K.wd F upper fun z hz => by
      cases List.mem_singleton.mp hz
      right
      show heap + 1200 ≤ p
      omega
  obtain ⟨a, b, c, d, h0, h8, h16, h24, decode⟩ := target.decoded
  rw [eq _ (by omega) (by omega)] at h0
  rw [eq _ (by omega) (by omega)] at h8
  rw [eq _ (by omega) (by omega)] at h16
  rw [eq _ (by omega) (by omega)] at h24
  refine ⟨⟨a, b, c, d, h0, h8, h16, h24, decode⟩, target.key.trans (K.bytes ?_ ?_)⟩
  · rw [lit_toNat (by omega)]
    intro z hz
    cases List.mem_singleton.mp hz
    right
    show heap + 1200 ≤ A i + aKey
    omega
  · rw [lit_toNat (by omega)]
    omega

theorem input_claim {g0 : GuestMem} (K : Keeps own_ g0 g) (w : Walked g c A L D l)
    (len : 481 ≤ l) (claim : ClaimInput g m D) : ClaimInput g0 m D := by
  have lo := w.low
  have hi := w.high
  refine ⟨claim.metas, claim.count, claim.data, claim.length, claim.opcode, claim.body.trans (K.bytes ?_ ?_)⟩
  · rw [lit_toNat (by omega)]
    intro z hz
    cases List.mem_singleton.mp hz
    right
    show heap + 1200 ≤ D + 1
    have : heap + 1200 ≤ input := by decide
    omega
  · rw [lit_toNat (by omega)]
    omega

/-- Replay a quiet prefix under the real runtime. This identifies the exact
CPI pre-state to which the length and account-count checks apply. -/
theorem restore (K : LaysOut S) (q : quietSlice a = true) (F : Flat g)
    (r : Runs (S.only fun _ => false) Trampoline.statements a g m) :
    Runs S Trampoline.statements a g m := by
  have funcs : ([1, 2, 3].all fun f => match Trampoline.statements[f]? with
      | some b => (b.only (fun _ => false) [1, 2, 3].contains []).isSome
      | none => true) = true := by decide +kernel
  induction a generalizing g with
  | nil => exact r
  | cons s l ih =>
    unfold quietSlice at q
    rw [List.all_cons, Bool.and_eq_true] at q
    obtain ⟨n, d, v, e, r⟩ := r.cons
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp q.1
    obtain ⟨same, flat⟩ := only_same K (all_only funcs) (n + 1) d s h F (.nil g)
    rw [same] at e
    exact ⟨n + 1, d, v, e, ih q.2 (flat v e).1 r⟩

/-- Account data, even after repeated growth, ends before the instruction.
The table of walked pointers is below the first possible write. -/
theorem account_span (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update)) (F : Flat g)
    (low : input ≤ D) (hi : D < 2^40) (data : wd g dataAt = some (.ofNat D))
    {vs : List UInt64}
    (call : Ran.runtimeOf clock rent (accountInvoke answer) sysInvoke vs g = some (0, v)) :
    Keeps (scratch D) g v := by
  rw [Ran.runtime_invoke] at call
  obtain ⟨us, -, writes⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_, out, same⟩ := Option.map_eq_some_iff.mp writes
  cases same
  suffices all : ∀ {m z : GuestMem} {xs : List Update}, Flat m →
      publishAll g xs m = some z → Keeps (scratch D) m z from all F out
  intro m z xs
  induction xs generalizing m with
  | nil => intro f e; cases e; exact .refl f
  | cons u xs ih =>
    intro f e
    obtain ⟨next, put, rest⟩ := Option.bind_eq_some_iff.mp e
    unfold publish at put
    obtain ⟨cnt, -, ok⟩ := Option.bind_eq_some_iff.mp put
    split at ok
    · obtain ⟨p, -, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨old, -, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · rename_i fits
        obtain ⟨mid, body, len⟩ := Option.bind_eq_some_iff.mp ok
        have K := (write_ok f body).1
        have H := store_keeps K.flat len
        have left := fits.2.1
        have right := fits.2.2.2.1
        rw [data, Option.getD_some, lit_toNat (by omega)] at right
        have below : walkP ≤ input := by decide
        have info := u.info.isLt
        have top : vInfos + 56 * maxCallAccounts ≤ input := by decide
        have start : walkP ≤ vInfos := by decide
        rw [lit_toNat fits.2.2.1] at K
        rw [lit_toNat (by omega)] at H
        refine Keeps.trans (W := scratch D) ?_ (ih H.flat rest)
        refine (K.widen ?_).trans (H.widen ?_)
        · intro x hx
          cases List.mem_singleton.mp hx
          refine ⟨(walkP, D - walkP), List.mem_singleton_self _, ?_⟩
          simp only
          omega
        · intro x hx
          cases List.mem_singleton.mp hx
          refine ⟨(walkP, D - walkP), List.mem_singleton_self _, ?_⟩
          simp only [size]
          omega
      · cases ok
    · cases ok

theorem mode_at {g₀ : GuestMem} (F : Flat g₀) (start : Began g₀ g c A L D l)
    (K : Keeps (scratch D) g m) :
    Trampoline.mode.val m = g₀.load .b1 (.ofNat (D + iTold)) := by
  have hi := start.walked.high
  have lo := start.walked.low
  have data := (K.wd start.flat (p := dataAt) (by decide)
    (fun w hw => by cases List.mem_singleton.mp hw; exact .inl (by decide : dataAt + 8 ≤ walkP))).trans start.walked.data
  rw [Trampoline.mode, w1, ixd, ld_at data, ofNat_off _ (by decide), K.load start.flat, start.kept.load F]
  · rw [lit_toNat (by have : iTold = 545 := rfl; omega)]
    intro a ha
    cases List.mem_singleton.mp ha
    exact .inr (Nat.le_trans (by decide : heap + 1200 ≤ input) (by omega))
  · rw [lit_toNat (by have : iTold = 545 := rfl; omega)]
    intro a ha
    cases List.mem_singleton.mp ha
    have below : walkP ≤ input := by decide
    exact .inr (show walkP + (D - walkP) ≤ D + iTold by omega)

theorem extend_scratch (lo : input ≤ D) (K : Keeps (scratch input) g m) : Keeps (scratch D) g m := by
  apply K.widen
  intro x hx
  cases List.mem_singleton.mp hx
  exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.add_le_add_left (Nat.sub_le_sub_right lo _) _⟩

/-- Count the output account from the actual mode byte and the checked
account equation. Even an empty venue list would have seven extra slots. -/
theorem sweep_slots {g₀ : GuestMem} (F : Flat g₀) (start : Began g₀ g c A L D l)
    (T : Tidy' S) (r : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m)
    (mode2 : g₀.load .b1 (.ofNat (D + iTold)) = some 2) :
    Trampoline.before + 1 < c := by
  rw [claim_text.1, show beforeClaim = checks ++ auth from (List.take_append_drop _ _).symm,
    List.append_assoc] at r
  obtain ⟨u, pre, rest⟩ := Runs.cut r
  have K := (fixed_steps (a := checks) (W := scratch input) T.tidy start.flat (by decide +kernel)).keeps pre
  obtain ⟨-, -, ct, -, -⟩ := checked T.tidy start.flat start.walked pre
  have modeRead := (mode_at F start (extend_scratch ct.lo K)).trans mode2
  obtain ⟨x, hx, small⟩ := ct.count
  have shape : auth = must 876 (eq (at_ countAt)
      (Trampoline.count + lit Trampoline.before + sweeping * 7)) :: auth.drop 1 := by decide +kernel
  rw [shape, List.cons_append] at rest
  obtain ⟨_, _, _, one, -⟩ := rest.cons
  obtain ⟨_, hcount, rhs⟩ := eq_held (must_ok one).1
  rw [at_val, K.wd start.flat (by decide) (by decide), start.walked.count] at hcount
  cases hcount
  have size : UInt64.ofNat c = x + 7 + 7 := by
    have val : (Trampoline.count + lit Trampoline.before + sweeping * 7).val u = some (x + 7 + 7) := by
      change (E.bin .add (.bin .add Trampoline.count (lit Trampoline.before)) (.bin .mul (.bin .rsh Trampoline.mode 1) 7)).val u = _
      rw [E.bin_val (by decide), E.bin_val (by decide), E.bin_val (by decide), E.bin_val (by decide), modeRead, hx]
      rfl
    exact Option.some.inj (rhs.symm.trans val)
  have countEq := congrArg UInt64.toNat size
  have few := start.walked.few
  rw [lit_toNat (by omega), UInt64.toNat_add, UInt64.toNat_add, show (7 : UInt64).toNat = 7 from rfl] at countEq
  change 7 + 1 < c
  omega

theorem account_copy (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update))
    (a b n : UInt64) (u : GuestMem) (z : UInt64) (v : GuestMem) (F : Flat u)
    (h : Ran.runtimeOf clock rent (accountInvoke answer) sysMemcpy [a, b, n] u = some (z, v)) :
    bytesAt v a n.toNat = bytesAt u b n.toNat := by
  replace h := (Ran.runtime_some (by decide) h).2
  rw [Ran.plain_copy, Ran.doCopy] at h
  split at h
  · have e := (write_ok F (Ran.wrote h).2).2
    rwa [bytesAt_length] at e
  · cases h

theorem account_layout (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update)) :
    LaysOut (Ran.runtimeOf clock rent (accountInvoke answer)) := by
  intro name vs g r g' F h
  by_cases inv : name = sysInvoke
  · subst name
    rw [Ran.runtime_invoke] at h
    obtain ⟨_, -, writes⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, out, same⟩ := Option.map_eq_some_iff.mp writes
    cases same
    exact (publish_all_stable F out).1
  have run := (Ran.runtime_some inv h).2
  have T : Tidy' (Ran.runtimeOf clock rent (accountInvoke answer)) := Ran.runtime_tidy
  cases ho : outArgs name with
  | some l => exact (T.tidy _ _ _ _ _ _ F ho h).flat
  | none =>
    unfold Ran.plain at run
    split at run <;> first | subst name; cases ho | skip
    split at run <;> first | subst name; cases ho | skip
    split at run <;> first | subst name; cases ho | skip
    split at run <;> first | subst name; cases ho | skip
    split at run <;> first | subst name; cases ho | skip
    split at run
    · subst name
      match vs, run with
      | [a, b, n], _ => exact (T.moves _ _ _ _ _ _ _ (.inr rfl) F h).flat
      | [], q | [_], q | [_, _], q | _ :: _ :: _ :: _ :: _, q => cases q
    split at run
    · subst name
      match vs, run with
      | [a, b, n], _ => exact (T.slides _ _ _ _ _ _ F h).flat
      | [], q | [_], q | [_, _], q | _ :: _ :: _ :: _ :: _, q => cases q
    split at run
    · subst name
      match vs, run with
      | [a, b, n], _ => exact (T.moves _ _ _ _ _ _ _ (.inl rfl) F h).flat
      | [], q | [_], q | [_, _], q | _ :: _ :: _ :: _ :: _, q => cases q
    split at run <;> first | subst name; cases ho | skip
    split at run
    · subst name
      match vs, run with
      | [a, b, n], _ => exact (T.points _ _ _ _ _ _ F h).flat
      | [], q | [_], q | [_, _], q | _ :: _ :: _ :: _ :: _, q => cases q
    split at run
    · subst name; cases ho
    · cases run

#assert_std_axioms account_copy account_layout

/-- Preserve all instruction bytes, including the order's suffix, together
with the words selecting those bytes. This covers both enqueue returns. -/
def OriginalInstruction (g₀ m : GuestMem) (D l : Nat) : Prop :=
  wd m dataAt = some (.ofNat D) ∧ wd m lenAt = some (.ofNat l) ∧
  ∀ (a : UInt64) (w : MemWidth), D ≤ a.toNat → m.load w a = g₀.load w a

theorem original_instruction {g₀ : GuestMem} (F : Flat g₀) (start : Began g₀ g c A L D l)
    (K : Keeps (scratch D) g m) : OriginalInstruction g₀ m D l := by
  have lo := start.walked.low
  have below : walkP ≤ input := by decide
  refine ⟨(K.wd start.flat (by decide) (fun a ha => by cases List.mem_singleton.mp ha; exact .inl (by decide : dataAt + 8 ≤ walkP))).trans start.walked.data,
    (K.wd start.flat (by decide) (fun a ha => by cases List.mem_singleton.mp ha; exact .inl (by decide : lenAt + 8 ≤ walkP))).trans start.walked.long, ?_⟩
  intro a w high
  refine (K.load start.flat (a := a) (w := w) ?_).trans (start.kept.load F ?_)
  · intro x hx
    cases List.mem_singleton.mp hx
    exact .inr (show walkP + (D - walkP) ≤ a.toNat by omega)
  · intro x hx
    cases List.mem_singleton.mp hx
    exact .inr (Nat.le_trans (by decide : heap + 1200 ≤ input) (by omega))

def withinInput : Stm → Bool
  | .seq a b => withinInput a && withinInput b
  | .unless _ b => withinInput b
  | .sys name args => name == sysInvoke || fixed (scratch input) (.sys name args)
  | s => fixed (scratch input) s

theorem sweep_frame (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update)) (F : Flat g)
    (lo : input ≤ D) (hi : D < 2^40) (data : wd g dataAt = some (.ofNat D))
    (h : withinInput s = true)
    (e : s.eval (Ran.runtimeOf clock rent (accountInvoke answer)) Trampoline.statements (n+1) d g = .ok m) :
    Keeps (scratch D) g m := by
  induction s generalizing g m with
  | seq a b ha hb =>
    obtain ⟨u, x, y⟩ := Res.bind_ok (show (a.eval (Ran.runtimeOf clock rent (accountInvoke answer))
        Trampoline.statements (n+1) d g).bind (b.eval (Ran.runtimeOf clock rent (accountInvoke answer))
        Trampoline.statements (n+1) d) = .ok m from e)
    simp only [withinInput, Bool.and_eq_true] at h
    have K := ha F data h.1 x
    have same := (K.wd F (p := dataAt) (by decide)
      (fun w hw => by cases List.mem_singleton.mp hw; exact .inl (by decide : dataAt + 8 ≤ walkP))).trans data
    exact K.trans (hb K.flat same h.2 y)
  | «unless» t b ih =>
    rcases unless_ok e with ⟨-, rfl⟩ | ⟨-, run⟩
    · exact .refl F
    exact ih F data h run
  | sys name args =>
    simp only [withinInput, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | small
    · have a := Res.of_ok e
      simp only [Option.bind_eq_some_iff] at a
      obtain ⟨vs, _, ⟨x, v⟩, hv, z⟩ := a
      split at z
      · cases z
        rename_i zero
        dsimp only at zero
        subst x
        exact account_span clock rent answer F lo hi data hv
      · cases z
    exact extend_scratch lo (fixed_step Ran.runtime_tidy.tidy F small e)
  | _ => exact extend_scratch lo (fixed_step Ran.runtime_tidy.tidy F h e)

#assert_std_axioms original_instruction sweep_frame

/-- What the runtime actually sees at the enqueue call. The amount word
is compared with the measurement surviving in the final memory. -/
def EnqueueHeader (final : GuestMem) (spl : Bool) (pre : GuestMem) : Prop :=
  pre.load .b1 (.ofNat vClaimBuf) = some 2 ∧
  wd pre (vClaimBuf + 33) = wd final (if spl then sActual else sChange) ∧
  TargetsAccount (table + 40) pre ∧
  wd pre (ixAt + 24) = some (.ofNat vClaimBuf) ∧
  wd pre (ixAt + 32) = some (.ofNat Clean.enqueueHeaderIxLen)

theorem prepare_next {a b : Stm}
    (e : (preparing (.seq a b)).eval S Trampoline.statements (n+1) d g = .ok m) :
    ∃ v, a.eval S Trampoline.statements (n+1) d g = .ok v ∧
      (preparing b).eval S Trampoline.statements (n+1) d v = .ok m := Res.bind_ok e

/-- The remainder of the header and the CPI buffers leave the tag and
eight amount bytes alone. -/
def headerSpace := [(0, vClaimBuf), (vClaimBuf + 1, 32), (vClaimBuf + 41, sInput - (vClaimBuf + 41))]

theorem amount_at_invoke (T : Tidy S) (I : InvocationFrame S) (F : Flat g)
    {spl : Bool} (e : (preparing (deposit spl)).eval S Trampoline.statements (n+1) d g = .ok m) :
    m.load .b1 (.ofNat vClaimBuf) = some 2 ∧
    wd m (vClaimBuf + 33) = wd m (if spl then sActual else sChange) := by
  obtain ⟨u, fund, rest⟩ := prepare_next e
  obtain ⟨v, clear, rest⟩ := prepare_next rest
  obtain ⟨w, tag, rest⟩ := prepare_next rest
  obtain ⟨y, amount, rest⟩ := prepare_next rest
  have Fu := (stable_words T I F (by cases spl <;> decide +kernel) fund).1
  have Fv := (below_stable T Fu (by decide +kernel) clear).1
  have store : v.store .b1 (.ofNat vClaimBuf) 2 = some w := Res.of_ok tag
  have Fw := (store_keeps Fv store).flat
  obtain ⟨p, read, written, K⟩ := put_ok Fw amount
  have H := fixed_step (W := headerSpace) T K.flat (by cases spl <;> decide +kernel) rest
  constructor
  · rw [H.load K.flat (by decide), K.load Fw (by decide), store_load_low Fv store]
    decide +kernel
  · rw [at_val] at read
    rw [H.wd K.flat (by decide) (by decide), H.wd K.flat (by cases spl <;> decide) (by cases spl <;> decide),
      K.wd Fw (p := if spl then sActual else sChange) (by cases spl <;> decide) (by cases spl <;> decide), read]
    exact written

/-- The pointer and length are read from the populated SolInstruction. -/
theorem enqueue_data (T : Tidy S) (I : InvocationFrame S) (F : Flat g)
    {spl : Bool} (e : (preparing (deposit spl)).eval S Trampoline.statements (n+1) d g = .ok m) :
    TargetsAccount (table + 40) m ∧
    wd m (ixAt + 24) = some (.ofNat vClaimBuf) ∧
    wd m (ixAt + 32) = some (.ofNat Clean.enqueueHeaderIxLen) := by
  let row := (preparing (deposit spl)).flat
  have r : Runs S Trampoline.statements row g m := run_flat e
  have shape : row = row.take (row.length - 8) ++ [
      put ixAt (acct 5 + lit aKey), put (ixAt + 8) (lit vMetas), put (ixAt + 16) (lit (if spl then 8 else 4)),
      put (ixAt + 24) (lit vClaimBuf), put (ixAt + 32) (lit Clean.enqueueHeaderIxLen),
      put signersAt (lit slices), put (signersAt + 8) (lit 4), .skip] := by
    unfold row
    cases spl <;> decide +kernel
  rw [shape] at r
  obtain ⟨u, front, r⟩ := Runs.cut r
  have flatFront : ∀ {a : List Stm} {g m : GuestMem},
      a.all protectedWords = true → Flat g → Runs S Trampoline.statements a g m → Flat m := by
    intro a b z h f go
    induction a generalizing b with
    | nil => cases go; exact f
    | cons s t ih =>
      obtain ⟨_, _, _, step, rest⟩ := go.cons
      rw [List.all_cons, Bool.and_eq_true] at h
      exact ih h.2 (stable_words T I f h.1 step).1 rest
  have Fu := flatFront (by unfold row; cases spl <;> decide +kernel) F front
  obtain ⟨_, _, _, main, r⟩ := r.cons
  obtain ⟨_, _, _, metas, r⟩ := r.cons
  obtain ⟨_, _, _, width, r⟩ := r.cons
  obtain ⟨_, _, _, e1, r⟩ := r.cons
  obtain ⟨_, _, _, e2, r⟩ := r.cons
  obtain ⟨_, _, _, e3, r⟩ := r.cons
  obtain ⟨_, _, _, e4, r⟩ := r.cons
  obtain ⟨_, _, _, e5, r⟩ := r.cons
  cases r
  obtain ⟨_, addr, dest, K0⟩ := put_word (by decide) Fu main
  obtain ⟨a, _, slot, key, rfl⟩ := E.bin_some addr
  cases key
  change (at_ (table + 40)).val u = some a at slot
  rw [at_val] at slot
  obtain ⟨_, -, -, Ka⟩ := put_word (by decide) K0.flat metas
  obtain ⟨_, -, -, Kb⟩ := put_word (by decide) Ka.flat width
  obtain ⟨_, h1, w1, K1⟩ := put_word (by decide) Kb.flat e1
  obtain ⟨_, h2, w2, K2⟩ := put_word (by decide) K1.flat e2
  obtain ⟨_, -, -, K3⟩ := put_word (by decide) K2.flat e3
  obtain ⟨_, -, -, K4⟩ := put_word (by decide) K3.flat e4
  cases e5
  refine ⟨⟨a, ?_, ?_⟩, ?_, ?_⟩
  · rw [K4.wd K3.flat (by decide) (by decide), K3.wd K2.flat (by decide) (by decide),
      K2.wd K1.flat (by decide) (by decide), K1.wd Kb.flat (by decide) (by decide),
      Kb.wd Ka.flat (by decide) (by decide), Ka.wd K0.flat (by decide) (by decide),
      K0.wd Fu (by decide) (by decide), slot]
  · rw [K4.wd K3.flat (by decide) (by decide), K3.wd K2.flat (by decide) (by decide),
      K2.wd K1.flat (by decide) (by decide), K1.wd Kb.flat (by decide) (by decide),
      Kb.wd Ka.flat (by decide) (by decide), Ka.wd K0.flat (by decide) (by decide)]
    exact dest
  · rw [K4.wd K3.flat (by decide) (by decide), K3.wd K2.flat (by decide) (by decide),
      K2.wd K1.flat (by decide) (by decide), w1]
    exact h1.symm
  · rw [K4.wd K3.flat (by decide) (by decide), K3.wd K2.flat (by decide) (by decide), w2]
    exact h2.symm

theorem sent_header (T : Tidy S) (I : InvocationFrame S) (F : Flat g)
    {spl : Bool} (h : Enqueued S (n+1) d spl g m) :
    Stable g m ∧ Enqueued S (n+1) d spl g m (EnqueueHeader m) := by
  obtain ⟨pre, prep, invoke, -⟩ := h
  obtain ⟨Fu, a1, a2, a3, a4, a5⟩ := stable_words T I F (by cases spl <;> decide +kernel) prep
  obtain ⟨Fm, b1, b2, b3, b4, b5⟩ := I _ _ _ Fu invoke
  obtain ⟨tag, amount⟩ := amount_at_invoke T I F prep
  refine ⟨⟨Fm, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩,
    pre, prep, invoke, tag, amount.trans ?_, enqueue_data T I F prep⟩
  cases spl
  · exact b3.symm
  · exact b4.symm

/-- The first operation sends the proceeds. A nonzero remainder sends the
change in the same execution. Both amounts match the final measurements. -/
theorem sent_amounts (T : Tidy S) (I : InvocationFrame S) (F : Flat g)
    (h : Deposited S g m) : Deposited S g m (EnqueueHeader m) := by
  obtain ⟨k, depth, saved, measured, seen, sized, ready, mid, save, measure, protection, sizeOk,
    rentOk, first, second⟩ := h
  have Fs := (put_word (by decide) F save).choose_spec.2.2.flat
  have Fa := (put_word (by decide) Fs measure).choose_spec.2.2.flat
  have Fc := (stable_words T I Fa (by decide +kernel) protection).1
  have Fz := (stable_words T I Fc (by decide +kernel) sizeOk).1
  have Fr := (stable_words T I Fz (by decide +kernel) rentOk).1
  obtain ⟨stable, paid⟩ := sent_header T I Fr first
  refine ⟨k, depth, saved, measured, seen, sized, ready, mid, save, measure, protection, sizeOk, rentOk, ?_⟩
  rcases second with ⟨hz, rfl⟩ | ⟨hn, back⟩
  · exact ⟨paid, .inl ⟨hz, rfl⟩⟩
  obtain ⟨⟨-, -, -, -, same, -⟩, done⟩ := sent_header T I stable.1 back
  obtain ⟨pre, prep, invoke, tag, amount, data⟩ := paid
  exact ⟨⟨pre, prep, invoke, tag, amount.trans same.symm, data⟩, .inr ⟨hn, done⟩⟩

#assert_std_axioms prepare_next amount_at_invoke enqueue_data sent_header sent_amounts

end Writes

open Writes

/-- In an accepted run of the emitted trampoline the first invocation claims
against the input's vault program, and the second invokes the original target.
The walk, account and instruction size checks, and both dynamic scratch bounds
follow from the code. Only runtime memory and syscall laws are required. -/
theorem trampoline_accepted_claims_first {out : Assembled} (b : Trampoline.build = .ok out)
    {h : SyscallHandler} {S : Runtime} (hS : Answers h S) {vm v : VmState}
    (V : Entry vm) (F : Flat vm.mem) (K : LaysOut S) (T : Tidy' S)
    (cp : ∀ a b n u z v, Flat u → S sysMemcpy [a, b, n] u = some (z, v) →
      bytesAt v a n.toNat = bytesAt u b n.toNat)
    (frame : AccountReturn S) {k : Nat} (e : Accepts out.prog h k vm v) :
    ∃ n u g c A L D l m1 m2 m3 v2 returned,
      accounts.eval S Trampoline.statements (n + 1) 0 vm.mem = .ok u ∧
      (put tagAt (w1 ixd)).eval S Trampoline.statements (n + 1) 0 u = .ok g ∧
      Trampoline.execute.eval S Trampoline.statements n 1 g = .ok returned ∧
      Trampoline.afterTarget.eval S Trampoline.statements (n + 1) 0 returned = .ok v.mem ∧
      ((ne Trampoline.mode 2).val returned = some false → Trampoline.Swept S returned v.mem) ∧
      Began vm.mem g c A L D l ∧ 6 < c ∧ 481 ≤ l ∧ DynamicWrites S beforeClaim g ∧
      Runs (S.only fun _ => false) Trampoline.statements (trampRow.take firstInvokeIdx) g m1 ∧
      TargetsAccount (table + 40) m1 ∧ OriginalTarget g m1 5 (A 5) ∧
      DecodedKey vm.mem m1 (A 5 + aKey) ∧
      bytesAt m1 (.ofNat (A 5 + aKey)) 32 = bytesAt vm.mem (.ofNat (A 5 + aKey)) 32 ∧
      ClaimInput vm.mem m1 D ∧
      S sysInvoke [.ofNat ixAt, .ofNat vInfos, 5, .ofNat signersAt, 1] m1 = some (0, m2) ∧
      DynamicWrites S betweenCalls m2 ∧ Short m2 ∧
      Runs (S.only fun _ => false) Trampoline.statements betweenCalls m2 m3 ∧
      TargetsAccount (table + 48) m3 ∧ OriginalTarget g m3 6 (A 6) ∧
      DecodedKey vm.mem m3 (A 6 + aKey) ∧
      bytesAt m3 (.ofNat (A 6 + aKey)) 32 = bytesAt vm.mem (.ofNat (A 6 + aKey)) 32 ∧
      S sysInvoke (.ofNat ixAt :: v2) m3 = some (0, returned) := by
  have main := CleanClosedWorld.trampoline_accepted b hS V e
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    cases k with
    | zero => cases main
    | succ n => exact ⟨n, rfl⟩
  unfold Trampoline.main at main
  obtain ⟨u, walkedRun, rest1⟩ := all_ok main
  obtain ⟨c, A, L, D, l, Ku, wu⟩ := walked F walkedRun
  obtain ⟨u1, test1, rest2⟩ := all_ok rest1
  obtain ⟨-, same1⟩ := must_ok test1
  subst u1
  obtain ⟨g, putTag, rest3⟩ := all_ok rest2
  obtain ⟨_, -, -, Kt⟩ := put_word (p := tagAt) (by decide) Ku.flat putTag
  have w := wu.keeps Ku.flat Kt (by decide)
  have Kg := Ku.trans (Kt.widen (by decide))
  obtain ⟨g1, test2, rest4⟩ := all_ok rest3
  obtain ⟨returned, call, tailRun⟩ := all_ok rest4
  obtain ⟨-, same2⟩ := must_ok test2
  subst g1
  have exec := called_ok (k := fExecute) (b := Trampoline.execute) (fs := Trampoline.statements) rfl call
  have whole : Runs S Trampoline.statements trampRow g returned := run_flat exec
  rw [← List.take_append_drop firstInvokeIdx trampRow] at whole
  obtain ⟨_, first, -⟩ := Runs.cut whole
  obtain ⟨many, len, -⟩ := first_bounds T Kg.flat w first
  obtain ⟨m1, m2, m3, v2, r1, t1, key1, claim, i1, r2, t2, key2, i2⟩ :=
    trampoline_claims_first K Kg.flat w many len T cp (before_claim T.tidy Kg.flat)
      (fun _ _ _ r c => between_calls T Kg.flat w frame r c) exec
  have q : quietSlice (trampRow.take firstInvokeIdx) = true := by decide +kernel
  have real := restore K q Kg.flat r1
  obtain ⟨frame2, ct2, len2⟩ := first_return T Kg.flat w frame real i1
  obtain ⟨read1, bytes1⟩ := input_key F Kg w (by omega : 5 < c) key1
  obtain ⟨read2, bytes2⟩ := input_key F Kg w many key2
  have swept : (ne Trampoline.mode 2).val returned = some false → Trampoline.Swept S returned v.mem := by
    intro mode2
    rcases unless_ok (t := ne Trampoline.mode 2) (s := Trampoline.sweep) tailRun with ⟨plain, -⟩ | ⟨-, run⟩
    · rw [mode2] at plain
      cases plain
    · exact Trampoline.sweep_ok run
  exact ⟨n, u, g, c, A, L, D, l, m1, m2, m3, v2, returned, walkedRun, putTag, exec, tailRun, swept,
    ⟨Kg.flat, w, Kg⟩, many, len, before_claim T.tidy Kg.flat, r1, t1, key1,
    read1, bytes1, input_claim Kg w len claim, i1, between_frame T frame2.flat ct2 len2,
    len2, r2, t2, key2, read2, bytes2, i2⟩

/-- From the mode byte in the *original instruction* to both final records.
There is no premise about the output account address, the mode remaining
unchanged at the venue, or agreement between the callee and a quote.
The runtime returns account images and cannot write instruction bytes. -/
theorem trampoline_partial_fill_conserves_and_reenqueues
    (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (answer : List UInt64 → GuestMem → Option (List Update))
    {out : Assembled} (b : Trampoline.build = .ok out)
    {h : SyscallHandler} (hS : Answers h (Ran.runtimeOf clock rent (accountInvoke answer)))
    {vm v : VmState} (V : Entry vm) (F : Flat vm.mem)
    {k : Nat} (e : Accepts out.prog h k vm v) :
    let S := Ran.runtimeOf clock rent (accountInvoke answer)
    Clean.statements.all Clean.outsideOnly = true ∧
    ∃ n g c A L D l pre paid target args returned,
      Began vm.mem g c A L D l ∧
      ClaimInput vm.mem pre D ∧ OriginalTarget g pre 5 (A 5) ∧
      S sysInvoke [.ofNat ixAt, .ofNat vInfos, 5, .ofNat signersAt, 1] pre = some (0, paid) ∧
      Runs (S.only fun _ => false) Trampoline.statements betweenCalls paid target ∧
      OriginalTarget g target 6 (A 6) ∧ S sysInvoke (.ofNat ixAt :: args) target = some (0, returned) ∧
      Trampoline.afterTarget.eval S Trampoline.statements (n+1) 0 returned = .ok v.mem ∧
      (vm.mem.load .b1 (.ofNat (D + iTold)) = some 2 →
        OriginalInstruction vm.mem returned D l ∧ OriginalInstruction vm.mem v.mem D l ∧
        Trampoline.Swept S returned v.mem ∧ Deposited S returned v.mem (EnqueueHeader v.mem) ∧
        wd v.mem sActual = Trampoline.actual.val returned ∧
        wd v.mem sChange = Trampoline.unspent.val returned ∧
        wd v.mem sSeq = wd returned sSeq ∧ wd v.mem sInput = wd returned sInput ∧
        wd v.mem sOutput = wd returned sOutput) := by
  let S := Ran.runtimeOf clock rent (accountInvoke answer)
  have K : LaysOut S := account_layout clock rent answer
  have cp := account_copy clock rent answer
  have T : Tidy' S := Ran.runtime_tidy
  have frame : AccountReturn S := account_return clock rent answer
  obtain ⟨n, _, g, c, A, L, D, l, pre, paid, target, args, returned, -, -, -, tailRun, swept,
    start, -, -, -, r1, -, key1, -, -, claim, i1, -, -, r2, -, key2, -, -, i2⟩ :=
    trampoline_accepted_claims_first b hS V F K T cp frame e
  refine ⟨Clean.clean_only_system_or_token_cpi, n, g, c, A, L, D, l, pre, paid, target,
    args, returned, start, claim, key1, i1, r2, key2, i2, tailRun, ?_⟩
  intro mode2
  have real1 := restore K (by decide +kernel) start.flat r1
  have slots := sweep_slots F start T real1 mode2
  obtain ⟨-, -, ct, -, f, k1⟩ := first_bounds T start.flat start.walked real1
  obtain ⟨k2, ct2, len2⟩ := first_return T start.flat start.walked frame real1 i1
  have real2 := restore K (by decide +kernel) k2.flat r2
  have k3 := (between_framed T k2.flat ct2 len2).keeps real2
  have ct3 := ct2.scratch k2.flat k3
  have k12 := (extend_scratch ct.lo k1).trans (account_span clock rent answer f ct.lo ct.hi ct.data i1)
  have k34 := (extend_scratch ct.lo k3).trans (account_span clock rent answer k3.flat ct3.lo ct3.hi ct3.data i2)
  have kept := k12.trans k34
  have eq2 := (mode_at F start kept).trans mode2
  rcases unless_ok (t := ne Trampoline.mode 2) (s := Trampoline.sweep) tailRun with ⟨skip, -⟩ | ⟨go, run⟩
  · obtain ⟨_, _, h1, h2, diff⟩ := ne_held skip
    rw [eq2] at h1
    cases h1
    cases h2
    exact (diff rfl).elim
  · have w := start.walked
    have whereOut := (kept.wd start.flat (p := table + 8 * (Trampoline.before + 1)) (by decide)
      (fun x hx => by cases List.mem_singleton.mp hx; exact .inl (by decide : table + 8 * (Trampoline.before + 1) + 8 ≤ walkP))).trans (w.walk.table _ slots)
    have lo := w.walk.low _ slots
    have hi := w.walk.top _ slots
    have high := w.high
    have src := original_instruction F start kept
    have final := sweep_frame clock rent answer kept.flat ct.lo ct.hi src.1 (by decide +kernel) run
    exact ⟨src, original_instruction F start (kept.trans final), swept go,
      sent_amounts T.tidy (account_invocation_frame clock rent answer) kept.flat (swept go).2.2.2.2,
      (account_measured_records clock rent answer kept.flat whereOut (by omega) (by omega) run).2⟩

#assert_std_axioms trampoline_partial_fill_conserves_and_reenqueues

#assert_std_axioms account_span mode_at extend_scratch sweep_slots between_framed

#assert_std_axioms before_claim checked first_bounds one_row row_loop trailer_frame between_frame
  publish_keeps publish_all_keeps account_return publish_stable publish_all_stable
  account_invocation_frame account_measured_records tooth_return_growth svm_return svm_invocation_stable
  first_return between_calls tooth_oversize_after_claim input_key input_claim restore trampoline_accepted_claims_first

end SolanaLift.Vault.CleanClosedWorld
