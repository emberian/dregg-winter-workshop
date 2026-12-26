-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanClosedWorld
import SolanaLift.Vault.AbsorbSound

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

def layoutCheck := must 876 (eq (at_ countAt) (Trampoline.count + lit Trampoline.before))
def limits := must 875 (le (at_ vLen) (lit maxCallData))

theorem checked (T : Tidy S) (F : Flat g) (w : Walked g c A L D l)
    (r : Runs S Trampoline.statements checks g m) :
    6 < c ∧ 481 ≤ l ∧ CountOK m D ∧ Short m ∧ Flat m := by
  have shape : checks = checks.take 4 ++ must 874 (le (lit iAccounts) ixl) ::
      must 875 (le (w1 ixd iTold) 1) :: must 875 (le Trampoline.count (lit maxCallAccounts)) ::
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
  obtain ⟨h5, same5⟩ := must_ok (r := 876) (t := eq (at_ countAt) (Trampoline.count + lit Trampoline.before)) test5
  change m = v2 at last
  rw [same5] at last
  subst m
  refine ⟨?_, len, cv, ⟨z, hz, lim⟩, K'.flat⟩
  obtain ⟨y, hcnt, h2⟩ := eq_held h5
  rw [at_val, (K.trans K').wd F (by decide) (by decide), w.count] at hcnt
  cases hcnt
  obtain ⟨t, ht, small⟩ := cv.count
  change (Trampoline.count.val v).bind (fun u => some (u + .ofNat Trampoline.before)) = _ at h2
  rw [ht, Option.bind_some] at h2
  have e := congrArg UInt64.toNat (Option.some.inj h2)
  have few := w.few
  rw [add_toNat (by change t.toNat + 7 < 2 ^ 64; omega), lit_toNat (by omega)] at e
  change t.toNat + 7 = c at e
  omega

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
    6 < c ∧ 481 ≤ l ∧ CountOK m D ∧ Short m ∧ Flat m := by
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
  exact ⟨many, len, ct.scratch Fu (K.widen (by decide)), short.keeps Fu K, Km.flat⟩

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

theorem between_frame (T : Tidy' S) (F : Flat g) (C : CountOK g D) (H : Short g) :
    DynamicWrites S betweenCalls g := by
  have shape : betweenCalls = setup ++ put vI 0 :: Stm.unless (eq Trampoline.count 0) rows ::
      copyN (lit vSay) (at_ vData) (at_ vLen) ::
      Stm.unless (ne (w1 ixd iTold) 1) trailer :: finalWords := by decide +kernel
  have pre := fixed_steps (a := setup) (W := side) T.tidy F (by decide +kernel)
  rw [shape]
  apply Framed.dynamic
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

/-- Only the writable parts of the account images can be refreshed by the CPI.
In particular the host does not write the caller's heap. -/
def refreshed (c : Nat) (A L : Nat → Nat) :=
  (List.range c).map fun i => (A i + aOwner, span (L i) - aOwner)

def AccountReturn (S : Runtime) : Prop :=
  ∀ {g m v : GuestMem} {c D l : Nat} {A L : Nat → Nat} {args : List UInt64},
    Flat m → Walked g c A L D l → Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m →
    S sysInvoke (.ofNat ixAt :: args) m = some (0, v) → Keeps (refreshed c A L) m v

theorem first_return (T : Tidy' S) (F : Flat g) (w : Walked g c A L D l)
    (frame : AccountReturn S) {args : List UInt64}
    (r : Runs S Trampoline.statements (trampRow.take firstInvokeIdx) g m)
    (call : S sysInvoke (.ofNat ixAt :: args) m = some (0, v)) :
    Keeps (mutableRanges c A L) m v ∧ CountOK v D ∧ Short v := by
  obtain ⟨-, -, ct, short, Fm⟩ := first_bounds T F w r
  have K := frame Fm w r call
  have range : ∀ z ∈ refreshed c A L, input ≤ z.1 ∧ z.1 + z.2 ≤ D := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have low := w.walk.low i (List.mem_range.mp hi)
    have high := w.walk.top i (List.mem_range.mp hi)
    simp only [span, aOwner, aData] at high ⊢
    omega
  refine ⟨K.mono (fun _ h => List.mem_cons_of_mem _ h),
    ct.keeps Fm K (fun z hz => ⟨Nat.le_trans (by decide : walkP ≤ input) (range z hz).1, (range z hz).2⟩), ?_⟩
  obtain ⟨x, read, small⟩ := short
  exact ⟨x, (K.wd Fm (by decide) (fun z hz => .inl (Nat.le_trans
    (by decide : vLen + 8 ≤ input) (range z hz).1))).trans read, small⟩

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
    ∃ n u g c A L D l m1 m2 m3 v2,
      accounts.eval S Trampoline.statements (n + 1) 0 vm.mem = .ok u ∧
      (put tagAt (w1 ixd)).eval S Trampoline.statements (n + 1) 0 u = .ok g ∧
      Trampoline.execute.eval S Trampoline.statements n 1 g = .ok v.mem ∧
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
      S sysInvoke (.ofNat ixAt :: v2) m3 = some (0, v.mem) := by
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
  obtain ⟨g1, test2, call⟩ := all_ok rest3
  obtain ⟨-, same2⟩ := must_ok test2
  subst g1
  have exec := called_ok (k := fExecute) (b := Trampoline.execute) (fs := Trampoline.statements) rfl call
  have whole : Runs S Trampoline.statements trampRow g v.mem := run_flat exec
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
  exact ⟨n, u, g, c, A, L, D, l, m1, m2, m3, v2, walkedRun, putTag, exec,
    ⟨Kg.flat, w, Kg⟩, many, len, before_claim T.tidy Kg.flat, r1, t1, key1,
    read1, bytes1, input_claim Kg w len claim, i1, between_frame T frame2.flat ct2 len2,
    len2, r2, t2, key2, read2, bytes2, i2⟩

#assert_std_axioms before_claim checked first_bounds one_row row_loop trailer_frame between_frame
  first_return between_calls tooth_oversize_after_claim input_key input_claim restore trampoline_accepted_claims_first

end SolanaLift.Vault.CleanClosedWorld
