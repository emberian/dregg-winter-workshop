-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.MeterRun
import SolanaLift.Vault.CleanDispatch
import SolanaLift.Vault.Carried
import SolanaLift.Vault.InputOf

/-! # Pricing the call tree and the account walk

The static pass refuses loops and unknown calls. It adds both parts of a
sequence, takes the larger arm of a branch, and prices a call every time it
occurs. The account loop has a separate proof using its counter in memory.
-/

namespace SolanaLift.Vault.Meter
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Extra CU for straight code with a table of callee bounds. -/
def scan (price : UInt32 → Nat) (call : Nat → Option Nat) : Stm → Option Nat
  | .skip | .raw _ | .st .. | .refuse _ => some 0
  | .sys k _ | .ask k _ _ => some (price k)
  | .seq a z => do return (← scan price call a) + (← scan price call z)
  | .ite _ a z => do return max (← scan price call a) (← scan price call z)
  | .unless _ s => do return (← scan price call s) + 1
  | .call f => do return (← call f) + 32770
  | .loop .. => none

def estimate (fs : List Stm) (price : UInt32 → Nat) : Nat → Stm → Option Nat
  | 0, _ => none
  | n+1, s => scan price (fun i => fs[i]?.bind (estimate fs price n)) s

variable {S : Runtime} {fs : List Stm} {price : UInt32 → Nat}
variable {n d b : Nat} {g : GuestMem} {s : Stm}

theorem scan_sound {call : Nat → Option Nat}
    (calls : ∀ f k, call f = some k → ∀ g b, k ≤ b → ∃ a, fs[f]? = some a ∧ d < 63 ∧
      Extra S fs price n (d+1) a g b)
    (fits : ∃ k, scan price call s = some k ∧ k ≤ b) :
    Extra S fs price (n+1) d s g b := by
  change extraWith S fs price n d (Extra S fs price n) s g b
  induction s generalizing g b with
  | skip | raw | st | refuse => trivial
  | sys | ask =>
    obtain ⟨k, h, le⟩ := fits
    simp only [scan, Option.some.injEq] at h
    subst k; exact le
  | loop => simp [scan] at fits
  | call f =>
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at fits
    obtain ⟨_, ⟨k, h, rfl⟩, le⟩ := fits
    obtain ⟨a, e, hd, r⟩ := calls f k h g (b-32770) (by omega)
    exact ⟨a, e, hd, by omega, r⟩
  | «unless» t s ih =>
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at fits
    obtain ⟨_, ⟨k, h, rfl⟩, le⟩ := fits
    exact ⟨by omega, fun _ => ih ⟨k, h, by omega⟩⟩
  | seq a z ia iz | ite _ a z ia iz =>
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at fits
    obtain ⟨_, ⟨i, h, j, e, rfl⟩, le⟩ := fits
    first
    | exact ⟨i, j, le, ia ⟨i, h, Nat.le_refl _⟩, fun _ _ => iz ⟨j, e, Nat.le_refl _⟩⟩
    | exact ⟨fun _ => ia ⟨i, h, by omega⟩, fun _ => iz ⟨j, e, by omega⟩⟩

theorem estimate_sound (depth : d + n ≤ 63)
    (fits : ∃ k, estimate fs price n s = some k ∧ k ≤ b) :
    Extra S fs price n d s g b := by
  induction n generalizing g s b d with
  | zero => simp [estimate] at fits
  | succ n ih =>
    rw [estimate] at fits
    refine scan_sound (fun f k h m j le => ?_) fits
    obtain ⟨a, e, r⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨a, e, by omega, ih (by omega) ⟨k, r, le⟩⟩

/-- What a call of the runtime may cost, beside the one unit of its instruction: 256 tries for an address at 1,500 each, 100,000 for an
invocation of the System program (Solana takes about 1,000, and one for each 250 bytes of the accounts), 2,000 for any other. -/
def tariff (k : UInt32) : Nat :=
  if k = sysFindPda then 256 * 1500 else if k = sysInvoke then 100000 else 2000

/-- The machine that charges the tariff itself. -/
def charge (k : UInt32) (_ : VmState) : Int64 := .ofNat (tariff k)

theorem charge_rates : Rates tariff charge := by
  intro k v
  unfold charge tariff
  split
  · decide
  · split <;> decide

/-- No calls in one round of the walk. -/
theorem body {b : Nat} (le : 4 ≤ b) :
    Extra S fs price (n+1) d walkBody g b := by
  refine scan_sound (call := fun _ => none) (fun _ _ h => by cases h) ⟨4, ?_, le⟩
  rfl

def walkTest := lt (at_ walkI) (at_ countAt)

variable {g0 : GuestMem} {c D l : Nat} {P A L : Nat → Nat}

theorem walk_rounds (F : Flat g0) (R : Roomy 32768 g0) (La : Laid g0 c P A L D l)
    {k : Nat} (M : Round g0 g c k P A) (hk : k < c) (hn : c ≤ k + n)
    (paid : (c-k)*32771 ≤ b) :
    Extra S fs price n 0 (.loop walkBody walkTest) g b := by
  induction n generalizing g k b with
  | zero => omega
  | succ n ih =>
    have rem : 32771 ≤ b := by omega
    refine ⟨4, by omega, body (Nat.le_refl _), fun m ran again => ⟨by omega, ?_⟩⟩
    obtain ⟨u, ⟨r, go⟩, next⟩ := round_goes (S := S) (d := 0) F R La M hk
    rw [Clean.plain_table fs statements _ _ _ (by decide +kernel)] at ran
    obtain rfl := Stm.eval_one ran (go r (Nat.le_refl _))
    have few : c ≤ 32 := La.few
    unfold walkTest at again
    rw [test_val (t := lt (at_ walkI) (at_ countAt)) ((at_val _ _).trans next.num)
      ((at_val _ _).trans next.count)] at again
    have small := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Option.some.inj again))
    rw [lit_toNat (by omega), lit_toNat (by omega)] at small
    have split : c-k = (c-(k+1))+1 := by omega
    rw [split, Nat.succ_mul] at paid
    exact ih next small (by omega) (Nat.le_sub_of_add_le paid)

theorem seq {a z : Stm} {i j : Nat} (le : i+j ≤ b)
    (left : Extra S fs price (n+1) d a g i)
    (right : ∀ m, a.eval S fs (n+1) d g = .ok m → Extra S fs price (n+1) d z m j) :
    Extra S fs price (n+1) d (.seq a z) g b := ⟨i, j, le, left, right⟩

theorem must_pay {err : Nat} {t : Test} :
    Extra S fs price (n+1) d (must err t) g 1 := ⟨by decide, fun _ => trivial⟩

def walkEnd : Stm := .all [
  must 3 (le (w8 (at_ walkP)) (lit maxLen)), put lenAt (w8 (at_ walkP)),
  put dataAt (at_ walkP + 8), put idAt (at_ walkP + 8 + at_ lenAt)]

/-- The first four statements establish the invariant of the account loop. -/
theorem walk (F0 : Flat g0) (R0 : Roomy 32768 g0) (La : Laid g0 c P A L D l)
    (few : c ≤ n+1) : Extra S fs price (n+1) 0 accounts g0 (c*32771 + 3) := by
  have cP : walkP = 12884902176 := rfl
  have cI : walkI = 12884902184 := rfl
  have cc : countAt = 12884901888 := rfl
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have c0 : (w8 (lit input)).val g0 = some (.ofNat c) := by
    show g0.load .b8 (.ofNat input + off (.ofNat 0)) = _
    rw [off_zero, UInt64.add_zero]; exact La.count
  obtain ⟨m1, r1, K1, w1_⟩ := put_goes_ (S := S) (fs := fs) (p := countAt) F0 R0 (by omega) c0
  obtain ⟨m2, r2, K2, w2⟩ := put_goes_ (S := S) (fs := fs) (p := walkP) (e := lit (input + 8)) K1.flat (R0.keeps K1) (by omega) rfl
  obtain ⟨m3, r3, K3, w3⟩ := put_goes_ (S := S) (fs := fs) (p := walkI) (e := 0) (v := 0) K2.flat ((R0.keeps K1).keeps K2) (by omega) rfl
  have M : Round g0 m3 c 0 P A := ⟨((K1.owned (by omega) (by omega)).trans (K2.owned (by omega) (by omega))).trans (K3.owned (by omega) (by omega)),
    by rw [K3.other K2.flat (by omega) (by omega), K2.other K1.flat (by omega) (by omega)]; exact w1_, by rw [K3.other K2.flat (by omega) (by omega), La.first]; exact w2, w3, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  change Extra S fs price (n+1) 0
    (.seq (must 1 (le (w8 (lit input)) (lit maxAccounts)))
      (.seq (put countAt (w8 (lit input))) (.seq (put walkP (lit (input+8))) (.seq (put walkI 0)
        (.seq (.unless (eq (at_ countAt) 0) (.loop walkBody walkTest)) walkEnd))))) g0 _
  refine seq (j := c*32771 + 2) (by omega) must_pay fun m h => ?_
  obtain rfl := (must_ok h).2
  refine seq (i := 0) (j := c*32771 + 2) (by omega) (by trivial) fun m h => ?_
  obtain rfl := Stm.eval_one h (r1 n 0)
  refine seq (i := 0) (j := c*32771 + 2) (by omega) (by trivial) fun m h => ?_
  obtain rfl := Stm.eval_one h (r2 n 0)
  refine seq (i := 0) (j := c*32771 + 2) (by omega) (by trivial) fun m h => ?_
  obtain rfl := Stm.eval_one h (r3 n 0)
  refine seq (i := c*32771 + 1) (j := 1) (by omega) ⟨by omega, fun test => ?_⟩ fun _ _ => ?_
  · have pos : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro z
      have cnt := M.count
      rw [z] at cnt
      rw [test_val (t := eq (at_ countAt) 0) ((at_val _ _).trans cnt) rfl] at test
      cases test
    exact walk_rounds (n := n+1) (b := c*32771+1-1) F0 R0 La M pos (by omega) (by omega)
  · exact scan_sound (call := fun _ => none) (fun _ _ h => by cases h) ⟨1, rfl, Nat.le_refl _⟩

def casesOf (first : Nat) (xs : List ((Nat × Stm) × Nat)) (ts : List Test) :=
  Stm.all ((xs.map fun ((op, _), i) => Stm.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first + i))) ++
    [need 8 ts])

theorem cases_cons {first i op : Nat} {a : Stm} {xs : List ((Nat × Stm) × Nat)} {ts : List Test} :
    casesOf first (((op,a),i)::xs) ts =
    .seq (.unless (Kit.ne (at_ tagAt) (lit op)) (.call (first+i))) (casesOf first xs ts) := by
  cases xs <;> rfl

/-- The price of the dispatcher includes one handler only. A successful handler
must preserve the discriminator, since execution continues past its call. -/
theorem cases_pay {first op : Nat} {ts : List Test} {allowance : Nat}
    (tag : (at_ tagAt).val g = some (.ofNat op)) (small : op < 256) :
    ∀ (xs : List ((Nat × Stm) × Nat)) (b : Nat), xs.length + ts.length + allowance ≤ b →
      ((xs.map fun x => x.1.1).Nodup) →
      (∀ x ∈ xs, x.1.1 < 256) →
      (∀ x ∈ xs, x.1.1 = op → fs[first+x.2]? = some x.1.2 ∧
        32770 ≤ allowance ∧ Extra S fs price n 1 x.1.2 g (allowance-32770) ∧
        ∀ m, x.1.2.eval S fs n 1 g = .ok m → (at_ tagAt).val m = some (.ofNat op)) →
      Extra S fs price (n+1) 0 (casesOf first xs ts) g b := by
  intro xs
  induction xs generalizing g allowance with
  | nil =>
    intro b le _ _ _
    have aux : ∀ (l : List Test) (k : Nat), l.length ≤ k → Extra S fs price (n+1) 0 (need 8 l) g k := by
      intro l
      induction l with
      | nil => exact fun _ _ => by trivial
      | cons t l ih =>
        intro k h
        rw [List.length_cons] at h
        exact ⟨by omega, fun _ => ih _ (by omega)⟩
    exact aux ts b (by omega)
  | cons x xs ih =>
    obtain ⟨⟨key, a⟩, i⟩ := x
    intro b le once sm eqn
    simp only [List.map_cons, List.nodup_cons] at once
    simp only [List.length_cons] at le
    have test := number_ne (op := key) tag (sm _ List.mem_cons_self) small
    rw [cases_cons]
    by_cases e : key = op
    · subst key
      obtain ⟨fn, room, pay, keep⟩ := eqn _ List.mem_cons_self rfl
      simp only at fn pay keep
      refine seq (i := allowance+1) (j := xs.length+ts.length) (by omega)
        ⟨by omega, fun _ => ⟨a, fn, by decide, room, pay⟩⟩ fun m h => ?_
      have call : a.eval S fs n 1 g = .ok m := by
        change (match (Kit.ne (at_ tagAt) (lit op)).val g with
          | none => Res.no | some true => .ok g | some false => (Stm.call (first+i)).eval S fs (n+1) 0 g) = _ at h
        rw [test, decide_eq_false (by simp)] at h
        change (match fs[first+i]? with | some s => s.eval S fs n 1 g | none => Res.no) = _ at h
        rwa [fn] at h
      exact ih (allowance := 0) (keep m call) _ (by omega) once.2
        (fun y hy => sm y (List.mem_cons_of_mem _ hy)) fun y hy ey =>
          False.elim (once.1 (List.mem_map.mpr ⟨y, hy, ey⟩))
    · rw [decide_eq_true (Ne.symm e)] at test
      refine seq (i := 1) (j := b-1) (by omega) ⟨by decide, fun k => by rw [test] at k; cases k⟩ fun m h => ?_
      have r : m = g := by
        rcases unless_ok h with ⟨_, h⟩ | ⟨k, _⟩
        · exact h
        · rw [test] at k; cases k
      subst m
      exact ih (allowance := allowance) tag _ (by omega) once.2
        (fun y hy => sm y (List.mem_cons_of_mem _ hy)) fun y hy => eqn y (List.mem_cons_of_mem _ hy)

open PanZk.Zkvm.SolanaSquared.Book

/-- The uniform handler limit below leaves room for dispatch and four accounts. -/
def limit := 1150000
def units := 1350000
theorem below_limit : units < 1400000 := by decide

-- With the numbers as variables: `omega` runs out of depth on them among the hypotheses below.
private theorem one_more_ (a k : Nat) : 1 + (a + k) ≤ a + (k + 1) := by omega
private theorem two_tests (l a k : Nat) (h : l ≤ 256) : l + l + (a + k) ≤ a + (k + 512) := by omega

/-- Budget including the walk, all tests, exactly the selected call when
reached, and the final check. Unknown opcodes cannot cause a call either. -/
theorem main_paid {op first cap : Nat} {hs : List (Nat × Stm)} (small : op < 256)
    (places : ∀ j x, hs[j]? = some x → fs[first+(0+j)]? = some x.2)
    (few : hs.length ≤ 256) (nd : (hs.map (·.1)).Nodup) (low : ∀ x ∈ hs, x.1 < 256)
    (F : Flat g0) (La : Laid g0 c P A L D l) (W : Whole g0 D l)
    (cnt : c ≤ n+1) (total : c*32771 + cap ≤ 1281700) (pos : 0 < l) (hd : g0.load .b1 (.ofNat D) = some (.ofNat op))
    (paid : ∀ a, (op, a) ∈ hs → ∀ m, Began g0 m c A L D l → Whole m D l →
      Extra S fs price n 1 a m cap ∧ ∀ u, a.eval S fs n 1 m = .ok u → TagSame m u) :
    Extra S fs price (n+1) 0 (mainOf hs first) g0 1315088 := by
  obtain ⟨m0, m, ⟨r, walk0⟩, _, noted, _, _, tag, B, Wm⟩ := starts (S := S) F La W pos hd
  obtain ⟨y, hy⟩ := W.heap
  have room : Roomy 32768 g0 := roomy_of F (o := 32760) (by decide) hy
  unfold mainOf
  rw [all_three]
  have sums : c*32771 + 3 + (cap+33283) ≤ 1315088 := by
    rw [Nat.add_assoc, Nat.add_left_comm 3, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right total _) (by decide)
  refine seq sums (walk F room La cnt) fun v ev => ?_
  rw [Clean.plain_table fs statements _ _ _ (by decide +kernel)] at ev
  obtain rfl := Stm.eval_one ev (walk0 r (Nat.le_refl _))
  refine seq (i := 1) (j := cap+33282) (one_more_ cap 33282) must_pay fun v ev => ?_
  obtain rfl := (must_ok ev).2
  refine seq (i := 0) (j := cap+33282) (Nat.le_of_eq (Nat.zero_add _)) (by trivial) fun v ev => ?_
  rw [Clean.plain_table fs statements _ _ _ (by decide +kernel)] at ev
  obtain rfl := Stm.eval_one ev (noted n)
  change Extra S fs price (n+1) 0 (casesOf first hs.zipIdx (hs.map numberIs)) _ _
  refine cases_pay (allowance := cap + 32770) tag small _ _ ?_ ?_ ?_ ?_
  · simp only [List.length_zipIdx, List.length_map]; exact two_tests _ cap 32770 few
  · have same := congrArg (List.map fun x : Nat × Stm => x.1) (List.zipIdx_map_fst 0 hs)
    rw [List.map_map] at same
    exact same.symm ▸ nd
  · exact fun x hx => low x.1 (List.fst_mem_of_mem_zipIdx hx)
  · rintro ⟨⟨k,a⟩,i⟩ hx e
    change k = op at e
    subst k
    obtain ⟨p, keep⟩ := paid a (List.fst_mem_of_mem_zipIdx hx) _ B Wm
    have loc := places i _ (List.mem_zipIdx_iff_getElem?.mp hx)
    rw [Nat.zero_add] at loc
    refine ⟨loc, Nat.le_add_left 32770 cap, by rw [Nat.add_sub_cancel]; exact p, fun u ran => ?_⟩
    rw [at_val] at tag ⊢
    exact keep u ran _ tag

/-- Concrete machine, with no extra fuel or units tucked into the initial state. -/
def initial (g : GuestMem) : VmState where
  regs := Array.replicate 11 0
  pc := 0
  cu := .ofNat units
  frames := #[]
  mem := g

theorem initial_entry : Entry (initial g) := ⟨by simp [initial], rfl, rfl⟩

theorem funded {out : Assembled} {cost : UInt32 → VmState → Int64} {m : Stm}
    (built : buildOf fs = .ok out) (top : fs[0]? = some m) (rate : Rates price cost)
    (bill : Extra S fs price (n+1) 0 m g 1315088) :
    Affords out.prog (handlerOf S cost) units (initial g) :=
  entry (buildOf_loaded built) rate top initial_entry bill (by decide) (by change (1315088 : Int) + 32770 ≤ 1350000; decide)

/-- The tag of an instruction, as the program reads it off its input. -/
theorem first_byte {I : Dg} {W : World} {ns : List Passed} {data : List UInt8} {op : Nat}
    (N : Allowed W ns) (d : data.length < 2^20) (small : op < 256)
    (hd : data[0]? = some (UInt8.ofNat op)) :
    (inputOf W I ns data).load .b1 (.ofNat (dataOf W ns)) = some (.ofNat op) := by
  obtain ⟨F, _, _, _, bd, rd⟩ := input_laid (I := I) N d
  have pos : 0 < data.length := (List.getElem?_eq_some_iff.1 hd).1
  rw [load_word F (w := .b1) fun i hi => rd i (by simp only [size] at hi; omega)]
  have := congrArg (fun l : List UInt8 => l[0]?) bd
  rw [hd] at this
  simp only [bytesAt, List.getElem?_map, List.getElem?_range pos, Option.map_some, Option.some.injEq] at this
  rw [show UInt64.ofNat (dataOf W ns) + UInt64.ofNat 0 = .ofNat (dataOf W ns) by simp] at this
  refine congrArg some ?_
  show ((memOf (inputOf W I ns data)).byte _).toUInt64 = _
  rw [this]
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', lit_toNat (by omega)]; omega

#assert_std_axioms estimate_sound charge_rates walk cases_pay main_paid funded first_byte
end SolanaLift.Vault.Meter
