-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Budget
import SolanaLift.Vault.Witness

/-!
# Compute units for the four instructions of the vault's witness

OPEN, DEPOSIT, FREEZE and RECLAIM of `Vault.build` (the image with seven opcodes is in `CleanBudget`). The bound counts the slots of the
compiled statements, the walk over the accounts, and `Meter.tariff` for each call of the runtime. That Solana charges no more than the
tariff is the premise `Rates`.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Life

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Meter

def within (fs : List Stm) (s : Stm) : Bool :=
  match estimate fs tariff 7 s with
  | some b => b ≤ limit
  | none => false

theorem within_ok {S : Runtime} {fs : List Stm} {s : Stm} {g : GuestMem}
    (h : within fs s = true) : Extra S fs tariff 7 1 s g limit := by
  unfold within at h
  split at h
  · exact estimate_sound (by decide) ⟨_, ‹_›, of_decide_eq_true h⟩
  · cases h

theorem open_budget : within statements open_ = true := by decide +kernel
theorem deposit_budget : within statements deposit = true := by decide +kernel
theorem freeze_budget : within statements freeze = true := by decide +kernel
theorem reclaim_budget : within statements reclaim = true := by decide +kernel

/-- Only the dispatch word is needed, even for a world that has no ledger.
The symbolic sweep covers repeated account indices as well. -/
def keepsOpcode (_ : Nat → Nat) (o : Trail) : Bool :=
  decide (Sym.look .b8 0 (tagAt - heap) o.at_.sym.cells = some (.old .b8 0 (tagAt - heap)))

theorem opcode_kept {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {K : List Nat}
    {g0 g u : GuestMem} {c D l N : Nat} {A L : Nat → Nat} {s : Stm}
    (nd : K.Nodup) (count : counts_first s N = true) (lt : ∀ i ∈ K, i < N)
    (swept : sweepsOf K (fun _ => []) s 4000 keepsOpcode = true)
    (B : Began g0 g c A L D l) (r : s.eval S statements 7 1 g = .ok u) : TagSame g u := by
  obtain rfl := count_is count B r
  obtain ⟨who, o, ε, _, h, _, _, e, H, _⟩ := endsAs_of T Y nd swept B lt r
  intro x hx
  exact tag_kept H (mem_regionsOf.mpr (.inl rfl)) (of_decide_eq_true h) (by rw [e]; exact hx)

theorem four {S : Runtime} (T : Tidy' S) (Y : SystemDoes S)
    {g0 g : GuestMem} {c D l op : Nat} {A L : Nat → Nat} {s : Stm}
    (hs : (op, s) ∈ handlers) (which : op ∈ [opOpen, opDeposit, opFreeze, opReclaim])
    (B : Began g0 g c A L D l) (W : Whole g D l) :
    Extra S statements tariff 7 1 s g limit ∧ ∀ u, s.eval S statements 7 1 g = .ok u → TagSame g u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl
  · cases handler_is hs (y := (opOpen, open_)) (by decide +kernel) rfl
    exact ⟨within_ok open_budget, fun _ r => (open_does T Y B W r).1⟩
  · cases handler_is hs (y := (opDeposit, deposit)) (by decide +kernel) rfl
    exact ⟨within_ok deposit_budget, fun _ r => opcode_kept T Y (K := [0,1,2]) (N := 4)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) B r⟩
  · cases handler_is hs (y := (opFreeze, freeze)) (by decide +kernel) rfl
    exact ⟨within_ok freeze_budget, fun _ r => opcode_kept T Y (K := [0]) (N := 1)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) B r⟩
  · cases handler_is hs (y := (opReclaim, reclaim)) (by decide +kernel) rfl
    exact ⟨within_ok reclaim_budget, fun _ r => opcode_kept T Y (K := [0,1,2,3]) (N := 4)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) B r⟩

theorem located (j : Nat) (x : Nat × Stm) (hx : handlers[j]? = some x) :
    statements[fHandlers + (0+j)]? = some x.2 := by
    rw [show statements = [main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions ++ handlers.map (·.2) from rfl,
      List.getElem?_append_right (by show 82 ≤ fHandlers + (0 + j); simp only [fHandlers]; omega), List.getElem?_map,
      show fHandlers + (0 + j) - ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts ++ Shown.functions ++ Stakers.functions).length = j from by
        show fHandlers + (0 + j) - 82 = j; simp only [fHandlers]; omega, hx]; rfl

/-- All inputs in the original domain, including malformed instructions and
repeated accounts. The one machine and its fuel are explicit. -/
theorem four_afford {out : Assembled} (built : build = .ok out)
    {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {cost : UInt32 → VmState → Int64}
    (rate : Rates tariff cost) {W : World} {ns : List Passed} {data : List UInt8} {op : Nat}
    (N : Allowed W ns) (cnt : ns.length ≤ 4) (len : data.length ≤ openLen)
    (which : op ∈ [opOpen, opDeposit, opFreeze, opReclaim]) (hd : data[0]? = some (.ofNat op)) :
    units < 1400000 ∧ Affords out.prog (handlerOf S cost) units (initial (inputOf W progK ns data)) := by
  have small : op < 256 := (by decide : ∀ i ∈ [opOpen, opDeposit, opFreeze, opReclaim], i < 256) _ which
  have d := Nat.lt_of_le_of_lt len (by decide : openLen < 2^20)
  obtain ⟨F, La, Wh, _⟩ := input_laid (I := progK) N d
  refine ⟨below_limit, funded (n := 7) (fs := statements) built (m := main) rfl rate ?_⟩
  exact main_paid (n := 7) (cap := limit) small located (by decide) (by decide)
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx))
    F La Wh (by omega) (by unfold limit; omega) (List.getElem?_eq_some_iff.mp hd).1 (first_byte N d small hd)
    (fun _ hs _ B Wm => four T Y hs which B Wm)

end Meter

/-- **Units enough** for every transaction of the four instructions that `Enough` is about, on any machine that charges a call of the
runtime no more than `Meter.tariff`: 1,350,000 of Solana's 1,400,000. Whether the instruction is valid or is refused makes no difference. -/
theorem enough {out : Assembled} (built : build = .ok out) (K : List UInt8 → Nat → UInt64)
    {cost : UInt32 → VmState → Int64} (rate : Meter.Rates Meter.tariff cost) :
    Enough out (fun t => handlerOf ((chainAt K t).run progK) cost) := by
  intro t W ns data op N cnt len which hd
  exact ⟨Meter.initial (inputOf W progK ns data), Meter.units, Meter.initial_entry, rfl,
    (Meter.four_afford built run_tidy run_system rate N cnt len which hd).2⟩

/-- The whole life of `a_whole_life`, at the prices of the tariff. -/
theorem funded_life {out : Assembled} (b : build = .ok out) (K : List UInt8 → Nat → UInt64)
    (Nt : Native Unit) {cost : UInt32 → VmState → Int64} (rate : Meter.Rates Meter.tariff cost) (Q : Asked)
    (heard : ∀ (t : UInt64) (W : World) (ns : List Passed) (data : List UInt8), Heard ((chainAt K t).run progK) Q (inputOf W progK ns data)) :
    ∃ W1 W2 W3 P3 Bs3 rent3 more slot W4,
      Ended K Q Nt out Dg.zero W1 W2 W3 P3 Bs3 rent3 more slot ∧
      Refunded K Q out Dg.zero W1 W2 W3 W4 more :=
  a_whole_life b K Nt cost (enough b K rate) Q heard

#assert_std_axioms Meter.four_afford enough funded_life
end SolanaLift.Vault
