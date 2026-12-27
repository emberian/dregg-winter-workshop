-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredHome
import PanZk.Zkvm.SemVmHiddenSponge
import PanZk.Zkvm.SolanaSquaredBook.ClosedSound
import PanZk.Zkvm.GigacircuitShardRegions

/-!
# The directory in the custody vault's first ledger

`solana-squared-node/src/l1_external_custody.rs` generates a network without
a pool. In `cli.rs` its accounts come from `names::genesis`. The directory
has an empty port and nonce zero. The registry is separate from the accounts.
A snapshot root check alone does not check the address of an initial key.
-/

namespace PanZk.Zkvm.SolanaSquared.Home.Directory

open Book
open PanZk.Zkvm.HiddenSponge (turbo)

set_option autoImplicit false

/-- `key_of(&oblivious_naming::ledger::ACCOUNT)`, four little-endian words. -/
def address : Dg := ⟨0x41eabb0d9deb314d#64, 0x89441e931615311c#64, 0x20bf6490960b9005#64, 0x2df1f7568d25b81e#64⟩

/-- `names::FRESH` starts with the bytes of "ssqnames". -/
def fresh : Dg := ⟨0x73656d616e717373#64, 0#64, 0#64, 0#64⟩

def initial (vk : Dg) : VkAccount := ⟨wide vk, none, wide fresh, [], 0⟩

def genesis (vk : Dg) (registry : List Digest) : L2State :=
  ⟨[(wide address, .vk (initial vk))], registry, [(native, 0)], 0, 0, [], 0, 0⟩

theorem good (vk : Dg) {registry : List Digest} (keys : GoodSet registry) :
    Good (genesis vk registry) where
  ledger := by
    refine ⟨fun e mem => ?_, fun e mem => ?_, by simp [genesis]⟩
    · cases List.mem_singleton.mp mem
      exact narrow_wide _
    · cases List.mem_singleton.mp mem
      exact .vk (initial vk) ⟨narrow_wide _, (fun _ h => by cases h), narrow_wide _,
        (by decide : 0 < 2 ^ 64), .none⟩
  registry := keys
  done := ⟨by simp [genesis], .nil⟩
  vault := ⟨0, by decide, rfl⟩
  fees := (by decide : 0 < lim)
  inbox := (by decide : 0 < 2 ^ 64)
  slot := (by decide : 0 < 2 ^ 64)
  bond := (by decide : 0 < 2 ^ 64)

theorem present (vk : Dg) (registry : List Digest) :
    get (wide address) (genesis vk registry).accounts = some (.vk (initial vk)) := by
  simp [genesis, get]

/-- For this record the check reduces to the actual public address comparison. -/
theorem checked_iff (vk : Dg) (registry : List Digest) :
    check turbo (fun _ => 0#64) (genesis vk registry).accounts = true ↔
      address = chain turbo (homeOf false vk Dg.zero fresh 0#64) := by
  simp only [genesis, check, List.all_cons, List.all_nil, Bool.and_true, initial,
    nar_wide, beq_self_eq_true, Bool.true_and, beq_iff_eq]
  exact ⟨wide_inj, congrArg wide⟩

open PanZk.Zkvm.GigacircuitSparseRam (realHash permList_eq getD_map_range25)
open PanZk.Zkvm.SemVmLinks (spongeOutOf)

/-- Use the book's list of lanes at each round so the kernel can reuse
the preceding round for every read of the same lane. -/
private theorem turbo_eq : turbo = fun a b => dgAt (realHash (a.words ++ b.words) 4) 0 := by
  funext a b
  have lane : ∀ j, j < 4 →
      (spongeOutOf 12 0x1f (a.words ++ b.words)).getD j 0#64 =
      (realHash (a.words ++ b.words) 4).getD j 0#64 := by
    intro j hj
    simp only [spongeOutOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
    rw [permList_eq _ _ (fun i hi => (getD_map_range25 _ i hi).symm) j (by omega)]
    simp only [realHash, show ¬ (4 = 25) by decide, ite_false,
      List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_true]
  exact Dg.ext (lane 0 (by decide)) (lane 1 (by decide)) (lane 2 (by decide)) (lane 3 (by decide))

set_option maxHeartbeats 2500000 in
/-- The zero key in the same well-formed record fails the address test. -/
theorem wrong_key : check turbo (fun _ => 0#64) (genesis Dg.zero []).accounts = false := by
  rw [← Bool.not_eq_true, checked_iff, turbo_eq]
  kernel_decide

/-- The first-key digest of `names::genesis` and the single registry entry
`note_box_vk()` in the no-pool fixture, with no bridged mints. The nonce,
floor and empty port are those of `step::account`. -/
def firstKey : Dg := ⟨0xcaeea95135f5c3c2#64, 0x7803cdaa6377b9bf#64, 0x633929ee6e3be95c#64, 0x618dddaa67d0bd24#64⟩
def noteBox : Dg := ⟨0xc380ab984d33cbcb#64, 0x9707cf5fa151ef25#64, 0x43c0bbe4810b16a4#64, 0x6d61f8aaf4f86c5f#64⟩
def start : L2State := genesis firstKey [wide noteBox]

set_option maxHeartbeats 2500000 in
/-- The node's address constant is the book's four-block digest. -/
theorem first_home : address = chain turbo (homeOf false firstKey Dg.zero fresh 0#64) := by
  rw [turbo_eq]
  kernel_decide

theorem checked : check turbo (fun _ => 0#64) start.accounts = true :=
  (checked_iff firstKey [wide noteBox]).2 first_home

theorem start_good : Good start := by
  apply good
  refine ⟨fun x mem => ?_, by simp⟩
  cases List.mem_singleton.mp mem
  exact .key noteBox (by decide)

/-- This is an actual key account. Even before the first action it
exhibits the first-key origin under every instance. -/
theorem first_account (Q : Asked) (ds : List Deposit) (inst : Dg) :
    let cfg := bookCfg turbo Q ds
    let be := closedBackend turbo Q (keccakPerm 12) inst
    AllHomed cfg be start ∧ get (wide address) start.accounts = some (.vk (initial firstKey)) ∧
    Homed cfg be (wide address) (initial firstKey) := by
  intro cfg be
  have all : AllHomed cfg be start := (begin_at checked).all
  exact ⟨all, present _ _, all _ _ (present _ _)⟩

/-- A nonempty run under the real book configuration and closed backend,
independent of the query set and the instance. This exercises the kernel,
without asserting that a verifier accepted a receipt. -/
theorem funded (Q : Asked) (inst : Dg) :
    let cfg := bookCfg turbo Q [{ asset := native, amount := 7, to := wide address }]
    let be := closedBackend turbo Q (keccakPerm 12) inst
    ∃ t, applyAll cfg be start [.deposit] = some t ∧ t.at_ (wide address) native = 7 ∧
      Ideal.Run (fun s a k => Agreed cfg be s k a) L2State.ideal cfg be start [.deposit] t ∧
      Origins cfg be start t := by
  intro cfg be
  let t := { start with
    accounts := [(wide address, .vk { initial firstKey with port := [(native, 7)] })]
    vault := [(native, 7)]
    inbox := 1 }
  have ran : applyAll cfg be start [.deposit] = some t := by rfl
  exact ⟨t, ran, by rfl, (begin_at checked).ideal ran⟩

#assert_std_axioms good present checked_iff wrong_key first_home checked start_good first_account funded

end PanZk.Zkvm.SolanaSquared.Home.Directory
