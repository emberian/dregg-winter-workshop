import Dsig.DarkCoord.DirectPayout

/-! Local auction escrow. The book stores authenticated funded notes under
unique spend keys. Both branches spend the same keys. A batch description
fixes slot priority before the clearing certificate is presented. -/
namespace Dsig.DarkCoord.DarkFbaSound.OrderLock

open DirectPayout

deriving instance DecidableEq for Terms

abbrev Amount := Nat × Nat
abbrev Receipt := Nat × Amount
def fits (a : Amount) : Prop := a.1 < 2^64 ∧ a.2 < 2^64
instance (a : Amount) : Decidable (fits a) := by unfold fits; infer_instance

structure Note where
  key : Nat
  owner : Nat
  batch : Nat
  expiry : Nat
  terms : Terms
  order : FbaOrder
  held : Amount
  deriving DecidableEq

structure Batch where
  id : Nat
  terms : Terms
  keys : List Nat

abbrev Book := Nat → Option Note

def erase (s : Book) (keys : List Nat) : Book :=
  fun k => if k ∈ keys then none else s k

def funded (n : Note) : Prop :=
  n.held = lock n.terms n.order ∧ fits n.held

instance (n : Note) : Decidable (funded n) := by unfold funded; infer_instance

def payouts (b : Batch) (ns : List Note) (c : DarkFbaCert) : List Receipt :=
  ns.zipWith (fun n f => (n.owner, issue b.terms c.price n.order f)) c.fills

def ready (s : Book) (now : Nat) (b : Batch) (ns : List Note) (c : DarkFbaCert) : Prop :=
  b.keys.Nodup ∧ ns.map Note.key = b.keys ∧ ns.map Note.order = c.orders ∧
  checkDarkFbaCert c = true ∧
  (∀ n ∈ ns, s n.key = some n ∧ funded n ∧ n.batch = b.id ∧
    n.terms = b.terms ∧ now < n.expiry) ∧
  ∀ r ∈ payouts b ns c, fits r.2

instance (s : Book) (now : Nat) (b : Batch) (ns : List Note) (c : DarkFbaCert) :
    Decidable (ready s now b ns c) := by unfold ready; infer_instance

def settle (s : Book) (now : Nat) (b : Batch) (ns : List Note) (c : DarkFbaCert) :=
  if ready s now b ns c then some (erase s b.keys, payouts b ns c) else none

def recover (s : Book) (now : Nat) (n : Note) :=
  if s n.key = some n ∧ funded n ∧ n.expiry ≤ now then
    some (erase s [n.key], (n.owner, n.held))
  else none

theorem recover_iff {s : Book} {now : Nat} {n : Note} {s' : Book} {r : Receipt} :
    recover s now n = some (s', r) ↔
    (s n.key = some n ∧ funded n ∧ n.expiry ≤ now) ∧
      erase s [n.key] = s' ∧ (n.owner, n.held) = r := by
  simp [recover]

theorem settle_iff {s : Book} {now : Nat} {b : Batch} {ns : List Note} {c : DarkFbaCert}
    {s' : Book} {rs : List Receipt} :
    settle s now b ns c = some (s', rs) ↔
    ready s now b ns c ∧ erase s b.keys = s' ∧ payouts b ns c = rs := by
  simp [settle]

theorem exclusive {s : Book} {now : Nat} {b : Batch} {ns : List Note} {c : DarkFbaCert}
    {s' : Book} {rs : List Receipt} (h : settle s now b ns c = some (s', rs))
    {n : Note} (hn : n ∈ ns) (later : Nat) :
    recover s now n = none ∧ recover s' later n = none := by
  obtain ⟨hr, rfl, _⟩ := settle_iff.mp h
  have ht := (hr.2.2.2.2.1 n hn).2.2.2.2
  have hk : n.key ∈ b.keys := hr.2.1 ▸ List.mem_map_of_mem hn
  simp [recover, erase, hk, Nat.not_le_of_lt ht]

/-- A missing key blocks either branch, even with a different opening. -/
theorem spent {s : Book} {n : Note} (h : s n.key = none) (now : Nat)
    (b : Batch) (ns : List Note) (c : DarkFbaCert) (hn : n ∈ ns) :
    recover s now n = none ∧ settle s now b ns c = none := by
  have bad : ¬ ready s now b ns c := by
    intro hr
    have := (hr.2.2.2.2.1 n hn).1
    simp [h] at this
  simp [recover, settle, h, bad]

def sum : List Amount → Amount
  | [] => (0, 0)
  | a :: as => (a.1 + (sum as).1, a.2 + (sum as).2)

private theorem totals (b : Batch) (p : Nat) (ns : List Note) (fs : List Nat)
    (hl : ns.length = fs.length)
    (hf : ∀ n ∈ ns, n.held = lock b.terms n.order) :
    sum ((ns.zipWith (fun n f => (n.owner, issue b.terms p n.order f)) fs).map Prod.snd) =
      DirectPayout.total (issue b.terms p) (ns.map Note.order) fs ∧
    sum (ns.map Note.held) = reserved b.terms (ns.map Note.order) fs := by
  induction ns generalizing fs with
  | nil => simp [sum, DirectPayout.total, reserved]
  | cons n ns ih =>
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      obtain ⟨ha, hb⟩ := ih fs (by simpa using hl) (fun m hm => hf m (by simp [hm]))
      unfold reserved at hb
      simp only [List.zipWith_cons_cons, List.map_cons, sum, DirectPayout.total, reserved, and_self, ha, hb, hf n (by simp)]

theorem conserve_receipts {s : Book} {now : Nat} {b : Batch} {ns : List Note}
    {c : DarkFbaCert} {s' : Book} {rs : List Receipt}
    (h : settle s now b ns c = some (s', rs)) :
    sum (rs.map Prod.snd) = sum (ns.map Note.held) := by
  obtain ⟨⟨_, _, ho, hc, hf, _⟩, _, rfl⟩ := settle_iff.mp h
  have hl := (checkDarkFbaCert_sound c hc).2.2.2.1.1
  rw [← ho, List.length_map] at hl
  have ⟨ha, hb⟩ := totals b c.price ns c.fills hl.symm (fun n hn => by
    obtain ⟨_, hfund, _, ht, _⟩ := hf n hn
    exact ht ▸ hfund.1)
  rw [payouts, ha, hb, ho]
  exact conserve b.terms c hc

theorem erase_spec (s : Book) (keys : List Nat) (k : Nat) :
    (k ∈ keys → erase s keys k = none) ∧ (k ∉ keys → erase s keys k = s k) := by
  by_cases h : k ∈ keys <;> simp [erase, h]

private def bid : Note := ⟨3, 11, 7, 20, ⟨10, 100, 5⟩, ⟨true, 5, 1⟩, (0, 125)⟩
private def book : Book := fun k => if k = 3 then some bid else none
private def batch : Batch := ⟨7, bid.terms, [3]⟩
private def noTrade : DarkFbaCert := ⟨[bid.order], [0], 64, 5, 0⟩

example : (settle book 19 batch [bid] noTrade).map Prod.snd =
    some [(11, 0, 125)] := by decide +kernel
example : (settle book 20 batch [bid] noTrade).isSome = false := by decide +kernel
example : (recover book 19 bid).isSome = false := by decide
example : (recover book 20 bid).map Prod.snd = some (11, 0, 125) := by decide
example : (settle book 19 {batch with keys := [3, 3]} [bid, bid]
    ⟨[bid.order, bid.order], [0, 0], 64, 5, 0⟩).isSome = false := by decide
example : ¬ fits (0, 2^64) := by decide

end Dsig.DarkCoord.DarkFbaSound.OrderLock
