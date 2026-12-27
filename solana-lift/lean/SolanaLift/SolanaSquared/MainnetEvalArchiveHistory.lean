-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchive
import SolanaLift.SolanaSquared.MainnetEvalHashAgreement

/-!
# The inbox between two runs of the deployed program

Start just after a run with no pending entries. Read the intervening
instructions and account keys from the program's input walk. An enqueue's
record comes from the account returned at that key. The history is newest
first, the resulting list of records oldest first.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean Clean.Inbox
open PanZk.Zkvm.SolanaSquared.Book (Dg Record Asked)
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 250000

/-- Read the account walk before dispatch. The default is unreachable on
a run in the history. Evaluation is deterministic even across fuel bounds. -/
noncomputable def page (r : Past_) : GuestMem := by
  classical
  exact if h : ∃ m n, accounts.eval r.runtime Vault.statements (n + 1) 0 r.input = .ok m then
    h.choose else r.input

noncomputable def opcode (r : Past_) : Nat := (((w1 ixd).val (page r)).getD 0).toNat
noncomputable def key (r : Past_) (i : Nat) := walkedKey (page r) i

theorem page_eq {r : Past_} {u : GuestMem} {n : Nat}
    (eval : accounts.eval r.runtime Vault.statements (n + 1) 0 r.input = .ok u) : page r = u := by
  have h : ∃ m n, accounts.eval r.runtime Vault.statements (n + 1) 0 r.input = .ok m := ⟨u, n, eval⟩
  rw [page, dite_eq_left h]
  obtain ⟨_, e⟩ := h.choose_spec
  exact Stm.eval_one e eval

theorem page_count {r : Past_} {g : GuestMem} {c D l : Nat} {A L : Nat → Nat}
    (flat : Flat r.input) (walk : Walks r.runtime r.input g) (b : Began r.input g c A L D l) :
    AccountScan.num (page r) countAt = c := by
  obtain ⟨_, _, _, eval, _, kept, _⟩ := walk
  obtain ⟨_, _, _, _, _, account, _⟩ := walked flat eval
  have w := b.walked.count
  rw [kept.wd account.flat (by decide) (by decide)] at w
  rw [page_eq (r := r) eval, AccountScan.num_of w, lit_toNat (by have := b.walked.few; omega)]

theorem read_page {r : Past_} {g m : GuestMem} {c op D l : Nat} {A L : Nat → Nat}
    (flat : Flat r.input) (walk : Walks r.runtime r.input g)
    (b : Began r.input g c A L D l) (tag : wd g tagAt = some (.ofNat op))
    (run : Dispatched r.runtime g m op) :
    opcode r = op ∧ ∀ i, i < c → key r i = keyOf_ g A i := by
  obtain ⟨n, u, _, eval, src, kept, stored⟩ := walk
  have seen := page_eq (r := r) eval
  obtain ⟨_, _, _, _, _, account, _⟩ := walked flat eval
  rw [at_val] at stored
  constructor
  · rw [opcode, seen, src, stored.symm.trans tag, Option.getD_some]
    exact lit_toNat (by cases run <;> decide)
  intro i hi
  have t : table = 12884901920 := rfl
  have x : tagAt = 12884903064 := rfl
  have a : aKey = 8 := rfl
  have lo : input = 17179869184 := rfl
  have few := b.walked.few
  have w := b.walked.walk.table i hi
  rw [kept.wd account.flat (by omega)
    (by intro z hz; cases List.mem_singleton.mp hz; simp only; omega)] at w
  unfold key walkedKey keyOf_
  rw [seen, w, Option.getD_some, ← UInt64.ofNat_add]
  have h := b.small hi
  symm
  apply kept.dg
  · rw [lit_toNat (by omega)]
    intro z hz
    cases List.mem_singleton.mp hz
    simp only
    omega
  · rw [lit_toNat (by omega)]
    omega

def Posted (v : Dg) (r : Past_) : Prop := opcode r = opEnqueue ∧ key r 1 = v

noncomputable def created (r : Past_) : Acc := r.after (key r 2)

/-- Exactly the record accounts returned by this vault's enqueues. -/
noncomputable def posts (v : Dg) : List Past_ → List Acc
  | [] => []
  | r :: tail => by
    classical
    exact if Posted v r then posts v tail ++ [created r] else posts v tail

def records (xs : List Acc) : List Record := xs.map fun x => atRecord x.g x.a

def link (x : Acc) := digest x.g x.a inChain

def saved (xs : List Acc) (n : Nat) : Dg := (xs[n]?.map link).getD Dg.zero

theorem saved_append (xs : List Acc) (x : Acc) :
    saved (xs ++ [x]) = save (saved xs) (records xs).length (link x) := by
  funext i
  simp only [save, records, List.length_map, saved]
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h, ite_eq_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  split
  · subst i; simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

section
variable {day : Runtime} {K : List UInt8 → Nat → UInt64} {I : Dg} {Vs : Dg → Prop}
  {Q : Asked} {out : Assembled} {runs front mid back : List Past_} {now : Nat} {W : World}
  {newer older : Past_}

/-- Forward induction along a slice of `Life`. Only owned, nonempty,
funded accounts can be carried forward through arbitrary bank actions. -/
theorem between (life : Life day K Q I Vs out runs now W)
    (slice : runs = front ++ newer :: (mid ++ older :: back))
    (P : List Past_ → World → Prop) (init : P [] older.after)
    (other : ∀ {rs X Y}, P rs X →
      (∀ k, (X k).own I → (X k).len ≠ 0 → Funded (X k) → (X k).Like (Y k) ∧ NoLess (X k) (Y k)) → P rs Y)
    (step : ∀ r ∈ mid, ∀ rs, P rs r.before → P (r :: rs) r.after) :
    P mid newer.before := by
  have to_head : ∀ {xs t U}, Life day K Q I Vs out xs t U →
      ∀ ys, xs = ys ++ older :: back → (∀ r ∈ ys, r ∈ mid) → P ys U := by
    intro xs t U h
    induction h with
    | deployed => intro ys eq; cases ys <;> cases eq
    | other _ _ _ owned _ _ ih => exact fun ys e sub => other (ih ys e sub) owned
    | ran _ _ _ _ _ _ _ _ ih =>
      intro ys eq sub
      cases ys with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        rw [← eq.1] at init
        exact init
      | cons r rs =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, e⟩ := eq
        exact step _ (sub _ List.mem_cons_self) rs (ih rs e fun x hx => sub x (List.mem_cons_of_mem _ hx))
  induction life generalizing front with
  | deployed => cases front <;> cases slice
  | other _ _ _ _ _ _ ih => exact ih slice
  | ran was _ _ _ _ _ _ _ ih =>
    cases front with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at slice
      rw [← slice.1]
      exact to_head was mid slice.2 (fun _ h => h)
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at slice
      exact ih slice.2

theorem flat_of_run (life : Life day K Q I Vs out runs now W) {r : Past_} (hr : r ∈ runs) :
    Flat r.input := by
  induction life with
  | deployed => cases hr
  | other _ _ _ _ _ _ ih => exact ih hr
  | ran _ _ _ _ F _ _ _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact F
    · exact ih hr
end

def balance (x : Acc) := ((x.hw aLamports).getD 0).toNat
def reserve (x : Acc) := ((x.w v3SolReserve).getD 0).toNat

theorem funded {x : Acc} (pos : 0 < balance x) : Funded x := by
  unfold balance at pos
  cases h : x.hw aLamports with
  | none => simp [h] at pos
  | some n => exact ⟨n, h, fun e => by simp [h, e] at pos⟩

theorem balance_le {x y : Acc} (h : NoLess x y) : balance x ≤ balance y := by
  obtain ⟨a, b, ha, hb, le⟩ := h
  unfold balance
  rw [ha, hb]
  exact le

private theorem rent_positive {S : Runtime} {per : UInt64} (p : Priced S)
    (said : AccountScan.RentSaid S per) : 0 < ((.ofNat vaultV3Len + 128) * per).toNat := by
  obtain ⟨u, u', x, f, h, w, e⟩ := said
  obtain ⟨nz, lim⟩ := p _ _ _ f h w
  have ne : x.toNat ≠ 0 := fun eq => nz (UInt64.toNat_inj.mp eq)
  have bounds : 0 < per.toNat ∧ per.toNat ≤ 2 ^ 33 := by
    rcases e with one | two
    · rw [one]; omega
    · rw [two, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
  change 0 < ((552 : UInt64) * per).toNat
  rw [UInt64.toNat_mul, show (552 : UInt64).toNat = 552 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Deposits and refunds move the reserve with the balance. A nonzero
claim is the only way to reduce their difference, and it checks rent. -/
theorem surplus {S : Runtime} {g₀ g m : GuestMem} {c op D l i : Nat} {A L : Nat → Nat}
    (price : Priced S) (T : AccountScan.Calls S) (B : Began g₀ g c A L D l)
    (run : Dispatched S g m op) (hi : i < c) (v : Clean.IsVault g (D + l) (A i))
    (paid : reserveOf g (A i) < lamportsOf g (A i)) : reserveOf m (A i) < lamportsOf m (A i) := by
  obtain ⟨rise, -, amount⟩ := clean_vault_surplus T B run hi v
  split at amount <;> split at amount
  · rename_i a b
    exact absurd (a.1.symm.trans b.1) (by decide)
  · omega
  · rename_i _ h
    obtain ⟨_, _, e, rent⟩ := ((clean_vault_sol_reserve_accounting_sound T B run hi v).claim h.1 h.2.1).1 h.2.2
    by_cases zero : AccountScan.num g (D + cxAmount) = 0
    · omega
    obtain ⟨per, said, lim⟩ := rent zero
    have := rent_positive price said
    omega
  · omega

/-- The cursor bound is an equality until the next settlement of this vault.
The enqueue journal itself also passes through settlements of this vault. -/
def Unsettled (v : Dg) (xs : List Past_) : Prop :=
  ∀ r ∈ xs, opcode r = opSettle → key r 1 ≠ v

def cursor (x : Acc) := AccountScan.num x.g (x.a + (aData + v3ConsumedSeq))

def Numbered (start : Nat) (xs : List Acc) : Prop :=
  ∀ (i : Nat) (x : Acc), xs[i]? = some x → x.w inSeq = some (.ofNat (start + i))

theorem Numbered.append {start : Nat} {xs : List Acc} {x : Acc} (h : Numbered start xs)
    (seq : x.w inSeq = some (.ofNat (start + xs.length))) : Numbered start (xs ++ [x]) := by
  intro i y hy
  by_cases l : i < xs.length
  · rw [List.getElem?_append_left l] at hy
    exact h i y hy
  rw [List.getElem?_append_right (by omega)] at hy
  by_cases eq : i = xs.length
  · subst i
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst y
    exact seq
  rw [List.getElem?_eq_none (by simp; omega)] at hy
  contradiction

structure Journal (I v : Dg) (start : Nat) (before : Dg) (xs : List Past_) (x : Acc) : Prop where
  header : Header I x
  paid : reserve x < balance x
  ch : Chained start before (records (posts v xs)) (saved (posts v xs)) x.g x.a
  numbered : Numbered start (posts v xs)
  floor : start ≤ cursor x
  cur : Unsettled v xs → cursor x = start

section
variable {I v before : Dg} {start : Nat} {xs : List Past_} {x y : Acc}

theorem Header.like (h : Header I x) (lk : x.Like y) : Header I y :=
  ⟨lk.own_.mpr h.own, lk.len.trans h.len,
    (lk.data 0 (by rw [h.size]; decide)).trans h.tag⟩

theorem Journal.funded (h : Journal I v start before xs x) : Funded x :=
  Archive.funded (Nat.lt_of_le_of_lt (Nat.zero_le _) h.paid)

theorem Journal.like (h : Journal I v start before xs x) (lk : x.Like y)
    (le : balance x ≤ balance y) : Journal I v start before xs y := by
  have read := fun (o : Nat) (ho : o + 8 ≤ vaultV3Len) => lk.data o (h.header.size.symm ▸ ho)
  have same : cursor y = cursor x :=
    congrArg (fun z : Option UInt64 => (z.getD 0).toNat) (read v3ConsumedSeq (by decide))
  refine ⟨h.header.like lk, ?_, ⟨h.ch.room, ?_, ?_, h.ch.history⟩, h.numbered,
    Nat.le_trans h.floor (Nat.le_of_eq same.symm), fun no => same.trans (h.cur no)⟩
  · unfold reserve
    rw [read v3SolReserve (by decide)]
    exact Nat.lt_of_lt_of_le h.paid le
  · exact (read v3InboxSeq (by decide)).trans h.ch.tip
  · refine Eq.trans ?_ h.ch.last
    apply Life.dg4_congr
    intro j hj
    have e := read (v3InboxChain + 8*j) (by unfold v3InboxChain vaultV3Len; omega)
    unfold Acc.w dw at e
    rw [← Nat.add_assoc aData] at e
    rw [e]

variable {day : Runtime} {K : List UInt8 → Nat → UInt64} {Vs : Dg → Prop}
  {Q : Asked} {r : Past_} {g m : GuestMem} {A L : Nat → Nat} {c D l : Nat}

theorem owner_words (B : Began r.input g c A L D l)
    (turn : Turn day r.runtime K I Vs Q r.before r.after g m c A D l)
    {i : Nat} (hi : i < c) (own : (Acc.mk g (A i)).own I) :
    ∀ j, j < 4 → ∃ x, wd g (A i + (aOwner + 8*j)) = some x ∧ wd g (D + l + 8*j) = some x := by
  rw [← turn.prog] at own
  intro j hj
  obtain ⟨x, hx⟩ := turn.whole.there B hi (o := aOwner + 8*j)
    (by simp only [aOwner, aData, growth]; omega)
  obtain ⟨y, hy⟩ := turn.whole.prog B hj
  cases (own_iff turn.whole B hi).mp own j hj x hx y hy
  exact ⟨x, hx, hy⟩

theorem Journal.step (h : Journal I v start before xs (r.before v))
    (t : Transition day K Q I Vs r) (flat : Flat r.input)
    (price : Priced r.runtime) (T : AccountScan.Calls r.runtime)
    (H : Hashes r.runtime K) (C : Compatible K) :
    Journal I v start before (r :: xs) (r.after v) := by
  classical
  obtain ⟨g, m, c, A, L, D, l, op, walk, b, tag, _, _, turn, run, _⟩ := t
  obtain ⟨code, keys⟩ := read_page flat walk b tag run
  have h1 : 1 < c := by have := (run.count b).1; omega
  have h2 : 2 < c := by have := (run.count b).1; omega
  have post : Posted v r ↔ op = opEnqueue ∧ keyOf_ g A 1 = v := by
    rw [Posted, code, keys 1 h1]
  have prior : Unsettled v (r :: xs) → Unsettled v xs :=
    fun no y hy => no y (List.mem_cons_of_mem _ hy)
  by_cases present : ∃ i, i < c ∧ keyOf_ g A i = v
  · obtain ⟨i, hi, k⟩ := present
    have a := turn.given_ i hi
    rw [k] at a
    have old := h.like a.1 (by unfold balance; rw [a.2]; exact Nat.le_refl _)
    have valid : Clean.IsVault g (D + l) (A i) :=
      ⟨owner_words b turn hi old.header.own, old.header.len, old.header.tag⟩
    obtain ⟨header, journal⟩ := vault_step T H C b hi valid old.header.own run old.ch
    have paid := surplus price T b run hi valid old.paid
    have ret := turn.after i hi
    rw [k] at ret
    rw [ret]
    have same := clean_vault_state_root_changes_only_on_settle T b run hi valid
    refine ⟨header, paid, ?_, ?_, ?_, ?_⟩
    · have eq : Posted v r ↔ op = opEnqueue ∧ A i = A 1 := by
        rw [post]
        exact and_congr_right fun _ => ⟨fun e => turn.keys i 1 hi h1 (k.trans e.symm),
          fun e => by unfold keyOf_ at k ⊢; rw [e] at k; exact k⟩
      rw [posts]
      by_cases e : Posted v r
      · rw [ite_eq_left e, saved_append, created, keys 2 h2, turn.after 2 h2]
        rw [ite_eq_left (eq.mp e)] at journal
        simp only [records, List.map_append, List.map_cons, List.map_nil, link] at journal ⊢
        exact journal.2
      · rw [ite_eq_right e]
        rw [ite_eq_right (mt eq.mpr e)] at journal
        exact journal
    · rw [posts]
      split
      · rename_i posted
        obtain ⟨opE, vk⟩ := post.mp posted
        have ai := turn.keys i 1 hi h1 (k.trans vk.symm)
        rw [opE] at run
        have tip := old.ch.tip
        change wd g (A i + (aData + v3InboxSeq)) = _ at tip
        rw [ai] at valid tip
        obtain ⟨_, was, _, made, _⟩ := enqueue_count T b valid run
        rw [created, keys 2 h2, turn.after 2 h2]
        apply h.numbered.append
        simp only [records, List.length_map] at tip
        exact made.trans (was.symm.trans tip)
      · exact h.numbered
    · refine Nat.le_trans old.floor ?_
      rcases same with ⟨settles, atV⟩ | kept
      · rw [settles] at run
        change AccountScan.num g (A i + (aData + v3ConsumedSeq)) ≤
          AccountScan.num m (A i + (aData + v3ConsumedSeq))
        rw [atV] at valid ⊢
        obtain ⟨_, _, _, was, _, _, now, le, _⟩ := (clean_vault_settle_advances T b run valid).2.1
        rw [AccountScan.num_of was, AccountScan.num_of now]
        exact le
      · exact Nat.le_of_eq (congrArg (fun z : Option UInt64 => (z.getD 0).toNat)
          (kept _ (show aData + v3ConsumedSeq ∈ cursorAt by decide))).symm
    · intro no
      have miss : ¬ (op = opSettle ∧ A i = A 1) := by
        rintro ⟨settles, atV⟩
        apply no r List.mem_cons_self (code.trans settles)
        rw [keys 1 h1, ← k]
        unfold keyOf_
        rw [atV]
      have kept := same.resolve_left miss _ (show aData + v3ConsumedSeq ∈ cursorAt by decide)
      exact (congrArg (fun z : Option UInt64 => (z.getD 0).toNat) kept).trans (old.cur (prior no))
  · have absent : ∀ i, i < c → v ≠ keyOf_ g A i := fun i hi e => present ⟨i, hi, e.symm⟩
    have miss : ¬ Posted v r := fun e => absent 1 h1 (post.mp e).2.symm
    rw [turn.rest v absent]
    refine ⟨h.header, h.paid, ?_, ?_, h.floor, fun no => h.cur (prior no)⟩
    · rw [posts, ite_eq_right miss]
      exact h.ch
    · rw [posts, ite_eq_right miss]
      exact h.numbered
end

/-- A checkpoint after a run. No link or cursor at a later run is part
of this observation. The old link is read from the checkpoint itself. -/
structure Checkpoint (I : Dg) (x : Acc) (seq : UInt64) : Prop where
  header : Header I x
  paid : reserve x < balance x
  tip : x.w v3InboxSeq = some seq
  taken : x.w v3ConsumedSeq = some seq

def priorLink (x : Acc) := digest x.g x.a v3InboxChain

section
variable {ι M : Type} {d : Deployment Ext ι M} {r anchor : Past_} {v receipt : Dg}
  {front mid back : List Past_} {seq : UInt64} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

/-- The journal is determined by the earlier program inputs and returned
accounts, even when there are other vault runs or bank actions in between. -/
theorem journal_at (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ r :: (mid ++ anchor :: back))
    (seed : Checkpoint d.setup.program (anchor.after v) seq)
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l) :
    Journal d.setup.program v seq.toNat (priorLink (anchor.after v)) mid ⟨g, A 1⟩ := by
  let P := fun (ys : List Past_) (W : World) =>
    Journal d.setup.program v seq.toNat (priorLink (anchor.after v)) ys (W v)
  have h : P mid r.before := by
    refine between a.life.life slice P ?_ ?_ ?_
    · exact ⟨seed.header, seed.paid, begin_at seed.tip, by simp [Numbered, posts],
        Nat.le_of_eq (AccountScan.num_of seed.taken).symm, fun _ => AccountScan.num_of seed.taken⟩
    · intro ys X Y old bank
      obtain ⟨lk, le⟩ := bank v old.header.own (by rw [old.header.size]; decide) old.funded
      exact old.like lk (balance_le le)
    · intro t ht ys old
      have mem : t ∈ d.setup.runs := by rw [slice]; simp [ht]
      obtain ⟨_, _, _, host, _⟩ := Packet.machine_of_member a.life.life mem
      exact old.step ((solana_squared_clean_history a).steps t mem) (flat_of_run a.life.life mem)
        host.price (a.calls mem) (deployment_hashes (d := d) mem) custody_compatible.1
  have lk := s.turn.given_ 1 (by decide)
  rw [s.vaultAt] at lk
  exact h.like lk.1 (by unfold balance; rw [lk.2]; exact Nat.le_refl _)

end
#assert_std_axioms read_page between surplus Journal.step journal_at
end SolanaLift.SolanaSquared.Whole.Archive
