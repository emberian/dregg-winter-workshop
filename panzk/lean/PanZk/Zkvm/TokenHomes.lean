-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AccountHomes

/-!
# Token accounts that change layers, and the reserve that stands for their tokens

The program that has a token account knows nothing of layers, so the account cannot be emptied and given up as others are. When it goes down, its tokens go into a
reserve that the bridge keeps for the mint, and the account stays at its address on Solana, empty and the bridge's: a shell. Below, it has its tokens. When it is home, the
reserve pays it what it has then, which is not what it left with.

The reserve is one heap for all accounts of a mint, and no list says whose tokens are in it. So the question is whether it has enough, whoever comes home first.

* `token_away_balances_sum_eq_reserve`: the reserve of a mint has exactly the tokens of the accounts of the mint that are away, wherever they
  are: on the way, on an instance, on one further down, or in the last state of a dead one. It holds in every world reached from one with nothing in the air and no
  account away.
* `reserve_pays`: so whichever account comes home next, the reserve has its tokens, and what is left is that of the others.
* `total_accounted`: a top-layer birth adds exactly the new balance. A top-layer run changes the total by its outputs less its inputs. All other steps preserve it.

What it asks of the token program is `Conserves`: a run below neither issues tokens nor burns them, account for account of a mint. Below there is no mint to do either
with, for none comes down. On Solana a run may do both. `tooth_paid_as_it_left` is what happens to the reserve when an account is paid as it left.
-/

namespace PanZk.Zkvm.TokenHomes

open PanZk.Zkvm.AccountHomes

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {L K C M : Type} [DecidableEq L] [DecidableEq K] [DecidableEq M]

/-- What is asked of accounts: the mint and the tokens of a token account; none of another account. -/
abbrev Holds (C M : Type) := C → Option (M × Nat)

/-- The tokens of `m` in an account. -/
def held (t : Holds C M) (m : M) (c : C) : Nat := match t c with
  | some (m', n) => if m' = m then n else 0
  | none => 0

/-- The tokens of `m` in the accounts of a run, before and after. -/
def before (t : Holds C M) (m : M) (rs : List (Change K C)) : Nat := (rs.map fun r => held t m r.2.1).sum
def after (t : Holds C M) (m : M) (rs : List (Change K C)) : Nat := (rs.map fun r => held t m r.2.2).sum

/-- A run moves tokens and makes and destroys none. -/
def Conserves (t : Holds C M) (rs : List (Change K C)) : Prop := ∀ m, after t m rs = before t m rs

/-! ## The ledger of one bridge

`top` is Solana. An account that is away left it for some instance; where it is by now, `AccountHomes.At` says, and its content is one (`one_place`). So the world is seen from
`top`: at each address, whether the account is home and what it has. -/

/-- An address as Solana's bridge sees it. -/
inductive Side (C : Type) where
  | home (c : C)
  | away (c : C)

def Side.content : Side C → C
  | .home c | .away c => c

/-- The addresses in use, each once, and the reserve of each mint. -/
structure Books (K C M : Type) where
  at_ : List (K × Side C)
  reserve : M → Nat

/-- The tokens of `m` away. -/
def away (t : Holds C M) (m : M) (l : List (K × Side C)) : Nat := (l.map fun e => match e.2 with
  | .away c => held t m c
  | .home _ => 0).sum

/-- The tokens of `m` everywhere. -/
def total (t : Holds C M) (m : M) (l : List (K × Side C)) : Nat := (l.map fun e => held t m e.2.content).sum

/-- An address gets another side. -/
def put (k : K) (s : Side C) (l : List (K × Side C)) : List (K × Side C) := l.map fun e => if e.1 = k then (k, s) else e

/-- What a run writes: each account it was given stays on its side, with its new content. -/
def wrote (mk : C → Side C) (rs : List (Change K C)) (l : List (K × Side C)) : List (K × Side C) :=
  rs.foldl (fun l r => put r.1 (mk r.2.2) l) l

/-- What happens to the books of the bridge. A run below is one of accounts that are away, whatever layer it is on (`a_run_is_a_run`). -/
inductive Step (t : Holds C M) (Runs : List (Change K C) → Prop) : Books K C M → Books K C M → Prop where
  /-- A run on Solana: of accounts that are home. It may issue and burn. -/
  | above (b : Books K C M) (rs : List (Change K C)) (once : (rs.map (·.1)).Nodup) (runs : Runs rs) (there : ∀ r ∈ rs, (r.1, Side.home r.2.1) ∈ b.at_) :
      Step t Runs b { b with at_ := wrote .home rs b.at_ }
  | below (b : Books K C M) (rs : List (Change K C)) (once : (rs.map (·.1)).Nodup) (runs : Runs rs) (keeps : Conserves t rs)
      (there : ∀ r ∈ rs, (r.1, Side.away r.2.1) ∈ b.at_) : Step t Runs b { b with at_ := wrote .away rs b.at_ }
  | born (b : Books K C M) (k : K) (c : C) (free : k ∉ b.at_.map (·.1)) : Step t Runs b { b with at_ := (k, .home c) :: b.at_ }
  /-- `SEND_TOKEN`: its tokens go into the reserve. -/
  | leave (b : Books K C M) (k : K) (c : C) (there : (k, Side.home c) ∈ b.at_) :
      Step t Runs b { at_ := put k (.away c) b.at_, reserve := fun m => b.reserve m + held t m c }
  /-- `FETCH_TOKEN`: the reserve pays it what it has by now, by whatever way it came: landed, out of a dead instance's last state, or never taken in. The token program pays
  no more than there is. -/
  | fetch (b : Books K C M) (k : K) (c : C) (there : (k, Side.away c) ∈ b.at_) (enough : ∀ m, held t m c ≤ b.reserve m) :
      Step t Runs b { at_ := put k (.home c) b.at_, reserve := fun m => b.reserve m - held t m c }

variable {t : Holds C M} {Runs : List (Change K C) → Prop} {b b' : Books K C M}

/-- Sums over the addresses, of a weight for each side. -/
def weigh (f : Side C → Nat) (l : List (K × Side C)) : Nat := (l.map fun e => f e.2).sum

theorem put_keys (k : K) (s : Side C) : ∀ l : List (K × Side C), (put k s l).map (·.1) = l.map (·.1)
  | [] => rfl
  | e :: l => by
    have ih := put_keys k s l
    simp only [put, List.map_cons, List.cons.injEq] at ih ⊢
    refine ⟨?_, ih⟩
    split
    · rename_i h; exact h.symm
    · rfl

theorem put_out {k : K} {s : Side C} : ∀ {l : List (K × Side C)}, k ∉ l.map (·.1) → put k s l = l
  | [], _ => rfl
  | e :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have := put_out (s := s) h.2
    simp only [put, List.map_cons] at this ⊢
    rw [ite_eq_right (fun q => h.1 q.symm), this]

/-- An address with side `s` gets `s'`: the sum loses the one weight and gains the other. -/
theorem weigh_put (f : Side C → Nat) {k : K} {s s' : Side C} : ∀ {l : List (K × Side C)}, (l.map (·.1)).Nodup → (k, s) ∈ l →
    weigh f (put k s' l) + f s = weigh f l + f s'
  | [], _, h => nomatch h
  | e :: l, nd, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with rfl | h
    · have out := put_out (s := s') nd.1
      simp only [put, weigh, List.map_cons, List.sum_cons, ite_true] at out ⊢
      rw [out]; omega
    · have ne : e.1 ≠ k := fun q => nd.1 (q ▸ List.mem_map_of_mem (f := (·.1)) h)
      have ih := weigh_put f (s' := s') nd.2 h
      simp only [put, weigh, List.map_cons, List.sum_cons, ite_eq_right ne] at ih ⊢
      omega

theorem mem_put {k k' : K} {s s' : Side C} {l : List (K × Side C)} (ne : k' ≠ k) (h : (k', s') ∈ l) : (k', s') ∈ put k s l :=
  List.mem_map.2 ⟨_, h, ite_eq_right ne⟩

/-- A run changes the sum by what it does to its own accounts. -/
theorem weigh_wrote (f : Side C → Nat) (mk : C → Side C) : ∀ (rs : List (Change K C)) {l : List (K × Side C)}, (l.map (·.1)).Nodup → (rs.map (·.1)).Nodup →
    (∀ r ∈ rs, (r.1, mk r.2.1) ∈ l) →
    ((wrote mk rs l).map (·.1) = l.map (·.1)) ∧ weigh f (wrote mk rs l) + (rs.map fun r => f (mk r.2.1)).sum = weigh f l + (rs.map fun r => f (mk r.2.2)).sum
  | [], l, _, _, _ => ⟨rfl, rfl⟩
  | r :: rs, l, nd, once, there => by
    simp only [List.map_cons, List.nodup_cons] at once
    have keys := put_keys r.1 (mk r.2.2) l
    have one := weigh_put f (s' := mk r.2.2) nd (there r List.mem_cons_self)
    obtain ⟨k, w⟩ := weigh_wrote f mk rs (l := put r.1 (mk r.2.2) l) (keys ▸ nd) once.2 fun q m =>
      mem_put (fun e => once.1 (e ▸ List.mem_map_of_mem m)) (there q (List.mem_cons_of_mem _ m))
    refine ⟨k.trans keys, ?_⟩
    simp only [wrote, List.foldl_cons, List.map_cons, List.sum_cons] at w ⊢
    omega

/-- The weights of the two sums. -/
def awayIn (t : Holds C M) (m : M) : Side C → Nat
  | .away c => held t m c
  | .home _ => 0

theorem away_eq (m : M) (l : List (K × Side C)) : away t m l = weigh (awayIn t m) l := by
  unfold away weigh; congr 1

theorem zeros {A : Type} : ∀ l : List A, (l.map fun _ => 0).sum = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, zeros l]

/-- The addresses are each there once, and the reserve of each mint is what is away of it. -/
structure Backed (t : Holds C M) (b : Books K C M) : Prop where
  once : (b.at_.map (·.1)).Nodup
  eq : ∀ m, away t m b.at_ = b.reserve m

theorem Backed.step (h : Backed t b) (s : Step t Runs b b') : Backed t b' := by
  obtain ⟨nd, eq⟩ := h
  cases s with
  | above rs once runs there =>
    have k := (weigh_wrote (fun _ => 0) .home rs nd once there).1
    refine ⟨k ▸ nd, fun m => ?_⟩
    have w := (weigh_wrote (awayIn t m) .home rs nd once there).2
    have z : ∀ g : Change K C → C, (rs.map fun r => awayIn t m (.home (g r))).sum = 0 := fun g => zeros rs
    rw [z fun r => r.2.1, z fun r => r.2.2] at w
    show away t m (wrote .home rs b.at_) = _
    rw [away_eq, ← eq m, away_eq]; omega
  | below rs once runs keeps there =>
    refine ⟨(weigh_wrote (fun _ => 0) .away rs nd once there).1 ▸ nd, fun m => ?_⟩
    have w := (weigh_wrote (awayIn t m) .away rs nd once there).2
    have c := keeps m
    unfold after before at c
    show away t m (wrote .away rs b.at_) = _
    simp only [awayIn] at w
    rw [away_eq, ← eq m, away_eq]
    omega
  | born k c free =>
    refine ⟨List.nodup_cons.2 ⟨free, nd⟩, fun m => ?_⟩
    show away t m ((k, .home c) :: b.at_) = b.reserve m
    rw [← eq m]; simp [away]
  | leave k c there =>
    refine ⟨put_keys k _ b.at_ ▸ nd, fun m => ?_⟩
    have w := weigh_put (awayIn t m) (s' := .away c) nd there
    show away t m (put k (.away c) b.at_) = b.reserve m + held t m c
    rw [away_eq, ← eq m, away_eq]; simp only [awayIn] at w ⊢; omega
  | fetch k c there enough =>
    refine ⟨put_keys k _ b.at_ ▸ nd, fun m => ?_⟩
    have w := weigh_put (awayIn t m) (s' := .home c) nd there
    show away t m (put k (.home c) b.at_) = b.reserve m - held t m c
    rw [away_eq, ← eq m, away_eq]; simp only [awayIn] at w ⊢; omega

inductive Steps (t : Holds C M) (Runs : List (Change K C) → Prop) : Books K C M → Books K C M → Prop where
  | nil (b : Books K C M) : Steps t Runs b b
  | cons {b b' b'' : Books K C M} (s : Step t Runs b b') (rest : Steps t Runs b' b'') : Steps t Runs b b''

theorem Backed.steps (h : Backed t b) (s : Steps t Runs b b') : Backed t b' := by
  induction s with
  | nil => exact h
  | cons s _ ih => exact ih (h.step s)

/-- Before anything left: every account home, the reserves empty. -/
def opened (l : List (K × C)) : Books K C M := ⟨l.map fun e => (e.1, .home e.2), fun _ => 0⟩

theorem opened_backed {l : List (K × C)} (once : (l.map (·.1)).Nodup) : Backed t (opened (M := M) l) := by
  refine ⟨by simpa [opened, List.map_map, Function.comp_def] using once, fun m => ?_⟩
  show away t m (l.map fun e => (e.1, .home e.2)) = 0
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.nodup_cons] at once; simpa [away] using ih once.2

/-- **The reserve of a mint is the tokens of its accounts that are away.** -/
theorem token_away_balances_sum_eq_reserve {l : List (K × C)} (once : (l.map (·.1)).Nodup) (s : Steps t Runs (opened l) b) (m : M) :
    away t m b.at_ = b.reserve m := ((opened_backed once).steps s).eq m

/-- What one account has of what is away is no more than all of it. -/
theorem held_le_away {k : K} {c : C} (m : M) : ∀ {l : List (K × Side C)}, (k, Side.away c) ∈ l → held t m c ≤ away t m l
  | [], h => nomatch h
  | e :: l, h => by
    simp only [away, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (held_le_away m h) (Nat.le_add_left _ _)

/-- **Whoever is home first is paid.** The step `fetch` can be made of every account that is away, in any order. -/
theorem reserve_pays {l : List (K × C)} (once : (l.map (·.1)).Nodup) (s : Steps t Runs (opened l) b) {k : K} {c : C} (there : (k, Side.away c) ∈ b.at_) :
    ∃ b', Step t Runs b b' ∧ (k, Side.home c) ∈ b'.at_ :=
  ⟨_, .fetch b k c there fun m => token_away_balances_sum_eq_reserve once s m ▸ held_le_away m there, List.mem_map.2 ⟨_, there, ite_eq_left rfl⟩⟩

/-- Each change in the total has an exact top-layer source. In particular
a newly listed account may already have a balance, even without a run. -/
theorem total_accounted (nd : (b.at_.map (·.1)).Nodup) (s : Step t Runs b b') (m : M) :
    total t m b'.at_ = total t m b.at_ ∨
    (∃ rs, Runs rs ∧ b'.at_ = wrote .home rs b.at_ ∧
      total t m b'.at_ + before t m rs = total t m b.at_ + after t m rs) ∨
    ∃ k c, b'.at_ = (k, .home c) :: b.at_ ∧ total t m b'.at_ = held t m c + total t m b.at_ := by
  have e : ∀ l : List (K × Side C), total t m l = weigh (fun s => held t m s.content) l := fun _ => rfl
  cases s with
  | above rs once runs there =>
    exact .inr (.inl ⟨rs, runs, rfl, (weigh_wrote (fun s => held t m s.content) .home rs nd once there).2⟩)
  | born k c free =>
    exact .inr (.inr ⟨k, c, rfl, by simp only [total, List.map_cons, List.sum_cons, Side.content]⟩)
  | below rs once runs keeps there =>
    have w := (weigh_wrote (fun s => held t m s.content) .away rs nd once there).2
    have c := keeps m
    unfold after before at c
    simp only [Side.content] at w
    refine .inl ?_
    rw [e, e]; simp only [Side.content]; omega
  | leave k c there =>
    have w := weigh_put (fun s => held t m s.content) (s' := .away c) nd there
    refine .inl ?_
    rw [e, e]; simp only [Side.content] at w ⊢; omega
  | fetch k c there enough =>
    have w := weigh_put (fun s => held t m s.content) (s' := .home c) nd there
    refine .inl ?_
    rw [e, e]; simp only [Side.content] at w ⊢; omega

/-- **To go down, to be changed there and to come home issues nothing and burns nothing.** -/
theorem total_kept (nd : (b.at_.map (·.1)).Nodup) (s : Step t Runs b b') (m : M) :
    total t m b'.at_ = total t m b.at_ ∨ (∃ rs, Runs rs ∧ b'.at_ = wrote .home rs b.at_) ∨ ∃ k c, b'.at_ = (k, .home c) :: b.at_ := by
  rcases total_accounted nd s m with eq | ⟨rs, runs, wrote', _⟩ | ⟨k, c, born, _⟩
  · exact .inl eq
  · exact .inr (.inl ⟨rs, runs, wrote'⟩)
  · exact .inr (.inr ⟨k, c, born⟩)

/-! ## The books are the layers'

`Step.below` and `Step.fetch` speak of the content of an account that is away. That there is one, and that it is what is home at the end, is `AccountHomes`. -/

/-- The books show the world `w` as it is from `top`: an account that is home there, or away with the content it has wherever it is. -/
def Shows (w : World L K C) (top : L) (b : Books K C M) : Prop := ∀ k s, (k, s) ∈ b.at_ → match s with
  | .home c => ∃ m, w.slot top k = some ⟨m, .here c⟩
  | .away c => (∃ m d i, w.slot top k = some ⟨m, .away d i⟩) ∧ ∃ p, At w top k p c

/-- **The books are true when they are opened**: of a world where each listed account is home at `top`. -/
theorem opened_shows {w : World L K C} {top : L} {l : List (K × C)} (home : ∀ e ∈ l, ∃ m, w.slot top e.1 = some ⟨m, .here e.2⟩) :
    Shows w top (opened (M := M) l) := by
  intro k s m
  obtain ⟨e, he, eq⟩ := List.mem_map.1 m
  cases eq
  exact home e he

/-- **A move below, a death included, leaves the books true**: what is away has what it had, so the reserve is still its tokens. Only moves that take an account from `top` or
put it there are steps of the bridge. -/
theorem Shows.move {depth : L → Nat} {w w' : World L K C} (h : Inv depth w) {N : Nat} (deep : ∀ l, depth l < N) {top : L} {b : Books K C M} (s : Shows w top b)
    (born : ∀ k st, w.slot top k = some st → st.mark = none) (mv : Moves depth w w') (still : ∀ k, w'.slot top k = w.slot top k) : Shows w' top b := by
  intro k side m
  have q := s k side m
  cases side with
  | home c => obtain ⟨x, q⟩ := q; exact ⟨x, (still k).trans q⟩
  | away c =>
    obtain ⟨⟨x, d, i, q⟩, p, a⟩ := q
    refine ⟨⟨x, d, i, (still k).trans q⟩, ?_⟩
    have none_ : x = none := born k _ q
    subst none_
    have is : Is w (top, k) c := ⟨⟨_, q⟩, p, a⟩
    exact ((moving_changes_nothing h deep mv _ _).1 is).2

/-! ### Token writes and recovery below the bridge -/

/-- Away from the root, writing a balance may change its amount, but the
mint (including the absence of a token account) has to be preserved. -/
def writeOk (t : Holds C M) (depth : L → Nat) (l : L) (old : Option C) (new : C) : Bool :=
  depth l == 0 || decide ((old.bind t).map Prod.fst = (t new).map Prod.fst)

/-- Each mint separately satisfies the birth rule, including a write to
an empty address or to an account of another program. -/
theorem mint_comes (t : Holds C M) (depth : L → Nat) (mint : M) :
    Comes depth (fun l old new => writeOk t depth l old new = true)
      (fun c => ∃ amount, t c = some (mint, amount)) := by
  rintro l old new below ok ⟨amount, hn⟩
  simp only [writeOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hn, Option.map_some] at ok
  have same := ok.resolve_left (Nat.ne_of_gt below)
  obtain ⟨⟨m, n⟩, prev, rfl⟩ := Option.map_eq_some_iff.mp same
  obtain ⟨c, hc, held⟩ := Option.bind_eq_some_iff.mp prev
  exact ⟨c, hc, n, held⟩

/-- Apply the birth check over a history, including messages in transit. -/
theorem no_token_born_below {depth : L → Nat} {N : Nat} (deep : ∀ l, depth l < N)
    {w : World L K C} (s : AccountHomes.Steps Runs depth
      (fun l old new => writeOk t depth l old new = true) empty w)
    {l : L} {k : K} {c : C} (a : Is w (l, k) c) {m : M} {n : Nat} (coin : t c = some (m, n)) :
    depth l = 0 := by
  have none := reached_noneBelow deep (mint_comes t depth m) s
  exact Nat.eq_zero_of_not_pos fun pos => none (l, k) c pos a ⟨n, coin⟩

/-- Take the last settled state from a dead child into its parent's shell.
The state may itself be a shell for a deeper account. -/
theorem escape_moves {depth : L → Nat} {w : World L K C} {l d : L} {k : K} {i : Nat}
    {m : Option Nat} {st : State L C} (dead : w.dead d = true)
    (last : w.slot d k = some ⟨some i, st⟩) (shell : w.slot l k = some ⟨m, .away d i⟩) :
    Moves depth w { w with slot := upd (upd w.slot d k none) l k (some ⟨m, st⟩) } :=
  .escape w l d i k m st dead last shell

/-- An escape between two lower layers needs no change to the top-level
token books. In particular there is no second draw from the reserve. -/
theorem Shows.escape_below {depth : L → Nat} {w : World L K C} {top l d : L} {k : K} {i : Nat}
    {b : Books K C M} {m : Option Nat} {st : State L C} (h : Inv depth w) {N : Nat}
    (deep : ∀ a, depth a < N) (s : Shows w top b)
    (born : ∀ a x, w.slot top a = some x → x.mark = none)
    (parent : top ≠ l) (child : top ≠ d) (dead : w.dead d = true)
    (last : w.slot d k = some ⟨some i, st⟩) (shell : w.slot l k = some ⟨m, .away d i⟩) :
    Shows { w with slot := upd (upd w.slot d k none) l k (some ⟨m, st⟩) } top b := by
  apply s.move h deep born (escape_moves dead last shell)
  intro a
  dsimp only
  rw [upd_other (fun eq => parent eq.1), upd_other (fun eq => child eq.1)]

/-- Zero balances are still accounts of their mint. A lower layer can
refill one, but cannot create or retag it. -/
#tooth tooth_empty_balance_is_not_an_empty_address :
    let check := writeOk (fun x : Nat × Nat => some x) (fun x : Nat => x)
    check 1 (some (3, 0)) (3, 8) = true ∧ check 1 none (3, 0) = false ∧
      check 1 (some (4, 0)) (3, 0) = false ∧ check 0 none (3, 0) = true := by
  decide

#assert_std_axioms mint_comes no_token_born_below escape_moves Shows.escape_below
  tooth_empty_balance_is_not_an_empty_address

namespace Example

/-- Two accounts of one mint, with 100 tokens and 5. -/
def two : Books Nat Nat Unit := opened [(1, 100), (2, 5)]

def coins : Holds Nat Unit := fun n => some ((), n)

/-- A starting balance enters the books at birth even if no program runs. -/
#tooth tooth_birth_is_an_input :
    let start : Books Nat Nat Unit := opened []
    let next := { start with at_ := [(1, Side.home 7)] }
    Step coins (fun _ => False) start next ∧ total coins () next.at_ ≠ total coins () start.at_ := by
  exact ⟨.born _ 1 7 (by simp [opened]), by decide⟩

/-- Both leave, the first pays the second 30 below, and the second is home first. -/
def paid : Books Nat Nat Unit := ⟨[(1, .away 70), (2, .home 35)], fun _ => 70⟩

theorem second_home_first : Steps coins (fun _ => True) two paid := by
  refine .cons (.leave two 1 100 (by simp [two, opened])) (.cons (.leave _ 2 5 (by simp [two, opened, put])) (.cons
    (.below _ [(1, 100, 70), (2, 5, 35)] (by decide) trivial (fun _ => rfl) (by simp [two, opened, put])) (.cons
      (.fetch _ 2 35 (by simp [two, opened, put, wrote]) (fun m => by cases m; decide)) ?_)))
  have e : paid = _ := rfl
  exact e ▸ .nil _

/-- Where an account is paid as it left, and not as it is, the reserve no longer has what is away. -/
#tooth tooth_paid_as_it_left : away coins () [((1 : Nat), Side.away 70), (2, .home 5)] ≠ 105 - 5 := by decide

end Example

#assert_std_axioms token_away_balances_sum_eq_reserve reserve_pays total_accounted total_kept Example.tooth_birth_is_an_input Shows.move Backed.step Example.second_home_first

end PanZk.Zkvm.TokenHomes
