-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# No deposit holds up the book

`deposit_never_blocks`: from any state the book keeps whose lamports the vault backs, the next deposit of L1's queue is an item
of the book, for whatever address it is: `deposit` where the address is a key's, `credit` where it is a Solana account's, a
mint's or nobody's. The siblings and the records are the state's own, so an operator that has the state has the item.
`no_address_squatting`: and the account an address is of can be made, whatever accounts others made. `backed_stays` keeps the hypothesis over any batch.
`tokens_never_block` handles token entries and `tokens_go_back` pairs each one with a matching exit.

The amount is below `lim`, `2^62` lamports, and the vault's balance with it: there are fewer lamports than that.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

theorem lamports_nonneg {a : Account} (g : GoodAcc a) : 0 ≤ net a.holds native := by
  cases g with
  | svm l x => simp [Account.holds, net]
  | token l a n x h ha => simp [Account.holds, net, ha]
  | mint l a n x h ha => simp [Account.holds, net, ha]
  | vk v h =>
    show 0 ≤ net v.port native
    have hp := h.port
    generalize v.port = p at hp
    cases hp with
    | none => simp [net]
    | one n => simp [net]
    | two n a m _ ha => simp [net, ha]

theorem lamports_le : ∀ {l : Ledger}, (∀ e ∈ l, GoodAcc e.2) → ∀ e ∈ l, net e.2.holds native ≤ net (SolanaSquared.held l) native
  | x :: l, g, e, m => by
    have rest : 0 ≤ net (SolanaSquared.held l) native := by
      have gl : ∀ e ∈ l, GoodAcc e.2 := fun e m => g e (List.mem_cons_of_mem _ m)
      clear g m
      induction l with
      | nil => exact Int.le_refl _
      | cons y l ih =>
        show 0 ≤ net (y.2.holds ++ SolanaSquared.held l) native
        rw [net_append]
        have := lamports_nonneg (gl y List.mem_cons_self)
        have := ih fun e m => gl e (List.mem_cons_of_mem _ m)
        omega
    show _ ≤ net (x.2.holds ++ SolanaSquared.held l) native
    rw [net_append]
    have hx := lamports_nonneg (g x List.mem_cons_self)
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := lamports_le (fun e m => g e (List.mem_cons_of_mem _ m)) e m
      omega

/-- What the ledger holds of lamports is what the vault does. -/
def Backed (s : L2State) : Prop := supply s native = net s.vault native

theorem backed_stays {P : Type} {cfg : Config} {be : Backend P} {acts : List (Action P)} {s s' : L2State} (h : applyAll cfg be s acts = some s')
    (b : Backed s) : Backed s' := by
  have := solanaSquared_zero_inflation native acts h
  unfold Backed at b ⊢; omega

/-- A ledger that nobody paid into yet holds nothing, and so does its vault. -/
theorem backed_opened {s : L2State} (accounts : s.accounts = []) (fees : s.fees = 0) (vault : net s.vault native = 0) : Backed s := by
  unfold Backed supply
  rw [accounts, fees, vault]
  rfl

/-- **The ledger holds the lamports that its vault does, after any actions of anybody** since it was opened. -/
theorem backed_reached {P : Type} {cfg : Config} {be : Backend P} {acts : List (Action P)} {s s' : L2State} (accounts : s.accounts = [])
    (fees : s.fees = 0) (vault : net s.vault native = 0) (h : applyAll cfg be s acts = some s') : Backed s' :=
  backed_stays h (backed_opened accounts fees vault)

/-- Whatever accounts the ledger has, that of `k` can be shown, there or not, and put: `apart` is that no other address of theirs hashes to what `k` does. -/
theorem free_put {k : Dg} (l : Ledger) (apart : ∀ e ∈ l, H Dg.zero (nar e.1) = H Dg.zero k → nar e.1 = k) (w : Dg) :
    ∃ r', Put H All (slotOf k) (accLeaf H l (slotOf k)) w (mapRoot H (accLeaf H l)) r' := by
  have there : ∀ i, accLeaf H l i ≠ Dg.zero → ∃ e ∈ l, slot e.1 = i ∧ accLeaf H l i = chain H (enc e.1 e.2) := fun i hi => by
    unfold accLeaf at hi ⊢
    split at hi
    · rename_i e f
      exact ⟨e, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, rfl⟩
    · exact absurd rfl hi
  refine put_of (slotOf k) w (fun i hi => ?_) fun i hi same => ?_
  · obtain ⟨e, _, rfl, v⟩ := there i hi
    rw [v]; exact enc_val (chainIn_all _ _)
  · obtain ⟨e, m, rfl, _⟩ := there i hi
    have := Dg.nat_inj same
    rw [show slot e.1 = slotOf (nar e.1) from rfl, dgOf_slotOf, dgOf_slotOf] at this
    rw [show slot e.1 = slotOf (nar e.1) from rfl, apart e m this]

/-- **The next deposit is an item, and nothing of it goes back**, wherever it goes and whoever else has an account. -/
theorem deposit_never_blocks {c : Cx} {s : L2State} (h : Rel H Q c s) (idle : c.op = 0#64) (backed : Backed s) (room : c.inbox + 1#64 ≠ 0#64)
    (k back what : Dg) (apart : ∀ e ∈ s.accounts, H Dg.zero (nar e.1) = H Dg.zero k → nar e.1 = k) {n : Word} (amount : n.toNat < lim) (held : c.vault.toNat + n.toNat < lim) :
    ∃ (q : Nat) (x : Left) (c' : Cx), (q = 5 ∨ q = 12) ∧ Step H All q c x c' ∧ x.deposits = [⟨k, n, kValue, carried H back what⟩] ∧ x.exits = [] ∧ c'.op = 0#64 ∧
      c'.inbox = c.inbox + 1#64 := by
  have a₁ := lt_lim h.vault.2
  have a₂ := lt_lim amount
  have a₃ : c.vault.toNat + n.toNat < 4611686018427387904 := held
  have sum : ∀ x : Word, x.toNat ≤ c.vault.toNat → (x + n).toNat < lim := by
    intro x hx
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hx _) held
  have hv := sum c.vault (Nat.le_refl _)
  have all : ∀ e ∈ s.accounts, net e.2.holds native ≤ c.vault.toNat := by
    intro e m
    have l := lamports_le h.good.ledger.accounts e m
    have b := backed
    unfold Backed supply at b
    rw [h.vault.1] at b
    simp only [net, ite_true] at b
    omega
  have hacc := h.acc
  cases f : s.accounts.find? (fun e => slot e.1 == slotOf k) with
  | none =>
    have leaf : accLeaf H s.accounts (slotOf k) = Dg.zero := by unfold accLeaf; rw [f]
    obtain ⟨r', p⟩ := free_put s.accounts apart (chain H (solRec k emptyData ⟨1#64, 0#64 + n, 0#64, 0#64⟩))
    rw [leaf, ← hacc] at p
    exact ⟨12, _, _, .inr rfl, .credit c k emptyData ⟨1#64, 0#64, 0#64, 0#64⟩ r' (carried H back what) false n idle room amount (.inl rfl)
      (fun _ => ⟨rfl, rfl⟩) (by rw [BitVec.zero_add]; exact amount) hv (chainIn_all _ _) (chainIn_all _ _) p, rfl, rfl, idle, rfl⟩
  | some e =>
    obtain ⟨j, a⟩ := e
    have m := List.mem_of_find?_eq_some f
    have leaf : accLeaf H s.accounts (slotOf k) = chain H (enc j a) := by unfold accLeaf; rw [f]
    have g := h.good.ledger.accounts _ m
    have le := all _ m
    simp only at g le
    have ek : nar j = k := slotOf_inj (show slot j = slotOf k by simpa using List.find?_some f)
    -- A Solana account or a mint.
    have sol : ∀ {x m' : Dg}, enc j a = solRec (nar j) x m' → (m'.a = 1#64 ∨ m'.a = 2#64 ∨ m'.a = 3#64) → m'.b.toNat ≤ c.vault.toNat →
        ∃ (q : Nat) (x : Left) (c' : Cx), (q = 5 ∨ q = 12) ∧ Step H All q c x c' ∧ x.deposits = [⟨k, n, kValue, carried H back what⟩] ∧ x.exits = [] ∧ c'.op = 0#64 ∧
          c'.inbox = c.inbox + 1#64 := by
      intro x m' e kind le
      · rw [ek] at e
        obtain ⟨r', p⟩ := free_put s.accounts apart (chain H (solRec k x ⟨m'.a, m'.b + n, m'.c, m'.d⟩))
        rw [leaf, e, ← hacc] at p
        exact ⟨12, _, _, .inr rfl, .credit c k x m' r' (carried H back what) true n idle room amount kind (fun t => by cases t) (sum _ le) hv
          (chainIn_all _ _) (chainIn_all _ _) p, rfl, rfl, idle, rfl⟩
    cases g with
    | svm l x hl =>
      refine sol (x := nar x) (m' := ⟨1#64, w64 l, 0#64, 0#64⟩) rfl (.inl rfl) ?_
      simp only [Account.holds, net, ite_true] at le
      rw [lim_word hl]; omega
    | token l b q x hl hb =>
      refine sol (x := nar x) (m' := ⟨2#64, w64 l, b, w64 q⟩) rfl (.inr (.inl rfl)) ?_
      simp only [Account.holds, net, ite_true, ite_eq_right hb] at le
      rw [lim_word hl]; omega
    | mint l b q x hl hb =>
      refine sol (x := nar x) (m' := ⟨3#64, w64 l, b, w64 q⟩) rfl (.inr (.inr rfl)) ?_
      simp only [Account.holds, net, ite_true, ite_eq_right hb] at le
      rw [lim_word hl]; omega
    | vk v gv =>
      · have paid : ∃ q, PortAdd (portW v.port) n 0#64 0#64 q := by
          simp only [Account.holds] at le
          have bound : (portW v.port).b.toNat ≤ c.vault.toNat := by
            have hp := gv.port
            generalize v.port = p at hp le
            cases hp with
            | none => exact Nat.zero_le _
            | one l hl =>
              simp only [net, ite_true] at le
              simp only [portW, portW_nat, lim_word hl]; omega
            | two l b q hl hb =>
              simp only [net, ite_true, ite_eq_right hb] at le
              simp only [portW, portW_nat, lim_word hl]; omega
          exact ⟨⟨if (portW v.port).a = 2#64 then 2#64 else 1#64, (portW v.port).b + n, (portW v.port).c, (portW v.port).d⟩, small_of_lt amount,
            rfl, sum _ bound, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
        obtain ⟨pt', paid⟩ := paid
        let m' : Dg := ⟨if v.floor.isSome then tagFloor else tagPlain, w64 v.nonce, 0#64, 0#64⟩
        have tag : m'.a = tagPlain ∨ m'.a = tagFloor := by
          show (if v.floor.isSome then tagFloor else tagPlain) = _ ∨ (if v.floor.isSome then tagFloor else tagPlain) = _
          cases v.floor with
          | none => exact .inl rfl
          | some _ => exact .inr rfl
        obtain ⟨r', p⟩ := free_put s.accounts apart (chain H [k, nar v.vk, m', (v.floor.map nar).getD Dg.zero, nar v.commitment, pt'])
        rw [leaf, ← hacc] at p
        simp only [enc, ek] at p
        exact ⟨5, _, _, .inl rfl, .deposit c k (nar v.vk) m' ((v.floor.map nar).getD Dg.zero) (nar v.commitment) (portW v.port) pt' r' (carried H back what) n idle room tag
          amount paid hv (chainIn_all _ _) (chainIn_all _ _) p, rfl, rfl, idle, rfl⟩

/-- **Nor is a call or an account**, whoever sent it and whatever it is: where it does not stay it can go back, on a claim that says so. -/
theorem call_never_blocks {c : Cx} (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (k back s : Dg) {n kind : Word}
    (more : kind = kCall ∨ kind = kAccount) (amount : n.toNat < lim) :
    ∃ x, Step H All 17 c x { c with inbox := c.inbox + 1#64 } ∧ x.deposits = [⟨k, n, kind, carried H back s⟩] ∧
      x.exits = [givenBack back n c.inbox] ∧ x.claims = [chain H (stuckOf (chain H (topBlocks H c)) k s n kind)] :=
  ⟨_, .bounce c k back s n kind more idle room amount trivial (chainIn_all _ _) (chainIn_all _ _) (chainIn_all _ _), rfl, rfl, rfl⟩

/-- **Nobody can take an address from who it belongs to.** Whatever accounts others made, at whatever addresses, the account that `k` is the address of (`homeOf`) can be made if it is not there, with
the lamports that were sent to it before. Only an address that is another and hashes to the same 32 bytes would be in its way. -/
theorem no_address_squatting {c : Cx} {s : L2State} (h : Rel H Q c s) (idle : c.op = 0#64) {k vk fl cm : Dg} {floored : Bool} {number : Word}
    (at_ : k = chain H (homeOf floored vk fl cm number)) (some_ : vk ≠ Dg.zero) (plain : floored = false → fl = Dg.zero) (known : wide vk ∈ s.registry)
    (absent : get (wide k) s.accounts = none ∨ ∃ l : Nat, get (wide k) s.accounts = some (.svm l none (wide emptyData)))
    (apart : ∀ e ∈ s.accounts, H Dg.zero (nar e.1) = H Dg.zero k → nar e.1 = k)
    (apart' : ∀ y ∈ s.registry, H Dg.zero (regKey y) = H Dg.zero vk → regKey y = vk) :
    ∃ x acc', Step H All 14 c x { c with acc := acc' } := by
  obtain ⟨r, p⟩ : ∃ r, Put H All (slotOf vk) (chain H (elemL vk)) (chain H (elemL vk)) c.reg r := by
    have leaf : setLeaf H s.registry (slotOf vk) = chain H (elemL vk) := by
      unfold setLeaf
      split
      · rename_i y f
        have same : regNum y = slotOf vk := by simpa using List.find?_some f
        have my := List.mem_of_find?_eq_some f
        rw [← regL_wide, one_by_key h.good.registry.slots my known (by rw [same, regNum_wide])]
      · rename_i f
        exact absurd (List.find?_eq_none.1 f _ known) (by simp [regNum_wide])
    have there : ∀ i, setLeaf H s.registry i ≠ Dg.zero → ∃ y ∈ s.registry, regNum y = i ∧ setLeaf H s.registry i = chain H (regL y) := fun i hi => by
      unfold setLeaf at hi ⊢
      split at hi
      · rename_i y f
        exact ⟨y, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, rfl⟩
      · exact absurd rfl hi
    have := put_of (H := H) (f := setLeaf H s.registry) (slotOf vk) (chain H (elemL vk)) (fun i hi => by
      obtain ⟨y, _, rfl, v⟩ := there i hi
      rw [v]; exact entry_val (chainIn_all _ _)) fun i hi same => by
      obtain ⟨y, m, rfl, _⟩ := there i hi
      have := Dg.nat_inj same
      rw [regNum, dgOf_slotOf, dgOf_slotOf] at this
      rw [regNum, apart' y m this]
    rw [leaf, ← h.reg] at this
    exact this
  have reg : IsIn H All vk Dg.zero c.reg := ⟨chainIn_all _ _, r, p⟩
  rcases absent with none_ | ⟨l, some_l⟩
  · have leaf : accLeaf H s.accounts (slotOf k) = Dg.zero := by
      unfold accLeaf
      split
      · rename_i e f
        have same : slot e.1 = slotOf k := by simpa using List.find?_some f
        have m := List.mem_of_find?_eq_some f
        have ek : e.1 = wide k := slot_inj (h.good.ledger.keys e m) (narrow_wide k) (same.trans (slot_wide k).symm)
        obtain ⟨j, a⟩ := e
        subst ek
        exact absurd none_ (get_ne_none m)
      · rfl
    obtain ⟨r', p'⟩ := free_put s.accounts apart (chain H [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, Dg.zero])
    rw [leaf, ← h.acc] at p'
    exact ⟨_, _, .create c k vk fl cm r' floored false number 0#64 idle some_ plain reg (chainIn_all _ _) at_ (chainIn_all _ _) (chainIn_all _ _) p' (chainIn_all _ _)⟩
  · have leaf : accLeaf H s.accounts (slotOf k) = chain H (solRec k emptyData ⟨1#64, w64 l, 0#64, 0#64⟩) := by
      rw [← slot_wide k, accLeaf_get h.good.ledger.slots some_l]
      simp only [enc, solRec, nar_wide]
    obtain ⟨r', p'⟩ := free_put s.accounts apart (chain H [k, vk, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩, fl, cm, ⟨1#64, w64 l, 0#64, 0#64⟩])
    rw [leaf, ← h.acc] at p'
    exact ⟨_, _, .create c k vk fl cm r' floored true number (w64 l) idle some_ plain reg (chainIn_all _ _) at_ (chainIn_all _ _) (chainIn_all _ _) p' (chainIn_all _ _)⟩

/-- **Nor are tokens**, of any mint and any amount, for any address: nothing is asked of the ledger's accounts, and no claim is made. They leave again in the same batch. -/
theorem tokens_never_block {c : Cx} (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (k back mint : Dg) (n : Word) {kind : Word}
    (token : kind &&& 0xff#64 = kToken) (low : kind.toNat < 2 ^ 16) :
    ∃ x, Step H All 18 c x { c with inbox := c.inbox + 1#64 } ∧ x.deposits = [⟨k, n, kind, carried H back mint⟩] ∧ x.exits = [⟨back, n, kind, mint⟩] ∧ x.claims = [] :=
  ⟨_, .tokens c k back mint n kind token low idle room trivial, rfl, rfl, rfl⟩

/-! ### Tokens leave as they came -/

/-- The exit `e` gives back what the entry `d` brought: as many tokens, of the mint and to the address that the entry's data is of. -/
structure GivesBack (H : Comp) (Q : Asked) (d e : Crossing) : Prop where
  amount : e.n = d.n
  kind : e.kind = d.kind
  asked : Q e.to e.data
  data : d.data = carried H e.to e.data

/-- One exit for each entry, in their order. -/
inductive EachBack (H : Comp) (Q : Asked) : List Crossing → List Crossing → Prop where
  | nil : EachBack H Q [] []
  | cons {d e : Crossing} {ds es : List Crossing} (one : GivesBack H Q d e) (rest : EachBack H Q ds es) : EachBack H Q (d :: ds) (e :: es)

theorem EachBack.mem {ds es : List Crossing} (h : EachBack H Q ds es) : ∀ e ∈ es, ∃ d ∈ ds, GivesBack H Q d e := by
  induction h with
  | nil => exact fun _ m => nomatch m
  | @cons d _ _ _ one _ ih =>
    intro x m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨d, List.mem_cons_self, one⟩
    · obtain ⟨d', m', g⟩ := ih x m
      exact ⟨d', List.mem_cons_of_mem _ m', g⟩

theorem run_tokens {k : Nat} {c : Cx} {x : Left} {r : Dg} (run : Run H Q k c x r) :
    EachBack H Q (x.deposits.filter Crossing.token) (x.exits.filter Crossing.token) := by
  induction run with
  | halt => exact .nil
  | @more k k' c c' x y r step rest ih =>
    have plain : x.deposits.filter Crossing.token = [] → x.exits.filter Crossing.token = [] →
        EachBack H Q ((x.add y).deposits.filter Crossing.token) ((x.add y).exits.filter Crossing.token) := fun a b => by
      simp only [Left.add, List.filter_append, a, b, List.nil_append]; exact ih
    have no : ∀ {z : Crossing}, z.kind &&& 0xff#64 ≠ kToken → [z].filter Crossing.token = [] := fun {z} h =>
      List.filter_eq_nil_iff.2 fun a m t => h (by rw [List.mem_singleton.1 m] at t; exact Crossing.token_iff.1 t)
    cases step with
    | tokens _ k back mint n kind token _ _ _ hd =>
      have t : ∀ a b, Crossing.token ⟨a, n, kind, b⟩ = true := fun _ _ => Crossing.token_iff.2 token
      simp only [Left.add, List.cons_append, List.nil_append, List.filter_cons, t, ite_true]
      exact .cons ⟨rfl, rfl, hd, rfl⟩ ih
    | exit _ _ _ _ _ _ _ _ _ p => exact plain rfl (no p)
    | bounce _ _ _ _ _ kind more =>
      have k : kind &&& 0xff#64 ≠ kToken := by
        rcases more with rfl | rfl
        · exact (show kCall &&& 0xff#64 ≠ kToken by decide)
        · exact (show kAccount &&& 0xff#64 ≠ kToken by decide)
      exact plain (no k) (no (show kBack &&& 0xff#64 ≠ kToken by decide))
    | deposit | credit => exact plain (no (show kValue &&& 0xff#64 ≠ kToken by decide)) rfl
    | call => exact plain (no (show kCall &&& 0xff#64 ≠ kToken by decide)) rfl
    | arrive => exact plain (no (show kAccount &&& 0xff#64 ≠ kToken by decide)) rfl
    | _ => exact plain rfl rfl

/-- **Every token that a batch pays out came in with it.** Its exits of tokens are, one for one and in their order, the entries of tokens that it took: as many, of the
same mint, to whom the entry names. So no transaction pays tokens, whatever its evidence says, and nobody is paid tokens out of what others brought. -/
theorem tokens_go_back {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) :
    EachBack H Q (x.deposits.filter Crossing.token) (x.exits.filter Crossing.token) := by
  obtain ⟨_, _, _, _, _, _, _, run⟩ := h
  exact run_tokens run

/-- **An exit of tokens has its entry** in the same batch. -/
theorem token_exit_came_in {pre inst post : Dg} {x : Left} (h : BookStep H Q pre inst post x) {e : Crossing} (m : e ∈ x.exits) (t : e.token = true) :
    ∃ d ∈ x.deposits, GivesBack H Q d e := by
  obtain ⟨d, m', g⟩ := (tokens_go_back h).mem e (List.mem_filter.2 ⟨m, t⟩)
  exact ⟨d, (List.mem_filter.1 m').1, g⟩

/-- **A transaction's exit is never of tokens**: whatever a transaction owes, the book does not let such an exit out. -/
#tooth tooth_a_transaction_pays_tokens : ∀ {c c' : Cx} {x : Left}, Step H Q 9 c x c' → ∀ e ∈ x.exits, e.token = false := by
  intro c c' x step
  cases step with
  | exit _ z _ _ _ _ _ _ _ plain =>
    intro e m
    rw [List.mem_singleton.1 m]
    exact Bool.eq_false_iff.2 fun t => plain (Crossing.token_iff.1 t)

#assert_std_axioms free_put lamports_le backed_stays deposit_never_blocks call_never_blocks no_address_squatting
  tokens_never_block run_tokens tokens_go_back token_exit_came_in tooth_a_transaction_pays_tokens

end PanZk.Zkvm.SolanaSquared.Book
