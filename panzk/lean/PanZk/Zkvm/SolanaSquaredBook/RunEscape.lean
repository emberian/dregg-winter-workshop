-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RunRead
import PanZk.Zkvm.SolanaSquaredBook.EverybodyOut

/-! # Checking a waiting entry and a frozen withdrawal

The owner of a native key has to sign the consent for this address and
recipient. For a one-time key the consent has a separate opening at the last
index. The signature that authorized the original leg does not authorize it.
-/

namespace PanZk.Zkvm.SolanaSquared.Book
set_option autoImplicit false
variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

def checkWait (p : Port) (now : Nat) : Bool :=
  match p.sent[p.v.inbox]? with
  | none => true
  | some t => decide (now ≤ t + p.window)

theorem keptUp_of_wait {p : Port} {now : Nat} (ok : checkWait p now = true) : KeptUp p now := by
  refine ⟨now - p.window, Nat.sub_le _ _, by omega, fun t e => ?_⟩
  simp only [checkWait, e, decide_eq_true_eq] at ok
  omega

theorem checked_progress {clock now was most : Nat} {p : Port} (h : Since H Q N vault clock p)
    (live : p.v.frozen = false) (ok : checkWait p was = true) (pace : now ≤ was + most * p.gap)
    (root' : Dg) (inb : p.v.inbox ≤ p.v.deposits.length) :
    let inbox' := min (p.v.inbox + most) p.v.deposits.length
    let p' : Port := ⟨{ p.v with inbox := inbox', exits := p.v.exits ++ [], root := root', settledAt := now }, p.sent, p.window, p.gap⟩
    Acts H Q N vault now p [] p' ∧ KeptUp p' now :=
  many_entries_stop_nobody h live (keptUp_of_wait ok) pace root' inb

open CrossRoot (checkOpening signatureInputs checkOpening_iff)

def checkLast (H : Comp) (log : Queries) (x m : Dg) (n : Word) (s : Sig) (path : List Dg) : Bool :=
  (n.toNat % 2 ^ keyDepth == lastKey) &&
    (recordedAll log (signatureInputs H n m s path) && checkOpening H x n m s path)

theorem checked_last {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b)
    {x m : Dg} {n : Word} {s : Sig} {path : List Dg} (ok : checkLast H log x m n s path = true) :
    LastSigns H Q x m s path ∧ EndsIn H Q s.shown (salted H m s.salt) ∧
      ∀ j a, s.shown[j]? = some a → WalkIn H Q (3 - salted H m s.salt / 4 ^ j % 4) a := by
  simp only [checkLast, Bool.and_eq_true, beq_iff_eq] at ok
  have cov : Covers Q (signatureInputs H n m s path) :=
    fun a b h => incl a b (covers_of_recordedAll ok.2.1 a b h)
  have sig := (checkOpening_iff cov).mp ok.2.2
  have hi := sig.2.2.2.2.1
  exact ⟨⟨n.toNat, ok.1, sig⟩, hi, fun _ _ h => EndsIn.get hi h⟩

/-- Native authorizations are read from the precompile for the appropriate
message. Only the last-key branch needs a second one-time opening. -/
def checkConsent (H : Comp) (log : Queries) (N : Native M) (vault k x to : Dg) (n : Word) (s : Sig)
    (path : List Dg) : Seen M → Bool
  | .signer pk => N.signs pk (wide (consentFor H vault k to))
  | .program _ _ owner _ _ => N.signs owner (wide (consentFor H vault k to))
  | .vault _ _ owner i o _ => N.signs owner (wide (releaseTo H vault k to i o))
  | .oneTime _ _ => checkLast H log x (consentFor H vault k to) n s path
  | _ => false

theorem agrees_of_check {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b)
    {k x to : Dg} {n : Word} {s : Sig} {path : List Dg} {p : Seen M}
    (ok : checkConsent H log N vault k x to n s path p = true) : Agrees H Q N vault k x to p := by
  cases p with
  | oneTime => exact ⟨s, path, (checked_last incl ok).1⟩
  | signer | program | vault => exact ok
  | tx | proof | address => cases ok

theorem checked_leg_exit {inst : Dg} {k : Key} {v : VkAccount} (gv : GoodVk v) {st : LegStatement} {p : Seen M}
    (leg : (l1Backend H Q N inst).leg v.vk st p = true) (from_ : st.before = v.commitment) (outward : net (ofDeltas st.deltas) native < 0)
    (rich : -net (ofDeltas st.deltas) native ≤ lam (.vk v)) {to : Dg} {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b)
    {n : Word} {s : Sig} {path : List Dg} (ok : checkConsent H log N vault (nar k) (nar v.vk) to n s path p = true) :
    ∃ p' n, Takes H Q N vault (enc k (.vk v)) 0 p' to n ∧ 0 < n ∧ n ≤ lam (.vk v) ∧ -net (ofDeltas st.deltas) native ≤ n :=
  taken_as_by_a_leg gv leg from_ outward rich (agrees_of_check incl ok)

inductive ConsentProof where
  | native (pk : Digest)
  | last (n : Word) (s : Sig) (path : List Dg)

def checkSigner (H : Comp) (log : Queries) (N : Native M) (x m : Dg) : ConsentProof → Bool
  | .native pk => (x == N.vk (.signer pk)) && (N.made (.signer pk) && N.signs pk (wide m))
  | .last n s path => checkLast H log x m n s path

theorem signs_of_check {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b) {x m : Dg} {proof : ConsentProof}
    (ok : checkSigner H log N x m proof = true) : KeySigns H Q N x m := by
  cases proof with
  | native pk =>
    simp only [checkSigner, Bool.and_eq_true, beq_iff_eq] at ok
    exact .inl ⟨pk, ok⟩
  | last n s path => exact .inr ⟨s, path, (checked_last incl ok).1⟩

theorem checked_waiting_exit (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (now : Nat)
    (f : v.frozen = true) {s : L2State} (u : Under H Q v s) {cfg : Config} (bc : BookCfg H Q cfg)
    {floored : Bool} {x fl cm : Dg} {number : Word} (plain : floored = false → fl = Dg.zero)
    (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number)) {l : Nat} (some_ : 0 < l)
    (waits : get (homeAt cfg floored x fl cm number) s.accounts = some (.svm l none cfg.empty))
    (whole : out v.escaped (slot (homeAt cfg floored x fl cm number)) = 0) {to : Dg}
    {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b) {proof : ConsentProof}
    (ok : checkSigner H log N x (consentFor H vault (nar (homeAt cfg floored x fl cm number)) to) proof = true) :
    ∃ v', Moves H Q N vault now v [(to, l)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ out v'.escaped (slot (homeAt cfg floored x fl cm number)) = l ∧
      ∀ {now' : Nat} {ps : List (Dg × Nat)} {v'' : Vault} {n : Nat}, 0 < n → Moves H Q N vault now' v' ps v'' →
        v''.escaped ≠ (slot (homeAt cfg floored x fl cm number), n) :: v'.escaped :=
  all_that_waits_goes_where_its_key_signs nb h now f u bc plain hashed some_ waits whole (signs_of_check incl ok)

namespace LedgersOut

def checkAccount : Account → Bool
  | .vk _ => true
  | .svm _ none x => nar x == emptyData
  | _ => false

theorem made_of_check (k : Key) {a : Account} (ok : checkAccount a = true) : Made (enc k a) := by
  cases a with
  | vk v =>
    obtain ⟨m, fl, pt, eq, key, _⟩ := keyed_vk k v
    rw [eq]
    exact .inl key
  | svm l t x =>
    cases t with
    | none => exact .inr ⟨rfl, beq_iff_eq.mp ok⟩
    | some => cases ok
  | mint => cases ok

theorem plain_of_check {s : L2State} (ok : (s.accounts.all fun e => checkAccount e.2) = true) : Plain s :=
  fun e m => made_of_check e.1 (List.all_eq_true.mp ok e m)

/-- The first ledger below a frozen vault. The key's exclusion from L1's
native keys, programs and signing trees is an independent requirement. -/
theorem checked_child {v : Vault} {s₀ s : L2State} {i : Key} {w : VkAccount}
    (here : (i, .vk w) ∈ s₀.accounts) (own : Own H Q N (nar w.vk)) (k : Kept H Q s)
    (plain : (s.accounts.all fun e => checkAccount e.2) = true)
    (root : stand v.went (slot i) (nar w.commitment) = rootOf H s)
    (backed : decide (has s ≤ lam (.vk w)) = true) :
    Fine H Q N vault v s₀ [nar i] (nameBelow H vault (nar i)) (stand v.went (slot i) (nar w.commitment)) s :=
  .first i w s here own ⟨k.good.ledger, k.within.ledger, k.root, root⟩ (plain_of_check plain) (of_decide_eq_true backed)

theorem checked_child_exit {d : Deep} {s₀ s : L2State} {i : Key} {w : VkAccount} (here : (i, .vk w) ∈ s₀.accounts)
    (g : Good s) (reg : checkRegisteredMints H s = true) (plain : (s.accounts.all fun e => checkAccount e.2) = true)
    (root : stand d.v.went (slot i) (nar w.commitment) = rootOf H s)
    (backed : decide (has s ≤ lam (.vk w)) = true) {k : Key} {a : Account} (account : (k, a) ∈ s.accounts)
    (now : Nat) {to : Dg} (extra : Asked) :
    let D := withState H s extra
    let p := [nar i, nar k]
    ¬ Broken H D → Led H D N vault d → d.v.frozen = true → Under H D d.v s₀ → Own H D N (nar w.vk) →
    FullAuthority H D N (nameBelow H vault (nar i)) (enc k a) (paidAt d.under p) to →
    paidAt d.under p < lam a →
    let n := lam a - paidAt d.under p
    (∃ e, Takes H D N (nameBelow H vault (nar i)) (enc k a) (paidAt d.under p) e to n) ∧
    ∃ d', Goes H D N vault now d [(to, n)] d' ∧ paidAt d'.under p = lam a ∧ Under H D d'.v s₀ := by
  intro D p nb h frozen u own auth owed
  exact everybody_below_gets_out nb h frozen u (checked_child (v := d.v) (vault := vault) here own (checked_state extra g reg) plain root backed) account auth owed

end LedgersOut

#assert_std_axioms keptUp_of_wait checked_progress checked_last agrees_of_check checked_leg_exit signs_of_check checked_waiting_exit
  LedgersOut.made_of_check LedgersOut.plain_of_check LedgersOut.checked_child LedgersOut.checked_child_exit

end PanZk.Zkvm.SolanaSquared.Book
