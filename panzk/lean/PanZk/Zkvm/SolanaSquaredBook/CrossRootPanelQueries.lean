-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.CrossRootPanelSound
import PanZk.Zkvm.SolanaSquaredBook.Follow
import PanZk.Zkvm.SolanaSquaredBook.Queries
import Dsig.Tooth

/-!
# Hash queries and signatures for a panel account

The program key, a vote at a given seat and a one-time signature each use a
finite list of blocks. A signature is checked against the supplied key, nonce
and leg digest. When the list of queries is covered, this check is equivalent
to `SigOk` and gives the program's signature test on the corresponding tapes.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.CrossRoot

open PanZk.Zkvm.ArbiterPanel (Outcome)
open PanZk.ZkLean.AgileVerifier (accepts tapeOf)

set_option autoImplicit false
variable {H : Comp} {Q : Asked}

def keyInputs (H : Comp) (asset : Word) (t : Terms) : Queries :=
  chainInputs H (progHead asset 2) (t.words ++ List.replicate keyDepth progTail)

def sealInputs (H : Comp) (step : Dg) (v : Word) (o : Outcome) (i : Nat) : Queries :=
  let x := wd (BitVec.ofNat 64 (code o))
  let y := H x (wd 21#64)
  [(x, wd 21#64), (wd v, y), (step, H (wd v) y), (voteD H step v o, wd (BitVec.ofNat 64 i))]

theorem keyIn_of_inputs {asset : Word} {t : Terms} (h : Covers Q (keyInputs H asset t)) :
    KeyIn H Q asset t := Covers.chain h

theorem sealIn_of_inputs {step : Dg} {v : Word} {o : Outcome} {i : Nat}
    (h : Covers Q (sealInputs H step v o i)) : SealIn H Q step v o i := by
  refine ⟨h _ _ ?_, h _ _ ?_, h _ _ ?_, h _ _ ?_⟩ <;> simp [sealInputs]

theorem covers_recorded (xs rest : Queries) : Covers (fun a b => (a, b) ∈ xs ++ rest) xs :=
  fun _ _ hm => List.mem_append_left _ hm

/-- The same transcript includes both the account key and the signed seat,
even when the caller supplies further blocks from the rest of the batch. -/
theorem key_and_seal_in (H : Comp) (asset : Word) (t : Terms) (v : Word) (o : Outcome) (i : Nat)
    (rest : Queries) :
    let qs := keyInputs H asset t ++ sealInputs H t.step v o i ++ rest
    let asked : Asked := fun a b => (a, b) ∈ qs
    KeyIn H asked asset t ∧ SealIn H asked t.step v o i := by
  intro qs asked
  have all : Covers asked (keyInputs H asset t ++ sealInputs H t.step v o i) := covers_recorded _ rest
  exact ⟨keyIn_of_inputs all.split.1, sealIn_of_inputs all.split.2⟩

/-- The signature reveals each chain at the position of its base-four digit. -/
def endInputs (H : Comp) : List Dg → Nat → Queries
  | [], _ => []
  | x :: xs, m =>
    chainInputs H x (List.replicate (3 - m % 4) Dg.zero) ++ endInputs H xs (m / 4)

private theorem walkIn_of_inputs : ∀ {k : Nat} {x : Dg},
    Covers Q (chainInputs H x (List.replicate k Dg.zero)) → WalkIn H Q k x
  | 0, _, _ => trivial
  | k + 1, x, h => by
    rw [List.replicate_succ, chainInputs] at h
    exact ⟨h x _ List.mem_cons_self, walkIn_of_inputs (k := k) fun a b hb =>
      h a b (List.mem_cons_of_mem _ hb)⟩

private theorem endsIn_of_inputs : ∀ {xs : List Dg} {m : Nat},
    Covers Q (endInputs H xs m) → EndsIn H Q xs m
  | [], _, _ => trivial
  | _ :: _, _, h => by
    rw [endInputs] at h
    exact ⟨walkIn_of_inputs h.split.1, endsIn_of_inputs h.split.2⟩

def climbInputs (H : Comp) : List Dg → Nat → Dg → Queries
  | [], _, _ => []
  | s :: ss, i, x =>
    let block := if i % 2 = 1 then (s, x) else (x, s)
    block :: climbInputs H ss (i / 2) (H block.1 block.2)

private theorem climbIn_of_inputs : ∀ {ss : List Dg} {i : Nat} {x : Dg},
    Covers Q (climbInputs H ss i x) → ClimbIn H Q ss i x
  | [], _, _, _ => trivial
  | s :: ss, i, x, h => by
    by_cases b : i % 2 = 1 <;>
      simp only [climbInputs, ClimbIn, b, ↓reduceIte] at h ⊢ <;>
      exact ⟨h _ _ List.mem_cons_self, climbIn_of_inputs (ss := ss) (i := i / 2)
        fun a b hb => h a b (List.mem_cons_of_mem _ hb)⟩

def signatureInputs (H : Comp) (n : Word) (y : Dg) (s : Sig) (path : List Dg) : Queries :=
  let m := salted H y s.salt
  let es := ends H s.shown m
  (y, saltOf s.salt) :: (endInputs H s.shown m ++
    (chainInputs H (genOf n.toNat) es ++
      climbInputs H path (n.toNat % 2 ^ keyDepth) (chainFrom H (genOf n.toNat) es)))

def checkOpening (H : Comp) (key : Dg) (n : Word) (y : Dg) (s : Sig) (path : List Dg) : Bool :=
  let m := salted H y s.salt
  let leaf := chainFrom H (genOf n.toNat) (ends H s.shown m)
  decide (s.shown.length = sigChains ∧ path.length = keyDepth ∧ digitSum sigChains m = sigSum ∧
    climb H path (n.toNat % 2 ^ keyDepth) leaf = key)

variable {n : Word} {key y : Dg} {s : Sig} {path : List Dg}

theorem checkOpening_iff (h : Covers Q (signatureInputs H n y s path)) :
    checkOpening H key n y s path = true ↔ SigOk H Q key n.toNat y s path := by
  simp only [checkOpening, decide_eq_true_eq, SigOk, path_is_climb]
  constructor
  · rintro ⟨len, depth, sum, root⟩
    have rest : Covers Q (signatureInputs H n y s path).tail :=
      fun a b hb => h a b (List.mem_cons_of_mem _ hb)
    simp only [signatureInputs, List.tail_cons] at rest
    exact ⟨len, depth, h _ _ List.mem_cons_self, sum, endsIn_of_inputs rest.split.1,
      Covers.chain rest.split.2.split.1, by rw [depth]; exact Nat.mod_lt _ (Nat.two_pow_pos _),
      climbIn_of_inputs rest.split.2.split.2, root⟩
  · exact fun ⟨len, depth, _, sum, _, _, _, _, root⟩ => ⟨len, depth, sum, root⟩

theorem signedN_of_opening {tp : Nat → Nat → Nat} {i : Nat}
    (hk : tp 0 i = key.nat) (hy : tp 1 2 = y.nat) (hn : tp 5 4 = n.toNat)
    (h : Covers Q (signatureInputs H n y s path)) (ok : checkOpening H key n y s path = true) :
    SignedN (bookInterp H Q) tp i := by
  unfold SignedN
  rw [hk, hy, hn]
  exact of_sg ⟨s, path, (checkOpening_iff h).mp ok⟩

/-- The payee's verification key is word 2 of the terms. Word 4 of the
message supplies the nonce used to check the opening. -/
theorem payee_signed {t : Terms} {msg : List Dg} (hn : msg.getD 4 Dg.zero = wd n)
    (h : Covers Q (signatureInputs H n y s path)) (ok : checkOpening H t.payee n y s path = true) :
    SignedN (bookInterp H Q) (legTapes t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount msg) 2 ∧
      SignedBy H Q t.payee y := by
  let tp := legTapes t (wd 1#64) (wd 2#64) y 0#64 0#64 t.lamports t.amount msg
  have w : tp 5 4 = (wd n).nat := (msg_word _ _ _ _ _ _ _ _ _ _).trans (congrArg Dg.nat hn)
  have sig : SignedN (bookInterp H Q) tp 2 := signedN_of_opening rfl rfl (w.trans (wd_nat n)) h ok
  exact ⟨sig, signedBy_of (tp := tp) (i := 2) rfl rfl w sig⟩

/-- Each seat signs its own seal using the view as the signature nonce. -/
theorem sealed_of_opening {step : Dg} {v : Word} {o : Outcome} {i : Nat}
    (h : Covers Q (sealInputs H step v o i ++ signatureInputs H v (sealD H step v o i) s path))
    (ok : checkOpening H key v (sealD H step v o i) s path = true) :
    Sealed H Q key step v o i :=
  ⟨sealIn_of_inputs h.split.1, s, path, (checkOpening_iff h.split.2).mp ok⟩

/-- A certificate and a checked payee opening suffice to execute the commit.
The program pays exactly the two amounts committed to by the account. -/
theorem checked_commit_is_taken {t : Terms} {v : Word}
    (cert : PanelCert H Q t.root t.step v .commit)
    (h : Covers Q (signatureInputs H n y s path)) (ok : checkOpening H t.payee n y s path = true) :
    ∃ msg : List Dg, accepts (bookInterp H Q) panelCode (tapeOf (t.words.map Dg.nat)) 0
      (tapeOf [(wd 1#64).nat, (wd 2#64).nat, y.nat])
      (tapeOf [(0#64 : Word).toNat, (0#64 : Word).toNat])
      (tapeOf [t.lamports.toNat, t.amount.toNat]) y.nat [msg.map Dg.nat] = true :=
  a_certificate_is_taken cert ⟨n, s, path, (checkOpening_iff h).mp ok⟩

/-- Every correctly shaped opening with the required digit sum passes at
the root it computes and fails at every different root. -/
#tooth opening_rejects_changed_root :
    s.shown.length = sigChains → path.length = keyDepth →
    digitSum sigChains (salted H y s.salt) = sigSum →
    let leaf := chainFrom H (genOf n.toNat) (ends H s.shown (salted H y s.salt))
    let root := climb H path (n.toNat % 2 ^ keyDepth) leaf
    checkOpening H root n y s path = true ∧
      ∀ other, other ≠ root → checkOpening H other n y s path = false := by
  intro len depth sum leaf root
  constructor
  · simp only [checkOpening, decide_eq_true_eq]
    exact ⟨len, depth, sum, rfl⟩
  intro other ne
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [checkOpening, decide_eq_true_eq] at bad
  exact ne bad.2.2.2.symm

#assert_std_axioms keyIn_of_inputs sealIn_of_inputs covers_recorded key_and_seal_in checkOpening_iff
  signedN_of_opening payee_signed sealed_of_opening checked_commit_is_taken opening_rejects_changed_root

end PanZk.Zkvm.SolanaSquared.Book.CrossRoot
