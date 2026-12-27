-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningSchedule

/-!
# Compile the fixed schedule to forward permutation calls

Only the pending words determine when a block fills. A marked block
starts a challenge. The final mark starts the joint grinding and index
test. Its remaining refills are evaluated by Query.terminal.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Emit.Duplex Dsig.Spine.FiatShamir Dsig.Spine.BinPcsVerify
open Dsig.Spine.FiatShamir.Lazy (S)
open Dsig.Spine.OpeningIop Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Block := List UInt64
abbrev Tape := List (Bool × Block)

def compile : List Cmd → Block → Tape
  | [], b => [(true,b)]
  | .word w :: xs, b =>
    if b.length = blockWords then (false,b) :: compile xs [UInt64.ofNat w]
    else compile xs (b ++ [UInt64.ofNat w])
  | .align :: xs, b =>
    if b.isEmpty then compile xs [] else (false,b) :: compile xs []
  | .field _ :: xs, b => (true,b) :: compile xs []

def kinds : List Cmd → List Bool
  | [] => []
  | .word _ :: xs | .align :: xs => kinds xs
  | .field b :: xs => b :: kinds xs

/-- Only the first operation of an absorbing phase may discard unread
output. Field commands and the final squeeze all close absorbing phases. -/
def ready : List Cmd → Bool → Prop
  | [], sq => sq = false
  | .word _ :: xs, _ | .align :: xs, _ => ready xs false
  | .field _ :: xs, sq => sq = false ∧ ready xs true

def argument (s : S) (b : Block) := input { init with st := s, pending := b }

def starts (p : S → S) : Tape → S → List S
  | [], _ => []
  | (mark,b)::bs, s =>
    let x := argument s b
    let tail := starts p bs (p x)
    if mark then x :: tail else tail

def readCoins (r : Row) (p : S → S) : List Bool → List S → List OpCoin
  | _, [] => []
  | [], x::_ => [terminal r p x]
  | two::ks, x::xs =>
    .pair (fieldAt (p x) 0, if two then fieldAt (p x) 5 else zero) :: readCoins r p ks xs

def paid : Tape → Nat
  | [] => 0
  | (true,_)::xs => paid xs + 1
  | (false,_)::xs => paid xs

theorem paid_eq (xs : List Cmd) (b : Block) :
    paid (compile xs b) = (kinds xs).length + 1 := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | word w | align =>
      rw [compile]
      split <;> simp only [paid, kinds, ih]
    | field => simp only [compile, paid, kinds, ih, List.length_cons]

theorem starts_length (p : S → S) (t : Tape) (s : S) :
    (starts p t s).length = paid t := by
  induction t generalizing s with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨m,w⟩ := a
    cases m <;> simp [starts, paid, ih]

theorem compile_bound (xs : List Cmd) (b : Block) :
    (compile xs b).length ≤ xs.length + 1 := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x with
    | word w | align =>
      rw [compile, List.length_cons]
      split
      all_goals first | exact Nat.succ_le_succ (ih _) | exact Nat.le_succ_of_le (ih _)
    | field => exact Nat.succ_le_succ (ih _)

theorem field_eq [H : Permutation] (two : Bool) (d : Duplex) (hs : d.squeezing = false) :
    let y := H.perm (argument d.st d.pending)
    field two (.duplex d) =
      ((fieldAt y 0, if two then fieldAt y 5 else zero),
        atPos { d.doCall d.pending with pending := [] } (if two then 10 else 5)) := by
  let e := { d.doCall d.pending with pending := [] }
  have he : (Transcript.duplex d).drawWord = (atPos e 0).drawWord := by
    rw [show (atPos e 0).drawWord = ((getLaneKs e.st 0).toNat, atPos e 1) by
      simp only [atPos, Transcript.drawWord, Transcript.drawWord64, draw, drawCall,
        Bool.not_true, Bool.false_eq_true, rateWords, Nat.zero_ne_add_one, ↓reduceIte,
        wordAt_output_lane e.st 0 (by decide)]]
    simp only [Transcript.drawWord, Transcript.drawWord64, draw, drawCall, hs, Bool.not_false,
      ↓reduceIte, wordAt_output_lane _ 0 (by decide)]
    rfl
  have hc : (Transcript.duplex d).challengeExt = (fieldAt e.st 0, atPos e 5) := by
    unfold Transcript.challengeExt
    rw [he]
    exact challenge_at e 0 (by decide)
  cases two <;> simp only [field, hc, Bool.false_eq_true, ↓reduceIte, challenge_at e 5 (by decide)]
    <;> rfl

private def finalInput : Transcript → S
  | .duplex d => input d
  | .chain _ => {}

private def isAbsorbing : Transcript → Prop
  | .duplex d => d.squeezing = false
  | .chain _ => False

/-- Compiling the command stream preserves both the field coins and
the terminal input. Unmarked full blocks update the permutation state. -/
theorem compile_spec [H : Permutation] (r : Row) (xs : List Cmd) (d : Duplex)
    (ok : ready xs d.squeezing) (pending : d.squeezing = true → d.pending = []) :
    let result := run xs (.duplex d)
    isAbsorbing result.2 ∧
    readCoins r H.perm (kinds xs) (starts H.perm (compile xs d.pending) d.st) =
      result.1.map OpCoin.pair ++ [terminal r H.perm (finalInput result.2)] := by
  induction xs generalizing d with
  | nil => exact ⟨ok,rfl⟩
  | cons cmd xs ih =>
    cases cmd with
    | word w =>
      let e := absorb d (UInt64.ofNat w)
      have h := ih e (by rw [show e.squeezing = false from absorb_squeezing _ _]; exact ok)
        (by simp [e, absorb_squeezing])
      have step : starts H.perm (compile (.word w :: xs) d.pending) d.st =
          starts H.perm (compile xs e.pending) e.st := by
        cases sq : d.squeezing
        · simp only [compile, e, absorb, sq, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        · simp only [compile, e, absorb, sq, ↓reduceIte, pending sq]
          rfl
      simp only [run, Transcript.absorbWord, kinds, step]
      exact h
    | align =>
      let e := if !d.squeezing && !d.pending.isEmpty then d.doCall d.pending else d
      let a : Duplex := { e with pending := [], squeezing := false, pos := 0 }
      have step : starts H.perm (compile (.align :: xs) d.pending) d.st =
          starts H.perm (compile xs []) a.st := by
        cases sq : d.squeezing
        · simp only [a, e, compile, sq, Bool.not_false, Bool.true_and]
          cases d.pending.isEmpty <;> rfl
        · simp only [a, e, compile, sq, pending sq]
          rfl
      simp only [run, kinds, step]
      exact ih a ok (by simp [a])
    | field two =>
      obtain ⟨hs, ht⟩ := (show d.squeezing = false ∧ ready xs true from ok)
      let e : Duplex := { d.doCall d.pending with pending := [], squeezing := true, pos := if two then 10 else 5 }
      have h := ih e ht (by simp [e])
      simp only [run, field_eq two d hs, kinds, compile, starts, ↓reduceIte,
        readCoins, List.map_cons, List.cons_append]
      exact ⟨h.1, congrArg (_ :: ·) h.2⟩

def initial : Block := [UInt64.ofNat Transcript.formatWord, 0]

def tape (r : Row) (out : Output) := compile (commands r out) initial

theorem tape_coins [H : Permutation] (r : Row) (out : Output)
    (ok : ready (commands r out) false) :
    let c := coinsBound (.turboShake r.target.digestBytes) r out.pf (stmtTranscript r out)
    readCoins r H.perm (kinds (commands r out)) (starts H.perm (tape r out) {}) =
      ((c.eta,c.alpha) :: c.rs).map OpCoin.pair ++ [.query c.powWord c.qIdx] := by
  let start : Duplex := { init with pending := initial }
  have h := compile_spec r (commands r out) start ok (by simp [start, init])
  change isAbsorbing (run (commands r out) (Transcript.new [])).2 ∧
    readCoins r H.perm (kinds (commands r out)) (starts H.perm (tape r out) {}) =
    (run (commands r out) (Transcript.new [])).1.map OpCoin.pair ++
      [terminal r H.perm (finalInput (run (commands r out) (Transcript.new [])).2)] at h
  rw [run_commands] at h
  refine h.2.trans ?_
  have eq := decompose (.turboShake r.target.digestBytes) r out.pf (stmtTranscript r out)
  obtain ⟨d,hd⟩ := beforeNonce_duplex r out
  apply congrArg (fun z => _ ++ [z])
  refine Eq.trans ?_ eq.symm
  rw [hd]
  exact (nonce_terminal r d out.pf.nonce).symm

#assert_std_axioms compile_spec paid_eq starts_length compile_bound tape_coins
end Dsig.Spine.OpeningFs.Query.Schedule
