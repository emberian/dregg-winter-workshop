import Core

/-!
The ETH delivery arm of the inference service. Each invocation is for one
channel and one immutable incoming voucher. The stream takes the next
voucher only after this invocation returns its acknowledgement.

There are two separate durable publications. `earned` contains the
cumulative voucher bytes a collector needs. `credit` is the tick permitting
more work. A crash can leave an earned tick without the corresponding
credit. Reversing these writes could authorize work without a stored claim.
-/
namespace Delivery

open Activity

inductive Op where
  | answered
  | live
  | verifyVoucher
  | consecutive
  | persistEarned
  | persistCredit
  | acknowledge
  deriving Repr, DecidableEq

def Op.name : Op → String
  | .answered => "answered"
  | .live => "live"
  | .verifyVoucher => "verifyVoucher"
  | .consecutive => "consecutive"
  | .persistEarned => "persistEarned"
  | .persistCredit => "persistCredit"
  | .acknowledge => "acknowledge"

private def order (first second : Op) : Program Op :=
  [Op.answered, .live, .verifyVoucher, .consecutive, first, second, .acknowledge].foldr
    (fun op k => .step op k .refuse) .done

def deliver : Program Op := order .persistEarned .persistCredit

/-! ## One serialized channel across crashes

The adapter supplies the observed reply count and the time sampled at the
liveness check. It also supplies a verifier including the channel binding
and cap. The model uses complete, atomic records and a non-rollbackable
store. Any operation may lose its answer either before or after its effect.
Timely transaction inclusion and receipt of the acknowledgement by a
remote peer are separate questions.
-/

variable {Wire : Type}

structure Terms (Wire : Type) where
  expiry : Nat
  cap : Nat
  verifies : Nat → Wire → Prop

structure Input (Wire : Type) where
  tick : Nat
  wire : Wire
  answered : Nat
  now : Nat

structure Disk (Wire : Type) where
  credit : Nat
  earned : Option (Nat × Wire)

/-- The collector reads the retained voucher even if credit publication
never happened. The credit file alone supplies no proof. -/
def Disk.earnedTick (s : Disk Wire) : Nat :=
  (s.earned.map Prod.fst).getD 0

def Disk.valid (e : Terms Wire) (s : Disk Wire) : Prop :=
  s.credit ≤ s.earnedTick ∧ s.earnedTick ≤ s.credit + 1 ∧
  ∀ n w, s.earned = some (n,w) → 0 < n ∧ n ≤ e.cap ∧ e.verifies n w

def checked (e : Terms Wire) (q : Input Wire) (s : Disk Wire) : Prop :=
  q.answered = q.tick * 24 ∧ q.now < e.expiry ∧
  (0 < q.tick ∧ q.tick ≤ e.cap ∧ e.verifies q.tick q.wire) ∧
  q.tick = s.credit + 1

def test (e : Terms Wire) (q : Input Wire) (s : Disk Wire) : Op → Prop
  | .answered => q.answered = q.tick * 24
  | .live => q.now < e.expiry
  | .verifyVoucher => 0 < q.tick ∧ q.tick ≤ e.cap ∧ e.verifies q.tick q.wire
  | .consecutive => q.tick = s.credit + 1
  | .persistEarned | .persistCredit | .acknowledge => True

def write (q : Input Wire) (s : Disk Wire) : Op → Disk Wire
  | .persistEarned => {s with earned := some (q.tick, q.wire)}
  | .persistCredit => {s with credit := q.tick}
  | _ => s

def host (e : Terms Wire) (q : Input Wire) (s : Disk Wire) (op : Op)
    (reply : Option Bool) (t : Disk Wire) : Prop :=
  match reply with
  | none => t = s ∨ (test e q s op ∧ t = write q s op)
  | some false => ¬test e q s op ∧ t = s
  | some true => test e q s op ∧ t = write q s op

def ack : Stop Op → Prop
  | .completed true | .interrupted .acknowledge => True
  | _ => False

variable {e : Terms Wire} {q : Input Wire} {s t : Disk Wire}
  {trace : List (Op × Bool)} {z : Stop Op}

private theorem advance {op k} (notAck : op ≠ .acknowledge)
    (go : Attempts (host e q) (.step op k .refuse) s trace z t) :
    ((t = s ∨ t = write q s op) ∧ ¬ ack z) ∨
    (test e q s op ∧ ∃ rest, Attempts (host e q) k (write q s op) rest z t) := by
  cases go with
  | interrupt h =>
    left
    refine ⟨Or.imp_right And.right h, ?_⟩
    cases op <;> simp_all [ack]
  | answer h rest =>
    rename_i b _ _
    cases b
    · cases rest; exact .inl ⟨.inl h.2, id⟩
    · obtain ⟨ok, rfl⟩ := h
      exact .inr ⟨ok, _, rest⟩

private theorem ack_unchanged
    (go : Attempts (host e q) (.step .acknowledge .done .refuse) s trace z t) :
    t = s := by
  cases go with
  | interrupt h => exact h.elim id And.right
  | answer h rest =>
    rename_i b _ _
    cases b <;> cases rest <;> exact h.2

/-- The complete list of possible durable cuts, including interrupted ACKs.
In either changed case, the verified input is the one stored. -/
theorem delivery_cuts
    (go : Executes (host e q) (compile deliver).rows (compile deliver).entry s trace z t) :
    (t = s ∧ ¬ack z) ∨
    (checked e q s ∧
     ((t = {s with earned := some (q.tick,q.wire)} ∧ ¬ack z) ∨
       t = ⟨q.tick,some (q.tick,q.wire)⟩)) := by
  have h := (compile_attempts_iff _ deliver _ _ _ _).mpr go
  simp only [deliver, order, List.foldr] at h
  rcases advance (by decide) h with ⟨stop,na⟩ | ⟨a,_,h⟩
  · exact .inl ⟨stop.elim id id,na⟩
  rcases advance (by decide) h with ⟨stop,na⟩ | ⟨b,_,h⟩
  · exact .inl ⟨stop.elim id id,na⟩
  rcases advance (by decide) h with ⟨stop,na⟩ | ⟨c,_,h⟩
  · exact .inl ⟨stop.elim id id,na⟩
  rcases advance (by decide) h with ⟨stop,na⟩ | ⟨d,_,h⟩
  · exact .inl ⟨stop.elim id id,na⟩
  have ok : checked e q s := ⟨a,b,c,d⟩
  rcases advance (by decide) h with ⟨h₁|h₁,na⟩ | ⟨_,_,h⟩
  · exact .inl ⟨h₁,na⟩
  · exact .inr ⟨ok,.inl ⟨h₁,na⟩⟩
  rcases advance (by decide) h with ⟨h₁|h₁,na⟩ | ⟨_,_,h⟩
  · exact .inr ⟨ok,.inl ⟨h₁,na⟩⟩
  · exact .inr ⟨ok,.inr h₁⟩
  exact .inr ⟨ok,.inr (ack_unchanged h)⟩

/-- Returning a positive ACK, or even reaching a lost ACK, implies
publication of both the verified input and the exact consecutive tick. -/
theorem acknowledge_sound
    (go : Executes (host e q) (compile deliver).rows (compile deliver).entry s trace z t)
    (seen : ack z) :
    checked e q s ∧ t.credit = q.tick ∧ t.earned = some (q.tick,q.wire) := by
  rcases delivery_cuts go with ⟨_,no⟩ | ⟨ok,⟨_,no⟩|out⟩
  · exact False.elim (no seen)
  · exact False.elim (no seen)
  · exact ⟨ok, by rw [out], by rw [out]⟩

/-- Non-vacuity for every checked input, not merely a sample trace. -/
theorem can_deliver (ok : checked e q s) :
    ∃ log, Executes (host e q) (compile deliver).rows (compile deliver).entry s log
      (.completed true) ⟨q.tick,some (q.tick,q.wire)⟩ := by
  obtain ⟨a,b,c,d⟩ := ok
  refine ⟨[(.answered,true),(.live,true),(.verifyVoucher,true),(.consecutive,true),
    (.persistEarned,true),(.persistCredit,true),(.acknowledge,true)],
    (compile_attempts_iff _ _ _ _ _ _).mp ?_⟩
  simp only [deliver, order, List.foldr]
  refine .answer (b := true) ⟨a,rfl⟩ ?_
  refine .answer (b := true) ⟨b,rfl⟩ ?_
  refine .answer (b := true) ⟨c,rfl⟩ ?_
  refine .answer (b := true) ⟨d,rfl⟩ ?_
  refine .answer (b := true) ⟨trivial,rfl⟩ ?_
  refine .answer (b := true) ⟨trivial,rfl⟩ ?_
  exact .answer (b := true) ⟨trivial,rfl⟩ .done

theorem delivery_safe (live : s.valid e)
    (go : Executes (host e q) (compile deliver).rows (compile deliver).entry s trace z t) :
    t.valid e ∧ s.credit ≤ t.credit ∧ s.earnedTick ≤ t.earnedTick := by
  rcases delivery_cuts go with ⟨rfl,_⟩ | ⟨ok,h⟩
  · exact ⟨live, Nat.le_refl _, Nat.le_refl _⟩
  have valid := ok.2.2.1
  have next := ok.2.2.2
  have earned : s.earnedTick ≤ q.tick := next.symm ▸ live.2.1
  have older : s.credit ≤ q.tick := Nat.le_trans live.1 earned
  have verified : ∀ n w, some (q.tick,q.wire) = some (n,w) →
      0 < n ∧ n ≤ e.cap ∧ e.verifies n w := by
    intro n w same
    cases same
    exact valid
  rcases h with ⟨rfl,_⟩ | rfl
  · exact ⟨⟨older,Nat.le_of_eq next,verified⟩,Nat.le_refl _,earned⟩
  · exact ⟨⟨Nat.le_refl _, Nat.le_succ _,verified⟩,older,earned⟩

/-- Calls for this lease are serialized. New invocations can follow
interruption, refusal or success and may submit different input bytes. -/
inductive History (e : Terms Wire) : Disk Wire → Disk Wire → Prop where
  | start {s : Disk Wire} : History e s s
  | next {s t u : Disk Wire} {q : Input Wire} {log stop} (past : History e s t)
      (go : Executes (host e q) (compile deliver).rows (compile deliver).entry t log stop u) :
      History e s u

theorem history_safe (live : s.valid e) (hist : History e s t) :
    t.valid e ∧ s.credit ≤ t.credit ∧ s.earnedTick ≤ t.earnedTick := by
  induction hist with
  | start => exact ⟨live, Nat.le_refl _, Nat.le_refl _⟩
  | next _ go ih =>
    obtain ⟨h, older, earned⟩ := delivery_safe ih.1 go
    exact ⟨h,Nat.le_trans ih.2.1 older,Nat.le_trans ih.2.2 earned⟩

/-- A lost ACK after both writes cannot authorize a second acceptance
of the same tick, even after arbitrary deliveries, failures and retries. -/
theorem no_second_ack {u v q' log stop} (live : s.valid e)
    (first : Executes (host e q) (compile deliver).rows (compile deliver).entry s trace z t)
    (sent : ack z) (later : History e t u)
    (again : Executes (host e q') (compile deliver).rows (compile deliver).entry u log stop v)
    (old : q'.tick ≤ q.tick) : ¬ ack stop := by
  intro second
  have credited := (acknowledge_sound first sent).2.1
  have growth := (history_safe (delivery_safe live first).1 later).2.1
  have next := (acknowledge_sound again second).1.2.2.2
  omega

/-- After syncing earned bytes but before publishing credit, the collector
can see a voucher that has not yet bought permission for more work. -/
theorem earned_first (ok : checked e q s) :
    ∃ log, Executes (host e q) (compile deliver).rows (compile deliver).entry s log
      (.interrupted .persistCredit) {s with earned := some (q.tick,q.wire)} := by
  obtain ⟨a,b,c,d⟩ := ok
  refine ⟨[(.answered,true),(.live,true),(.verifyVoucher,true),(.consecutive,true),
    (.persistEarned,true)],(compile_attempts_iff _ _ _ _ _ _).mp ?_⟩
  simp only [deliver, order, List.foldr]
  refine .answer (b := true) ⟨a,rfl⟩ ?_
  refine .answer (b := true) ⟨b,rfl⟩ ?_
  refine .answer (b := true) ⟨c,rfl⟩ ?_
  refine .answer (b := true) ⟨d,rfl⟩ ?_
  refine .answer (b := true) ⟨trivial,rfl⟩ ?_
  exact .interrupt (.inl rfl)

/-- Negative control. With identical checks and the writes reversed, loss
of the credit acknowledgement can leave a higher credit than earned tick. -/
theorem reversed_breaks (ok : checked e q s) (aligned : s.credit = s.earnedTick) :
    let bad := compile (order .persistCredit .persistEarned)
    ∃ log t, Executes (host e q) bad.rows bad.entry s log (.interrupted .persistCredit) t ∧
      t.earnedTick < t.credit := by
  have ahead : s.earnedTick < q.tick := by rw [ok.2.2.2, ←aligned]; exact Nat.lt_succ_self _
  obtain ⟨a,b,c,d⟩ := ok
  refine ⟨[(.answered,true),(.live,true),(.verifyVoucher,true),(.consecutive,true)],
    {s with credit := q.tick},(compile_attempts_iff _ _ _ _ _ _).mp ?_,ahead⟩
  simp only [order, List.foldr]
  refine .answer (b := true) ⟨a,rfl⟩ ?_
  refine .answer (b := true) ⟨b,rfl⟩ ?_
  refine .answer (b := true) ⟨c,rfl⟩ ?_
  refine .answer (b := true) ⟨d,rfl⟩ ?_
  exact .interrupt (.inr ⟨trivial,rfl⟩)

end Delivery
