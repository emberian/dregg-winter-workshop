module
public import Veil

/-!
Finite stress test of two live rent stages at the deadline.
One unit per principal. Penalties and fees are accounted separately
in the unbounded Dreggference.RowService model. An honest turn sees
the current queue. Others may close a stage or recall at any time.
The mutation reopens a stage by spending idle principal after expiry.
-/
veil module RowExit

immutable individual latch : Bool
individual outstanding : Nat
individual idle : Nat
individual recalled : Nat
individual turns : Nat
individual delayed : Bool

#gen_state

after_init {
  outstanding := 2
  idle := 0
  recalled := 0
  turns := 0
  delayed := false
}

action keeper {
  require outstanding > 0
  outstanding := outstanding - 1
  idle := idle + 1
}

action public_recall {
  require idle > 0
  recalled := recalled + idle
  idle := 0
}

action independent {
  delayed := !delayed
}

action reopen {
  require ¬ latch
  require idle > 0
  idle := idle - 1
  outstanding := outstanding + 1
}

action sponsor_turn {
  require recalled < 2
  require turns < 3
  turns := turns + 1
  if outstanding > 0 then
    outstanding := outstanding - 1
    idle := idle + 1
  else
    recalled := recalled + idle
    idle := 0
}

safety [principal] outstanding + idle + recalled = 2
safety [three_turn_exit] turns = 3 → recalled = 2

#gen_spec
#model_check interpreted {} { latch := true } (sequential := true)
/--
error: ❌ Violation: safety_failure (violates: three_turn_exit)
  Theory:
    latch = false
  State 0 (via init):
    outstanding = 2
    idle = 0
    recalled = 0
    turns = 0
    delayed = false
  State 1 (via sponsor_turn):
    outstanding = 1
    idle = 1
    recalled = 0
    turns = 1
    delayed = false
  State 2 (via reopen):
    outstanding = 2
    idle = 0
    recalled = 0
    turns = 1
    delayed = false
  State 3 (via sponsor_turn):
    outstanding = 1
    idle = 1
    recalled = 0
    turns = 2
    delayed = false
  State 4 (via sponsor_turn):
    outstanding = 0
    idle = 2
    recalled = 0
    turns = 3
    delayed = false
-/
#guard_msgs in
#model_check interpreted {} { latch := false } (sequential := true)
end RowExit
