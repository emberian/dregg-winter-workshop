-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolBaseEnv.Checked1
import PanZk.ZkHol.HolBaseEnv.Checked2
import PanZk.ZkHol.HolBaseEnv.Checked3
import PanZk.ZkHol.HolBaseEnv.Checked4
import PanZk.ZkHol.HolBaseEnv.Checked5
import PanZk.ZkHol.HolBaseEnv.Checked6
import PanZk.ZkHol.HolBaseEnv.Checked7
import PanZk.ZkHol.HolBaseEnv.Checked8
import PanZk.ZkHol.HolBaseEnv.Checked9
import PanZk.ZkHol.HolBaseEnv.Checked10

/-!
# HOL's base axioms are theorems of `PanZk.ZkLean` over what is given

`baseEnv_checked`: the kernel accepts every declaration of `HolBaseEnv.baseDecls` in the environment before it. `ax_proved`: so each
axiom of the base has a proof term there.
-/

namespace PanZk.ZkHol.HolBaseEnv

open PanZk.ZkLean

set_option autoImplicit false

/-- **Each declaration of `baseEnv` was accepted by the kernel in the environment before it.** -/
theorem baseEnv_checked : baseDecls.length = 127 ∧ ∀ i < 127, ∃ c, accepts i c = true := by
  refine ⟨by decide +kernel, fun i h => ?_⟩
  match i with
  | 0 => exact ⟨_, accepted0⟩
  | 1 => exact ⟨_, accepted1⟩
  | 2 => exact ⟨_, accepted2⟩
  | 3 => exact ⟨_, accepted3⟩
  | 4 => exact ⟨_, accepted4⟩
  | 5 => exact ⟨_, accepted5⟩
  | 6 => exact ⟨_, accepted6⟩
  | 7 => exact ⟨_, accepted7⟩
  | 8 => exact ⟨_, accepted8⟩
  | 9 => exact ⟨_, accepted9⟩
  | 10 => exact ⟨_, accepted10⟩
  | 11 => exact ⟨_, accepted11⟩
  | 12 => exact ⟨_, accepted12⟩
  | 13 => exact ⟨_, accepted13⟩
  | 14 => exact ⟨_, accepted14⟩
  | 15 => exact ⟨_, accepted15⟩
  | 16 => exact ⟨_, accepted16⟩
  | 17 => exact ⟨_, accepted17⟩
  | 18 => exact ⟨_, accepted18⟩
  | 19 => exact ⟨_, accepted19⟩
  | 20 => exact ⟨_, accepted20⟩
  | 21 => exact ⟨_, accepted21⟩
  | 22 => exact ⟨_, accepted22⟩
  | 23 => exact ⟨_, accepted23⟩
  | 24 => exact ⟨_, accepted24⟩
  | 25 => exact ⟨_, accepted25⟩
  | 26 => exact ⟨_, accepted26⟩
  | 27 => exact ⟨_, accepted27⟩
  | 28 => exact ⟨_, accepted28⟩
  | 29 => exact ⟨_, accepted29⟩
  | 30 => exact ⟨_, accepted30⟩
  | 31 => exact ⟨_, accepted31⟩
  | 32 => exact ⟨_, accepted32⟩
  | 33 => exact ⟨_, accepted33⟩
  | 34 => exact ⟨_, accepted34⟩
  | 35 => exact ⟨_, accepted35⟩
  | 36 => exact ⟨_, accepted36⟩
  | 37 => exact ⟨_, accepted37⟩
  | 38 => exact ⟨_, accepted38⟩
  | 39 => exact ⟨_, accepted39⟩
  | 40 => exact ⟨_, accepted40⟩
  | 41 => exact ⟨_, accepted41⟩
  | 42 => exact ⟨_, accepted42⟩
  | 43 => exact ⟨_, accepted43⟩
  | 44 => exact ⟨_, accepted44⟩
  | 45 => exact ⟨_, accepted45⟩
  | 46 => exact ⟨_, accepted46⟩
  | 47 => exact ⟨_, accepted47⟩
  | 48 => exact ⟨_, accepted48⟩
  | 49 => exact ⟨_, accepted49⟩
  | 50 => exact ⟨_, accepted50⟩
  | 51 => exact ⟨_, accepted51⟩
  | 52 => exact ⟨_, accepted52⟩
  | 53 => exact ⟨_, accepted53⟩
  | 54 => exact ⟨_, accepted54⟩
  | 55 => exact ⟨_, accepted55⟩
  | 56 => exact ⟨_, accepted56⟩
  | 57 => exact ⟨_, accepted57⟩
  | 58 => exact ⟨_, accepted58⟩
  | 59 => exact ⟨_, accepted59⟩
  | 60 => exact ⟨_, accepted60⟩
  | 61 => exact ⟨_, accepted61⟩
  | 62 => exact ⟨_, accepted62⟩
  | 63 => exact ⟨_, accepted63⟩
  | 64 => exact ⟨_, accepted64⟩
  | 65 => exact ⟨_, accepted65⟩
  | 66 => exact ⟨_, accepted66⟩
  | 67 => exact ⟨_, accepted67⟩
  | 68 => exact ⟨_, accepted68⟩
  | 69 => exact ⟨_, accepted69⟩
  | 70 => exact ⟨_, accepted70⟩
  | 71 => exact ⟨_, accepted71⟩
  | 72 => exact ⟨_, accepted72⟩
  | 73 => exact ⟨_, accepted73⟩
  | 74 => exact ⟨_, accepted74⟩
  | 75 => exact ⟨_, accepted75⟩
  | 76 => exact ⟨_, accepted76⟩
  | 77 => exact ⟨_, accepted77⟩
  | 78 => exact ⟨_, accepted78⟩
  | 79 => exact ⟨_, accepted79⟩
  | 80 => exact ⟨_, accepted80⟩
  | 81 => exact ⟨_, accepted81⟩
  | 82 => exact ⟨_, accepted82⟩
  | 83 => exact ⟨_, accepted83⟩
  | 84 => exact ⟨_, accepted84⟩
  | 85 => exact ⟨_, accepted85⟩
  | 86 => exact ⟨_, accepted86⟩
  | 87 => exact ⟨_, accepted87⟩
  | 88 => exact ⟨_, accepted88⟩
  | 89 => exact ⟨_, accepted89⟩
  | 90 => exact ⟨_, accepted90⟩
  | 91 => exact ⟨_, accepted91⟩
  | 92 => exact ⟨_, accepted92⟩
  | 93 => exact ⟨_, accepted93⟩
  | 94 => exact ⟨_, accepted94⟩
  | 95 => exact ⟨_, accepted95⟩
  | 96 => exact ⟨_, accepted96⟩
  | 97 => exact ⟨_, accepted97⟩
  | 98 => exact ⟨_, accepted98⟩
  | 99 => exact ⟨_, accepted99⟩
  | 100 => exact ⟨_, accepted100⟩
  | 101 => exact ⟨_, accepted101⟩
  | 102 => exact ⟨_, accepted102⟩
  | 103 => exact ⟨_, accepted103⟩
  | 104 => exact ⟨_, accepted104⟩
  | 105 => exact ⟨_, accepted105⟩
  | 106 => exact ⟨_, accepted106⟩
  | 107 => exact ⟨_, accepted107⟩
  | 108 => exact ⟨_, accepted108⟩
  | 109 => exact ⟨_, accepted109⟩
  | 110 => exact ⟨_, accepted110⟩
  | 111 => exact ⟨_, accepted111⟩
  | 112 => exact ⟨_, accepted112⟩
  | 113 => exact ⟨_, accepted113⟩
  | 114 => exact ⟨_, accepted114⟩
  | 115 => exact ⟨_, accepted115⟩
  | 116 => exact ⟨_, accepted116⟩
  | 117 => exact ⟨_, accepted117⟩
  | 118 => exact ⟨_, accepted118⟩
  | 119 => exact ⟨_, accepted119⟩
  | 120 => exact ⟨_, accepted120⟩
  | 121 => exact ⟨_, accepted121⟩
  | 122 => exact ⟨_, accepted122⟩
  | 123 => exact ⟨_, accepted123⟩
  | 124 => exact ⟨_, accepted124⟩
  | 125 => exact ⟨_, accepted125⟩
  | 126 => exact ⟨_, accepted126⟩
  | _ + 127 => omega

/-- So an axiom of the base has a proof, over what `givenEnv` declares alone. -/
theorem ax_proved (i : Nat) (h : i < 127) {n : Nat} {ty v : Expr} (e : baseDecls.getD i default = .thm n [] ty v) :
    HasType ⟨envBefore i, []⟩ [] v ty ∧ ∃ u, Level.isZero u = true ∧ HasType ⟨envBefore i, []⟩ [] ty (.sort u) := by
  obtain ⟨c, a⟩ := baseEnv_checked.2 i h
  rw [accepts, e] at a
  obtain ⟨env', he⟩ := Option.isSome_iff_exists.mp a
  have s := checkDeclCert_sound _ _ _ _ he
  exact ⟨s.2.1, s.1⟩

end PanZk.ZkHol.HolBaseEnv

#assert_std_axioms PanZk.ZkHol.HolBaseEnv.baseEnv_checked PanZk.ZkHol.HolBaseEnv.ax_proved
