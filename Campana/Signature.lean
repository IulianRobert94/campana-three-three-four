/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Harmonic.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An absolute cutoff for every primitive signed weak Campana triple of orders (3,3,4). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {X Y Z : ℤ}

/-- The fourth-full entry can have either sign and need not be the largest. -/
theorem away {U : ℕ} (hu : 1 ≤ U) (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : FullAway U 3 X.natAbs) (fy : FullAway U 3 Y.natAbs) (fz : FullAway U 4 Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^2210 * U^150 := by
  have xz : X.natAbs.Coprime Z.natAbs := by
    change Int.gcd X Z = 1
    rw [← sum,add_comm,Int.gcd_add_self_right]
    exact cop
  exact Harmonic.cutoff ⟨primitive_of_coprime hx hy hz sum xz,hu,fx,fy,fz⟩

theorem signed (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 3 Y.natAbs) (fz : IsKFull 4 Z.natAbs) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^2210 := by
  simpa only [one_pow,mul_one] using away (U:=1) le_rfl hx hy hz sum cop
    (.of_full fx) (.of_full fy) (.of_full fz)

/-- For large coprime cube-full terms, some prime of their signed sum has order 1, 2 or 3. -/
theorem small_order (hx : X≠0) (hy : Y≠0) (hz : Z≠0)
    (sum : X+Y=Z) (cop : X.natAbs.Coprime Y.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 3 Y.natAbs)
    (h : 2^2210 ≤ max X.natAbs (max Y.natAbs Z.natAbs)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Z.natAbs ∧ ¬ p^4 ∣ Z.natAbs := by
  by_contra! no
  exact h.not_gt (signed hx hy hz sum cop fx fy no)

end Campana
