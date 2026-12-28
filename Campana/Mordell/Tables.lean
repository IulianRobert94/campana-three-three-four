/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The normalized cubic forms at the five possible absolute discriminant parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

namespace Model

theorem positive2 (h : Model (2) y T b a c) :
    (b = -1 ∧ a = 1 ∧ c = 1) ∨
    (b = -1 ∧ a = 7 ∧ c = 5) :=
  h.small_table (S := fun b a c => (b = -1 ∧ a = 1 ∧ c = 1) ∨
    (b = -1 ∧ a = 7 ∧ c = 5))
    (by decide) (by decide +kernel) (by decide)

theorem positive3 (h : Model (3) y T b a c) :
    (b = -2 ∧ a = 2 ∧ c = 2) ∨
    (b = -2 ∧ a = 10 ∧ c = 6) :=
  h.small_table (S := fun b a c => (b = -2 ∧ a = 2 ∧ c = 2) ∨
    (b = -2 ∧ a = 10 ∧ c = 6))
    (by decide) (by decide +kernel) (by decide)

theorem positive5 (h : Model (5) y T b a c) :
    (b = -4 ∧ a = 4 ∧ c = 4) ∨
    (b = -4 ∧ a = 16 ∧ c = 8) ∨
    (b = -1 ∧ a = 2 ∧ c = 1) :=
  h.small_table (S := fun b a c => (b = -4 ∧ a = 4 ∧ c = 4) ∨
    (b = -4 ∧ a = 16 ∧ c = 8) ∨
    (b = -1 ∧ a = 2 ∧ c = 1))
    (by decide) (by decide +kernel) (by decide)

theorem positive7 (h : Model (7) y T b a c) :
    (b = -6 ∧ a = 6 ∧ c = 6) ∨
    (b = -6 ∧ a = 22 ∧ c = 10) ∨
    (b = -6 ∧ a = 34 ∧ c = 14) ∨
    (b = -3 ∧ a = 1 ∧ c = 2) ∨
    (b = -3 ∧ a = 6 ∧ c = 3) ∨
    (b = -3 ∧ a = 15 ∧ c = 6) ∨
    (b = -3 ∧ a = 34 ∧ c = 13) :=
  h.small_table (S := fun b a c => (b = -6 ∧ a = 6 ∧ c = 6) ∨
    (b = -6 ∧ a = 22 ∧ c = 10) ∨
    (b = -6 ∧ a = 34 ∧ c = 14) ∨
    (b = -3 ∧ a = 1 ∧ c = 2) ∨
    (b = -3 ∧ a = 6 ∧ c = 3) ∨
    (b = -3 ∧ a = 15 ∧ c = 6) ∨
    (b = -3 ∧ a = 34 ∧ c = 13))
    (by decide) (by decide +kernel) (by decide)

theorem negative7 (h : Model (-7) y T b a c) :
    (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 2 ∧ a = 1 ∧ c = 1) ∨
    (b = 4 ∧ a = 1 ∧ c = 3) ∨
    (b = 4 ∧ a = 6 ∧ c = 2) ∨
    (b = 4 ∧ a = 8 ∧ c = 0) ∨
    (b = 7 ∧ a = 0 ∧ c = 7) :=
  h.small_table (S := fun b a c => (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 2 ∧ a = 1 ∧ c = 1) ∨
    (b = 4 ∧ a = 1 ∧ c = 3) ∨
    (b = 4 ∧ a = 6 ∧ c = 2) ∨
    (b = 4 ∧ a = 8 ∧ c = 0) ∨
    (b = 7 ∧ a = 0 ∧ c = 7))
    (by decide) (by decide +kernel) (by decide)

theorem negative5 (h : Model (-5) y T b a c) :
    (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 4 ∧ a = 8 ∧ c = 0) ∨
    (b = 5 ∧ a = 0 ∧ c = 5) :=
  h.small_table (S := fun b a c => (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 4 ∧ a = 8 ∧ c = 0) ∨
    (b = 5 ∧ a = 0 ∧ c = 5))
    (by decide) (by decide +kernel) (by decide)

theorem negative3 (h : Model (-3) y T b a c) :
    (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 3 ∧ a = 0 ∧ c = 3) :=
  h.small_table (S := fun b a c => (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 3 ∧ a = 0 ∧ c = 3))
    (by decide) (by decide +kernel) (by decide)

theorem negative2 (h : Model (-2) y T b a c) :
    (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 2 ∧ a = 0 ∧ c = 2) :=
  h.small_table (S := fun b a c => (b = 1 ∧ a = 1 ∧ c = 0) ∨
    (b = 2 ∧ a = 0 ∧ c = 2))
    (by decide) (by decide +kernel) (by decide)

theorem negative1 (h : Model (-1) y T b a c) :
    (b = 1 ∧ a = 0 ∧ c = 1) ∨
    (b = 1 ∧ a = 1 ∧ c = 0) :=
  h.small_table (S := fun b a c => (b = 1 ∧ a = 0 ∧ c = 1) ∨
    (b = 1 ∧ a = 1 ∧ c = 0))
    (by decide) (by decide +kernel) (by decide)

end Model

end Mordell
