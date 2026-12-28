/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Profiles
public import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Three choices of cyclic geometry and band for a pair of marked points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LocalJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

inductive Mode where
  | fourth
  | cubic

namespace Mode

def geo : Mode → Shape
  | .fourth => square
  | .cubic => hex

def q : Mode → ℝ
  | .fourth => 8/3
  | .cubic => 4

def scale (a : Mode) : ℝ := 2/a.geo.n

def depthMin : Mode → ℕ
  | .fourth => 4
  | _ => 3

def first : Mode → ℝ
  | .fourth => 0.697
  | .cubic => 0.546

def second : Mode → ℝ
  | .fourth => 0.395
  | .cubic => 0.254

def rate (a : Mode) := a.first + a.second

def factor (a : Mode) := 1-1/(a.depthMin:ℝ)

def value (a : Mode) (short : Bool) := if short then a.first else a.second

def reward (a : Mode) {p : Nat.Primes} (x : PadicAlgCl p.val) :=
  a.first*max 0 (padVal (x-1)) + a.second*max 0 (padVal (x+1))

variable (a : Mode)

theorem one_lt : 1 < a.q := by cases a <;> norm_num [q]

theorem coeff : 0 ≤ a.second ∧ a.second ≤ a.first ∧ a.first ≤ 0.7 ∧ a.second ≤ 0.4 := by
  cases a <;> norm_num [first,second]

theorem calc_scale : a.scale = 1 ∨ a.scale = 2/3 := by
  cases a <;> norm_num [scale,geo,Shape.n]

theorem pos : 0 < a.scale := by rcases a.calc_scale with e|e <;> linarith

theorem deep (short : Bool) :
    a.value short ≤ score a.q (a.geo.weightLog short) 1 a.factor := by
  cases a <;> cases short <;>
    simp [q,geo,weightLog,factor,depthMin,score,value,first,second] <;> beal_num

theorem flat (short : Bool) :
    a.value short ≤ score a.q (a.geo.weightLog short) 1 1 := by
  cases a <;> cases short <;>
    simp [q,geo,weightLog,score,value,first,second] <;> beal_num

theorem geometry (p : Nat.Primes) (short : Bool) :
    0 ≤ a.geo.vd p.val ∧ a.geo.vd p.val ≤ a.geo.wild p.val ∧
    a.geo.wild p.val ≤ δ p + γ p ∧ 0 ≤ a.geo.vf p.val short ∧
    a.geo.vf p.val short ≤ a.geo.vd p.val := by
  have x : square.wild p.val = δ p := rfl
  have y : hex.wild p.val = γ p := rfl
  have d := (marks p).1
  have g := (marks p).2.1
  cases a <;> cases short <;> simp only [geo,vf,vd,x,y,ite_true,Bool.false_eq_true,
    ite_false,reduceCtorEq] <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Mode

end LocalJet
