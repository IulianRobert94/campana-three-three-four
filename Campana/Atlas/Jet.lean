/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.CoeffJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Transport the derivative estimate through multiplication, powers and certificate equalities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Campana (Taylor)
variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}
variable {J : Jet p.val} {U : ℂ_[p.val]} {k : ℝ}

def TJ (J : Jet p.val) (w t : PadicAlgCl p.val) (U : ℂ_[p.val]) (x : Row) (d k : ℝ) :=
  Taylor J (x.value w (t^2)) ((x.rd.value w (t^2):PadicAlgCl p.val)*(2*(t:ℂ_[p.val])*U)) d k

namespace TJ
variable {x z : Row} {l : ℝ} {a0 : Six}

theorem replace (h : x.same z = true) (t0 : TJ J w t U z d k) : TJ J w t U x d k := by
  unfold TJ
  rw [Row.same_value h,Row.rd_eq _ _ h]
  exact t0

theorem mul (hw : a0.Root w) (a : TJ J w t U x d k) (b : TJ J w t U z l k) :
    TJ J w t U (x.times a0 z) (d+l) k := by
  unfold TJ at *
  rw [Row.value_times hw,Row.rd_mul hw]
  convert a.mul b using 1
  simp only [PadicComplex.coe_eq,map_add,map_mul]
  ring

theorem pow (hw : a0.Root w) (a : TJ J w t U x d k) (n : ℕ) :
    TJ J w t U (x.raised a0 n) (n*d) k := by
  unfold TJ at *
  rw [Row.value_raised hw,Row.rd_pow hw]
  convert a.pow n using 1
  simp only [PadicComplex.coe_eq,map_pow,map_mul,map_natCast]
  ring

theorem scalar (u : Taylor J (a0.ev w) 0 d k) : TJ J w t U (Row.scalar a0) d k := by
  unfold TJ
  rw [Row.value_scalar,Row.rd_scalar,PadicComplex.coe_eq,map_zero,zero_mul]
  exact u

theorem variableRow (u : Taylor J t U v k) : TJ J w t U Row.variableRow (2*v) k := by
  unfold TJ
  rw [Row.value_variable,Row.rd_variable,PadicComplex.coe_eq,map_one,one_mul]
  simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one,PadicComplex.coe_eq] using u.pow 2

theorem minusOne (a : Taylor J (t-1) U i k) (b : Taylor J (t+1) U j k) :
    TJ J w t U Row.minusOne (i+j) k := by
  unfold TJ
  rw [Row.value_minusOne,Row.rd_minusOne,PadicComplex.coe_eq,map_one,one_mul]
  convert a.mul b using 1
  · ring
  · simp only [PadicComplex.coe_eq,map_add,map_sub,map_one]; ring

theorem raw (z : Row) (r0 : Taylor J w 0 0 k) (a : Taylor J t U 0 k) :
    TJ J w t U z 0 k := by
  have b := a.pow 2
  rw [mul_zero] at b
  simpa only [TJ,Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one] using z.jet r0 b

theorem promote {k0 : ℝ} (a : TJ J w t U x 0 k0)
    (b : VExact p.val (x.value w (t^2)) d) (h : k0+d ≤ k) (hn : 0 ≤ d) :
    TJ J w t U x d k := Taylor.promote a b h hn

end TJ

end Atlas
