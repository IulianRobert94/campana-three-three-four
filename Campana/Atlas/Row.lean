/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Six
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exact dense polynomial arithmetic used by the cover certificates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

abbrev Row := List Six

namespace Row

def scalar (a : Six) : Row := [a]
def constZ (a : ℤ) : Row := [Six.ofInt a]
def variableRow : Row := [Six.ofInt 0,Six.ofInt 1]
def minusOne : Row := [Six.ofInt (-1),Six.ofInt 1]

def plus : Row → Row → Row
  | [], y => y
  | a::x, [] => a::x
  | a::x, b::y => a.add b :: plus x y

def byInt (n : ℤ) (x : Row) : Row := x.map (Six.scale n)
def minus (x y : Row) : Row := x.plus (y.byInt (-1))
def times (g : Six) : Row → Row → Row
  | [], _ => []
  | a::x, y => plus (y.map (Six.mul g a)) (Six.ofInt 0 :: times g x y)

def raised (g : Six) (x : Row) : ℕ → Row
  | 0 => constZ 1
  | n+1 => times g (raised g x n) x

def rd : Row → Row
  | [] => []
  | _::x => plus x (Six.ofInt 0 :: rd x)

def allZero (x : Row) : Bool := x.all fun a => decide (a = Six.ofInt 0)
def same (x y : Row) : Bool := (x.minus y).allZero
def atInt (z : ℤ) : Row → Six
  | [] => Six.ofInt 0
  | a::x => a.add ((atInt z x).scale z)

def weight (R : ℕ) : Row → ℕ
  | [] => 0
  | a::x => a.size R + weight R x

variable {K : Type*} [CommRing K] {w z : K} {g : Six}

def value (w z : K) : Row → K
  | [] => 0
  | a::x => a.ev w + z * value w z x

theorem zero_value {x : Row} (h : x.allZero=true) (w z : K) : x.value w z = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [allZero,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [value,h.1,ih h.2,Six.ev_ofInt,Int.cast_zero,mul_zero,add_zero]

theorem value_const (w z : K) (n : ℤ) : (constZ n).value w z = n := by
  simp [constZ,value,Six.ev_ofInt]

theorem value_scalar (w z : K) (a : Six) : (scalar a).value w z = a.ev w := by
  simp [scalar,value]

theorem value_variable (w z : K) : variableRow.value w z = z := by
  simp [variableRow,value,Six.ev_ofInt]

theorem value_minusOne (w z : K) : minusOne.value w z = z-1 := by
  simp [minusOne,value,Six.ev_ofInt]; ring

theorem value_plus (w z : K) (x y : Row) :
    (x.plus y).value w z = x.value w z + y.value w z := by
  induction x generalizing y with
  | nil => simp [plus,value]
  | cons a x ih =>
    cases y with
    | nil => simp [plus,value]
    | cons b y => rw [plus,value,value,value,Six.ev_add,ih y]; ring

theorem value_byInt (w z : K) (x : Row) (n : ℤ) :
    (x.byInt n).value w z = n*x.value w z := by
  induction x with
  | nil => simp [byInt,value]
  | cons a x ih =>
    change value w z (Six.scale n a :: byInt n x) = _
    rw [value,ih,Six.ev_scale,value]; ring

theorem value_minus (w z : K) (x y : Row) :
    (x.minus y).value w z = x.value w z - y.value w z := by
  rw [minus,value_plus,value_byInt,Int.cast_neg,Int.cast_one]; ring

theorem value_scale (hw : Six.Root g w) (z : K) (a : Six) (x : Row) :
    value w z (x.map (Six.mul g a)) = a.ev w*x.value w z := by
  induction x with
  | nil => simp [value]
  | cons b x ih =>
    rw [List.map_cons,value,value,ih,Six.ev_mul hw]; ring

theorem value_times (hw : Six.Root g w) (z : K) (x y : Row) :
    (x.times g y).value w z = x.value w z * y.value w z := by
  induction x with
  | nil => simp [times,value]
  | cons a x ih =>
    rw [times,value_plus,value_scale hw,value,Six.ev_ofInt,Int.cast_zero,ih,value]; ring

theorem value_raised (hw : Six.Root g w) (z : K) (x : Row) (n : ℕ) :
    (x.raised g n).value w z = (x.value w z)^n := by
  induction n with
  | zero => rw [raised,value_const,Int.cast_one,pow_zero]
  | succ n ih => rw [raised,value_times hw,ih,pow_succ]

theorem value_atInt (w : K) (a : ℤ) (x : Row) :
    (x.atInt a).ev w = x.value w (a:K) := by
  induction x with
  | nil => rw [atInt,Six.ev_ofInt,Int.cast_zero,value]
  | cons b x ih => rw [atInt,Six.ev_add,Six.ev_scale,ih,value]

theorem same_value {x y : Row} (h : same x y=true) (w z : K) :
    x.value w z = y.value w z := by
  exact sub_eq_zero.mp ((value_minus w z x y).symm.trans (zero_value h w z))

theorem value_map {L : Type*} [CommRing L] (σ : K →+* L) (x : Row) (w z : K) :
    σ (x.value w z)=x.value (σ w) (σ z) := by
  induction x with
  | nil => exact map_zero σ
  | cons a x ih => rw [value,map_add,map_mul,Six.ev_map,ih,value]

end Row

end Atlas
