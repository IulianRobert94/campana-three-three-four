/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A degree-six coefficient model with a checked evaluation map. No irreducibility assumption is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

/-- Coordinates in the power basis, reduced using w^6 = g(w). -/
structure Six where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  deriving DecidableEq, Repr, Inhabited

namespace Six

def ofInt (n : ℤ) : Six := ⟨n,0,0,0,0,0⟩
def add (x y : Six) : Six := ⟨x.c0+y.c0, x.c1+y.c1, x.c2+y.c2, x.c3+y.c3, x.c4+y.c4, x.c5+y.c5⟩
def sub (x y : Six) : Six := ⟨x.c0-y.c0, x.c1-y.c1, x.c2-y.c2, x.c3-y.c3, x.c4-y.c4, x.c5-y.c5⟩
def scale (a : ℤ) (x : Six) : Six := ⟨a*x.c0, a*x.c1, a*x.c2, a*x.c3, a*x.c4, a*x.c5⟩
def shift (g x : Six) : Six := add ⟨0,x.c0,x.c1,x.c2,x.c3,x.c4⟩ (g.scale x.c5)

def mul (g x y : Six) : Six :=
  (y.scale x.c0).add (shift g ((y.scale x.c1).add
    (shift g ((y.scale x.c2).add (shift g ((y.scale x.c3).add
    (shift g ((y.scale x.c4).add (shift g (y.scale x.c5))))))))))

def deriv (g : Six) : Six := ⟨g.c1,2*g.c2,3*g.c3,4*g.c4,5*g.c5,0⟩
def jac (g : Six) : Six := sub ⟨0,0,0,0,0,6⟩ g.deriv

variable {K : Type*} [CommRing K]

def ev (x : Six) (w : K) :=
  x.c0 + x.c1*w + x.c2*w^2 + x.c3*w^3 + x.c4*w^4 + x.c5*w^5

def size (x : Six) (R : ℕ) :=
  x.c0.natAbs+x.c1.natAbs*R+x.c2.natAbs*R^2+x.c3.natAbs*R^3+x.c4.natAbs*R^4+x.c5.natAbs*R^5

def Root (g : Six) (w : K) : Prop := w^6 = g.ev w

variable {w : K} {g : Six}

theorem ev_ofInt (n : ℤ) (w : K) : (ofInt n).ev w = (n:K) := by simp [ev,ofInt]

theorem ev_add (x y : Six) (w : K) : (x.add y).ev w = x.ev w+y.ev w := by
  simp only [add,ev,Int.cast_add]; ring

theorem ev_sub (x y : Six) (w : K) : (x.sub y).ev w = x.ev w-y.ev w := by
  simp only [sub,ev,Int.cast_sub]; ring

theorem ev_scale (x : Six) (a : ℤ) (w : K) : (x.scale a).ev w = (a:K)*x.ev w := by
  simp only [scale,ev,Int.cast_mul]; ring

theorem ev_shift (hw : Root g w) (x : Six) : (shift g x).ev w = w*x.ev w := by
  rw [shift,ev_add,ev_scale,← hw]
  simp only [ev,Int.cast_zero]; ring

theorem ev_mul (hw : Root g w) (x y : Six) : (mul g x y).ev w = x.ev w*y.ev w := by
  simp only [mul,ev_add,ev_shift hw,ev_scale]
  unfold ev
  ring

theorem ev_jac (g : Six) (w : K) : g.jac.ev w = 6*w^5-g.deriv.ev w := by
  rw [jac,ev_sub]
  simp [ev]

theorem ev_map {L : Type*} [CommRing L] (σ : K →+* L) (x : Six) (w : K) :
    σ (x.ev w) = x.ev (σ w) := by simp only [ev,map_intCast,map_pow,map_mul,map_add]

theorem Root.map {L : Type*} [CommRing L] (hw : Root g w) (σ : K →+* L) : Root g (σ w) := by
  rw [Root,← map_pow,hw,ev_map]
end Six

end Atlas
