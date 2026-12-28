/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Except
public import Campana.Local.Robust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The degree-ten map A8 of van Hoeij and Vidūnas in harmonic coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Harmonic
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {K : Type*} [CommRing K] {w : K}

def F (w t : K) := 16*t^3+3*w*t^2-24*t+4*w
def G (w t : K) := 4*t^3+12*w*t^2+3*t-8*w
def H (w t : K) := 4*t^2-7*w*t+4
def A (w t : K) := 2*(F w t)^3
def B (w t : K) := 4*w*t*(G w t)^3
def C (w t : K) := w*(t-1)*(t+1)*(H w t)^4
def pencil (w x z t : K) := z*A w t-x*C w t

theorem cube (hw : w^2 = -2) : w^3 = -2*w := by rw [pow_succ,hw]
theorem fourth (hw : w^2 = -2) : w^4 = 4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hw]; ring
theorem fifth (hw : w^2 = -2) : w^5 = 4*w := by rw [pow_succ,fourth hw]

theorem balance (hw : w^2 = -2) (t : K) : A w t+B w t=C w t := by
  unfold A B C F G H
  ring_nf
  simp only [fifth hw,fourth hw,cube hw,hw]
  ring

def dF (w t : K) := 48*t^2+6*w*t-24
def dG (w t : K) := 12*t^2+24*w*t+3
def dH (w t : K) := 8*t-7*w
def dA (w t : K) := 6*(F w t)^2*dF w t
def dB (w t : K) := 4*w*(G w t)^2*(G w t+3*t*dG w t)
def dC (w t : K) := w*(H w t)^3*(2*t*H w t+4*(t^2-1)*dH w t)
def wr (w t : K) := -8*w*(F w t)^2*(G w t)^2*(H w t)^3

theorem wrA (hw : w^2 = -2) (t : K) :
    C w t*dA w t - A w t*dC w t = wr w t := by
  have z : 6*(t^2-1)*H w t*dF w t-2*F w t*(2*t*H w t+4*(t^2-1)*dH w t) =
      -8*(G w t)^2 := by
    unfold F G H dF dH
    ring_nf
    simp only [hw]
    ring
  unfold C dA A dC wr
  linear_combination w*(F w t)^2*(H w t)^3*z

theorem wrB (hw : w^2 = -2) (t : K) :
    C w t*dB w t - B w t*dC w t = -wr w t := by
  have z : dA w t+dB w t=dC w t := by
    unfold dA dB dC F G H dF dG dH
    ring_nf
    simp only [fifth hw,fourth hw,cube hw,hw]
    ring
  linear_combination C w t*z - dC w t * balance hw t - wrA hw t

end Harmonic
