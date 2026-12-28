/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Implicit
public import Campana.Local.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The assigned multiplicities pay for every derivative of an integer coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open LocalJet (Mode)

structure Suitable (A : Mode) (s : Spec) : Prop where
  high : A.depthMin ≤ s.k
  left : 4 ≤ s.k → 2*A.geo.n ≤ s.k
  right : 4 ≤ s.l → 2*A.geo.n ≤ s.l
  three : 3 ∣ s.D

theorem Suitable.clear {A : Mode} {s : Spec} {p : Nat.Primes} (fit : Suitable A s)
    (ok : ShapeOK s) (h : s.fee p=0) : δ p + γ p = 0 := by
  obtain ⟨b,e⟩ := fit.three
  have g : γ p ≤ s.fee p := by
    apply (ok.dval p).bound_iff.mp
    rw [e,Nat.cast_mul,Nat.cast_ofNat]
    simpa only [add_zero] using (HigherPowerful.Quartic.three p).bound.mul (Campana.vint p b)
  linarith [(marks p).1,(marks p).2.1,ok.two p]

variable {s : Spec} {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}

private theorem budget_term {v u f h a y k j b fee x rho : ℝ}
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hh : 0 ≤ h) (ha : a ≤ fee) (hy : 0 ≤ y)
    (hk : 1 ≤ k) (hj : j ≤ k) (hb : 2*b ≤ rho*k) (hn : 0 ≤ fee)
    (he : a+u+(b*(2*v)+k*f+j*h) = y+x) (hx : k ≤ x) :
    1 ≤ rho*v+u+f+h+fee := by
  apply le_of_mul_le_mul_left _ (show 0<k by linarith)
  linarith only [he,hx,hy,ha,mul_le_mul_of_nonneg_right hb hv,
    mul_le_mul_of_nonneg_right hj hh,mul_le_mul_of_nonneg_right hk hu,
    mul_le_mul_of_nonneg_right hk hn]

namespace Site
variable (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
include u

theorem activation {A : Mode} (fit : Suitable A s) (reg : Orders s p X Y Z)
    (k : ℝ) (eq : k = v+i+j+f+g+h+q-(v-v/(A.geo.n:ℝ))+2*s.fee p) :
    (ν p X = 0 ∨ 1 ≤ k) ∧ (ν p Y = 0 ∨ 1 ≤ k) ∧ (ν p Z = 0 ∨ 1 ≤ k) := by
  obtain ⟨hv,hi,hj,hf,hg,hh,hq⟩ := u.units
  obtain ⟨_,ha,_,hb,_,hd,_⟩ := u.co
  obtain ⟨hk,hl,hj0,hjl⟩ := u.shape.ord
  obtain ⟨add,bi,bo⟩ := u.ok.branch
  have bn := s.fee_nn p
  have hy := u.common.1
  have n0 : (0:ℝ) < A.geo.n := by cases A <;> norm_num [LocalJet.Mode.geo,Shape.n]
  have hx : 2*(m.i:ℝ) ≤ (1/(A.geo.n:ℝ))*s.k := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ n0]
    exact_mod_cast (show 2*m.i*A.geo.n ≤ s.k by
      by_cases z : m.i=1
      · simpa only [z,mul_one] using fit.left (bi z)
      rw [show m.i=0 by omega,mul_zero,zero_mul]
      exact Nat.zero_le _)
  have hz : 2*(m.o:ℝ) ≤ (1/(A.geo.n:ℝ))*s.l := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ n0]
    exact_mod_cast (show 2*m.o*A.geo.n ≤ s.l by
      by_cases z : m.o=1
      · simpa only [z,mul_one] using fit.right (bo z)
      rw [show m.o=0 by omega,mul_zero,zero_mul]
      exact Nat.zero_le _)
  rw [show v/(A.geo.n:ℝ)=1/(A.geo.n:ℝ)*v by ring] at eq
  have nk : 0 ≤ (1/(A.geo.n:ℝ))*v := by positivity
  have hk1 : 1 ≤ (s.k:ℝ) := by exact_mod_cast (show 1 ≤ s.k by omega)
  have hl1 : 1 ≤ (s.l:ℝ) := by exact_mod_cast (show 1 ≤ s.l by omega)
  refine ⟨?_,?_,?_⟩
  · rcases reg.left with z|z
    · exact .inl z
    have d0 := budget_term (f:=f) (h:=0) (j:=0) hv (add_nonneg hi hj) le_rfl ha hy hk1
      (by linarith) hx bn (by simpa only [mul_zero,add_zero] using u.first_order) z
    exact .inr (by linarith)
  · rcases reg.right with z|z
    · exact .inl z
    exact .inr (by linarith [u.second_order])
  · rcases reg.high with z|z
    · exact .inl z
    have d0 := budget_term (f:=g) (u:=0) (j:=(s.j:ℝ)) hv le_rfl hh hd hy hl1
      (by exact_mod_cast hjl) hz bn (by linarith only [u.last_order]) z
    exact .inr (by linarith)

end Site

end Atlas
