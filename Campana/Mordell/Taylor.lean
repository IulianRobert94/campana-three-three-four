/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Cubic descent by division of two integer coefficients, without a unique factorization hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

def P (D u v : ℤ) := u^3+3*D*u*v^2
def Q (D u v : ℤ) := 3*u^2*v+D*v^3

theorem norm_identity (D u v : ℤ) : (P D u v)^2-D*(Q D u v)^2=(u^2-D*v^2)^3 := by
  unfold P Q
  ring

private theorem factor (ct : IsCoprime y T) (eq : x^2-D*T^2=y^3) (dvd : y ∣ T*u-x*v) :
    y ∣ u^2-D*v^2 ∧ y^3 ∣ x*P D u v-D*T*Q D u v ∧ y^3 ∣ T*P D u v-x*Q D u v := by
  let m := T*u-x*v
  have dm : y^3 ∣ m^3 := pow_dvd_pow_of_dvd dvd 3
  have de : y^3 ∣ x^2-D*T^2 := dvd_of_eq eq.symm
  have ct₃ : IsCoprime (y^3) (T^3) := ct.pow_left.pow_right
  refine ⟨(ct.pow_right (n:=2)).dvd_of_dvd_mul_left ?_,
    ct₃.dvd_of_dvd_mul_left ?_,ct₃.dvd_of_dvd_mul_left ?_⟩
  · rw [show T^2*(u^2-D*v^2)=m*(T*u+x*v)+(x^2-D*T^2)*v^2 by dsimp [m]; ring]
    exact dvd_add (dvd_mul_of_dvd_left dvd _)
      (dvd_mul_of_dvd_left ((dvd_pow_self y (by decide : 3 ≠ 0)).trans de) _)
  · rw [show T^3*(x*P D u v-D*T*Q D u v) =
        x*m^3+(x^2-D*T^2)*(3*m^2*v+3*m*x*v^2+(x^2+D*T^2)*v^3) by
          unfold P Q; dsimp [m]; ring]
    exact dvd_add (dvd_mul_of_dvd_right dm _) (dvd_mul_of_dvd_left de _)
  · rw [show T^3*(T*P D u v-x*Q D u v) =
        T*m^3+(x^2-D*T^2)*(-3*m*T*v^2-2*x*T*v^3) by
          unfold P Q; dsimp [m]; ring]
    exact dvd_add (dvd_mul_of_dvd_right dm _) (dvd_mul_of_dvd_left de _)

structure Descent (D x y T u v a b c : ℤ) : Prop where
  hu : u^2 ≤ y
  hv : v^2 < y
  nu : u ≠ 0
  nv : v ≠ 0
  nb : b ≠ 0
  small : u^2-D*v^2=y*b
  re : x*P D u v-D*T*Q D u v=y^3*a
  im : T*P D u v-x*Q D u v=y^3*c
  norm : a^2-D*c^2=b^3
  form : c*P D u v+a*Q D u v=T*b^3

theorem descend (big : 1 < y) (ct : IsCoprime y T) (cx : IsCoprime y x)
    (dis : D < 0 ∨ D=2 ∨ D=3 ∨ D=5 ∨ D=7) (eq : x^2-D*T^2=y^3) :
    ∃ u v a b c, Descent D x y T u v a b c := by
  obtain ⟨u,v,nu,nv,hu,hv,d⟩ := vector big ct cx
  obtain ⟨⟨b,hb⟩,⟨a,ha⟩,⟨c,hc⟩⟩ := factor ct eq d
  have nb : b ≠ 0 := by
    intro e
    apply norm_ne dis nu nv
    rw [hb,e,mul_zero]
  have ny : y^3 ≠ 0 := pow_ne_zero _ (by omega)
  refine ⟨u,v,a,b,c,hu,hv,nu,nv,nb,hb,ha,hc,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ny)
    rw [show (y^3)^2*(a^2-D*c^2) = (y^3*a)^2-D*(y^3*c)^2 by ring,← ha,← hc,
      show (x*P D u v-D*T*Q D u v)^2-D*(T*P D u v-x*Q D u v)^2 =
        (x^2-D*T^2)*((P D u v)^2-D*(Q D u v)^2) by ring,norm_identity,hb,eq]
    ring
  · apply mul_left_cancel₀ ny
    rw [show y^3*(c*P D u v+a*Q D u v) =
        (y^3*c)*P D u v+(y^3*a)*Q D u v by ring,← hc,← ha,
      show (T*P D u v-x*Q D u v)*P D u v+(x*P D u v-D*T*Q D u v)*Q D u v =
        T*((P D u v)^2-D*(Q D u v)^2) by ring,norm_identity,hb]
    ring

end Mordell
