/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Modulo at most 81 the reducible forms and one irreducible form contradict primitivity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}

namespace Window

theorem negative1_2 (h : Window 2 y T) (m : Model (-1) y T b a c) :
    False := by
  rcases m.negative1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := u) (q := u^2-3*v^2) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 4, i^2-3*j^2=0 →
      (i^2-(-1)*j^2)*(2)=0 := by decide +kernel
    have z : (((u^2-(-1)*v^2)*(2):ℤ) : ZMod 4) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := -v) (q := v^2-3*u^2) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 4, j^2-3*i^2=0 →
      (i^2-(-1)*j^2)*(2)=0 := by decide +kernel
    have z : (((u^2-(-1)*v^2)*(2):ℤ) : ZMod 4) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega

theorem negative1_3 (h : Window 3 y T) (m : Model (-1) y T b a c) :
    False := by
  rcases m.negative1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := u) (q := u^2-3*v^2) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 9, i^2-3*j^2=0 →
      (i^2-(-1)*j^2)*(3)=0 := by decide +kernel
    have z : (((u^2-(-1)*v^2)*(3):ℤ) : ZMod 9) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := -v) (q := v^2-3*u^2) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 9, j^2-3*i^2=0 →
      (i^2-(-1)*j^2)*(3)=0 := by decide +kernel
    have z : (((u^2-(-1)*v^2)*(3):ℤ) : ZMod 9) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega

theorem negative2_2 (h : Window 2 y T) (m : Model (-2) y T b a c) :
    False := by
  rcases m.negative2 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := v) (q := 3*u^2-2*v^2) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 4, 3*i^2-2*j^2=0 →
      (i^2-(-2)*j^2)*(2)=0 := by decide +kernel
    have z : (((u^2-(-2)*v^2)*(2):ℤ) : ZMod 4) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := u) (q := 2*(u^2-6*v^2)) (k := 3)
      (by decide) (by decide : (2:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 8, 2*(i^2-6*j^2)=0 →
      (i^2-(-2)*j^2)*(2)=0 := by decide +kernel
    have z : (((u^2-(-2)*v^2)*(2):ℤ) : ZMod 8) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega

theorem negative3_3 (h : Window 3 y T) (m : Model (-3) y T b a c) :
    False := by
  rcases m.negative3 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := v) (q := 3*(u-v)*(u+v)) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have h1 := h.cofactor (l := u-v) (q := 3*v*(u+v)) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have h2 := h.cofactor (l := u+v) (q := 3*v*(u-v)) (k := 2)
      (by decide) (by decide : (1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 9, 3*(i-j)*(i+j)=0 → 3*j*(i+j)=0 → 3*j*(i-j)=0 →
      (i^2-(-3)*j^2)*(3)=0 := by decide +kernel
    have z : (((u^2-(-3)*v^2)*(3):ℤ) : ZMod 9) = 0 := by
      push_cast at h0 h1 h2 ⊢
      exact tab _ _ h0 h1 h2
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := u) (q := 3*(u-3*v)*(u+3*v)) (k := 4)
      (by decide) (by decide : (3:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have h1 := h.cofactor (l := u-3*v) (q := 3*u*(u+3*v)) (k := 4)
      (by decide) (by decide : (3:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have h2 := h.cofactor (l := u+3*v) (q := 3*u*(u-3*v)) (k := 4)
      (by decide) (by decide : (3:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 81, 3*(i-3*j)*(i+3*j)=0 → 3*i*(i+3*j)=0 → 3*i*(i-3*j)=0 →
      (i^2-(-3)*j^2)*(9)=0 := by decide +kernel
    have z : (((u^2-(-3)*v^2)*(9):ℤ) : ZMod 81) = 0 := by
      push_cast at h0 h1 h2 ⊢
      exact tab _ _ h0 h1 h2
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega

theorem positive3_3 (h : Window 3 y T) (m : Model (3) y T b a c) :
    False := by
  rcases m.positive3 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := 1) (q := 2*(u^3+3*3*u*v^2)+2*(3*u^2*v+3*v^3)) (k := 2)
      (by decide) (by decide : (-2:ℤ) ≠ 0) (by norm_num) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 9, 2*(i^3+3*3*i*j^2)+2*(3*i^2*j+3*j^3)=0 →
      (i^2-(3)*j^2)*(3)=0 := by decide +kernel
    have z : (((u^2-(3)*v^2)*(3):ℤ) : ZMod 9) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := u+v) (q := 6*(u^2+4*u*v+5*v^2)) (k := 2)
      (by decide) (by decide : (-2:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 9, 6*(i^2+4*i*j+5*j^2)=0 →
      (i^2-(3)*j^2)*(3)=0 := by decide +kernel
    have z : (((u^2-(3)*v^2)*(3):ℤ) : ZMod 9) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega

theorem positive2_2 (h : Window 2 y T) (m : Model (2) y T b a c) :
    ∃ u v : ℤ, u^2 ≤ y ∧ v^2 < y ∧ u^2-2*v^2= -y ∧
      u^3+3*u^2*v+6*u*v^2+2*v^3 = -T := by
  rcases m.positive2 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    refine ⟨u,v,hu,hv,?_,?_⟩
    · linarith
    · unfold P Q at f
      linarith
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := h.short hu
    have vs := h.short hv.le
    have h0 := h.cofactor (l := u+v) (q := 5*u^2+16*u*v+14*v^2) (k := 2)
      (by decide) (by decide : (-1:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have tab : ∀ i j : ZMod 4, 5*i^2+16*i*j+14*j^2=0 →
      (i^2-(2)*j^2)*(-2)=0 := by decide +kernel
    have z : (((u^2-(2)*v^2)*(-2):ℤ) : ZMod 4) = 0 := by
      push_cast at h0 ⊢
      exact tab _ _ h0
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    exfalso
    apply h.unit
    norm_num at z ⊢
    omega

end Window

end Mordell
