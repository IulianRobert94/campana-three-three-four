/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Five
public import Campana.Mordell.Seven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The local directions exclude all nonsplit models at five and seven. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {y b a c u v : ℤ} {k p : ℕ}

namespace Window

private theorem primitive (w : Window p y ((p:ℤ)^k)) {D : ℤ}
    (small : ¬(p:ℤ) ∣ b) (e : u^2-D*v^2=y*b) :
    (u:ZMod p)^2-(D:ZMod p)*(v:ZMod p)^2 ≠ 0 := by
  have t : (((u^2-D*v^2:ℤ)) : ZMod p) ≠ 0 := by
    rw [Ne,vanish,e,Int.natAbs_mul,w.prime.dvd_mul]
    exact not_or.mpr ⟨divide.not.mpr w.unit,divide.not.mpr small⟩
  push_cast at t
  exact t

theorem negative1_5 (w : Window 5 y ((5:ℤ)^k)) (m : Model (-1) y ((5:ℤ)^k) b a c)
    (lo : 72 ≤ k) (sy : y < (2^85:ℤ)^2) : False := by
  rcases m.negative1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_m1_0 (k:=k) (u:=u) (v:=v)
    · refine ⟨by decide,lo,by decide,su,sv,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=1) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_m1_1 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=1) (by decide) e
      norm_num at h ⊢
      exact h

theorem negative5_5 (w : Window 5 y ((5:ℤ)^k)) (m : Model (-5) y ((5:ℤ)^k) b a c)
    (lo : 72 ≤ k) (sy : y < (2^85:ℤ)^2) : False := by
  rcases m.negative5 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_m5_0 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=1) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_m5_1 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=4) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := w.short hu
    have h0 := w.cofactor (l := u) (q := 5*(u^2-15*v^2)) (k := 3)
      (by decide) (by decide : (5:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have h1 : (((u^2-15*v^2 : ℤ)) : ZMod 25) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 ⊢
      norm_num at h0 ⊢
      omega
    have tab : ∀ i j : ZMod 25, i^2-15*j^2=0 →
      i^2-(-5)*j^2=0 := by decide +kernel
    have z : (((u^2-(-5)*v^2:ℤ)) : ZMod 25) = 0 := by
      push_cast at h1 ⊢
      exact tab _ _ h1
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    apply w.unit
    norm_num at z ⊢
    omega

theorem positive5_5 (w : Window 5 y ((5:ℤ)^k)) (m : Model (5) y ((5:ℤ)^k) b a c)
    (lo : 72 ≤ k) (sy : y < (2^85:ℤ)^2) : False := by
  rcases m.positive5 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_d5_0 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-4) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_d5_1 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-4) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p5_d5_2 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-1) (by decide) e
      norm_num at h ⊢
      exact h

theorem negative1_7 (w : Window 7 y ((7:ℤ)^k)) (m : Model (-1) y ((7:ℤ)^k) b a c)
    (lo : 72 ≤ k) (sy : y < (2^85:ℤ)^2) : False := by
  rcases m.negative1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m1_0 (k:=k) (u:=u) (v:=v)
    · refine ⟨by decide,lo,by decide,su,sv,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=1) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m1_1 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=1) (by decide) e
      norm_num at h ⊢
      exact h

theorem negative7_7 (w : Window 7 y ((7:ℤ)^k)) (m : Model (-7) y ((7:ℤ)^k) b a c)
    (lo : 72 ≤ k) (sy : y < (2^85:ℤ)^2) : False := by
  rcases m.negative7 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m7_0 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=1) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m7_1 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=2) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m7_2 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=4) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m7_3 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=4) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_m7_4 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=4) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have us := w.short hu
    have h0 := w.cofactor (l := u) (q := 7*(u^2-21*v^2)) (k := 3)
      (by decide) (by decide : (7:ℤ) ≠ 0) (by norm_num; omega) (by unfold P Q at f; linear_combination f)
    have h1 : (((u^2-21*v^2 : ℤ)) : ZMod 49) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 ⊢
      norm_num at h0 ⊢
      omega
    have tab : ∀ i j : ZMod 49, i^2-21*j^2=0 →
      i^2-(-7)*j^2=0 := by decide +kernel
    have z : (((u^2-(-7)*v^2:ℤ)) : ZMod 49) = 0 := by
      push_cast at h1 ⊢
      exact tab _ _ h1
    rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at z
    apply w.unit
    norm_num at z ⊢
    omega

theorem positive7_7 (w : Window 7 y ((7:ℤ)^k)) (m : Model (7) y ((7:ℤ)^k) b a c)
    (lo : 72 ≤ k) (sy : y < (2^85:ℤ)^2) : False := by
  rcases m.positive7 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_0 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-6) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_1 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-6) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_2 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-6) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_3 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-3) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_4 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-3) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_5 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-3) (by decide) e
      norm_num at h ⊢
      exact h
  · obtain ⟨u,v,hu,hv,e,f⟩ := m.line
    have su := abs_lt_of_sq_lt_sq (hu.trans_lt sy) (by positivity : 0 ≤ (2:ℤ)^85)
    have sv := abs_lt_of_sq_lt_sq (hv.trans sy) (by positivity : 0 ≤ (2:ℤ)^85)
    apply p7_d7_6 (k:=k) (u:=v) (v:=u)
    · refine ⟨by decide,lo,by decide,sv,su,?_⟩
      unfold Form.value
      unfold P Q at f
      linear_combination f
    · have h := primitive w (b:=-3) (by decide) e
      norm_num at h ⊢
      exact h

end Window

end Mordell
