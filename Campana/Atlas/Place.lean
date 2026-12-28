/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Homogeneous scaling and the reciprocal chart at a non-integral parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {K : Type*} [Field K] {c b : K} {s : Spec}

theorem ShapeOK.positive (hs : ShapeOK s) : 0 < 2*s.n :=
  Nat.mul_pos (by decide) hs.deg.1

theorem scale_ne (hs : ShapeOK s) (e : c*b^(2*s.n)=1) : b ≠ 0 := by
  intro u
  rw [u,zero_pow hs.positive.ne',mul_zero] at e
  exact zero_ne_one e

theorem flip_scale {t : K} (e : c*b^(2*s.n)=1) (ht : t≠0) :
    c/t^(2*s.n)*(t*b)^(2*s.n) = 1 := by
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht),e]

def Spec.deg (s : Spec) : ℝ := ((2*s.n:ℕ):ℝ)

theorem ShapeOK.deg_pos (h : ShapeOK s) : 0 < s.deg := by
  unfold Spec.deg
  exact_mod_cast h.positive

section Local
variable {m : Chart} {r : Cover} {X Y Z : ℤ} {p : Nat.Primes} {w t c : PadicAlgCl p.val}
  {v i j f g h q a b d e y : ℝ}
variable {B : PadicAlgCl p.val} {A : LocalJet.Mode}

theorem Site.normalized (u : Site s m p X Y Z w t c v i j f g h q a b d e y)
    (b0 : c*B^(2*s.n)=1) :
    A.geo.padMin (t*B) B ≤ 0 ∧ -(A.scale*s.fee p)/s.deg ≤ A.geo.padMin (t*B) B := by
  have a0 := vExact_padVal (scale_ne u.shape b0)
  have v0 := u.vy.mul (a0.pow (2*s.n))
  rw [b0] at v0
  have h0 := v0.unique VExact.one
  rw [padMin,(u.vt.mul a0).padVal,min_eq_right (by linarith [u.units.1])]
  change A.scale*padVal B ≤ 0 ∧ -(A.scale*s.fee p)/s.deg ≤ A.scale*padVal B
  have h1 : (1:ℝ) ≤ ((2*s.n:ℕ):ℝ) := by exact_mod_cast u.shape.positive
  obtain ⟨hy,hf⟩ := u.common
  have b1 : padVal B ≤ 0 := by
    by_contra! h2
    linarith [mul_pos (show (0:ℝ)<((2*s.n:ℕ):ℝ) by linarith) h2]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos A.pos.le b1,(div_le_iff₀ u.shape.deg_pos).mpr ?_⟩
  unfold Spec.deg
  linarith only [mul_le_mul_of_nonneg_left hf A.pos.le,congrArg (fun x => A.scale*x) h0]

theorem local_point {U : ℕ} (hr : Good r) (fit : Suitable A r.s) (s0 : Data X Y Z)
    (reg : Orders r.s p X Y Z ∨ 1 ≤ ν p U)
    (pt : Point r.s r.front X Y Z w t c) (sc : c*B^(2*r.s.n)=1) :
    A.geo.padMin (t*B) B ≤ 0 ∧ -(A.scale*r.s.fee p)/r.s.deg ≤ A.geo.padMin (t*B) B ∧
    (r.s.fee p=0 → A.geo.Local p A.q t (A.reward t - ν p U)) := by
  have ht := (pt.factors s0).1
  have a := vExact_padVal ht
  rcases le_or_gt 0 (padVal t) with zero|neg
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := pt.values s0 (a.bound.mono zero)
    obtain ⟨hp,hm⟩ := u.normalized (A:=A) sc
    exact ⟨hp,hm,fun hf => u.paid fit hf reg⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := (Point.reciprocal hr ht pt).values s0
    (a.inv.bound.mono (by linarith))
  obtain ⟨hp,hm⟩ := u.normalized (A:=A) (flip_scale sc ht)
  rw [inv_mul_cancel_left₀ ht] at hp hm
  have flip : A.geo.padMin B (t*B) = A.geo.padMin (t*B) B := by
    unfold padMin; rw [min_comm]
  rw [flip] at hp hm
  refine ⟨hp,hm,fun hf => ?_⟩
  have o : VBound p.val (1:PadicAlgCl p.val) 0 := VExact.one.bound
  rw [LocalJet.Mode.reward,(a.sub_of_lt o neg).padVal,(a.add_of_lt o neg).padVal,max_eq_left neg.le]
  have d0 := (u.inactive fit hf reg).2
  rw [inv_inv] at d0
  rwa [mul_zero,mul_zero,add_zero,zero_sub]

end Local

end Atlas
