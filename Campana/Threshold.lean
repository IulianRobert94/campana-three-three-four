/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Dyadic
public import Campana.Complex
public import Campana.Pair
public import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An initial uniform size bound for a high entry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Limits
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open Real
variable {X Y Z : ℤ} {p : Nat.Primes} {M : ℝ} {t : ℝ} {w : Nat.Primes → ℝ}

private theorem large_expense :
    log 1.43 + hex.delta + max 0 (log 24 + budget q) +
      1.06*log 2 + 1.517*log 3 ≤ 5.905 := by
  unfold delta budget q
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

theorem large_height (s : Data X Y Z) (hz : 145*log 2 ≤ log Z.natAbs) (hw : HasPrimeSum w t)
    (cover : ∀ p, cost X Y Z p ≤ w p ∨ 145 ≤ ν p Z ∧ -1.56*δ p-0.517*γ p ≤ w p)
    (big : 2^12 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    0.100065*log X.natAbs - 1/12*log Z.natAbs ≤ log M/6 + 5.905 + t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((Y:Qbar)/Z) (by decide : 0 < 2)
  have h := s.lift hv
  obtain ⟨r,f⟩ := four_exist (coeff v)
  obtain ⟨u,hu⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := envelope s h f u
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (signed r i) (by decide : 0 < 4)
  have inside (i) : a i/(a i/signed r i) ∈ R := by
    rw [ratio (ha i) (f.signed_ne i)]
    exact mem i
  have sg := revenue_sum (X:=X) (Z:=Z) hw
  have cap : HasPrimeSum (reserve Z) (log 2/2-log Z.natAbs/12) :=
    (HasPrimeSum.two.div_const 2).sub ((HasPrimeSum.factorization Z.natAbs).div_const 12)
  have ge := Brocard.spectral_input hex u R a (fun i => a i/signed r i)
    q (log 1.43 + log M/6) (revenue X Z w) (reserve Z)
    hu stable avoid inside (by norm_num [q]) sg.fin cap.fin
    (main_arch h f ha big hx) (by
      intro p σ
      rcases cover p with standard|⟨deep,pay⟩
      · obtain ⟨D,uD,dD⟩ := place s h f ha p σ
        refine ⟨D,fun i => ⟨(uD i).1,upper_scaled s h f ha p σ i⟩,le_trans ?_ dD⟩
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold revenue localGain
        linarith only [standard]
      have y := deep_pole s h f ha p σ deep
      refine ⟨fun _ => -γ p/2,fun i => ⟨(y i).1,upper_scaled s h f ha p σ i⟩,?_⟩
      rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i _
      have x0 := (s.primitive p).resolve_right (by linarith)
      have iy := (y i).2
      unfold revenue reserve at *
      linarith only [x0,pay,iy]) (by
      rw [cap.eq]
      have m := log_le_log (by norm_num) big
      rw [log_pow,Nat.cast_ofNat] at m
      have l : 0.345 ≤ log 1.43 := by beal_num
      linarith only [m,hz,log_two_gt_d9,l])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem (true,0)⟩
  have frame : log ((hex.n:ℝ)*R.card/2) ≤ log 24 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 16 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget q))
  rw [sg.eq] at ge
  linarith only [ge,cmp,large_expense]


theorem large_entry (s : Data X Y Z) (o : Deep X Y Z) (h : 370*log 2 ≤ log Z.natAbs)
    (hw : HasPrimeSum w t) (cover : ∀ p, cost X Y Z p ≤ w p ∨ 145 ≤ ν p Z ∧ -1.56*δ p-0.517*γ p ≤ w p) :
    (0.100065-1/12)*log X.natAbs ≤ 5.905+t ∧
    0.03329*log Z.natAbs ≤ (log X.natAbs-log Z.natAbs)/3+2.98 := by
  have sep := separated s o (by linarith only [h,log_two_gt_d9])
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  have lim : (2:ℝ)^12 ≤ √((X.natAbs:ℝ)/Z.natAbs) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat,log_sqrt cmp.le,log_div x.ne' z.ne']
    linarith only [sep,h,log_two_gt_d9]
  have u := large_height s (by linarith only [h,log_two_gt_d9]) hw cover lim
    (Real.sq_sqrt cmp.le).ge
  rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at u
  exact ⟨by linarith only [u],sep⟩

private theorem free_cost (o : Deep X Y Z) (p : Nat.Primes) : cost X Y Z p ≤ 0 := by
  have e := cost_ratio o.toOrders (le_refl (0:ℝ))
    (fun p => (o.high p).imp_right (by intro hp; linarith)) p
  simpa only [zero_mul] using e

theorem upper (s : Data X Y Z) (o : Deep X Y Z) : Z.natAbs < 2^475 := by
  apply log_to_int (Int.natAbs_pos.mpr s.hz)
  by_contra! h
  rw [Nat.cast_ofNat] at h
  obtain ⟨u,sep⟩ := large_entry s o (by linarith only [h,log_two_gt_d9]) HasPrimeSum.zero
    (fun p => Or.inl (free_cost o p))
  linarith only [u,sep,h,log_two_gt_d9]

theorem even_upper (s : Data X Y Z) (o : Deep X Y Z) (d : 2 ∣ Z.natAbs) :
    Z.natAbs < 2^390 := by
  apply log_to_int (Int.natAbs_pos.mpr s.hz)
  by_contra! h
  rw [Nat.cast_ofNat] at h
  have hs : HasPrimeSum (fun p => -1.56*δ p) (-1.56*log 2) := HasPrimeSum.two.const_mul _
  have ok (p : Nat.Primes) : cost X Y Z p ≤ -1.56*δ p ∨
      145 ≤ ν p Z ∧ -1.56*δ p-0.517*γ p ≤ -1.56*δ p := by
    by_cases v : p.val = 2
    · have lo : 1 ≤ ν p Z := by
        have l := (Nat.prime_two.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr s.hz)).mp d
        rw [ν,v]
        exact_mod_cast l
      exact .inr ⟨(o.high p).resolve_left (by linarith),by linarith [(marks p).2.1]⟩
    exact .inl (by simpa only [δ,ite_eq_right v,mul_zero] using free_cost o p)
  obtain ⟨u,sep⟩ := large_entry s o (by linarith only [h,log_two_gt_d9]) hs ok
  linarith only [u,sep,h,log_two_gt_d9]

theorem mixed_upper (s : Data X Y Z) (o : Deep X Y Z)
    (d : 2 ∣ Z.natAbs) (e : 3 ∣ Z.natAbs) : Z.natAbs < 2^370 := by
  apply log_to_int (Int.natAbs_pos.mpr s.hz)
  by_contra! h
  rw [Nat.cast_ofNat] at h
  have hs : HasPrimeSum (fun p => -1.56*δ p-0.517*γ p) (-1.56*log 2-0.517*log 3) :=
    (HasPrimeSum.two.const_mul _).sub (HasPrimeSum.three.const_mul _)
  have ok (p : Nat.Primes) : cost X Y Z p ≤ -1.56*δ p-0.517*γ p ∨
      145 ≤ ν p Z ∧ -1.56*δ p-0.517*γ p ≤ -1.56*δ p-0.517*γ p := by
    by_cases v : p.val = 2 ∨ p.val = 3
    · have lo : 1 ≤ ν p Z := by
        have l := (p.property.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr s.hz)).mp
          (show p.val ∣ Z.natAbs by rcases v with v|v <;> rw [v] <;> assumption)
        rw [ν]
        exact_mod_cast l
      exact .inr ⟨(o.high p).resolve_left (by linarith),le_rfl⟩
    push Not at v
    exact .inl (by simpa only [δ,γ,ite_eq_right v.1,ite_eq_right v.2,mul_zero,sub_zero]
      using free_cost o p)
  obtain ⟨u,sep⟩ := large_entry s o h hs ok
  linarith only [u,sep,h,log_two_gt_d9,log_three_gt_d9]

theorem deep_of_full (s : Data X Y Z) (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (fz : IsKFull 145 Z.natAbs) : Deep X Y Z := by
  have high (p : Nat.Primes) : ν p Z = 0 ∨ 145 ≤ ν p Z := by
    simpa only [Nat.cast_ofNat] using order s.hz fz p
  exact ⟨⟨fun p => by simpa only [Nat.cast_ofNat] using order s.hx fx p,
    fun p => by simpa only [Nat.cast_ofNat] using order s.hy fy p,
    fun p => (high p).imp_right (by intro g; linarith)⟩,high⟩

end Limits
