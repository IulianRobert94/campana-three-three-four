/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The effective Fermat–Catalan box and the exact finiteness statement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y z a b c : ℕ}

private theorem cap_power {X Y Z : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : 3 ≤ a ∨ 3 ≤ b)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0) (sum : X+Y=Z)
    (cop : X.natAbs.Coprime Y.natAbs) (cx : X.natAbs=x^a) (cy : Y.natAbs=y^b)
    (cz : Z.natAbs=z^c) (large : 1 < Z.natAbs) : c < 145 := by
  by_contra! h
  apply power_gap ha hb hi hx hy hz sum cop cx cy large
  rw [cz]
  exact (perfect z c).mono h

theorem perfect_box {X Y Z : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0) (sum : X+Y=Z)
    (cop : X.natAbs.Coprime Y.natAbs) (cx : X.natAbs=x^a) (cy : Y.natAbs=y^b)
    (cz : Z.natAbs=z^c) :
    max X.natAbs (max Y.natAbs Z.natAbs) < 2^29221 ∧
    (1 < X.natAbs → a < 145) ∧ (1 < Y.natAbs → b < 145) ∧ (1 < Z.natAbs → c < 145) := by
  have yx : (-Y).natAbs.Coprime Z.natAbs := by
    rw [Int.natAbs_neg]
    change Int.gcd Y Z = 1
    rw [← sum,Int.gcd_add_self_right]
    exact cop.symm
  have zx : Z.natAbs.Coprime (-X).natAbs := by
    rw [Int.natAbs_neg]
    apply Nat.Coprime.symm
    change Int.gcd X Z = 1
    rw [← sum,add_comm,Int.gcd_add_self_right]
    exact cop
  obtain ⟨ab,bc,ca⟩ := indices ha hb hc hyp
  have e := Atlas.hyperbolic ha hb hc hyp hx hy hz sum cop
    (by rw [cx]; exact perfect _ _) (by rw [cy]; exact perfect _ _) (by rw [cz]; exact perfect _ _)
  exact ⟨e,cap_power hb hc bc (neg_ne_zero.mpr hy) hz hx (by omega) yx
      (by rw [Int.natAbs_neg]; exact cy) cz cx,
    cap_power hc ha ca hz (neg_ne_zero.mpr hx) hy (by omega) zx cz
      (by rw [Int.natAbs_neg]; exact cx) cy,
    cap_power ha hb ab hx hy hz sum cop cx cy cz⟩

/-- Only powers of 1 can have arbitrarily large written exponents. -/
theorem fermat_catalan_box (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (hyp : 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) < 1)
    (sum : x^a + y^b = z^c) (cop : x.Coprime y) :
    z^c < 2^29221 ∧ (1 < x → a < 145) ∧ (1 < y → b < 145) ∧ (1 < z → c < 145) := by
  have ha : 2 ≤ a := by
    by_contra! h
    rw [show a=1 by omega,Nat.cast_one,div_one] at hyp
    linarith [show 0 ≤ 1/(b:ℝ) by positivity,show 0 ≤ 1/(c:ℝ) by positivity]
  have hb : 2 ≤ b := by
    by_contra! h
    rw [show b=1 by omega,Nat.cast_one,div_one] at hyp
    linarith [show 0 ≤ 1/(a:ℝ) by positivity,show 0 ≤ 1/(c:ℝ) by positivity]
  have hc : 2 ≤ c := by
    by_contra! h
    rw [show c=1 by omega,Nat.cast_one,div_one] at hyp
    linarith [show 0 ≤ 1/(a:ℝ) by positivity,show 0 ≤ 1/(b:ℝ) by positivity]
  have fx : 0 < x^a := by positivity
  have fy : 0 < y^b := by positivity
  have fz : 0 < z^c := by positivity
  have h := perfect_box (x:=x) (y:=y) (z:=z) ha hb hc hyp (Int.ofNat_ne_zero.mpr fx.ne')
    (Int.ofNat_ne_zero.mpr fy.ne') (Int.ofNat_ne_zero.mpr fz.ne')
    (by exact_mod_cast sum) (by simp only [Int.natAbs_natCast]; exact (cop.pow_left a).pow_right b)
    (Int.natAbs_natCast _) (Int.natAbs_natCast _) (Int.natAbs_natCast _)
  simp only [Int.natAbs_natCast,max_lt_iff] at h
  exact ⟨h.1.2.2,fun e => h.2.1 (one_lt_pow₀ e pa.ne'),
    fun e => h.2.2.1 (one_lt_pow₀ e pb.ne'),fun e => h.2.2.2 (one_lt_pow₀ e pc.ne')⟩

end Campana

open scoped Function

namespace FermatCatalanConjecture

/- The following three definitions reproduce the Formal Conjectures entry.
Copyright 2025 The Formal Conjectures Authors. See NOTICE. -/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

theorem inside {t : ℕ × ℕ × ℕ} (h : t ∈ FermatCatalanSet) :
    t.1 < 2^29221 ∧ t.2.1 < 2^29221 ∧ t.2.2 < 2^29221 := by
  obtain ⟨f,⟨hf,co,sum,hyp⟩,rfl⟩ := h
  have cp : (f 0).Coprime (f 1) := co (by simp) (by simp) (by decide : (0:Fin 6) ≠ 1)
  have e : Finset.Icc (3:Fin 6) 5 = {3,4,5} := by decide
  rw [e] at hyp
  simp only [Finset.sum_insert (by decide : (3:Fin 6) ∉ ({4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4:Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton,← add_assoc] at hyp
  have a := (Campana.fermat_catalan_box (hf 0) (hf 1) (hf 2) (hf 3) (hf 4) (hf 5) hyp sum cp).1
  have b : (f 0)^(f 3)+(f 1)^(f 4) < 2^29221 := sum.trans_lt a
  exact ⟨(Nat.le_add_right _ _).trans_lt b,(Nat.le_add_left _ _).trans_lt b,a⟩

theorem fermat_catalan : fermatCatalanConjecture := by
  let I := Set.Iio ((2:ℕ)^29221)
  have h : I.Finite := Set.finite_Iio _
  apply (h.prod (h.prod h)).subset
  exact fun _ ht => inside ht

end FermatCatalanConjecture
