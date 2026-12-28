/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Local.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Finite expansions in powers of a uniformizer, with a derivative attached to each nonzero digit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LocalJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

open NumberField OAI.NumberTheory.Transcendence.Arith
open Campana (Taylor)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {σ : K →+* PadicAlgCl p.val}
variable {J : Jet p.val} {M : ℕ}
variable {x z : K} {n : ℕ}

def level (σ : K →+* PadicAlgCl p.val) (n : ℕ) : ℝ := n/(ram σ:ℝ)

theorem level_nn (σ : K →+* PadicAlgCl p.val) (n : ℕ) : 0 ≤ level σ n := by
  unfold level; positivity

theorem level_zero (σ : K →+* PadicAlgCl p.val) : level σ 0 = 0 := by simp [level]

theorem level_ram (σ : K →+* PadicAlgCl p.val) : level σ (ram σ) = 1 :=
  div_self (ram_real σ).ne'

theorem level_succ (σ : K →+* PadicAlgCl p.val) (n : ℕ) :
    level σ (n+1) = level σ n + 1/(ram σ:ℝ) := by
  rw [level,level,Nat.cast_succ,add_div]

theorem level_split (σ : K →+* PadicAlgCl p.val) (n : ℕ) :
    level σ n = ((n/ram σ:ℕ):ℝ) + (n%ram σ:ℕ)*(1/(ram σ:ℝ)) := by
  have a : ((n%ram σ:ℕ):ℝ) + (ram σ:ℝ)*(n/ram σ:ℕ) = n := by exact_mod_cast Nat.mod_add_div n (ram σ)
  unfold level
  rw [← a]
  have z0 := (ram_real σ).ne'
  field_simp
  ring

theorem advance (v : VBound p.val (σ x) (level σ n)) :
    VBound p.val (σ x) (level σ (n+1)) ∨ VExact p.val (σ x) (level σ n) := by
  by_cases a : x=0
  · rw [a,map_zero]; exact .inl VBound.zero
  obtain ⟨j,h⟩ := discrete (σ:=σ) a
  have z0 := ram_real σ
  have m := h.bound_iff.mp v
  rw [level,div_le_div_iff_of_pos_right z0] at m
  have d : (n:ℤ) ≤ j := by exact_mod_cast m
  rcases eq_or_lt_of_le d with eq|lt
  · right
    rw [← eq,Int.cast_natCast] at h
    exact h
  left
  apply h.bound_iff.mpr
  rw [level,div_le_div_iff_of_pos_right z0]
  exact_mod_cast (show (n:ℤ)+1 ≤ j by omega)

def slope (J : Jet p.val) (σ : K →+* PadicAlgCl p.val) (z : K) :=
  J.D (σ z)/(σ z:ℂ_[p.val])

theorem gen_jet (J : Jet p.val) (v : VExact p.val (σ z) (1/(ram σ:ℝ))) (i : ℕ) :
    Taylor J ((σ z)^i) (((i:PadicAlgCl p.val)*(σ z)^i:PadicAlgCl p.val)*slope J σ z)
      0 0 := by
  have a := (Taylor.self J le_rfl (v.bound.mono (ram_frac σ).le)).pow i
  rw [mul_zero] at a
  convert a using 1
  unfold slope
  simp only [PadicComplex.coe_eq,map_mul,map_natCast,map_pow]
  cases i with
  | zero => simp
  | succ i =>
    have h := (map_ne_zero (algebraMap (PadicAlgCl p.val) ℂ_[p.val])).mpr v.ne
    rw [pow_succ,Nat.succ_sub_one]
    field_simp

theorem Bounded.step (h : Bounded σ J M) (v : VExact p.val (σ z) (1/(ram σ:ℝ)))
    (a : VExact p.val (σ x) (level σ n)) :
    ∃ d : K, VExact p.val (σ d) (level σ n) ∧
      VBound p.val (σ (x-d)) (level σ (n+1)) ∧
      Taylor J (σ d) ((((n%ram σ:ℕ):PadicAlgCl p.val) * σ d : PadicAlgCl p.val)*slope J σ z) 0 0 := by
  let k := n/ram σ
  let i := n%ram σ
  let b := (p.val:K)^k*z^i
  have vb : VExact p.val (σ b) (level σ n) := by
    unfold b
    rw [map_mul,map_pow,map_pow,map_natCast,level_split]
    simpa only [mul_one] using ((VExact.self (p:=p.val)).pow k).mul (v.pow i)
  have y := a.div vb
  rw [sub_self,← map_div₀] at y
  obtain ⟨u,vu,du,eu⟩ := h.digit y
  refine ⟨b*u,?_,?_,?_⟩
  · rw [map_mul]
    simpa only [add_zero] using vb.mul vu
  · rw [show x-b*u=b*(x/b-u) by
        rw [mul_sub,mul_div_cancel₀ _ ((map_ne_zero σ).mp vb.ne)],map_mul,level_succ]
    exact vb.bound.mul eu
  · have uv : Taylor J (σ u) 0 0 0 := ⟨le_rfl,vu.bound,by rw [sub_zero,sub_zero]; exact du⟩
    have pc := Taylor.const_num J le_rfl (p.val^k)
    rw [Nat.cast_pow] at pc
    have r := (pc.mul (gen_jet J v i)).mul uv
    rw [zero_add,zero_add] at r
    unfold b
    rw [map_mul,map_mul,map_pow,map_pow,map_natCast]
    convert r using 1
    simp only [PadicComplex.coe_eq,map_mul,map_pow,map_natCast]
    unfold i
    ring

end LocalJet
