/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Except
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Jet proxies whose multiplicative precision is independent of the number of factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Campana
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {p : Nat.Primes}

theorem vint (p : Nat.Primes) (n : ℕ) : VBound p.val (n : PadicAlgCl p.val) 0 :=
  (JBound.natCast n).val

theorem vprod {s t : PadicAlgCl p.val} (hs : VBound p.val s 0) (ht : VBound p.val t 0) :
    VBound p.val (s*t) 0 := by simpa only [add_zero] using hs.mul ht

theorem vsq {s : PadicAlgCl p.val} (hs : VBound p.val s 0) :
    VBound p.val (s^2) 0 := by simpa only [mul_zero] using hs.pow 2

variable {J : Jet p.val}
  {x y : PadicAlgCl p.val} {u v : ℂ_[p.val]} {a b k : ℝ}

/-- The error is measured relative to a lower bound for the order. -/
structure Taylor (J : Jet p.val) (x : PadicAlgCl p.val) (u : ℂ_[p.val]) (a k : ℝ) : Prop where
  nn : 0 ≤ k
  val : VBound p.val x a
  err : VBound p.val (J.D x - u) (a-k)

namespace Taylor

theorem mul (f : Taylor J x u a k) (g : Taylor J y v b k) :
    Taylor J (x*y) (x*v+y*u) (a+b) k := by
  refine ⟨f.nn,f.val.mul g.val,?_⟩
  have e := (J.mul_err f.val g.val).mono (by linarith [f.nn] : a+b-k ≤ a+b)
  apply ((e.add ((f.val.coe.mul g.err).mono (by linarith))).add
    ((f.err.mul g.val.coe).mono (by linarith))).congr
  ring

theorem add (f : Taylor J x u a k) (g : Taylor J y v a k) :
    Taylor J (x+y) (u+v) a k := by
  refine ⟨f.nn,f.val.add g.val,?_⟩
  apply ((((J.add_err f.val g.val).mono (by linarith [f.nn] : a-k ≤ a)).add f.err).add g.err).congr
  ring

theorem neg (f : Taylor J x u a k) : Taylor J (-x) (-u) a k := by
  refine ⟨f.nn,f.val.neg,?_⟩
  have d := J.add_err f.val.neg f.val
  rw [neg_add_cancel,Jet.D_zero] at d
  apply (((d.mono (by linarith [f.nn] : a-k ≤ a)).add f.err).neg).congr
  ring

theorem sub (f : Taylor J x u a k) (g : Taylor J y v a k) :
    Taylor J (x-y) (u-v) a k := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact f.add g.neg

theorem const_num (J : Jet p.val) (hk : 0 ≤ k) (n : ℕ) :
    Taylor J (n:PadicAlgCl p.val) 0 0 k := by
  refine ⟨hk,vint p n,?_⟩
  rw [sub_zero]
  exact ((JBound.natCast n).der J).mono (by linarith)

theorem one (J : Jet p.val) (hk : 0 ≤ k) : Taylor J 1 0 0 k := by
  simpa only [Nat.cast_one] using const_num J hk 1

theorem pow (f : Taylor J x u a k) (n : ℕ) :
    Taylor J (x^n) (n*(x:ℂ_[p.val])^(n-1)*u) (n*a) k := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,Nat.cast_zero,zero_mul,zero_mul,zero_mul]; exact one J f.nn
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,Nat.cast_succ,add_mul _ _ a,one_mul a,Nat.add_sub_cancel]
    convert ih.mul f using 1
    simp only [PadicComplex.coe_eq,map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ,Nat.succ_sub_one]; ring

theorem mono (f : Taylor J x u a k) (h : b ≤ a) : Taylor J x u b k :=
  ⟨f.nn,f.val.mono h,f.err.mono (by linarith)⟩

theorem promote (f : Taylor J x u 0 a) (hv : VExact p.val x b) (h : a+b ≤ k)
    (hb : 0 ≤ b) : Taylor J x u b k :=
  ⟨by linarith [f.nn],hv.bound,f.err.mono (by linarith)⟩

theorem self (J : Jet p.val) (hk : 0 ≤ k) (hx : VBound p.val x a) :
    Taylor J x (J.D x) a k :=
  ⟨hk,hx,by rw [sub_self]; exact VBound.zero⟩

theorem cast_int {X : ℤ} (J : Jet p.val) (hx : X ≠ 0) (hk : 0 ≤ k)
    (ha : ν p X = 0 ∨ 1 ≤ k) : Taylor J (X : PadicAlgCl p.val) 0 (ν p X) k := by
  refine ⟨hk,(exact_int p hx).val.bound,?_⟩
  rw [sub_zero]
  rcases ha with h|h
  · exact ((JBound.intCast X).der J).mono (by linarith)
  · exact ((exact_int p hx).der J).mono (by linarith)

theorem vanishes (f : Taylor J x u a k) (hx : x=0) : VBound p.val u (a-k) := by
  have h := f.err
  rw [hx,J.D_zero,zero_sub] at h
  simpa only [neg_neg] using h.neg

end Taylor

end Campana
