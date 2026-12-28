/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A test value of the pencil bounds both sums of contact depths. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {p : Nat.Primes} {X Y Z : ℤ} {r : Cover}

private theorem at_sign {w v : PadicAlgCl p.val} (hr : Good r) (d : Data X Y Z)
    (hw : r.s.g.Root w) (hv : v^2=1) :
    VBound p.val (pencil r.front w (X:PadicAlgCl p.val) Z v) (ν p X) ∧
    pencil r.front w (X:PadicAlgCl p.val) Z v ≠ 0 := by
  have ha : r.front.A.value w (v^2)=0 := by
    rw [hr.front.factorA hw,show (v-1)*(v+1)=0 by linear_combination hv,mul_zero,zero_mul]
  have hc : r.front.C.value w (v^2) ≠ 0 := by
    intro e
    have q := hr.front.restore hw (v^2)
    rw [ha,e,mul_zero,mul_zero,add_zero] at q
    exact (hr.shape.dval p).ne q.symm
  rw [pencil,ha,mul_zero,zero_add]
  refine ⟨?_,mul_ne_zero (exact_int p d.hx).val.ne hc⟩
  have v0 : VBound p.val (v^2) 0 := by rw [hv]; exact VExact.one.bound
  simpa only [add_zero] using
    (exact_int p d.hx).val.bound.mul (r.front.C.integral hw.integral v0)

private theorem at_test {w : PadicAlgCl p.val} (hr : Good r) (d : Data X Y Z)
    (hw : r.s.g.Root w) (h : r.s.fee p < ν p X) :
    ∃ k, VExact p.val (pencil r.front w (X:PadicAlgCl p.val) Z r.test) k ∧ k ≤ r.s.fee p := by
  have z := (d.primitive p).resolve_left (by linarith [r.s.fee_nn p])
  obtain ⟨k,v,_,l⟩ := hr.test.order hr.shape hw
  rw [Row.value_atInt,Int.cast_pow] at v
  have a := (exact_int p d.hz).val.mul v
  rw [z,zero_add] at a
  have b := (exact_int p d.hx).val.bound.mul (r.front.C.integral hw.integral
    (Campana.vsq (JBound.intCast r.test).val))
  exact ⟨k,a.add_of_lt b (by linarith),l⟩

variable {w : Qbar} {t : Fin (2*r.s.n) → Qbar}

theorem contacts (d : Data X Y Z) (f : Fibre r w (X:Qbar) Z t)
    (σ : Qbar →+* PadicAlgCl p.val) (v : ℤ) (hv : v^2=1) :
    ν p X - r.s.fee p ≤ ∑ i, max 0 (padVal (σ (t i)-(v:PadicAlgCl p.val))) := by
  by_cases h : ν p X ≤ r.s.fee p
  · exact (sub_nonpos.mpr h).trans (Finset.sum_nonneg fun i _ => le_max_left ..)
  have hw := f.root.map σ
  have val (a : ℤ) :
      pencil r.front (σ w) (X:PadicAlgCl p.val) Z a =
        σ (pen r.front w (X:Qbar) Z).leadingCoeff * ∏ i, ((a:PadicAlgCl p.val) - σ (t i)) := by
    simpa only [pencil,Row.value_map,map_prod,map_mul,map_add,map_pow,map_sub,map_intCast] using
      congrArg σ (f.factor a)
  have h0 : (v:PadicAlgCl p.val)^2=1 := by exact_mod_cast hv
  obtain ⟨a,b⟩ := at_sign f.ok d hw h0
  obtain ⟨k,u,l⟩ := at_test f.ok d hw (lt_of_not_ge h)
  rw [val v] at a b
  rw [val r.test] at u
  exact (sub_le_sub_left l _).trans (compare_products (fun i => σ (t i)) _ _ _
    ((JBound.intCast r.test).val.sub (JBound.intCast v).val) a b u)

end Atlas
