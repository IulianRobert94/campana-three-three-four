/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Atlas.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Ring consequences of a certificate and the two equal expressions for the Wronskian. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {s : Spec} {m : Chart} {K : Type*} [CommRing K] {w : K}

theorem Spec.divBy.eq {a b : Six} (h : s.divBy a b) (hw : s.g.Root w) :
    a.ev w*b.ev w = (s.D:K) := by
  rw [← Six.ev_mul hw,show Six.mul s.g a b = Six.ofInt s.D from h,Six.ev_ofInt,Int.cast_natCast]

theorem Spec.divBy.ne [Nontrivial K] [CharZero K] {a b : Six}
    (h : s.divBy a b) (ok : ShapeOK s) (hw : s.g.Root w) : a.ev w ≠ 0 := by
  intro u
  have v := h.eq hw
  rw [u,zero_mul] at v
  exact ok.den.1.ne' (Nat.cast_eq_zero.mp v.symm)

def Chart.det (m : Chart) (w t : K) :=
  t*(wrAux w (t^2))
where wrAux (w z : K) := 2*(m.A.rd.value w z*m.C.value w z - m.A.value w z*m.C.rd.value w z)

namespace Valid
variable (h : Valid s m) (hw : s.g.Root w)
include h

theorem balance (w z : K) : m.A.value w z + m.C.value w z = m.B.value w z :=
  (Row.value_plus w z m.A m.C).symm.trans (Row.same_value h.sum w z)

theorem dbalance (w z : K) : m.A.rd.value w z + m.C.rd.value w z = m.B.rd.value w z :=
  (Row.rd_sum w z m.A m.C).symm.trans (Row.rd_eq w z h.sum)

theorem detB (w t : K) : m.det w t = t*(2*(m.B.rd.value w (t^2)*m.C.value w (t^2) -
    m.B.value w (t^2)*m.C.rd.value w (t^2))) := by
  rw [← h.balance,← h.dbalance]
  unfold Chart.det Chart.det.wrAux
  ring

include hw
theorem factorA (t : K) :
    m.A.value w (t^2) = m.a.ev w * ((t-1)*(t+1)) * ((t^2)^m.i*(m.F.value w (t^2))^s.k) := by
  rw [Row.same_value h.ma,Chart.facA]
  simp only [Row.value_times hw,Row.value_scalar,Row.value_minusOne,Row.value_raised hw,
    Row.value_variable,show t^2-1=(t-1)*(t+1) by ring]

theorem factorB (t : K) :
    m.B.value w (t^2) = m.b.ev w*(m.Q.value w (t^2))^2 := by
  rw [Row.same_value h.mb,Chart.facB,Row.value_times hw,Row.value_scalar,Row.value_raised hw]

theorem factorC (t : K) :
    m.C.value w (t^2) = m.c.ev w*(t^2)^m.o*((m.G.value w (t^2))^s.l*(m.H.value w (t^2))^s.j) := by
  rw [Row.same_value h.mc,Chart.facC]
  simp only [Row.value_times hw,Row.value_scalar,Row.value_raised hw,Row.value_variable]

theorem factorDet (t : K) :
    m.det w t = t*(m.e.ev w*(m.F.value w (t^2))^(s.k-1)*(m.G.value w (t^2))^(s.l-1)*
      ((m.H.value w (t^2))^(s.j-1)*m.Q.value w (t^2))) := by
  have e := Row.same_value h.wr w (t^2)
  simp only [Chart.wr,Chart.facWr,Row.value_byInt,Row.value_minus,Row.value_times hw,
    Row.value_scalar,Row.value_raised hw,Int.cast_ofNat] at e
  exact congrArg (t * ·) e

theorem restore (z : K) :
    m.U.value w z*m.A.value w z + m.V.value w z*m.C.value w z = (s.D:K) := by
  have e := Row.same_value h.bez w z
  simpa only [Chart.bez,Row.value_plus,Row.value_times hw,Row.value_const,Int.cast_natCast] using e

end Valid

end Atlas
