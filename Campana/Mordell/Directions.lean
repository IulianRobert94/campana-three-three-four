/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Campana.Mordell.Gate
public import Campana.Mordell.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Four intervals and eighteen rational directions, all checked by the kernel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Mordell
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic FixedGap

variable {x y T D u v a b c : ℤ}
variable {k : ℕ}

theorem Trapped.eliminate (t : Trapped k u v) (lo : 72 ≤ k) (hi : k ≤ 194) : False := by
  by_cases e89 : k ≤ 89
  · rcases le_total |v| ((2:ℤ)^34) with l34|h34
    · exact t.small (h:=72) (l:=34) (by omega) l34
        (A:= -65941217554) (B:=24536646913) (C:= 99026872894) (D:=34767011481)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases le_total |v| ((2:ℤ)^48) with l48|h48
    · exact t.sector (h:=72) (l:=34) (L:=48) (K:=89) (by omega) (by omega) h34 l48
        (A:= 274824773983874) (B:=461059977959431) (C:= 1132874823591194) (D:=1900568238087707)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact t.sector (h:=72) (l:=48) (L:=70) (K:=89) (by omega) (by omega) h48 t.short.le
      (A:= 3253376978640867509618) (B:=5458030161689892615759) (C:= 4610940262361272546530) (D:=7735547153294164435543)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases e115 : k ≤ 115
  · rcases le_total |v| ((2:ℤ)^43) with l43|h43
    · exact t.small (h:=90) (l:=43) (by omega) l43
        (A:= 28705645958386) (B:=23049230367887) (C:= -19453071609878) (D:=27505450026483)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases le_total |v| ((2:ℤ)^55) with l55|h55
    · exact t.sector (h:=90) (l:=43) (L:=55) (K:=115) (by omega) (by omega) h43 l55
        (A:= 8233595424504774) (B:=13813102301577461) (C:= 224427275916117902) (D:=376510567221622577)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact t.sector (h:=90) (l:=55) (L:=70) (K:=115) (by omega) (by omega) h55 t.short.le
      (A:= 1962703407905367533890) (B:=3292730743817549370791) (C:= 3062380887116684350786) (D:=5137605435275502546855)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases e149 : k ≤ 149
  · rcases le_total |v| ((2:ℤ)^56) with l56|h56
    · exact t.small (h:=116) (l:=56) (by omega) l56
        (A:= 250878545379349026) (B:=138652747803668663) (C:= -366904864304381534) (D:=128366425552758519)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact t.sector (h:=116) (l:=56) (L:=70) (K:=149) (by omega) (by omega) h56 t.short.le
      (A:= 771797072910592736538) (B:=1294805907870486966811) (C:= 7400362494631486410622) (D:=12415223290779809548537)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact t.small (h:=150) (l:=70) (by omega) t.short.le
    (A:= -29269086385784681469542) (B:=10218659036917927509467) (C:= 121217087049015462661546) (D:=6442688651711924332051)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dyadic (w : Window 2 y ((2:ℤ)^k))
    (d : D = -1 ∨ D = -2 ∨ D = 2)
    (m : Model D y ((2:ℤ)^k) b a c) (lo : 72 ≤ k) (hi : k ≤ 194) : False := by
  rcases d with rfl|rfl|rfl
  · exact w.negative1_2 m
  · exact w.negative2_2 m
  obtain ⟨_,_,_,hv,e,f⟩ := w.positive2_2 m
  exact (trapped w e f hv).eliminate lo hi

theorem triadic (w : Window 3 y T) (d : D = -1 ∨ D = -3 ∨ D = 3)
    (m : Model D y T b a c) : False := by
  rcases d with rfl|rfl|rfl
  · exact w.negative1_3 m
  · exact w.negative3_3 m
  · exact w.positive3_3 m

end Mordell
