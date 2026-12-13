module

public import LeanLab.DtRS1998.Decomp121b
public import LeanLab.DtRS1998.DQ3Decisions

/-!
DESIGN QUEUE DQ3, run 20261120T0802Z-11103, lean architect. P0037 Theorem 2 page 206:
the exact FullTheorem2, from the proved first family and the named hypothesis
DtRSTable2Hyp of DQ3Decisions.lean. The Decomp121b import closure holds the heavy
PocklingtonB7 certificate rows, so this module needs a large build machine.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.DtRS1998.DQ3

open LeanLab Task71.Paper

/-- P0037 Theorem 2 page 206, first family, i = 3 to 20, with no hypothesis. -/
theorem first_family :
    ∀ i : ℕ, 3 ≤ i → i ≤ 20 → IntervalSum (10 ^ (5 * i)) (10 ^ 8) := by
  intro i hlo hhi
  by_cases hi : i ≤ 14
  · exact Decomp121b.first_family_proved i hlo hi
  · exact Decomp121b.first_family_remaining i (by omega) hhi

/-- P0037 Theorem 2 page 206, exactly `FullTheorem2`, from the named hypothesis
DtRSTable2Hyp alone. The first family, i = 3 to 20, is proved outright. -/
theorem theorem2_of_table2_hyp (h : DtRSTable2Hyp) : FullTheorem2 :=
  Decomp121b.theorem2_of_remaining Decomp121b.first_family_remaining
    (second_family_of_table2_hyp h)

end LeanLab.DtRS1998.DQ3

