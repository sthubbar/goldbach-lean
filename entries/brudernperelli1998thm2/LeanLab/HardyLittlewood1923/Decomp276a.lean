module

public import LeanLab.HardyLittlewood1923.Decomp105
public import LeanLab.HardyLittlewood1923.DecompJ203

/-!
AI wrote this Lean code for CODEX task276.
P0004 pages 22 to 26 equations 3.116 to 3.156.
Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.HardyLittlewood1923.Decomp276a

open Real Finset
open scoped ArithmeticFunction.Moebius
open LeanLab.HardyLittlewood1923.U1438
open LeanLab.HardyLittlewood1923.Decomp105

/-- Reduced rational points of order N between minus one and two.
P0004 page 5 section 1.4 and page 22 equation 3.116, with translates for the arc about zero. -/
def fareyPoints (N : ℕ) : Finset ℚ :=
  (Icc 1 N).biUnion fun q =>
    ((Icc (-(q : ℤ)) (2 * (q : ℤ))).filter fun p => p.natAbs.Coprime q).image
      fun p : ℤ => (p : ℚ) / q

/-- The preceding Farey fraction, including the translate to the left of zero.
P0004 page 22 equation 3.116. The default is used only outside the intended range. -/
def fareyPrev (N : ℕ) (r : ℚ) : ℚ :=
  let s := (fareyPoints N).filter fun t => t < r
  if h : s.Nonempty then s.max' h else r - 1

/-- The following Farey fraction.
P0004 page 22 equation 3.116. The default is used only outside the intended range. -/
def fareyNext (N : ℕ) (r : ℚ) : ℚ :=
  let s := (fareyPoints N).filter fun t => r < t
  if h : s.Nonempty then s.min' h else r + 1

/-- The mediant of two reduced rational fractions.
P0004 page 5 section 1.4 and page 22 equation 3.116. -/
def mediant (r s : ℚ) : ℚ :=
  (r.num + s.num : ℤ) / ((r.den + s.den : ℕ) : ℚ)

/-- The left angular endpoint relative to p over q, in radians.
P0004 page 22 equation 3.118. -/
noncomputable def arcLeft (N p q : ℕ) : ℝ :=
  let r : ℚ := (p : ℚ) / q
  2 * π * ((mediant (fareyPrev N r) r : ℚ) - r : ℚ)

/-- The right angular endpoint relative to p over q, in radians.
P0004 page 22 equation 3.118. -/
noncomputable def arcRight (N p q : ℕ) : ℝ :=
  let r : ℚ := (p : ℚ) / q
  2 * π * ((mediant r (fareyNext N r) : ℚ) - r : ℚ)

/-- The model rational arc integral at r equal to three.
P0004 page 25 equation 3.151, parametrized by Y equal to 1/n minus i theta. -/
noncomputable def modelArc (n p q : ℕ) : ℂ :=
  (1 / (2 * π : ℂ)) * ((μ q : ℂ) / (q.totient : ℂ)) ^ 3 *
    ∫ θ in arcLeft (Nat.sqrt n) p q..arcRight (Nat.sqrt n) p q,
      ((1 / (n : ℂ)) - Complex.I * θ) ^ (-3 : ℤ) *
        Complex.exp ((n : ℂ) * ((1 / (n : ℂ)) - Complex.I * θ))

/-- The finite Farey model sum before extending its local integrals.
P0004 page 25 equation 3.142. -/
noncomputable def fareyModel (n : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 (Nat.sqrt n), ∑ p ∈ (range q).filter (fun p => p.Coprime q),
    Complex.exp (-2 * π * Complex.I * (n : ℂ) * p / q) * modelArc n p q

/-- P0004 page 5 section 1.4. A concrete Farey predecessor at order two. -/
theorem fareyPrev_two_zero : fareyPrev 2 0 = -1 / 2 := by decide +kernel

/-- P0004 page 5 section 1.4. A concrete Farey successor at order two. -/
theorem fareyNext_two_zero : fareyNext 2 0 = 1 / 2 := by decide +kernel

/-- P0004 page 5 section 1.4. The joined left endpoint for the zero arc at order two. -/
theorem arcLeft_two_zero_one : arcLeft 2 0 1 = -2 * π / 3 := by
  simp only [arcLeft, Nat.cast_zero, zero_div, sub_zero, fareyPrev_two_zero]
  rw [show mediant (-1 / 2) 0 = -1 / 3 by decide +kernel]
  norm_num; ring

/-- P0004 page 5 section 1.4. The joined right endpoint for the zero arc at order two. -/
theorem arcRight_two_zero_one : arcRight 2 0 1 = 2 * π / 3 := by
  simp only [arcRight, Nat.cast_zero, zero_div, sub_zero, fareyNext_two_zero]
  rw [show mediant 0 (1 / 2) = 1 / 3 by decide +kernel]
  norm_num; ring






end LeanLab.HardyLittlewood1923.Decomp276a
