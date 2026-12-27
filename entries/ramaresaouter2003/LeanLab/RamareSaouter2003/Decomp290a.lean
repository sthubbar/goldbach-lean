module

public import Mathlib
public import LeanLab.RamareSaouter2003.CountConvergence359
public import LeanLab.RamareSaouter2003.Decomp359f

/-!
P0099, Theorem 4, printed pp. 17 to 20, displays 10 to 18.
The explicit formula uses the sign correction in Ramare 2023, Lemma 1.1.
The corrected constant cancels in the psi difference.
AI wrote this Lean code. Binary Goldbach is OPEN.
The published inputs are explicit hypotheses: Montgomery and Vaughan 1973, Schoenfeld 1976,
the verified height of the Riemann hypothesis, and the zero count of Lemma 1.
-/

@[expose] public section


namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

/-- The weighted identity split into near and far sums. Proved from the
explicit formula and convergence in Decomp290c. -/
theorem weighted_formula (m : ℕ) (X u T : ℝ) (hm : 2 ≤ m)
    (hX : 10 ^ 12 ≤ X) (hu : 0 < u) (hmu : (m : ℝ) * u ≤ 0.0001)
    (hT : 1000 ≤ T) :
    (∫ t in (0 : ℝ)..1, Dψ X u (m * u) t * fm m t) =
      (∫ t in (0 : ℝ)..1,
        (Real.exp u * (1 + m * u * t) * X - (1 + m * u * t) * X) * fm m t) -
      nearSum m X u T - farSum m X u T -
        ∫ t in (0 : ℝ)..1,
          (1 / 2) * (Real.log (1 - 1 / (Real.exp u * ((1 + m * u * t) * X)) ^ 2) -
            Real.log (1 - 1 / ((1 + m * u * t) * X) ^ 2)) * fm m t := by
  have hs := Decomp290c.zero_sum_split m X u T
    (Decomp290c.zeroTerm_summable m X u hm hX hu hmu)
  have hformula := Decomp290c.weighted_formula_total m X u hm hX hu hmu
  linarith

/-- P0099 p. 19, the two near zero bounds after display 13, summed
 with multiplicity. Reuse Decomp1531a.near_zero_term_le and the true count.
 This bounds only the near zero contribution in display 15. -/
theorem near_sum_le (hRH : RHUpTo 3300000000) (m : ℕ) (X u T : ℝ)
    (hm : 2 ≤ m) (hX : 10 ^ 12 ≤ X) (hu : 0 < u)
    (hmu : (m : ℝ) * u ≤ 0.0001) (hT : 1000 ≤ T) (hTT : T ≤ 3300000000) :
    nearSum m X u T ≤ 2 * L1Zeta.NZr T *
      (u * (1 + m * u) * √X * ∫ t in (0 : ℝ)..1, fm m t) := by
  exact _root_.LeanLab.RamareSaouter2003.Decomp359f.near_sum_le hRH m X u T hm hX hu hmu hT hTT

/-- P0099 p. 20, display 14 summed over the far zeros in display 15.
 Reuse Decomp1531a.far_zero_term_le. Lemma 1 supplies summability through
 Lemma 2. This bounds only the far zero contribution. -/
theorem far_sum_le (hN : L1Zeta.Lemma1N) (m : ℕ) (X u T : ℝ)
    (hm : 2 ≤ m) (hX : 10 ^ 12 ≤ X) (hu : 0 < u)
    (hmu : (m : ℝ) * u ≤ 0.0001) (hT : 1000 ≤ T) :
    farSum m X u T ≤ (Real.exp u + 1) * (1 + m * u) ^ (m + 1) * muStar m *
      (∫ t in (0 : ℝ)..1, fm m t) / (m * u) ^ m * ZsF gZ bZ m T X := by
  exact _root_.LeanLab.RamareSaouter2003.CountConvergence359.far_sum_le hN m X u T hm hX hu hmu hT

/-- Display 15 from the weighted identity and the two zero sum leaves.
Assumes the verified height and Lemma 1. -/
theorem display15 (hRH : RHUpTo 3300000000) (hN : L1Zeta.Lemma1N) :
    JLower15Lit L1Zeta.NZr (ZsF gZ bZ) 3300000000 := by
  intro m X u T hm hX hu hmu hT hTT
  apply Decomp1531b.display15_of_split hm hX hu hmu
  · simpa only [Dψ] using weighted_formula m X u T hm hX hu hmu hT
  · exact near_sum_le hRH m X u T hm hX hu hmu hT hTT
  · exact far_sum_le hN m X u T hm hX hu hmu hT

/-- Theorem 4 for the true zero count, from the four published inputs. -/
theorem theorem4_of_lemma1 (hMV : MVBrunTitchmarsh)
    (hS : SchoenfeldPT 0.998697 1.001093) (hRH : RHUpTo 3300000000) (hN : L1Zeta.Lemma1N) : Theorem4Fm L1Zeta.NZr 3300000000 :=
  Thm4LiteralZeta.theorem4Fm_of_zeta_lit hMV hS (display15 hRH hN)
    hRH (L1Zeta.lemma1Count_zeta hN)

end LeanLab.RamareSaouter2003.Decomp290a
