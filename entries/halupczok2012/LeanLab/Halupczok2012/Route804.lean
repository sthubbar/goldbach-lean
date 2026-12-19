module

public import LeanLab.Halupczok2012.MinorArcClosure804
public import LeanLab.Halupczok2012.MinorEnergy804
public import LeanLab.Halupczok2012.MinorMass804
public import LeanLab.Halupczok2012.MinorMoment804
public import LeanLab.Halupczok2012.MinorWeightDensity804
public import LeanLab.Halupczok2012.V2Conditional1208

/-!
Halupczok journal Theorem 1.2 pages 333 and 334 and section 4 pages 343 through 345.
This route uses the PP1993 error placement on page 47 display 20.
Sources https://doi.org/10.5802/jtnb.839 and https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804Route

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Decomp398a
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Task804Minor (minor_window_mangoldt_mass)
open LeanLab.Halupczok2012.Task804MinorEnergy (pp1993_minor_energy)
open LeanLab.Halupczok2012.Task804MinorArcClosure (display5_of_character_moment)
open LeanLab.Halupczok2012.Task804MinorMoment (character_moment_of_zero_weights)
open LeanLab.Halupczok2012.Task804MinorWeightDensity (good_character_zero_density)
open LeanLab.Halupczok2012.V2Conditional1208

/-- PP1993 page 48 display 26 and page 44 display 5.
CONDITIONAL ON the zero free and density estimates in page 47 displays
16 through 18 and the explicit formula in page 48 display 22. -/
theorem display5_of_printed_inputs (hZ : ZeroFreeHyp) (hD : DensityHyp)
    (hEF : ExplicitFormulaHyp) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → Display5 ε A :=
  display5_of_character_moment hZ hD
    (character_moment_of_zero_weights hEF (good_character_zero_density hD))

/-- PP1993 page 44 displays 3 and 5. The local character energy bounds
the minor arc coefficient energy. CONDITIONAL ON the same three
printed inputs as display5_of_printed_inputs. -/
theorem minor_energy_of_printed_inputs (hZ : ZeroFreeHyp) (hD : DensityHyp)
    (hEF : ExplicitFormulaHyp) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2 ≤
        C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A) := by
  intro ε A hε hε3 hA
  obtain ⟨c, hc, hbt⟩ := minor_window_mangoldt_mass
  obtain ⟨N1, hN1⟩ := hbt ε hε
  obtain ⟨C1, hC1, h1⟩ := pp1993_minor_energy
  obtain ⟨C2, hC2, h2⟩ := Split398aMinor.leaf_B2
  obtain ⟨C5, N5, h5⟩ := display5_of_printed_inputs hZ hD hEF ε A hε hε3 hA
  set C5' := max C5 0 with hC5'
  have hC5'0 : 0 ≤ C5' := le_max_right _ _
  refine ⟨C1 * c ^ (3 / 2 : ℝ) * Real.sqrt (C2 * C5'), max 3 (max N1 N5), ?_⟩
  intro N Y hN hlow hYN
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN5 : N5 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN1' : (1 : ℝ) ≤ N := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1' (by linarith)).trans hlow
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  obtain ⟨hS1, hS2⟩ := hN1 N Y hNN1 hlow hYN
  set H := Split398aMinor.Hs Y ε with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hY0.le _
  set V := C5' * Y * Real.log N ^ (-(2 * A + 3)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hloc : ∀ ξ : ℝ, Split398aMinor.localS2 N Y ε A ξ ≤ V := by
    intro ξ
    refine (h5 N Y hNN5 hlow hYN ξ).trans ?_
    have : 0 ≤ Y * Real.log N ^ (-(2 * A + 3)) := by positivity
    have hle : C5 ≤ C5' := le_max_left _ _
    rw [hV, mul_assoc C5', mul_assoc C5]
    exact mul_le_mul_of_nonneg_right hle this
  have hw := h2 ε A N Y V hε hA hN3 hY1 hYN hV0 hloc
  set M := Real.sqrt (C2 * H ^ 2 * V) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hwM : ∀ ξ : ℝ, Split398aMinor.weightedS2 N Y ε A ξ ≤ M ^ 2 := by
    intro ξ
    rw [hM, Real.sq_sqrt (by positivity)]
    exact hw ξ
  have hmain := h1 ε A N Y c M hε hA hN3 hY1 hYN hc.le hM0 hS1 hS2 hwM
  have hMval : M = Real.sqrt (C2 * C5') * H * Real.sqrt Y *
      Real.log N ^ (-(A + 3 / 2)) := by
    rw [hM, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    symm
    have hsq1 : Real.sqrt (C2 * C5') ^ 2 = C2 * C5' := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hsq3 : (Real.log N ^ (-(A + 3 / 2))) ^ 2 = Real.log N ^ (-(2 * A + 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    calc (Real.sqrt (C2 * C5') * H * Real.sqrt Y * Real.log N ^ (-(A + 3 / 2))) ^ 2
        = Real.sqrt (C2 * C5') ^ 2 * H ^ 2 * Real.sqrt Y ^ 2 *
            (Real.log N ^ (-(A + 3 / 2))) ^ 2 := by ring
      _ = C2 * H ^ 2 * V := by rw [hsq1, hsq2, hsq3, hV]; ring
  have hpow : (c * Y * Real.log N) ^ (3 / 2 : ℝ) * Real.sqrt Y *
      Real.log N ^ (-(A + 3 / 2)) = c ^ (3 / 2 : ℝ) * Y ^ 2 * Real.log N ^ (-A) := by
    rw [Real.mul_rpow (by positivity) hL0.le, Real.mul_rpow hc.le hY0.le,
      Real.sqrt_eq_rpow]
    have e1 : Y ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y ^ 2 := by
      rw [← Real.rpow_add hY0]; norm_num
    have e2 : Real.log N ^ (3 / 2 : ℝ) * Real.log N ^ (-(A + 3 / 2)) =
        Real.log N ^ (-A) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    calc c ^ (3 / 2 : ℝ) * Y ^ (3 / 2 : ℝ) * Real.log N ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) *
          Real.log N ^ (-(A + 3 / 2))
        = c ^ (3 / 2 : ℝ) * (Y ^ (3 / 2 : ℝ) * Y ^ (1 / 2 : ℝ)) *
            (Real.log N ^ (3 / 2 : ℝ) * Real.log N ^ (-(A + 3 / 2))) := by ring
      _ = _ := by rw [e1, e2]
  calc ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2
      = ∑ k ∈ kRange (N / 2) (Split398aMinor.Hs Y ε / 2),
          ‖arcCoeff N Y (2 * k) (Split398aMinor.minorArcs N Y ε A)‖ ^ 2 := rfl
    _ ≤ C1 * (c * Y * Real.log N) ^ (3 / 2 : ℝ) * M := hmain
    _ = C1 * Real.sqrt (C2 * C5') * H *
          ((c * Y * Real.log N) ^ (3 / 2 : ℝ) * Real.sqrt Y *
            Real.log N ^ (-(A + 3 / 2))) := by rw [hMval]; ring
    _ = C1 * c ^ (3 / 2 : ℝ) * Real.sqrt (C2 * C5') * Y ^ (1 / 3 + ε) * Y ^ 2 *
          Real.log N ^ (-A) := by rw [hpow, hH, Split398aMinor.Hs]; ring

/-- Halupczok journal page 333 Theorem 1.2, the lab Theorem2 conclusion.
Conditional on the project-formulated small conductor hypothesis PPS1984Display5,
motivated by PPS1984 page 531 display 5, the large conductor estimate in PPS1984
page 531 display 6, the short interval character estimate in PP1993 page 45
display 6, the zero free and density estimates in page 47 displays 16 through
18 and the explicit formula in page 48 display 22. -/
theorem theorem2_from_printed_inputs
    (hHI : Resplit398c.PPS1984Display5) (hPD : Resplit398c.PPS1984Display6)
    (h6 : Split398aMajor.ShortSW) (hZ : ZeroFreeHyp) (hD : DensityHyp)
    (hEF : ExplicitFormulaHyp) : Theorem2 :=
  theorem2_U1462 (theorem3_of_uniform (pps_uniform_v2 hHI hPD))
    (theorem5_small (pp_small (Split398aMajor.major_energy_of_shortSW h6)
      (minor_energy_of_printed_inputs hZ hD hEF)))

/-- Halupczok journal page 333 Theorem 1.2 in the repaired form summed over all `q ≤ Q`,
with the main term `T0`, which is 0 when `a` and `q` are not coprime. Conditional on the same
six hypotheses as `theorem2_from_printed_inputs`. -/
theorem theorem2Zeroed_from_printed_inputs
    (hHI : Resplit398c.PPS1984Display5) (hPD : Resplit398c.PPS1984Display6)
    (h6 : Split398aMajor.ShortSW) (hZ : ZeroFreeHyp) (hD : DensityHyp)
    (hEF : ExplicitFormulaHyp) : Theorem2Zeroed :=
  theorem2Zeroed_U1462 (theorem3_of_uniform (pps_uniform_v2 hHI hPD))
    (theorem5_small (pp_small (Split398aMajor.major_energy_of_shortSW h6)
      (minor_energy_of_printed_inputs hZ hD hEF)))

end LeanLab.Halupczok2012.Task804Route
