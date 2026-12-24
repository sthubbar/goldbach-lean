module

public import Mathlib

/-!
# Integrability of the integrand of J

Ported from the lab file of the same name, only the lemma that is used.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Decomp1520
open Real Chebyshev Finset MeasureTheory Filter

/-- The integrand of `J`, display 2 of P0030, is interval integrable on every interval.
Unit U-1520. -/
theorem jg_integrand_integrable (w a b : ℝ) :
    IntervalIntegrable (fun x => (θ (x + w) - θ x - w) ^ 2) MeasureTheory.volume a b := by
  apply IntegrableOn.intervalIntegrable
  have hm : Measurable (fun x : ℝ => (θ (x + w) - θ x - w) ^ 2) :=
    ((theta_mono.measurable.comp (measurable_id.add_const w)).sub
      theta_mono.measurable |>.sub measurable_const).pow_const 2
  apply IntegrableOn.of_bound (isCompact_uIcc.measure_lt_top) hm.aestronglyMeasurable
    ((θ (max a b + w) + θ (max a b) + |w|) ^ 2)
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with x hx
  have hxmax : x ≤ max a b := hx.2
  have ht : |θ (x + w)| ≤ θ (max a b + w) := by
    rw [abs_of_nonneg (theta_nonneg _)]
    exact theta_mono (by linarith)
  have ht' : |θ x| ≤ θ (max a b) := by
    rw [abs_of_nonneg (theta_nonneg _)]
    exact theta_mono hxmax
  have hb : |θ (x + w) - θ x - w| ≤ θ (max a b + w) + θ (max a b) + |w| := by
    calc
      _ ≤ |θ (x + w) - θ x| + |w| := abs_sub _ _
      _ ≤ |θ (x + w)| + |θ x| + |w| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs (θ (x + w) - θ x - w), abs_nonneg (θ (x + w) - θ x - w)]

end LeanLab.GoldbachGaps.Decomp1520
