module

public import LeanLab.ExceptionalSet.Decomp450a

/-!
P0082 page 356, first proof display of Lemma 1.
Source: https://doi.org/10.5802/aif.1621
Local absolute convergence of kernel translates also supplies product integrability.
This connects the fold and Poisson steps to one convergence input.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Decomp450b

open Real MeasureTheory
open LeanLab.ExceptionalSet.U1539 (eC ftR hcheck norm_eC)

/-- P0082 page 356, integrability justification for the first proof display.
A periodic function integrable on one period can be multiplied by a continuous
kernel with summable translate sup norms on the unit interval. -/
theorem product_integrable_of_translate_norm (h K : ℝ → ℂ)
    (hper : Function.Periodic h 1) (hh : IntervalIntegrable h volume 0 1)
    (hcont : Continuous K)
    (hnorm : Summable (fun n : ℤ =>
      ‖((⟨K, hcont⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight (n : ℝ))).restrict
        (Set.Icc 0 1)‖)) :
    Integrable (fun x : ℝ => h x * K x) := by
  let c : ℤ → ℝ := fun n =>
    ‖((⟨K, hcont⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight (n : ℝ))).restrict
      (Set.Icc 0 1)‖
  have hperiod (n : ℤ) (x : ℝ) : h (x + n) = h x := by
    simpa only [mul_one] using hper.int_mul n x
  have hhn (n : ℤ) : IntervalIntegrable h volume (n : ℝ) (n + 1) := by
    have hi := hh.comp_add_right (-(n : ℝ))
    simp only [show (fun x : ℝ => h (x + -(n : ℝ))) = h from
      funext (fun x => by simpa only [Int.cast_neg] using hperiod (-n) x)] at hi
    convert hi using 1 <;> ring
  have hgn (n : ℤ) : IntegrableOn (fun x : ℝ => h x * K x)
      (Set.Ioc (n : ℝ) (n + 1)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hhn n).mul_continuousOn hcont.continuousOn)
  have hbound (n : ℤ) (x : ℝ) (hx : x ∈ Set.Ioc (n : ℝ) (n + 1)) : ‖K x‖ ≤ c n := by
    have hb := (((⟨K, hcont⟩ : C(ℝ, ℂ)).comp
      (ContinuousMap.addRight (n : ℝ))).restrict (Set.Icc 0 1)).norm_coe_le_norm
        ⟨x - n, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    simpa only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.coe_addRight, sub_add_cancel] using hb
  have hintegral (n : ℤ) :
      (∫ x in Set.Ioc (n : ℝ) (n + 1), ‖h x‖) = ∫ x in (0 : ℝ)..1, ‖h x‖ := by
    rw [← intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ n + 1)]
    have hi := intervalIntegral.integral_comp_add_right (fun x : ℝ => ‖h x‖) (n : ℝ)
      (a := 0) (b := 1)
    rw [show (1 : ℝ) + n = n + 1 by ring] at hi
    simpa only [zero_add, hperiod] using hi.symm
  have hs : Summable (fun n : ℤ =>
      ∫ x in Set.Ioc (n : ℝ) (n + 1), ‖h x * K x‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
      (fun n => ?_) (hnorm.mul_left (∫ x in (0 : ℝ)..1, ‖h x‖))
    calc
      _ ≤ ∫ x in Set.Ioc (n : ℝ) (n + 1), ‖h x‖ * c n := by
        apply setIntegral_mono_on (hgn n).norm
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hhn n)).norm.mul_const _)
          measurableSet_Ioc
        intro x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound n x hx) (norm_nonneg _)
      _ = (∫ x in (0 : ℝ)..1, ‖h x‖) * c n := by
        rw [integral_mul_const, hintegral]
  have hi := integrableOn_iUnion_of_summable_integral_norm hgn hs
  simpa only [iUnion_Ioc_intCast, integrableOn_univ] using hi

end LeanLab.ExceptionalSet.Decomp450b
