module

public import Mathlib
public import LeanLab.RamareSaouter2003.ZeroTerm594

/-!
P0099 pp. 15 and 16, Lemma 4, applied before display 13 on p. 19.
Ramare 2023 Lemma 1.1 supplies the corrected negative constant.
The single-scale formula, zero-series subtraction and logarithmic subtraction
are separate tasks. The final difference has no split height.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

@[expose] public section


namespace LeanLab.RamareSaouter2003.Decomp359d

open Real Chebyshev Smooth Thm4Assembly L3Zeta Decomp290c

/-- LEAF. P0099 p. 19, factorization of the zero contribution in display 13.
Only the two actual integrated zero series are subtracted here.
No Chebyshev function or explicit formula is part of this leaf. -/
theorem zero_series_difference (m : ℕ) (X u : ℝ) (hm : 2 ≤ m)
    (hX : 10 ^ 12 ≤ X) (hu : 0 < u) (hmu : (m : ℝ) * u ≤ 0.0001) :
    (∑' i : ZI, ∫ t in (0 : ℝ)..1,
      (((X * Real.exp u * (1 + m * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
        (i.1 : ℂ) * (fm m t : ℂ)).re -
    (∑' i : ZI, ∫ t in (0 : ℝ)..1,
      (((X * (1 + m * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
        (i.1 : ℂ) * (fm m t : ℂ)).re =
      (∑' i : ZI, zeroTerm m X u i).re := by
  classical
  have hδ : 0 < (m : ℝ) * u :=
    mul_pos (by exact_mod_cast (by omega : 0 < m)) hu
  have hXpos : 0 < X := by linarith
  have hX2 : 2 ≤ X := by linarith
  have hXE : 2 ≤ X * Real.exp u := by
    have he := Real.one_le_exp hu.le
    nlinarith
  have hrec : Summable (fun i : ZI => 1 / ‖(i.1 : ℂ) * ((i.1 : ℂ) + 1)‖) := by
    rw [summable_sigma_of_nonneg (fun _ => by positivity)]
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, LeanLab.PNTPort.ExplicitPsi1.hw,
      div_eq_mul_inv, one_mul] using LeanLab.PNTPort.ExplicitPsi1.summable_hw
  have hibp : ∀ {s : ℂ}, s ≠ -1 → ∀ {δ : ℝ}, 0 < δ → ∀ {g g' : ℝ → ℝ},
      (∀ t, HasDerivAt g (g' t) t) → Continuous g' → g 0 = 0 → g 1 = 0 →
      ∫ t in (0 : ℝ)..1, (((1 + δ * t : ℝ) : ℂ) ^ s) * (g t : ℂ) =
        -(1 / ((s + 1) * δ)) * ∫ t in (0 : ℝ)..1,
          (((1 + δ * t : ℝ) : ℂ) ^ (s + 1)) * (g' t : ℂ) := by
    intro s hs δ hδ g g' hg hg' h0 h1
    let U : ℝ → ℂ := fun t => ((1 + δ * t : ℝ) : ℂ) ^ (s + 1) / (s + 1) / (δ : ℂ)
    have hbase (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + δ * t := by
      nlinarith [ht.1]
    have hc (r : ℂ) : ContinuousOn (fun t : ℝ => ((1 + δ * t : ℝ) : ℂ) ^ r) (Set.Icc 0 1) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      exact (Complex.continuousAt_ofReal_cpow_const (1 + δ * t) r (Or.inr (hbase t ht).ne')).comp_of_eq (by fun_prop : ContinuousAt (fun x : ℝ => 1 + δ * x) t) rfl
    have hdu (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt U (((1 + δ * t : ℝ) : ℂ) ^ s) t := by
      have hi : HasDerivAt (fun x : ℝ => 1 + δ * x) δ t := by
        simpa using ((hasDerivAt_id t).const_mul δ).const_add 1
      have hd := ((hasDerivAt_ofReal_cpow_const' (hbase t ht).ne' hs).scomp t hi).div_const (δ : ℂ)
      have hd' : HasDerivAt U (δ • (((1 + δ * t : ℝ) : ℂ) ^ s) / (δ : ℂ)) t := by
        simpa only [U, Function.comp_apply] using hd
      convert hd' using 1
      change _ = (δ : ℂ) * _ / (δ : ℂ)
      field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']
    have hgcont : Continuous (fun t => (g t : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt)
    have hg'cont : Continuous (fun t => (g' t : ℂ)) := Complex.continuous_ofReal.comp hg'
    have hUcont : ContinuousOn U (Set.Icc 0 1) := fun t ht => (hdu t ht).continuousAt.continuousWithinAt
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t => (g t : ℂ)) (v := U)
      (u' := fun t => (g' t : ℂ)) (v' := fun t => ((1 + δ * t : ℝ) : ℂ) ^ s)
      hgcont.continuousOn
      (by simpa only [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hUcont)
      (fun t _ => (hg t).ofReal_comp)
      (fun t ht => hdu t ⟨by simpa using ht.1.le, by simpa using ht.2.le⟩)
      (hg'cont.intervalIntegrable _ _)
      ((hc s).intervalIntegrable_of_Icc (by norm_num))
    simp only [h0, h1, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hp
    calc
      (∫ t in (0 : ℝ)..1, ((1 + δ * t : ℝ) : ℂ) ^ s * (g t : ℂ)) =
          ∫ t in (0 : ℝ)..1, (g t : ℂ) * ((1 + δ * t : ℝ) : ℂ) ^ s := by
            congr 1; funext t; ring
      _ = -(∫ t in (0 : ℝ)..1, (g' t : ℂ) * U t) := hp
      _ = -(1 / ((s + 1) * δ)) * ∫ t in (0 : ℝ)..1,
          (((1 + δ * t : ℝ) : ℂ) ^ (s + 1)) * (g' t : ℂ) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        congr 1
        funext t
        dsimp [U]
        have hs1 : s + 1 ≠ 0 := by
          intro h
          apply hs
          linear_combination h
        field_simp [hs1, Complex.ofReal_ne_zero.mpr hδ.ne']
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) (fm m) := by
    unfold fm
    fun_prop
  have hnormshift : ∀ {ρ : ℂ}, 0 ≤ ρ.re → ρ.re ≤ 1 → ∀ {δ : ℝ}, 0 ≤ δ →
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ (k : ℕ),
      ‖((1 + δ * t : ℝ) : ℂ) ^ (ρ + k)‖ ≤ (1 + δ) ^ (k + 1) := by
    intro ρ h0 h1 δ hδ t ht k
    have hb : 1 ≤ 1 + δ * t := by nlinarith [ht.1]
    have hB : 1 + δ * t ≤ 1 + δ := by nlinarith [ht.2]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + δ * t)]
    simp only [Complex.add_re, Complex.natCast_re]
    calc
      (1 + δ * t) ^ (ρ.re + k) ≤ (1 + δ * t) ^ ((k + 1 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hb
        push_cast
        linarith
      _ = (1 + δ * t) ^ (k + 1) := Real.rpow_natCast _ _
      _ ≤ (1 + δ) ^ (k + 1) := pow_le_pow_left₀ (by linarith) hB _
  have hsingle_norm : ∀ (A δ : ℝ), 2 ≤ A → 0 < δ → ∀ i : ZI,
      ‖∫ t in (0 : ℝ)..1,
        (((A * (1 + δ * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
          (i.1 : ℂ) * (fm m t : ℂ)‖ ≤
        (A * ((1 + δ) ^ 2 / δ *
          ∫ t in (0 : ℝ)..1, |iteratedDeriv 1 (fm m) t|)) *
            (1 / ‖(i.1 : ℂ) * ((i.1 : ℂ) + 1)‖) := by
    intro A δ hA hδ i
    let ρ : ℂ := (i.1 : ℂ)
    have h0 : 0 ≤ ρ.re := (bZ_mem i).1
    have h1 : ρ.re ≤ 1 := (bZ_mem i).2
    have hs : ρ ≠ -1 := by
      intro hh
      rw [hh] at h0
      norm_num at h0
    have hd (t : ℝ) : HasDerivAt (fm m) (iteratedDeriv 1 (fm m) t) t := by
      rw [iteratedDeriv_one]
      exact ((hdiff.differentiable (by simp) t).hasDerivAt)
    have hdc : Continuous (iteratedDeriv 1 (fm m)) :=
      hdiff.continuous_iteratedDeriv 1 (by simp)
    have hb0 : fm m 0 = 0 := by
      unfold fm
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    have hb1 : fm m 1 = 0 := by
      unfold fm
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    have hb_step := hibp hs hδ hd hdc hb0 hb1
    have hI : ‖∫ t in (0 : ℝ)..1,
        (((1 + δ * t : ℝ) : ℂ) ^ (ρ + 1)) *
          ((iteratedDeriv 1 (fm m) t : ℝ) : ℂ)‖ ≤
        (1 + δ) ^ 2 * ∫ t in (0 : ℝ)..1, |iteratedDeriv 1 (fm m) t| := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · apply Filter.Eventually.of_forall
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa using (hnormshift h0 h1 hδ.le ⟨ht.1.le, ht.2⟩ 1)
      · exact (continuous_const.mul hdc.abs).intervalIntegrable 0 1
    have hfactor : (∫ t in (0 : ℝ)..1,
        (((A * (1 + δ * t) : ℝ) : ℂ) ^ ρ) / ρ * (fm m t : ℂ)) =
        ((A : ℂ) ^ ρ / ρ) *
          ∫ t in (0 : ℝ)..1, (((1 + δ * t : ℝ) : ℂ) ^ ρ) * (fm m t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hb : 0 ≤ 1 + δ * t := by nlinarith [ht.1]
      dsimp only
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith : 0 ≤ A) hb]
      ring
    have hApow : ‖(A : ℂ) ^ ρ‖ ≤ A := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < A)]
      calc _ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
        _ = A := Real.rpow_one A
    change ‖∫ t in (0 : ℝ)..1,
      (((A * (1 + δ * t) : ℝ) : ℂ) ^ ρ) / ρ * (fm m t : ℂ)‖ ≤ _
    rw [hfactor, hb_step, norm_mul, norm_mul, norm_div, norm_neg, norm_div, norm_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    calc
      _ ≤ (A / ‖ρ‖) * (1 / (‖ρ + 1‖ * δ) *
          ((1 + δ) ^ 2 * ∫ t in (0 : ℝ)..1, |iteratedDeriv 1 (fm m) t|)) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_right hApow (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left hI (by positivity)
        · positivity
        · positivity
      _ = _ := by
        simp only [norm_mul, div_eq_mul_inv, mul_inv_rev]
        ring
  have hsumm : ∀ (A δ : ℝ), 2 ≤ A → 0 < δ →
      Summable (fun i : ZI => ∫ t in (0 : ℝ)..1,
        (((A * (1 + δ * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
          (i.1 : ℂ) * (fm m t : ℂ)) := by
    intro A δ hA hδ
    exact Summable.of_norm_bounded
      (hrec.mul_left (A * ((1 + δ) ^ 2 / δ *
        ∫ t in (0 : ℝ)..1, |iteratedDeriv 1 (fm m) t|)))
      (hsingle_norm A δ hA hδ)
  have hsingle (i : ZI) :
      (∫ t in (0 : ℝ)..1,
        (((X * Real.exp u * (1 + m * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
          (i.1 : ℂ) * (fm m t : ℂ)) -
      (∫ t in (0 : ℝ)..1,
        (((X * (1 + m * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
          (i.1 : ℂ) * (fm m t : ℂ)) = zeroTerm m X u i := by
    have hδ0 : 0 ≤ (m : ℝ) * u := by positivity
    have hint (A : ℝ) (hA : 0 < A) : IntervalIntegrable (fun t : ℝ =>
        (((A * (1 + m * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ)) /
          (i.1 : ℂ) * (fm m t : ℂ)) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      apply ContinuousOn.mul
      · apply ContinuousOn.div_const
        intro t ht
        apply ContinuousAt.continuousWithinAt
        apply (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ?_)).comp_of_eq
          (by fun_prop : ContinuousAt (fun t : ℝ => A * (1 + m * u * t)) t) rfl
        have : 0 ≤ (m : ℝ) * u * t := mul_nonneg hδ0 ht.1
        positivity
      · exact (Complex.continuous_ofReal.comp (continuous_fm m)).continuousOn
    rw [← intervalIntegral.integral_sub (hint (X * Real.exp u) (by positivity)) (hint X hXpos)]
    unfold zeroTerm
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hb : 0 ≤ 1 + (m : ℝ) * u * t := by
      have hp : 0 ≤ (m : ℝ) * u * t := mul_nonneg hδ0 ht.1
      nlinarith
    have he : ((Real.exp u : ℝ) : ℂ) ^ (i.1 : ℂ) = Complex.exp (u * (i.1 : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    have htop : (((X * Real.exp u * (1 + (m : ℝ) * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ))
        = Complex.exp (u * (i.1 : ℂ)) *
            ((1 + (m : ℝ) * u * t : ℝ) : ℂ) ^ (i.1 : ℂ) *
              (X : ℂ) ^ (i.1 : ℂ) := by
      rw [show X * Real.exp u * (1 + (m : ℝ) * u * t) =
        Real.exp u * (1 + (m : ℝ) * u * t) * X by ring]
      rw [Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg
          (mul_nonneg (Real.exp_pos u).le hb) hXpos.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos u).le hb, he]
    have hbot : (((X * (1 + (m : ℝ) * u * t) : ℝ) : ℂ) ^ (i.1 : ℂ))
        = ((1 + (m : ℝ) * u * t : ℝ) : ℂ) ^ (i.1 : ℂ) *
            (X : ℂ) ^ (i.1 : ℂ) := by
      rw [show X * (1 + (m : ℝ) * u * t) =
        (1 + (m : ℝ) * u * t) * X by ring]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb hXpos.le]
    dsimp only
    rw [htop, hbot]
    ring
  have hts := hsumm (X * Real.exp u) (m * u) hXE hδ
  have hbs := hsumm X (m * u) hX2 hδ
  rw [← Complex.sub_re, ← hts.tsum_sub hbs]
  congr 1
  apply tsum_congr
  exact hsingle

/-- LEAF. P0099 p. 19 before display 13.
The corrected log 2pi constants cancel in the difference of integrals.
This leaf is solely an identity of real logarithmic integrals. -/
theorem log_integral_difference (m : ℕ) (X u : ℝ) (hm : 2 ≤ m)
    (hX : 10 ^ 12 ≤ X) (hu : 0 < u) (hmu : (m : ℝ) * u ≤ 0.0001) :
    (∫ t in (0 : ℝ)..1,
      (Real.log (2 * π) + (1 / 2) *
        Real.log (1 - 1 / (X * Real.exp u * (1 + m * u * t)) ^ 2)) * fm m t) -
    (∫ t in (0 : ℝ)..1,
      (Real.log (2 * π) + (1 / 2) *
        Real.log (1 - 1 / (X * (1 + m * u * t)) ^ 2)) * fm m t) =
    ∫ t in (0 : ℝ)..1,
      (1 / 2) * (Real.log (1 - 1 / (Real.exp u * ((1 + m * u * t) * X)) ^ 2) -
        Real.log (1 - 1 / ((1 + m * u * t) * X) ^ 2)) * fm m t := by
  have hδ : 0 ≤ (m : ℝ) * u := by positivity
  have hint (A : ℝ) (hA : 2 ≤ A) : IntervalIntegrable (fun t : ℝ =>
      (Real.log (2 * π) + (1 / 2) *
        Real.log (1 - 1 / (A * (1 + m * u * t)) ^ 2)) * fm m t)
      MeasureTheory.volume 0 1 := by
    have hZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 2 ≤ A * (1 + m * u * t) := by
      have hp : 0 ≤ (m : ℝ) * u * t := mul_nonneg hδ ht.1
      nlinarith
    have hZ0 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < A * (1 + m * u * t) := by
      linarith [hZ t ht]
    have harg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        0 < 1 - 1 / (A * (1 + m * u * t)) ^ 2 := by
      have hz := hZ t ht
      have hsq : 1 < (A * (1 + m * u * t)) ^ 2 := by nlinarith
      have hd := (div_lt_one (by positivity : 0 < (A * (1 + m * u * t)) ^ 2)).mpr hsq
      linarith
    have hc : ContinuousOn (fun t : ℝ => Real.log (1 - 1 / (A * (1 + m * u * t)) ^ 2))
        (Set.Icc 0 1) := by
      apply ContinuousOn.log
      · apply ContinuousOn.sub continuousOn_const
        exact ContinuousOn.div continuousOn_const (by fun_prop)
          (fun t ht => pow_ne_zero _ (hZ0 t ht).ne')
      · intro t ht
        exact (harg t ht).ne'
    exact ((continuousOn_const.add (hc.const_mul (1 / 2 : ℝ))).mul
      (continuous_fm m).continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hX2 : 2 ≤ X := by linarith
  have hXE : 2 ≤ X * Real.exp u := by
    have he := Real.one_le_exp hu.le
    nlinarith
  rw [← intervalIntegral.integral_sub (hint (X * Real.exp u) hXE) (hint X hX2)]
  apply intervalIntegral.integral_congr
  intro t _
  have hup : X * Real.exp u * (1 + m * u * t) =
      Real.exp u * ((1 + m * u * t) * X) := by ring
  have hbot : X * (1 + m * u * t) = (1 + m * u * t) * X := by ring
  dsimp only
  rw [hup, hbot]
  ring

end LeanLab.RamareSaouter2003.Decomp359d

