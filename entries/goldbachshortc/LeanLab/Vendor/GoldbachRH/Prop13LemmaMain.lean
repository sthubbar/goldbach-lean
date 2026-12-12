module

public import LeanLab.Vendor.GoldbachRH.Prop13ZeroSums

/-!
# Lemma 11 (the main zero sum)

`lemmaMain_of`: Lemma 11 from an explicit zero count, the absence of zeros below height 14, and
the Mellin moments of `(sin s/s)²`. RH is not used.

## Provenance

Vendored from `lean/GoldbachRH/Prop13LemmaMain.lean` of
https://github.com/anser-software/goldbach-numbers-in-short-intervals, commit
471d1c374c326bb26730940269cca3677e5c0817, Zenodo doi:10.5281/zenodo.24441477.
Copyright (c) 2026 Anton Vynohradov. MIT License; the licence text is in
`THIRD_PARTY/GoldbachRH-LICENSE` of this entry.
The proof of the script T row of Proposition 13 from cited results, the `Prop13*`
files, is by Avinash Bhojanapalli, pull request 2 of that repository.
Changes made in this copy are listed in `PORTING.md`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

open Real

namespace GoldbachRH.Prop13

open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

section
open MeasureTheory Set

/-- **Summation by parts against a counting function**, as an upper bound.
`g i ∈ (a, T]` are points with weights `μ i`, `N₀` is a smooth model of the counting function
`t ↦ Σ_{g i ≤ t} μ i`, and `q` bounds the difference. -/
theorem abel_count {ι : Type*} (s : Finset ι) (μ g : ι → ℝ) {a T : ℝ} (haT : a ≤ T)
    (hg : ∀ i ∈ s, a < g i ∧ g i ≤ T)
    {f f' N0 N0' q : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a T, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a T))
    (hN0 : ∀ t ∈ Icc a T, HasDerivAt N0 (N0' t) t) (hN0' : ContinuousOn N0' (Icc a T))
    (hq : ContinuousOn q (Icc a T))
    (hQ : ∀ t ∈ Icc a T, |(∑ i ∈ s, if g i ≤ t then μ i else 0) - N0 t| ≤ q t) :
    ∑ i ∈ s, μ i * f (g i) ≤ q T * |f T| + N0 a * f a
      + (∫ t in a..T, N0' t * f t) + ∫ t in a..T, q t * |f' t| := by
  have hu : uIcc a T = Icc a T := uIcc_of_le haT
  have hf'i : IntervalIntegrable f' volume a T := (hu ▸ hf').intervalIntegrable
  have hN0'i : IntervalIntegrable N0' volume a T := (hu ▸ hN0').intervalIntegrable
  have hN0c : ContinuousOn N0 (Icc a T) := HasDerivAt.continuousOn hN0
  set N : ℝ → ℝ := fun t => ∑ i ∈ s, if g i ≤ t then μ i else 0 with hN
  have h1 : ∀ i ∈ s, ∫ t in a..T, (Ici (g i)).indicator f' t = f T - f (g i) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hg i hi
    rw [intervalIntegral.integral_of_le haT, setIntegral_indicator measurableSet_Ici]
    have e : Ioc a T ∩ Ici (g i) = Icc (g i) T := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨lt_of_lt_of_le h1 h.1, h.2⟩, h.1⟩
    rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [uIcc_of_le h2] at hx
      exact hf x ⟨h1.le.trans hx.1, hx.2⟩
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le h2]
      exact hf'.mono (Icc_subset_Icc h1.le le_rfl)
  have hind : ∀ i ∈ s, IntervalIntegrable (fun t => μ i * (Ici (g i)).indicator f' t)
      volume a T := fun i _ =>
    IntervalIntegrable.const_mul
      ⟨hf'i.1.indicator measurableSet_Ici, hf'i.2.indicator measurableSet_Ici⟩ _
  have hNf : (fun t => N t * f' t) = fun t => ∑ i ∈ s, μ i * (Ici (g i)).indicator f' t := by
    funext t
    simp only [hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g i ≤ t
    · simp [indicator, h]
    · simp [indicator, h]
  have hNfi : IntervalIntegrable (fun t => N t * f' t) volume a T := by
    rw [hNf]
    have := IntervalIntegrable.sum s hind
    refine this.congr ?_
    intro t; simp [Finset.sum_apply]
  have h2 : ∫ t in a..T, N t * f' t = ∑ i ∈ s, μ i * (f T - f (g i)) := by
    rw [hNf, intervalIntegral.integral_finsetSum hind]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [intervalIntegral.integral_const_mul, h1 i hi]
  have hNT : N T = ∑ i ∈ s, μ i := by
    simp only [hN]
    exact Finset.sum_congr rfl fun i hi => by simp [(hg i hi).2]
  have hsum : ∑ i ∈ s, μ i * f (g i) = N T * f T - ∫ t in a..T, N t * f' t := by
    rw [h2, hNT, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hibp : ∫ t in a..T, N0 t * f' t = N0 T * f T - N0 a * f a - ∫ t in a..T, N0' t * f t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx => hN0 x (hu ▸ hx))
      (fun x hx => hf x (hu ▸ hx)) hN0'i hf'i
  have hN0fi : IntervalIntegrable (fun t => N0 t * f' t) volume a T :=
    (hu ▸ hN0c.mul hf').intervalIntegrable
  have hsplit : ∫ t in a..T, N t * f' t
      = (∫ t in a..T, N0 t * f' t) + ∫ t in a..T, (N t - N0 t) * f' t := by
    rw [← intervalIntegral.integral_add hN0fi (by
      have := hNfi.sub hN0fi
      refine this.congr ?_
      intro t; simp [sub_mul])]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hqi : IntervalIntegrable (fun t => q t * |f' t|) volume a T :=
    (hu ▸ hq.mul hf'.abs).intervalIntegrable
  have herr : |∫ t in a..T, (N t - N0 t) * f' t| ≤ ∫ t in a..T, q t * |f' t| := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) haT
      (f := fun t => (N t - N0 t) * f' t) (g := fun t => q t * |f' t|)
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hQ t (Ioc_subset_Icc_self ht)) (abs_nonneg _)) hqi
    simpa [Real.norm_eq_abs] using this
  have hTb : (N T - N0 T) * f T ≤ q T * |f T| := by
    calc (N T - N0 T) * f T ≤ |(N T - N0 T) * f T| := le_abs_self _
      _ = |N T - N0 T| * |f T| := abs_mul _ _
      _ ≤ q T * |f T| := mul_le_mul_of_nonneg_right (hQ T ⟨haT, le_rfl⟩) (abs_nonneg _)
  have := (abs_le.1 herr).1
  rw [hsum, hsplit, hibp]
  linarith

/-! ## Bounds for `f` and `f'` -/

lemma log_div_two_pi_nonneg {t : ℝ} (ht : 14 ≤ t) : 0 ≤ log (t / (2 * π)) := by
  apply log_nonneg
  rw [le_div_iff₀ (by positivity)]
  linarith [pi_lt_d2]

lemma log_div_two_pi_le {t : ℝ} (ht : 14 ≤ t) : log (t / (2 * π)) ≤ log t := by
  apply log_le_log (by positivity)
  apply div_le_self (by linarith)
  linarith [pi_gt_three]

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
include hδ hδ1

lemma fR_nonneg {t : ℝ} (ht : 14 ≤ t) : 0 ≤ fR δ t :=
  mul_nonneg (cR_nonneg hδ t) (log_div_two_pi_nonneg ht)

lemma fR_le {t : ℝ} (ht : 14 ≤ t) : fR δ t ≤ 4.1 / t ^ 2 * log t := by
  have ht0 : 0 < t := by linarith
  have hb := bb_le hδ
  have hb1 := one_le_bb hδ
  have h1 : cR δ t ≤ 4.1 / t ^ 2 := by
    refine (cR_le_inv hδ ht0).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hl0 := log_div_two_pi_nonneg ht
  have hl1 := log_div_two_pi_le ht
  unfold fR
  exact mul_le_mul h1 hl1 hl0 (by positivity)

lemma fR_fourteen : fR δ 14 ≤ 1.3 * (δ ^ 2 * (1 + δ)) := by
  have h1 := cR_le hδ 14
  have h2 : log (14 / (2 * π)) ≤ 1.3 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 14 / (2 * π) by positivity)
    have h3 : (14 : ℝ) / (2 * π) ≤ 2.3 := by
      rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_d2]
    linarith
  have h0 := log_div_two_pi_nonneg (le_refl (14 : ℝ))
  unfold fR
  have := mul_le_mul h1 h2 h0 (by positivity : (0 : ℝ) ≤ δ ^ 2 * (1 + δ))
  linarith

/-- Range A: `14 ≤ t ≤ 1/ℓ`. -/
theorem fR'_boundA {t : ℝ} (ht : 14 ≤ t) (htl : t * ell δ ≤ 1) :
    |fR' δ t| ≤ (1 + δ) * δ ^ 2 * (2 * log t + 1) / t := by
  have ht0 : 0 < t := by linarith
  have hℓ0 := ell_pos hδ
  have hℓδ := ell_le hδ
  have hb1 := one_le_bb hδ
  have hbu := bb_le hδ
  have hb0 : 0 < bb δ := by linarith
  set d : ℝ := 1 / 4 + t ^ 2 with hd
  have hd0 : 0 < d := by positivity
  have hdt : t ^ 2 ≤ d := by rw [hd]; linarith
  set θ : ℝ := t * ell δ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set M : ℝ := 2 * ((1 + δ) * δ ^ 2) / t with hM
  have hc0 := cR_nonneg hδ t
  have hc1 := cR_le hδ t
  -- the two parts of the derivative
  set P : ℝ := 2 * bb δ * ell δ * sin θ / d with hP
  set Q : ℝ := cR δ t * (2 * t / d) with hQ
  have hsplit : cR' δ t = P - Q := by
    rw [hP, hQ]; unfold cR' cR; rw [← hd, ← hθ]; field_simp
  have hsin0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_gt_three])
  have hsin1 : sin θ ≤ θ := sin_le hθ0
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hℓ2 : ell δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hℓ0.le hℓδ 2
  have hPle : P ≤ M := by
    have h1 : P ≤ 2 * bb δ * ell δ * θ / t ^ 2 := by
      rw [hP]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsin1 (by positivity)) (by positivity) hdt
    have h2 : 2 * bb δ * ell δ * θ / t ^ 2 = 2 * (bb δ * ell δ ^ 2) / t := by
      rw [hθ]; field_simp
    have h3 : bb δ * ell δ ^ 2 ≤ (1 + δ) * δ ^ 2 :=
      mul_le_mul (by linarith) hℓ2 (by positivity) (by linarith)
    rw [h2] at h1
    refine h1.trans ?_
    rw [hM]
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQle : Q ≤ M := by
    have h1 : 2 * t / d ≤ 2 / t := by
      rw [div_le_div_iff₀ hd0 ht0]; nlinarith
    have h2 : Q ≤ δ ^ 2 * (1 + δ) * (2 / t) := by
      rw [hQ]; exact mul_le_mul hc1 h1 (by positivity) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hM]; ring
  have hcabs : |cR' δ t| ≤ M := by
    rw [hsplit, abs_le]; constructor <;> linarith
  have hm0 := log_div_two_pi_nonneg ht
  have hm1 := log_div_two_pi_le ht
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 : |cR' δ t * log (t / (2 * π))| ≤ M * log t := by
    rw [abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul hcabs hm1 hm0 hM0
  have h2 : |cR δ t / t| ≤ δ ^ 2 * (1 + δ) / t := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hc1 ht0.le
  unfold fR'
  refine (abs_add_le _ _).trans ?_
  have e : (1 + δ) * δ ^ 2 * (2 * log t + 1) / t = M * log t + δ ^ 2 * (1 + δ) / t := by
    rw [hM]; ring
  rw [e]; linarith

/-- Valid for all `t ≥ 14`; used on the range `t ≥ 1/ℓ`. -/
theorem fR'_boundB {t : ℝ} (ht : 14 ≤ t) :
    |fR' δ t| ≤ (2.01 * ell δ / t ^ 2 + 10 / t ^ 3) * (log t + 1) := by
  have ht0 : 0 < t := by linarith
  have hℓ0 := ell_pos hδ
  have hb1 := one_le_bb hδ
  have hbu := bb_le hδ
  have hb0 : 0 < bb δ := by linarith
  set d : ℝ := 1 / 4 + t ^ 2 with hd
  have hd0 : 0 < d := by positivity
  have hdt : t ^ 2 ≤ d := by rw [hd]; linarith
  set θ : ℝ := t * ell δ with hθ
  set P : ℝ := 2 * bb δ * ell δ * sin θ / d with hP
  set Q : ℝ := num δ t * (2 * t) / d ^ 2 with hQ
  have hsplit : cR' δ t = P - Q := by
    rw [hP, hQ]; unfold cR'; rw [← hd, ← hθ]; field_simp
  have hn0 := num_nonneg hδ t
  have hn1 := num_le hδ t
  have hb2 : (1 + bb δ) ^ 2 ≤ 4.03 := by nlinarith
  have hPabs : |P| ≤ 2.01 * ell δ / t ^ 2 := by
    rw [hP, abs_div, abs_of_pos hd0]
    have h1 : |2 * bb δ * ell δ * sin θ| ≤ 2.01 * ell δ := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * bb δ * ell δ)]
      have := abs_sin_le_one θ
      have h2 : 2 * bb δ * ell δ ≤ 2.01 * ell δ :=
        mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
      calc 2 * bb δ * ell δ * |sin θ| ≤ 2 * bb δ * ell δ * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ 2.01 * ell δ := by linarith
    exact div_le_div₀ (by positivity) h1 (by positivity) hdt
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQle : Q ≤ 8.06 / t ^ 3 := by
    have h1 : Q ≤ 4.03 * (2 * t) / (t ^ 2) ^ 2 := by
      rw [hQ]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hn1.trans hb2) (by positivity)) (by positivity)
        (pow_le_pow_left₀ (by positivity) hdt 2)
    refine h1.trans (le_of_eq ?_)
    field_simp; ring
  have hcabs : |cR' δ t| ≤ 2.01 * ell δ / t ^ 2 + 8.06 / t ^ 3 := by
    rw [hsplit]
    calc |P - Q| ≤ |P| + |Q| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hQ0]; linarith
  have hm0 := log_div_two_pi_nonneg ht
  have hm1 := log_div_two_pi_le ht
  have hlog0 : 0 ≤ log t := hm0.trans hm1
  have h1 : |cR' δ t * log (t / (2 * π))| ≤ (2.01 * ell δ / t ^ 2 + 8.06 / t ^ 3) * log t := by
    rw [abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul hcabs hm1 hm0 (by positivity)
  have h2 : |cR δ t / t| ≤ 4.03 / t ^ 3 := by
    rw [abs_of_nonneg (div_nonneg (cR_nonneg hδ t) ht0.le)]
    have := (cR_le_inv hδ ht0).trans (div_le_div_of_nonneg_right hb2 (by positivity))
    calc cR δ t / t ≤ 4.03 / t ^ 2 / t := div_le_div_of_nonneg_right this ht0.le
      _ = 4.03 / t ^ 3 := by field_simp
  unfold fR'
  refine (abs_add_le _ _).trans ?_
  have hA : 0 ≤ 2.01 * ell δ / t ^ 2 := by positivity
  have hB : (0 : ℝ) ≤ 1 / t ^ 3 := by positivity
  have e1 : (8.06 : ℝ) / t ^ 3 = 8.06 * (1 / t ^ 3) := by ring
  have e2 : (4.03 : ℝ) / t ^ 3 = 4.03 * (1 / t ^ 3) := by ring
  have e3 : (10 : ℝ) / t ^ 3 = 10 * (1 / t ^ 3) := by ring
  rw [e1] at h1; rw [e2] at h2; rw [e3]
  nlinarith [mul_nonneg hB hlog0, mul_nonneg hA hlog0]
end

/-! ## Integrals of the bounding functions -/

/-- `∫_a^b φ ≤ G(b) - G(a)` when `φ ≤ G'`. -/
lemma integral_le_of_antideriv {a b : ℝ} (hab : a ≤ b) {φ G G' : ℝ → ℝ}
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (G' x) x) (hφ : ContinuousOn φ (Icc a b))
    (h : ∀ x ∈ Icc a b, φ x ≤ G' x) : ∫ y in a..b, φ y ≤ G b - G a :=
  intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab (HasDerivAt.continuousOn hG)
    (fun x hx => (hG x (Ioo_subset_Icc_self hx)).hasDerivWithinAt) hφ.integrableOn_Icc
    (fun x hx => h x (Ioo_subset_Icc_self hx))

lemma continuousOn_log_Icc {a b : ℝ} (ha : 0 < a) : ContinuousOn log (Icc a b) :=
  continuousOn_log.mono fun _ ht => (ha.trans_le ht.1).ne'

/-- The bound `2(log t + 4)` for the two-sided remainder in the zero count. -/
noncomputable def qq (t : ℝ) : ℝ := 2 * (log t + 4)

lemma continuousOn_qq {a b : ℝ} (ha : 0 < a) : ContinuousOn qq (Icc a b) :=
  ((continuousOn_log_Icc ha).add continuousOn_const).const_mul 2

lemma log_fourteen_le : log (14 : ℝ) ≤ 2.648 := by
  have h1 : log (14 : ℝ) = 4 * log 2 + log (7 / 8) := by
    rw [show (14 : ℝ) = 2 ^ 4 * (7 / 8) by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow]; push_cast; ring
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
  have := log_two_lt_d9
  linarith

lemma hasDerivAt_GA (C : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => C * (2 / 3 * log y ^ 3 + 9 / 2 * log y ^ 2 + 4 * log y))
      (C * (2 * log t ^ 2 + 9 * log t + 4) / t) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h := ((((hl.pow 3).const_mul (2 / 3 : ℝ)).add ((hl.pow 2).const_mul (9 / 2 : ℝ))).add
    (hl.const_mul (4 : ℝ))).const_mul C
  convert h using 1
  field_simp
  ring

lemma hasDerivAt_log_sq {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => log y ^ 2) (2 * log t * t⁻¹) t := by
  have h := (Real.hasDerivAt_log ht.ne').pow 2
  exact h.congr_deriv (by norm_num)

lemma hasDerivAt_GB (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => -2 * (c * ((log y ^ 2 + 7 * log y + 11) / y)
        + 10 * ((log y ^ 2 / 2 + 3 * log y + 3.5) / y ^ 2)))
      (2 * (log t + 4) * ((c / t ^ 2 + 10 / t ^ 3) * (log t + 1))) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hL2 := hasDerivAt_log_sq ht
  have hN1 : HasDerivAt (fun y : ℝ => log y ^ 2 + 7 * log y + 11)
      (2 * log t * t⁻¹ + 7 * t⁻¹) t := (hL2.add (hl.const_mul 7)).add_const 11
  have hD1 : HasDerivAt (fun y : ℝ => (log y ^ 2 + 7 * log y + 11) / y)
      (((2 * log t * t⁻¹ + 7 * t⁻¹) * t - (log t ^ 2 + 7 * log t + 11) * 1) / t ^ 2) t :=
    hN1.div (hasDerivAt_id' t) ht.ne'
  have hN2 : HasDerivAt (fun y : ℝ => log y ^ 2 / 2 + 3 * log y + 3.5)
      (2 * log t * t⁻¹ / 2 + 3 * t⁻¹) t := ((hL2.div_const 2).add (hl.const_mul 3)).add_const 3.5
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hD2 : HasDerivAt (fun y : ℝ => (log y ^ 2 / 2 + 3 * log y + 3.5) / y ^ 2)
      (((2 * log t * t⁻¹ / 2 + 3 * t⁻¹) * t ^ 2
        - (log t ^ 2 / 2 + 3 * log t + 3.5) * (2 * t)) / (t ^ 2) ^ 2) t :=
    hN2.div hp (pow_ne_zero 2 ht.ne')
  have h := ((hD1.const_mul c).add (hD2.const_mul 10)).const_mul (-2 : ℝ)
  refine h.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_G2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => -((log y ^ 2 + 2 * log y + 2) / y)) (log t ^ 2 / t ^ 2) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hL2 := hasDerivAt_log_sq ht
  have hN1 : HasDerivAt (fun y : ℝ => log y ^ 2 + 2 * log y + 2)
      (2 * log t * t⁻¹ + 2 * t⁻¹) t := (hL2.add (hl.const_mul 2)).add_const 2
  have hD1 : HasDerivAt (fun y : ℝ => (log y ^ 2 + 2 * log y + 2) / y)
      (((2 * log t * t⁻¹ + 2 * t⁻¹) * t - (log t ^ 2 + 2 * log t + 2) * 1) / t ^ 2) t :=
    hN1.div (hasDerivAt_id' t) ht.ne'
  refine hD1.neg.congr_deriv ?_
  field_simp
  ring

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
include hδ hδ1

lemma continuousOn_q_absf' {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => qq t * |fR' δ t|) (Icc a b) :=
  (continuousOn_qq ha).mul (continuousOn_fR' hδ ha).abs

/-- The error integral on `[14, u]`, `u ≤ 1/ℓ`. -/
theorem intA {u : ℝ} (hu : 14 ≤ u) (hul : u * ell δ ≤ 1) :
    ∫ t in (14 : ℝ)..u, qq t * |fR' δ t|
      ≤ 2 * ((1 + δ) * δ ^ 2) * (2 / 3 * log u ^ 3 + 9 / 2 * log u ^ 2 + 4 * log u) := by
  have hℓ0 := ell_pos hδ
  have h := integral_le_of_antideriv hu
    (G := fun y => 2 * ((1 + δ) * δ ^ 2) * (2 / 3 * log y ^ 3 + 9 / 2 * log y ^ 2 + 4 * log y))
    (fun x hx => hasDerivAt_GA _ (by linarith [hx.1])) (continuousOn_q_absf' hδ hδ1 (by norm_num))
    (fun t ht => by
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : 0 ≤ log t := log_nonneg (by linarith [ht.1])
      have hb := fR'_boundA hδ hδ1 ht.1
        ((mul_le_mul_of_nonneg_right ht.2 hℓ0.le).trans hul)
      have hq : 0 ≤ qq t := by unfold qq; linarith
      calc qq t * |fR' δ t| ≤ qq t * ((1 + δ) * δ ^ 2 * (2 * log t + 1) / t) :=
            mul_le_mul_of_nonneg_left hb hq
        _ = 2 * ((1 + δ) * δ ^ 2) * (2 * log t ^ 2 + 9 * log t + 4) / t := by
            unfold qq; ring)
  have h14 : 0 ≤ log (14 : ℝ) := log_nonneg (by norm_num)
  have hG14 : 0 ≤ 2 * ((1 + δ) * δ ^ 2) *
      (2 / 3 * log (14 : ℝ) ^ 3 + 9 / 2 * log (14 : ℝ) ^ 2 + 4 * log (14 : ℝ)) := by positivity
  linarith

/-- The error integral on `[u, T]`. -/
theorem intB {u T : ℝ} (hu : 14 ≤ u) (huT : u ≤ T) :
    ∫ t in u..T, qq t * |fR' δ t|
      ≤ 2 * (2.01 * ell δ * ((log u ^ 2 + 7 * log u + 11) / u)
        + 10 * ((log u ^ 2 / 2 + 3 * log u + 3.5) / u ^ 2)) := by
  have hℓ0 := ell_pos hδ
  have hu0 : (0 : ℝ) < u := by linarith
  have h := integral_le_of_antideriv huT
    (G := fun y => -2 * (2.01 * ell δ * ((log y ^ 2 + 7 * log y + 11) / y)
        + 10 * ((log y ^ 2 / 2 + 3 * log y + 3.5) / y ^ 2)))
    (fun x hx => hasDerivAt_GB _ (by linarith [hx.1])) (continuousOn_q_absf' hδ hδ1 hu0)
    (fun t ht => by
      have hlog : 0 ≤ log t := log_nonneg (by linarith [ht.1])
      have hb := fR'_boundB hδ hδ1 (hu.trans ht.1)
      have hq : 0 ≤ qq t := by unfold qq; linarith
      calc qq t * |fR' δ t|
          ≤ qq t * ((2.01 * ell δ / t ^ 2 + 10 / t ^ 3) * (log t + 1)) :=
            mul_le_mul_of_nonneg_left hb hq
        _ = _ := by unfold qq; rfl)
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 ≤ log T := log_nonneg (by linarith)
  have hGT : 0 ≤ 2.01 * ell δ * ((log T ^ 2 + 7 * log T + 11) / T)
      + 10 * ((log T ^ 2 / 2 + 3 * log T + 3.5) / T ^ 2) := by positivity
  linarith

/-- `∫_14^T log² t / t² dt ≤ 1.0221`. -/
theorem int_log_sq {T : ℝ} (hT : 14 ≤ T) :
    ∫ t in (14 : ℝ)..T, log t ^ 2 / t ^ 2 ≤ 1.0221 := by
  have h := integral_le_of_antideriv hT (φ := fun t => log t ^ 2 / t ^ 2)
    (G := fun y => -((log y ^ 2 + 2 * log y + 2) / y))
    (fun x hx => hasDerivAt_G2 (by linarith [hx.1]))
    (ContinuousOn.div ((continuousOn_log_Icc (by norm_num)).pow 2)
      (continuous_pow 2).continuousOn fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
    (fun t _ => le_rfl)
  have hT0 : (0 : ℝ) < T := by linarith
  have hlogT : 0 ≤ log T := log_nonneg (by linarith)
  have hGT : 0 ≤ (log T ^ 2 + 2 * log T + 2) / T := by positivity
  have h14 := log_fourteen_le
  have h140 : 0 ≤ log (14 : ℝ) := log_nonneg (by norm_num)
  have hK : (log (14 : ℝ) ^ 2 + 2 * log 14 + 2) / 14 ≤ 1.0221 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith
end

/-! ## The main integral -/

/-- **Cited constants** (the Mellin moments of `(sin s / s)²`):
`(2/π) ∫₀^∞ (sin s/s)² (c + log s)² ds = c² + 2a₁c + a₂` for every real `c`, with
`a₁ = 1 - γ - log 2` and `a₂ = a₁² + 1 + π²/12`. Equivalently the three integrals of
`(sin s/s)² logᵏ s`, `k = 0, 1, 2`, are `π/2`, `(π/2)a₁`, `(π/2)a₂`. -/
def SincLogMoments : Prop :=
  ∀ c : ℝ, IntegrableOn (fun s : ℝ => (sin s / s) ^ 2 * (c + log s) ^ 2) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (sin s / s) ^ 2 * (c + log s) ^ 2
      = π / 2 * (c ^ 2 + 2 * a1 * c + (a1 ^ 2 + 1 + π ^ 2 / 12))

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
include hδ hδ1

/-- The oscillatory part of the main integral. -/
theorem int_sin_part (hMom : SincLogMoments) {T : ℝ} (hT : 14 ≤ T) :
    ∫ t in (14 : ℝ)..T, sin (ell δ / 2 * t) ^ 2 * log (t / (2 * π)) ^ 2 / t ^ 2
      ≤ ell δ / 2 * (π / 2 * (log (1 / (π * ell δ)) ^ 2 + 2 * a1 * log (1 / (π * ell δ))
          + (a1 ^ 2 + 1 + π ^ 2 / 12))) := by
  have hℓ0 := ell_pos hδ
  set k : ℝ := ell δ / 2 with hk
  have hk0 : 0 < k := by positivity
  set c0 : ℝ := log (1 / (π * ell δ)) with hc0
  set g : ℝ → ℝ := fun s => (sin s / s) ^ 2 * (c0 + log s) ^ 2 with hg
  obtain ⟨hint, hval⟩ := hMom c0
  have heq : ∀ t : ℝ, 0 < t →
      sin (k * t) ^ 2 * log (t / (2 * π)) ^ 2 / t ^ 2 = k ^ 2 * g (k * t) := by
    intro t ht
    have e1 : c0 + log (k * t) = log (t / (2 * π)) := by
      rw [hc0, hk, log_mul (by positivity) ht.ne', one_div, log_inv,
        log_mul pi_pos.ne' hℓ0.ne', log_div hℓ0.ne' (by norm_num),
        log_div ht.ne' (by positivity), log_mul (by norm_num) pi_pos.ne']
      ring
    simp only [hg]
    rw [e1]
    field_simp
  have hgint : IntegrableOn (fun t => g (k * t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff g 0 hk0, mul_zero]; exact hint
  have hgval : ∫ t in Ioi (0 : ℝ), g (k * t)
      = k⁻¹ * (π / 2 * (c0 ^ 2 + 2 * a1 * c0 + (a1 ^ 2 + 1 + π ^ 2 / 12))) := by
    rw [integral_comp_mul_left_Ioi g 0 hk0, mul_zero, smul_eq_mul, hval]
  rw [intervalIntegral.integral_of_le hT]
  calc ∫ t in Ioc (14 : ℝ) T, sin (k * t) ^ 2 * log (t / (2 * π)) ^ 2 / t ^ 2
      = ∫ t in Ioc (14 : ℝ) T, k ^ 2 * g (k * t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => heq t (by linarith [ht.1])
    _ ≤ ∫ t in Ioi (0 : ℝ), k ^ 2 * g (k * t) := by
        refine setIntegral_mono_set (hgint.const_mul _) ?_ ?_
        · exact Filter.Eventually.of_forall fun t => by
            simp only [hg, Pi.zero_apply]; positivity
        · exact Filter.Eventually.of_forall fun t (ht : t ∈ Ioc (14 : ℝ) T) =>
            (show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    _ = k ^ 2 * (k⁻¹ * (π / 2 * (c0 ^ 2 + 2 * a1 * c0 + (a1 ^ 2 + 1 + π ^ 2 / 12)))) := by
        rw [integral_const_mul, hgval]
    _ = _ := by field_simp

set_option maxHeartbeats 1600000 in
/-- The main integral `∫_14^T N₀'(t) f(t) dt`. -/
theorem mainInt (hMom : SincLogMoments) {T : ℝ} (hT : 14 ≤ T) :
    ∫ t in (14 : ℝ)..T, log (t / (2 * π)) / π * fR δ t
      ≤ bb δ * ell δ * (log (1 / (π * ell δ)) ^ 2 + 2 * a1 * log (1 / (π * ell δ))
          + (a1 ^ 2 + 1 + π ^ 2 / 12)) + 0.0814 * δ ^ 2 := by
  have hℓ0 := ell_pos hδ
  have hb1 := one_le_bb hδ
  have hbu := bb_le hδ
  have hb0 : 0 < bb δ := by linarith
  set h1 : ℝ → ℝ := fun t => sin (ell δ / 2 * t) ^ 2 * log (t / (2 * π)) ^ 2 / t ^ 2 with hh1
  set h2 : ℝ → ℝ := fun t => log t ^ 2 / t ^ 2 with hh2
  have hlogc : ContinuousOn (fun t : ℝ => log (t / (2 * π))) (Icc 14 T) :=
    ContinuousOn.log (continuous_id.div_const _).continuousOn fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      positivity
  have hpw : ∀ t ∈ Icc (14 : ℝ) T, t ^ 2 ≠ 0 := fun t ht => pow_ne_zero 2 (by linarith [ht.1])
  have hc1 : ContinuousOn h1 (Icc 14 T) :=
    ContinuousOn.div (ContinuousOn.mul
      (((continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn)
      (hlogc.pow 2)) (continuous_pow 2).continuousOn hpw
  have hc2 : ContinuousOn h2 (Icc 14 T) :=
    ContinuousOn.div ((continuousOn_log_Icc (by norm_num)).pow 2)
      (continuous_pow 2).continuousOn hpw
  have hu : uIcc (14 : ℝ) T = Icc 14 T := uIcc_of_le hT
  have hi1 : IntervalIntegrable h1 volume 14 T := (hu ▸ hc1).intervalIntegrable
  have hi2 : IntervalIntegrable h2 volume 14 T := (hu ▸ hc2).intervalIntegrable
  have hc0 : ContinuousOn (fun t => log (t / (2 * π)) / π * fR δ t) (Icc 14 T) := by
    unfold fR
    exact (hlogc.div_const π).mul ((continuous_cR hδ).continuousOn.mul hlogc)
  have hpt : ∀ t ∈ Icc (14 : ℝ) T, log (t / (2 * π)) / π * fR δ t
      ≤ 4 * bb δ / π * h1 t + (bb δ - 1) ^ 2 / π * h2 t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    have hm0 := log_div_two_pi_nonneg ht.1
    have hm1 := log_div_two_pi_le ht.1
    have hm2 : log (t / (2 * π)) ^ 2 ≤ log t ^ 2 := pow_le_pow_left₀ hm0 hm1 2
    have hnum : num δ t = (bb δ - 1) ^ 2 + 4 * bb δ * sin (ell δ / 2 * t) ^ 2 := by
      unfold num
      rw [show t * ell δ = 2 * (ell δ / 2 * t) by ring, cos_two_mul]
      nlinarith [sin_sq_add_cos_sq (ell δ / 2 * t)]
    have hcle : cR δ t ≤ num δ t / t ^ 2 := by
      unfold cR
      exact div_le_div_of_nonneg_left (num_nonneg hδ t) (by positivity) (by linarith)
    have hsq0 : 0 ≤ log (t / (2 * π)) ^ 2 := sq_nonneg _
    have e : log (t / (2 * π)) / π * fR δ t = cR δ t * (log (t / (2 * π)) ^ 2 / π) := by
      unfold fR; ring
    rw [e]
    calc cR δ t * (log (t / (2 * π)) ^ 2 / π)
        ≤ num δ t / t ^ 2 * (log (t / (2 * π)) ^ 2 / π) :=
          mul_le_mul_of_nonneg_right hcle (by positivity)
      _ = 4 * bb δ / π * h1 t
          + (bb δ - 1) ^ 2 / π * (log (t / (2 * π)) ^ 2 / t ^ 2) := by
          rw [hnum]; simp only [hh1]; field_simp; ring
      _ ≤ 4 * bb δ / π * h1 t + (bb δ - 1) ^ 2 / π * h2 t := by
          have : log (t / (2 * π)) ^ 2 / t ^ 2 ≤ h2 t := by
            simp only [hh2]; exact div_le_div_of_nonneg_right hm2 (by positivity)
          have hcoef : 0 ≤ (bb δ - 1) ^ 2 / π := by positivity
          linarith [mul_le_mul_of_nonneg_left this hcoef]
  have hmono := intervalIntegral.integral_mono_on hT ((hu ▸ hc0).intervalIntegrable)
    ((hi1.const_mul _).add (hi2.const_mul _)) hpt
  rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hs := int_sin_part hδ hδ1 hMom hT
  have hl := int_log_sq hδ hδ1 hT
  have hb2 : (bb δ - 1) ^ 2 ≤ δ ^ 2 / 4 := by
    have := pow_le_pow_left₀ (show (0 : ℝ) ≤ bb δ - 1 by linarith)
      (show bb δ - 1 ≤ δ / 2 by linarith) 2
    linarith [this]
  have hA : 4 * bb δ / π * (∫ t in (14 : ℝ)..T, h1 t)
      ≤ 4 * bb δ / π * (ell δ / 2 * (π / 2 * (log (1 / (π * ell δ)) ^ 2
          + 2 * a1 * log (1 / (π * ell δ)) + (a1 ^ 2 + 1 + π ^ 2 / 12)))) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hAe : 4 * bb δ / π * (ell δ / 2 * (π / 2 * (log (1 / (π * ell δ)) ^ 2
          + 2 * a1 * log (1 / (π * ell δ)) + (a1 ^ 2 + 1 + π ^ 2 / 12))))
      = bb δ * ell δ * (log (1 / (π * ell δ)) ^ 2 + 2 * a1 * log (1 / (π * ell δ))
          + (a1 ^ 2 + 1 + π ^ 2 / 12)) := by
    field_simp; ring
  have hB : (bb δ - 1) ^ 2 / π * (∫ t in (14 : ℝ)..T, h2 t) ≤ 0.0814 * δ ^ 2 := by
    have h0 : 0 ≤ ∫ t in (14 : ℝ)..T, h2 t :=
      intervalIntegral.integral_nonneg hT fun t ht => by
        simp only [hh2]; positivity
    have h3 : (bb δ - 1) ^ 2 / π ≤ δ ^ 2 / 4 / π :=
      div_le_div_of_nonneg_right hb2 pi_pos.le
    calc (bb δ - 1) ^ 2 / π * (∫ t in (14 : ℝ)..T, h2 t)
        ≤ δ ^ 2 / 4 / π * 1.0221 := mul_le_mul h3 hl h0 (by positivity)
      _ ≤ 0.0814 * δ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
          nlinarith [pi_gt_d2, sq_nonneg δ]
  linarith
end

/-! ## The zero count and the assembly of Lemma 11 -/

/-- The number of nontrivial zeros with `|Im ρ| ≤ T`, with multiplicity. -/
noncomputable def N2 (T : ℝ) : ℝ := ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ)

/-- **Explicit zero count.** `|#{ρ : |Im ρ| ≤ T} - 2 N₀(T)| ≤ 2(log T + 4)` for `T ≥ 14`, where
`N₀(T) = (T/2π) log(T/2πe) + 7/8`. This is much weaker than the published explicit bounds for
`N(T)` (see `zeroCount_of_explicit`); the passage from the one-sided `N(T)` to the two-sided
count uses the symmetry `ρ ↦ ρ̄` of the zeros and the absence of real zeros in the strip. -/
def ZeroCount : Prop :=
  ∀ T : ℝ, 14 ≤ T →
    |N2 T - 2 * (T / (2 * π) * log (T / (2 * π * exp 1)) + 7 / 8)| ≤ 2 * (log T + 4)

/-- Any bound of Trudgian's shape `a log T + b log log T + c + 0.2/T` with `a + b ≤ 1` and
`c ≤ 3.98` gives `ZeroCount`. This covers `(0.112, 0.278, 2.510)` and `(0.111, 0.275, 2.450)`. -/
theorem zeroCount_of_explicit {a b c : ℝ} (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hc : c ≤ 3.98)
    (h : ∀ T : ℝ, 14 ≤ T →
      |N2 T - 2 * (T / (2 * π) * log (T / (2 * π * exp 1)) + 7 / 8)|
        ≤ 2 * (a * log T + b * log (log T) + c + 0.2 / T)) : ZeroCount := by
  intro T hT
  refine (h T hT).trans ?_
  have h0 : 0 ≤ log T := log_nonneg (by linarith)
  have h1 : log (log T) ≤ log T := log_le_self h0
  have h2 : 0.2 / T ≤ 0.02 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hb]

/-- No nontrivial zero has `|Im ρ| ≤ 14` (the first zero is at height `14.13…`). -/
def NoLowZeros : Prop := ∀ ρ : ℂ, IsNontrivialZero ρ → 14 < |ρ.im|

/-- The smooth model `2 N₀(t)` of the two-sided zero count. -/
noncomputable def N0 (t : ℝ) : ℝ := 2 * (t / (2 * π) * log (t / (2 * π * exp 1)) + 7 / 8)

lemma mem_zerosUpTo {T : ℝ} {ρ : ℂ} : ρ ∈ zerosUpTo T ↔ IsNontrivialZero ρ ∧ |ρ.im| ≤ T := by
  simp [zerosUpTo]

lemma log_div_two_pi_e {t : ℝ} (ht : 0 < t) :
    log (t / (2 * π * exp 1)) = log (t / (2 * π)) - 1 := by
  rw [show t / (2 * π * exp 1) = t / (2 * π) / exp 1 by field_simp,
    log_div (by positivity) (exp_pos 1).ne', log_exp]

lemma hasDerivAt_N0 {t : ℝ} (ht : 0 < t) : HasDerivAt N0 (log (t / (2 * π)) / π) t := by
  have h1 : HasDerivAt (fun y : ℝ => y / (2 * π)) (1 / (2 * π)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * π)
  have h2 : HasDerivAt (fun y : ℝ => log (y / (2 * π * exp 1))) (1 / t) t := by
    have h : HasDerivAt (fun y : ℝ => y / (2 * π * exp 1)) (1 / (2 * π * exp 1)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * π * exp 1)
    exact (h.log (by positivity)).congr_deriv (by field_simp)
  have h3 : HasDerivAt (fun y : ℝ => 2 * (y / (2 * π) * log (y / (2 * π * exp 1)) + 7 / 8))
      (2 * (1 / (2 * π) * log (t / (2 * π * exp 1)) + t / (2 * π) * (1 / t))) t :=
    ((h1.mul h2).add_const (7 / 8)).const_mul 2
  refine h3.congr_deriv ?_
  rw [log_div_two_pi_e ht]; field_simp; ring

lemma N0_fourteen_le : N0 14 ≤ 7 / 4 := by
  unfold N0
  have h1 : log ((14 : ℝ) / (2 * π * exp 1)) ≤ 0 := by
    apply log_nonpos (by positivity)
    rw [div_le_one (by positivity)]
    nlinarith [pi_gt_three, exp_one_gt_d9]
  have h2 : (0 : ℝ) ≤ 14 / (2 * π) := by positivity
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h2 h1]

lemma cR_abs (δ t : ℝ) : cR δ |t| = cR δ t := by
  unfold cR num
  rw [sq_abs]
  rcases abs_choice t with h | h <;> rw [h]
  rw [neg_mul, cos_neg]

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
include hδ hδ1

set_option maxHeartbeats 1600000 in
/-- The bound for the zeros up to height `T`. -/
theorem finite_bound (hTr : ZeroCount) (hLow : NoLowZeros) (hMom : SincLogMoments) {T : ℝ}
    (hT14 : 14 ≤ T) (hTℓ : 1 / ell δ ≤ T) :
    ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ) * fR δ |ρ.im| ≤ qq T * |fR δ T| + mainBound δ := by
  have hℓ0 := ell_pos hδ
  have hℓδ := ell_le hδ
  have hu14 : (14 : ℝ) ≤ 1 / ell δ := by
    rw [le_div_iff₀ hℓ0]; nlinarith
  have hN0'c : ContinuousOn (fun t : ℝ => log (t / (2 * π)) / π) (Icc 14 T) :=
    (ContinuousOn.log (continuous_id.div_const _).continuousOn fun t ht => by
      have : (0 : ℝ) < t := by linarith [ht.1]
      exact (div_pos this (by positivity)).ne').div_const π
  have hab := abel_count (zerosUpTo T) (fun ρ => (zeroMult ρ : ℝ)) (fun ρ => |ρ.im|) hT14
    (fun ρ hρ => ⟨hLow ρ (mem_zerosUpTo.1 hρ).1, (mem_zerosUpTo.1 hρ).2⟩)
    (f := fR δ) (f' := fR' δ) (N0 := N0) (N0' := fun t => log (t / (2 * π)) / π) (q := qq)
    (fun t ht => hasDerivAt_fR hδ (by linarith [ht.1])) (continuousOn_fR' hδ (by norm_num))
    (fun t ht => hasDerivAt_N0 (by linarith [ht.1])) hN0'c (continuousOn_qq (by norm_num))
    (fun t ht => by
      have e : (∑ ρ ∈ zerosUpTo T, if |ρ.im| ≤ t then (zeroMult ρ : ℝ) else 0) = N2 t := by
        unfold N2
        rw [← Finset.sum_filter]
        congr 1
        ext ρ
        simp only [Finset.mem_filter, mem_zerosUpTo]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans ht.2⟩, h3⟩
      rw [e]
      exact hTr t ht.1)
  -- the error integral, split at `1/ℓ`
  have hi1 : IntervalIntegrable (fun t => qq t * |fR' δ t|) volume 14 (1 / ell δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu14]; exact continuousOn_q_absf' hδ hδ1 (by norm_num)
  have hi2 : IntervalIntegrable (fun t => qq t * |fR' δ t|) volume (1 / ell δ) T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hTℓ]; exact continuousOn_q_absf' hδ hδ1 (by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hA := intA hδ hδ1 hu14 (le_of_eq (one_div_mul_cancel hℓ0.ne'))
  have hB := intB hδ hδ1 hu14 hTℓ
  have hmain := mainInt hδ hδ1 hMom hT14
  have hf14 := fR_fourteen hδ hδ1
  have hf140 := fR_nonneg hδ hδ1 (le_refl (14 : ℝ))
  have h14 : N0 14 * fR δ 14 ≤ 7 / 4 * (1.3 * (δ ^ 2 * (1 + δ))) :=
    (mul_le_mul_of_nonneg_right N0_fourteen_le hf140).trans
      (mul_le_mul_of_nonneg_left hf14 (by norm_num))
  -- rewrite everything in terms of `Λ = log(1/ℓ)`
  set Lam : ℝ := log (1 / ell δ) with hLam
  have hLam0 : 0 ≤ Lam := log_nonneg (by linarith)
  have hB' : 2 * (2.01 * ell δ * ((Lam ^ 2 + 7 * Lam + 11) / (1 / ell δ))
        + 10 * ((Lam ^ 2 / 2 + 3 * Lam + 3.5) / (1 / ell δ) ^ 2))
      = 2 * ell δ ^ 2 * (7.01 * Lam ^ 2 + 44.07 * Lam + 57.11) := by
    field_simp; ring
  rw [hB'] at hB
  have hℓ2 : ell δ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hℓ0.le hℓδ 2
  have hPB : 0 ≤ 7.01 * Lam ^ 2 + 44.07 * Lam + 57.11 := by positivity
  have hPA : 0 ≤ 2 / 3 * Lam ^ 3 + 9 / 2 * Lam ^ 2 + 4 * Lam := by positivity
  have hB2 : 2 * ell δ ^ 2 * (7.01 * Lam ^ 2 + 44.07 * Lam + 57.11)
      ≤ 2 * δ ^ 2 * (7.01 * Lam ^ 2 + 44.07 * Lam + 57.11) :=
    mul_le_mul_of_nonneg_right (by linarith) hPB
  have hA2 : 2 * ((1 + δ) * δ ^ 2) * (2 / 3 * Lam ^ 3 + 9 / 2 * Lam ^ 2 + 4 * Lam)
      ≤ 2.02 * δ ^ 2 * (2 / 3 * Lam ^ 3 + 9 / 2 * Lam ^ 2 + 4 * Lam) := by
    apply mul_le_mul_of_nonneg_right _ hPA
    nlinarith [sq_nonneg δ]
  have h14' : 7 / 4 * (1.3 * (δ ^ 2 * (1 + δ))) ≤ 2.3 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hX : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hX1 := mul_nonneg hX hLam0
  have hX2 := mul_nonneg hX (sq_nonneg Lam)
  have hX3 := mul_nonneg hX (pow_nonneg hLam0 3)
  have hmb : mainBound δ = bb δ * ell δ * (log (1 / (π * ell δ)) ^ 2
        + 2 * a1 * log (1 / (π * ell δ)) + (a1 ^ 2 + 1 + π ^ 2 / 12))
      + δ ^ 2 * (8 / 3 * Lam ^ 3 + 33 * Lam ^ 2 + 136 * Lam + 250) + 0.081 * δ ^ 2 := by
    rw [bb_eq_sqrt hδ, hLam]; unfold mainBound ell; ring
  rw [hmb]
  rw [← hsplit] at hab
  nlinarith

/-- The bound for an arbitrary finite set of zeros. -/
theorem finset_bound (hTr : ZeroCount) (hLow : NoLowZeros) (hMom : SincLogMoments)
    (s : Finset Zero) :
    ∑ ρ ∈ s, (zeroMult (ρ : ℂ) : ℝ) * fR δ |(ρ : ℂ).im| ≤ mainBound δ := by
  have hℓ0 := ell_pos hδ
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := (s.image fun ρ : Zero => |(ρ : ℂ).im|).bddAbove
  set T : ℝ := max (max 14 (1 / ell δ)) (max M (50 / ε)) with hT
  have hT14 : 14 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTℓ : 1 / ell δ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTM : M ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTε : 50 / ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT0 : 0 < T := by linarith
  have h1 : ∑ ρ ∈ s, (zeroMult (ρ : ℂ) : ℝ) * fR δ |(ρ : ℂ).im|
      ≤ ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ) * fR δ |ρ.im| := by
    have e : ∑ ρ ∈ s, (zeroMult (ρ : ℂ) : ℝ) * fR δ |(ρ : ℂ).im|
        = ∑ ρ ∈ s.map (Function.Embedding.subtype _), (zeroMult ρ : ℝ) * fR δ |ρ.im| := by
      rw [Finset.sum_map]; rfl
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ
      obtain ⟨ρ', hρ', rfl⟩ := Finset.mem_map.1 hρ
      rw [mem_zerosUpTo]
      exact ⟨ρ'.2, (hM (by
        simp only [Finset.coe_image, mem_image, Finset.mem_coe]
        exact ⟨ρ', hρ', rfl⟩)).trans hTM⟩
    · intro ρ hρ _
      exact mul_nonneg (Nat.cast_nonneg _)
        (fR_nonneg hδ hδ1 (hLow ρ (mem_zerosUpTo.1 hρ).1).le)
  have h2 := finite_bound hδ hδ1 hTr hLow hMom hT14 hTℓ
  -- the boundary term at `T`
  have h3 : qq T * |fR δ T| ≤ ε := by
    have hf0 := fR_nonneg hδ hδ1 hT14
    have hf1 := fR_le hδ hδ1 hT14
    rw [abs_of_nonneg hf0]
    set r : ℝ := √T with hr
    have hr2 : r ^ 2 = T := sq_sqrt hT0.le
    have hr0 : 0 < r := sqrt_pos.2 hT0
    have hr2' : (2 : ℝ) ≤ r := by
      rw [hr]; apply le_sqrt_of_sq_le; linarith
    have hlog : log T ≤ 2 * r - 2 := by
      have := log_le_sub_one_of_pos hr0
      rw [hr, log_sqrt hT0.le] at this
      rw [hr]; linarith
    have hlog0 : 0 ≤ log T := log_nonneg (by linarith)
    have hq : qq T ≤ 6 * r := by unfold qq; linarith
    have hq0 : 0 ≤ qq T := by unfold qq; linarith
    have hf2 : fR δ T ≤ 8.2 * r / T ^ 2 := by
      refine hf1.trans ?_
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    calc qq T * fR δ T ≤ 6 * r * (8.2 * r / T ^ 2) :=
          mul_le_mul hq hf2 hf0 (by positivity)
      _ = 49.2 * r ^ 2 / T ^ 2 := by ring
      _ = 49.2 / T := by rw [hr2]; field_simp
      _ ≤ 50 / T := div_le_div_of_nonneg_right (by norm_num) hT0.le
      _ ≤ ε := by
          rw [div_le_iff₀ hT0]
          have := (div_le_iff₀ hε).1 hTε
          linarith
  linarith
end

/-- **Lemma 11 from the cited results**: an explicit bound for the zero count, the absence of
zeros below height 14, and the Mellin moments of `(sin s/s)²`. RH is not used. -/
theorem lemmaMain_of (hTr : ZeroCount) (hLow : NoLowZeros) (hMom : SincLogMoments) :
    LemmaMain := by
  intro _ δ hδ hδ1
  have hFeq : ∀ ρ : Zero, (zeroMult (ρ : ℂ) : ℝ) * (c2 δ ρ * log (|(ρ : ℂ).im| / (2 * π)))
      = (zeroMult (ρ : ℂ) : ℝ) * fR δ |(ρ : ℂ).im| := by
    intro ρ
    unfold c2 fR
    rw [normSq_cco_eq hδ, cR_abs]
  have hF0 : (0 : Zero → ℝ) ≤ fun ρ : Zero =>
      (zeroMult (ρ : ℂ) : ℝ) * (c2 δ ρ * log (|(ρ : ℂ).im| / (2 * π))) := fun ρ => by
    simp only [Pi.zero_apply]
    rw [hFeq]
    exact mul_nonneg (Nat.cast_nonneg _) (fR_nonneg hδ hδ1 (hLow ρ ρ.2).le)
  have hbound : ∀ s : Finset Zero,
      ∑ ρ ∈ s, (zeroMult (ρ : ℂ) : ℝ) * (c2 δ ρ * log (|(ρ : ℂ).im| / (2 * π)))
        ≤ mainBound δ := by
    intro s
    rw [Finset.sum_congr rfl fun ρ _ => hFeq ρ]
    exact finset_bound hδ hδ1 hTr hLow hMom s
  exact ⟨summable_of_sum_le hF0 hbound, Real.tsum_le_of_sum_le hF0 hbound⟩

end

end GoldbachRH.Prop13
