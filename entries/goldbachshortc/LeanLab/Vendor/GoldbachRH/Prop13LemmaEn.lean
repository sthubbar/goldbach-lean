module

public import LeanLab.Vendor.GoldbachRH.Prop13LemmaMain

/-!
# Lemma 10 (averaged prime terms)

`lemmaEn_of`: Lemma 10 from the Weil explicit formula for its test function.

## Provenance

Vendored from `lean/GoldbachRH/Prop13LemmaEn.lean` of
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

/-! ## Lemma 10 from the explicit formula for one test function -/

/-- `κ(u) = e^{ℓ - |u|/2} - e^{|u|/2}` on `[-ℓ, ℓ]`, zero outside: the autocorrelation of
`e^{t/2} 1_{[0,ℓ]}`, whose Fourier transform `∫ κ(u) e^{iru} du` is `|c(r)|²`. -/
noncomputable def kappa (δ u : ℝ) : ℝ :=
  if |u| ≤ ell δ then exp (ell δ - |u| / 2) - exp (|u| / 2) else 0

/-- The archimedean weight `q(ξ) = e^{-|ξ|/2} / (1 - e^{-2|ξ|})`. -/
noncomputable def qArch (x : ℝ) : ℝ := exp (-|x| / 2) / (1 - exp (-2 * |x|))

/-- **The Weil explicit formula for the test function of Lemma 10**, i.e. for
`h(r) = |c(r)|² cos(r log n)`, `g(u) = ½(κ(u - log n) + κ(u + log n))`, under RH:
`Σ_γ h(γ) = h(i/2) + h(-i/2) - ∫ κ(u) q(log n + u) du - Σ_m Λ(m) m^{-1/2} κ(log(m/n))`.
The two pole values are `h(±i/2) = ½ ℓ δ (√n + 1/√n)`. The archimedean term is in its
real-variable form, which is valid because `g` vanishes near `0`. The sum over `m` is finite
because `κ(log(m/n)) = 0` unless `n/2 < m < 2n`. -/
def WeilEn : Prop :=
  RiemannHypothesis → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 100 → ∀ n : ℕ, 2 ≤ n →
    rsum (fun ρ => c2 δ ρ * cos (ρ.im * log n))
      = ell δ * δ * (√(n : ℝ) + 1 / √(n : ℝ))
        - (∫ u in (-ell δ)..(ell δ),
            (exp (ell δ - |u| / 2) - exp (|u| / 2)) * qArch (log n + u))
        - ∑ m ∈ Finset.Icc 1 (2 * n), Λ m / √(m : ℝ) * kappa δ (log ((m : ℝ) / n))

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
include hδ hδ1

lemma exp_ell : exp (ell δ) = 1 + δ := exp_log (by linarith)

lemma ell_le_hundredth : ell δ ≤ 1 / 100 := (ell_le hδ).trans hδ1

/-- `q(log n + u) ≤ 1.3425 e^{-u/2}/√n` for `|u| ≤ ℓ`, `n ≥ 2`. -/
lemma qArch_bound {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : |u| ≤ ell δ) :
    0 ≤ qArch (log n + u) ∧ qArch (log n + u) ≤ 1.3425 / √(n : ℝ) * exp (-u / 2) := by
  have hℓ := ell_le_hundredth hδ hδ1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : log 2 ≤ log (n : ℝ) := log_le_log (by norm_num) hn2
  have hl2 := log_two_gt_d9
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hx : 0 < log (n : ℝ) + u := by linarith
  have hsq : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  unfold qArch
  rw [abs_of_pos hx]
  have he1 : exp (-(log (n : ℝ) + u) / 2) = exp (-u / 2) / √(n : ℝ) := by
    have h1 : exp (log (n : ℝ) / 2) = √(n : ℝ) := by rw [exp_half, exp_log hn0]
    rw [show -(log (n : ℝ) + u) / 2 = -u / 2 - log (n : ℝ) / 2 by ring, exp_sub, h1]
  have he2 : exp (-2 * (log (n : ℝ) + u)) ≤ 0.2551 := by
    have h1 : -2 * (log (n : ℝ) + u) ≤ -(log 2 + log 2) + (ell δ + ell δ) := by linarith
    have h2 : exp (-(log 2 + log 2) + (ell δ + ell δ)) = (1 + δ) ^ 2 / 4 := by
      rw [exp_add, exp_neg, exp_add, exp_add, exp_log (by norm_num), exp_ell hδ hδ1]; ring
    have h3 := exp_le_exp.2 h1
    rw [h2] at h3
    nlinarith
  have hden : 0.7449 ≤ 1 - exp (-2 * (log (n : ℝ) + u)) := by linarith
  rw [he1]
  have hnum0 : 0 ≤ exp (-u / 2) / √(n : ℝ) := by positivity
  constructor
  · exact div_nonneg hnum0 (by linarith)
  · rw [div_le_iff₀ (by linarith)]
    have e : 1.3425 / √(n : ℝ) * exp (-u / 2) = 1.3425 * (exp (-u / 2) / √(n : ℝ)) := by ring
    rw [e]
    nlinarith

lemma kappa_part_nonneg {u : ℝ} (hu : |u| ≤ ell δ) :
    0 ≤ exp (ell δ - |u| / 2) - exp (|u| / 2) := by
  have : exp (|u| / 2) ≤ exp (ell δ - |u| / 2) := exp_le_exp.2 (by linarith)
  linarith

set_option maxHeartbeats 1600000 in
/-- The archimedean term of Lemma 10. -/
theorem arch_bound {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (∫ u in (-ell δ)..(ell δ), (exp (ell δ - |u| / 2) - exp (|u| / 2)) * qArch (log n + u))
    ∧ (∫ u in (-ell δ)..(ell δ), (exp (ell δ - |u| / 2) - exp (|u| / 2)) * qArch (log n + u))
        ≤ 1.3425 / √(n : ℝ) * (ell δ * δ) := by
  have hℓ0 := ell_pos hδ
  have hℓ := ell_le_hundredth hδ hδ1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hl2 := log_two_gt_d9
  have hlog2 : log 2 ≤ log (n : ℝ) := log_le_log (by norm_num) hn2
  set C : ℝ := 1.3425 / √(n : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  set φ : ℝ → ℝ := fun u => (exp (ell δ - |u| / 2) - exp (|u| / 2)) * qArch (log n + u) with hφ
  have hcont : ContinuousOn φ (Icc (-ell δ) (ell δ)) := by
    have hk : Continuous fun u : ℝ => exp (ell δ - |u| / 2) - exp (|u| / 2) :=
      (Real.continuous_exp.comp (continuous_const.sub (continuous_abs.div_const 2))).sub
        (Real.continuous_exp.comp (continuous_abs.div_const 2))
    have hx : Continuous fun u : ℝ => |log (n : ℝ) + u| :=
      (continuous_const.add continuous_id).abs
    have hnum : Continuous fun u : ℝ => exp (-|log (n : ℝ) + u| / 2) :=
      Real.continuous_exp.comp (hx.neg.div_const 2)
    have hden : Continuous fun u : ℝ => 1 - exp (-2 * |log (n : ℝ) + u|) :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul hx))
    apply ContinuousOn.mul hk.continuousOn
    unfold qArch
    apply ContinuousOn.div hnum.continuousOn hden.continuousOn
    intro u hu
    have hx : 0 < log (n : ℝ) + u := by linarith [hu.1]
    rw [abs_of_pos hx]
    have : exp (-2 * (log (n : ℝ) + u)) < 1 := by
      have h := exp_lt_exp.2 (show -2 * (log (n : ℝ) + u) < 0 by linarith)
      rwa [exp_zero] at h
    linarith
  have hmem : ∀ u ∈ Icc (-ell δ) (ell δ), |u| ≤ ell δ := fun u hu => abs_le.2 hu
  constructor
  · exact intervalIntegral.integral_nonneg (by linarith) fun u hu =>
      mul_nonneg (kappa_part_nonneg hδ hδ1 (hmem u hu)) (qArch_bound hδ hδ1 hn (hmem u hu)).1
  · have hi1 : IntervalIntegrable φ volume (-ell δ) 0 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      exact hcont.mono (Icc_subset_Icc le_rfl hℓ0.le)
    have hi2 : IntervalIntegrable φ volume 0 (ell δ) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hℓ0.le]
      exact hcont.mono (Icc_subset_Icc (by linarith) le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    -- the negative half
    have hneg := integral_le_of_antideriv (a := -ell δ) (b := 0) (by linarith) (φ := φ)
      (G := fun u => C * (u * exp (ell δ) + exp (-u)))
      (G' := fun u => C * (exp (ell δ) - exp (-u)))
      (fun u _ => by
        have h1 : HasDerivAt (fun u : ℝ => u * exp (ell δ)) (exp (ell δ)) u := by
          simpa using (hasDerivAt_id' u).mul_const (exp (ell δ))
        have h2 : HasDerivAt (fun u : ℝ => exp (-u)) (exp (-u) * -1) u :=
          (hasDerivAt_id' u).neg.exp
        exact ((h1.add h2).const_mul C).congr_deriv (by ring))
      (hcont.mono (Icc_subset_Icc le_rfl hℓ0.le))
      (fun u hu => by
        have hu' : |u| ≤ ell δ := abs_le.2 ⟨hu.1, by linarith [hu.2]⟩
        obtain ⟨_, hq⟩ := qArch_bound hδ hδ1 hn hu'
        have hk := kappa_part_nonneg hδ hδ1 hu'
        have habs : |u| = -u := abs_of_nonpos hu.2
        have e1 : exp (ell δ - -u / 2) * exp (-u / 2) = exp (ell δ) := by
          rw [← exp_add]; ring_nf
        have e2 : exp (-u / 2) * exp (-u / 2) = exp (-u) := by
          rw [← exp_add]; ring_nf
        simp only [hφ]
        rw [habs] at hk ⊢
        calc (exp (ell δ - -u / 2) - exp (-u / 2)) * qArch (log n + u)
            ≤ (exp (ell δ - -u / 2) - exp (-u / 2)) * (C * exp (-u / 2)) :=
              mul_le_mul_of_nonneg_left hq hk
          _ = C * (exp (ell δ) - exp (-u)) := by
              rw [← e1, ← e2]; ring)
    -- the positive half
    have hpos := integral_le_of_antideriv (a := 0) (b := ell δ) hℓ0.le (φ := φ)
      (G := fun u => C * (-exp (ell δ - u) - u))
      (G' := fun u => C * (exp (ell δ - u) - 1))
      (fun u _ => by
        have h1 : HasDerivAt (fun u : ℝ => exp (ell δ - u)) (exp (ell δ - u) * -1) u :=
          ((hasDerivAt_id' u).const_sub (ell δ)).exp
        exact ((h1.neg.sub (hasDerivAt_id' u)).const_mul C).congr_deriv (by ring))
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun u hu => by
        have hu' : |u| ≤ ell δ := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
        obtain ⟨_, hq⟩ := qArch_bound hδ hδ1 hn hu'
        have hk := kappa_part_nonneg hδ hδ1 hu'
        have habs : |u| = u := abs_of_nonneg hu.1
        have e1 : exp (ell δ - u / 2) * exp (-u / 2) = exp (ell δ - u) := by
          rw [← exp_add]; ring_nf
        have e2 : exp (u / 2) * exp (-u / 2) = 1 := by
          rw [← exp_add]; ring_nf; exact exp_zero
        simp only [hφ]
        rw [habs] at hk ⊢
        calc (exp (ell δ - u / 2) - exp (u / 2)) * qArch (log n + u)
            ≤ (exp (ell δ - u / 2) - exp (u / 2)) * (C * exp (-u / 2)) :=
              mul_le_mul_of_nonneg_left hq hk
          _ = C * (exp (ell δ - u) - 1) := by
              rw [← e1, ← e2]; ring)
    have hE := exp_ell hδ hδ1
    simp only [neg_neg, neg_zero, zero_mul, exp_zero, sub_self, sub_zero, zero_add] at hneg hpos
    rw [hE] at hneg hpos
    nlinarith

/-- Only `m = n` contributes to the prime sum when `δ n < 1`. -/
lemma kappa_log_eq_zero {n m : ℕ} (hn : 2 ≤ n) (hδn : δ * n < 1) (hm : 1 ≤ m) (hmn : m ≠ n) :
    kappa δ (log ((m : ℝ) / n)) = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  unfold kappa
  rw [ite_eq_right]
  rw [not_le]
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · -- m ≤ n - 1
    have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hlt : log ((m : ℝ) / n) < -ell δ := by
      rw [log_lt_iff_lt_exp (by positivity), exp_neg, exp_ell hδ hδ1, div_lt_iff₀ hn0,
        inv_mul_eq_div, lt_div_iff₀ (by linarith)]
      nlinarith
    rw [lt_abs]; right; linarith
  · have hm1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have hlt : ell δ < log ((m : ℝ) / n) := by
      rw [lt_log_iff_exp_lt (by positivity), exp_ell hδ hδ1, lt_div_iff₀ hn0]
      nlinarith
    rw [lt_abs]; left; exact hlt
end

/-- **Lemma 10 from the explicit formula**, the bound `Σ γ⁻² ≤ 0.12` (for summability) and the
absence of low zeros. -/
theorem lemmaEn_of (hW : WeilEn) (h4 : L4) (hLow : NoLowZeros) : LemmaEn := by
  intro hRH δ V hδ hδ1 hδV n hn hnV
  have hℓ0 := ell_pos hδ
  have hℓδ := ell_le hδ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hsq1 : 1 ≤ √(n : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith)
  have hδn : δ * n < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnV hδ.le) hδV
  constructor
  · -- absolute summability
    have hb : (1 + bb δ) ^ 2 ≤ 4.03 := by
      have := bb_le hδ; have := one_le_bb hδ; nlinarith
    refine Summable.of_norm_bounded (g := fun ρ : Zero =>
      4.03 * ((zeroMult (ρ : ℂ) : ℝ) * (1 / (ρ : ℂ).im ^ 2))) (h4.1.mul_left _) fun ρ => ?_
    have him : 0 < |(ρ : ℂ).im| := by linarith [hLow ρ ρ.2]
    have hc : c2 δ ρ ≤ 4.03 / (ρ : ℂ).im ^ 2 := by
      unfold c2
      rw [normSq_cco_eq hδ, ← cR_abs, ← sq_abs (ρ : ℂ).im]
      exact (cR_le_inv hδ him).trans (div_le_div_of_nonneg_right hb (by positivity))
    have hc0 : 0 ≤ c2 δ ρ := Complex.normSq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hc0]
    have hcos := abs_cos_le_one ((ρ : ℂ).im * log n)
    have hμ : (0 : ℝ) ≤ (zeroMult (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    calc (zeroMult (ρ : ℂ) : ℝ) * (c2 δ ρ * |cos ((ρ : ℂ).im * log n)|)
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (4.03 / (ρ : ℂ).im ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc hcos (abs_nonneg _) (by positivity)) hμ
      _ = _ := by ring
  · have hprime : ∑ m ∈ Finset.Icc 1 (2 * n), Λ m / √(m : ℝ) * kappa δ (log ((m : ℝ) / n))
        = δ * Λ n / √(n : ℝ) := by
      rw [Finset.sum_eq_single n]
      · have : kappa δ (log ((n : ℝ) / n)) = δ := by
          rw [div_self hn0.ne', log_one]
          unfold kappa
          rw [ite_eq_left (by simpa using hℓ0.le)]
          simp [exp_ell hδ hδ1]
        rw [this]; ring
      · intro m hm hmn
        rw [kappa_log_eq_zero hδ hδ1 hn hδn (Finset.mem_Icc.1 hm).1 hmn, mul_zero]
      · intro h
        exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h
    obtain ⟨hA0, hA1⟩ := arch_bound hδ hδ1 hn
    rw [hW hRH δ hδ hδ1 n hn, hprime]
    set A := ∫ u in (-ell δ)..(ell δ), (exp (ell δ - |u| / 2) - exp (|u| / 2)) * qArch (log n + u)
    have hpole0 : 0 ≤ ell δ * δ * (√(n : ℝ) + 1 / √(n : ℝ)) := by positivity
    have hinv : 1 / √(n : ℝ) ≤ 1 := by rw [div_le_one hsq]; exact hsq1
    have hA2 : A ≤ ell δ * δ * (√(n : ℝ) + 1 / √(n : ℝ)) := by
      refine hA1.trans ?_
      have : 1.3425 / √(n : ℝ) ≤ √(n : ℝ) + 1 / √(n : ℝ) := by
        rw [div_le_iff₀ hsq]; have := mul_pos hsq hsq; field_simp; nlinarith
      nlinarith [mul_pos hℓ0 hδ]
    have hfin : ell δ * δ * (√(n : ℝ) + 1 / √(n : ℝ)) ≤ δ ^ 2 * (√(n : ℝ) + 2.4 / √(n : ℝ)) := by
      have h1 : ell δ * δ ≤ δ ^ 2 := by nlinarith
      have h2 : √(n : ℝ) + 1 / √(n : ℝ) ≤ √(n : ℝ) + 2.4 / √(n : ℝ) := by
        have : 1 / √(n : ℝ) ≤ 2.4 / √(n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hsq.le
        linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [abs_le]
    constructor <;> linarith

end

end GoldbachRH.Prop13
