module

public import LeanLab.Routes.GoldbachSub.Defs
public import LeanLab.Vendor.GoldbachRH.Prop13Main

/-!
# The script-T row of Proposition 13 for a general relative length

The vendored `GoldbachRH.Prop13.prop13T_of_lemmas` and `GoldbachRH.Prop13.final_ineq` fix
`δ = dl L`. Here both are redone for every `δ` with `2 / x ≤ δ ≤ dl (log x)`. The inputs
(Lemmas 9 to 12) are already general in `δ`; only the bookkeeping uses the size of `δ`, through
`L - 2 log L ≤ log (1/δ) ≤ L - log 2`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

open Real

namespace LeanLab.Routes.GoldbachSub

open GoldbachRH GoldbachRH.Prop13

open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 1600000 in
/-- The bookkeeping inequality with `δ` free. It is the vendored `final_ineq`, where the facts
about `log (dl L)` are replaced by the two bounds `hlo` and `hhi` on `-log δ`. -/
theorem final_ineq_g {L δ : ℝ} (hL : (42.8 : ℝ) ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hlo : L - 2 * log L ≤ -log δ) (hhi : -log δ ≤ L - log 2) {Smain Sinv P1 Eabs : ℝ}
    (hMain : Smain ≤ log (1 + δ) * √(1 + δ) *
        (log (1 / (π * log (1 + δ))) ^ 2 + 2 * a1 * log (1 / (π * log (1 + δ)))
          + (a1 ^ 2 + 1 + π ^ 2 / 12))
      + δ ^ 2 * (8 / 3 * log (1 / log (1 + δ)) ^ 3 + 33 * log (1 / log (1 + δ)) ^ 2
          + 136 * log (1 / log (1 + δ)) + 250)
      + 0.081 * δ ^ 2)
    (hInv : Sinv ≤ 0.12 * (δ ^ 2 * (1 + δ)))
    (hP1 : P1 ≤ 0.04 + Vp L ^ 2 / π ^ 2)
    (hE : Eabs ≤ δ ^ 2 * (exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
        + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2)) :
    Smain + ((1 / 4 + sg L ^ 2) / 2 + 4 * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2)) * Sinv
      + 2 * δ * P1 + 2 * Eabs ≤ δ * Tbg δ L := by
  have hL0 := L_pos hL
  set ℓ := log (1 + δ) with hℓ
  have hℓ0 : 0 < ℓ := log_pos (by linarith)
  have hℓle : ℓ ≤ δ := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + δ by linarith); linarith
  -- `-log ℓ` is between `-log δ` and `-log δ + δ`
  have hlogℓ_le : log ℓ ≤ log δ := log_le_log hℓ0 hℓle
  have hlogℓ_ge : log δ - δ ≤ log ℓ := by
    have h1 : δ / (1 + δ) ≤ ℓ := by
      have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + δ by linarith)
      have e : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
      rw [e] at this; exact this
    have h2 : log (δ / (1 + δ)) ≤ log ℓ := log_le_log (by positivity) h1
    rw [log_div hδ0.ne' (by linarith)] at h2
    have h3 : log (1 + δ) ≤ δ := hℓle
    linarith
  have hlog1 : log (1 / ℓ) = -log ℓ := by rw [one_div, log_inv]
  have hlogπ : log (1 / (π * ℓ)) = -log π - log ℓ := by
    rw [one_div, log_inv, log_mul pi_pos.ne' hℓ0.ne']; ring
  rw [hlogπ, hlog1] at hMain
  have h1L := one_le_log_L hL
  have h2L := two_log_L_le hL
  have hl2 := log_two_gt_d9
  -- constants
  have hπ0 : 0 < log π := log_pos (by linarith [pi_gt_three])
  have hπ1 : log π ≤ 1.39 := by
    have h4 : log π ≤ log 4 := log_le_log pi_pos (by linarith [pi_lt_d2])
    have e : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
    have := log_two_lt_d9
    linarith
  have ha1u : a1 ≤ 0 := by
    unfold a1
    have := one_half_lt_eulerMascheroniConstant
    have := log_two_gt_d9
    linarith
  have ha1l : -0.37 ≤ a1 := by
    unfold a1
    have := eulerMascheroniConstant_lt_two_thirds
    have := log_two_lt_d9
    linarith
  obtain ⟨hpl, hpu⟩ := pi_sq_bounds
  set D : ℝ := 1 + π ^ 2 / 12 with hD
  have hD0 : 0 ≤ D := by positivity
  have hD2 : D ≤ 2 := by rw [hD]; linarith
  set X : ℝ := -log δ - log π + a1 with hX
  have hX0 : 0 ≤ X := by rw [hX]; linarith
  have hXL : X ≤ L := by rw [hX]; linarith
  -- `Λ₁ + a₁`
  set Y : ℝ := -log π - log ℓ + a1 with hY
  have hY0 : 0 ≤ Y := by rw [hY]; linarith
  have hYX : Y ≤ X + δ := by rw [hY, hX]; linarith
  set Lam : ℝ := -log ℓ with hLam
  have hLam0 : 0 ≤ Lam := by rw [hLam]; linarith
  have hLamL : Lam ≤ L := by rw [hLam]; linarith
  -- the main term
  have hsq : √(1 + δ) ≤ 1 + δ := by
    calc √(1 + δ) ≤ √((1 + δ) ^ 2) := sqrt_le_sqrt (by nlinarith)
      _ = 1 + δ := sqrt_sq (by linarith)
  have hQ : (-log π - log ℓ) ^ 2 + 2 * a1 * (-log π - log ℓ) + (a1 ^ 2 + 1 + π ^ 2 / 12)
      = Y ^ 2 + D := by rw [hY, hD]; ring
  have hYsq : Y ^ 2 ≤ (X + δ) ^ 2 := pow_le_pow_left₀ hY0 hYX 2
  have hfac : ℓ * √(1 + δ) ≤ δ * (1 + δ) :=
    mul_le_mul hℓle hsq (sqrt_nonneg _) hδ0.le
  have hM1 : ℓ * √(1 + δ) * (Y ^ 2 + D) ≤ δ * (1 + δ) * ((X + δ) ^ 2 + D) :=
    mul_le_mul hfac (by linarith) (by positivity) (by positivity)
  have hM2 : (1 + δ) * ((X + δ) ^ 2 + D) ≤ X ^ 2 + D + δ * (L ^ 2 + 3 * L) := by
    have e : (1 + δ) * ((X + δ) ^ 2 + D)
        = X ^ 2 + D + δ * (X ^ 2 + D + (1 + δ) * (2 * X + δ)) := by ring
    rw [e]
    have hX2 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hX0 hXL 2
    have h3 : (1 + δ) * (2 * X + δ) ≤ 1.01 * (2 * L + 0.01) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have h4 : X ^ 2 + D + (1 + δ) * (2 * X + δ) ≤ L ^ 2 + 3 * L := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hδ0.le
    linarith
  have hM3 : ℓ * √(1 + δ) * (Y ^ 2 + D) ≤ δ * (X ^ 2 + D) + δ * (δ * (L ^ 2 + 3 * L)) := by
    calc _ ≤ δ * ((1 + δ) * ((X + δ) ^ 2 + D)) := by rw [← mul_assoc]; exact hM1
      _ ≤ δ * (X ^ 2 + D + δ * (L ^ 2 + 3 * L)) := mul_le_mul_of_nonneg_left hM2 hδ0.le
      _ = _ := by ring
  -- the polynomial error
  have hpoly : 8 / 3 * Lam ^ 3 + 33 * Lam ^ 2 + 136 * Lam + 250
      ≤ 8 / 3 * L ^ 3 + 33 * L ^ 2 + 136 * L + 250 := by
    have h2 : Lam ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hLam0 hLamL 2
    have h3 : Lam ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hLam0 hLamL 3
    linarith
  have hP : δ ^ 2 * (8 / 3 * Lam ^ 3 + 33 * Lam ^ 2 + 136 * Lam + 250)
      ≤ δ * (δ * (8 / 3 * L ^ 3 + 33 * L ^ 2 + 136 * L + 250)) := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly hδ0.le) hδ0.le
  rw [hQ] at hMain
  -- the remaining rows
  have hσ0 := sg_nonneg hL
  set C1 : ℝ := (1 / 4 + sg L ^ 2) / 2 + 4 * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2) with hC1
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hI : C1 * Sinv ≤ C1 * (0.12 * (δ ^ 2 * (1 + δ))) := mul_le_mul_of_nonneg_left hInv hC10
  have hPP : 2 * δ * P1 ≤ 2 * δ * (0.04 + Vp L ^ 2 / π ^ 2) :=
    mul_le_mul_of_nonneg_left hP1 (by positivity)
  set EE : ℝ := exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
      + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2 with hEE
  have hEE0 : 0 ≤ EE := by
    rw [hEE]; have := log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hpole0 : 0 ≤ (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2) := by positivity
  -- assemble
  have key : δ * Tbg δ L = δ * (X ^ 2 + D) + δ * (δ * (L ^ 2 + 3 * L))
      + δ * (δ * (8 / 3 * L ^ 3 + 33 * L ^ 2 + 136 * L + 250)) + 0.081 * δ ^ 2
      + C1 * (0.12 * (δ ^ 2 * (1 + δ))) + 2 * δ * (0.04 + Vp L ^ 2 / π ^ 2) + 2 * (δ ^ 2 * EE)
      + (0.019 * δ ^ 2 + 0.02 * (δ ^ 2 * EE)
          + 0.02 * (δ ^ 2 * (1 + δ)) * ((sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2))) := by
    rw [hC1, hEE, hX, hD]
    unfold Tbg Tpr RTg
    ring
  have hslack : 0 ≤ 0.019 * δ ^ 2 + 0.02 * (δ ^ 2 * EE)
      + 0.02 * (δ ^ 2 * (1 + δ)) * ((sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2)) := by
    positivity
  rw [key]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The script-T row for a general `δ` from Lemmas 9 to 12.** -/
theorem tRowG_of_lemmas (hR : GoldbachRH.Prop13.LemmaR) (hEn : GoldbachRH.Prop13.LemmaEn)
    (hMn : GoldbachRH.Prop13.LemmaMain) (h4 : GoldbachRH.Prop13.L4)
    (hAr : GoldbachRH.Prop13.ArithInputs) : TRowG := by
  intro hRH x hx δ hlo hhi
  have hL := log_ge_of_ge hx
  have hx0 : (0 : ℝ) < x := by linarith
  set L := log x with hLdef
  have hd0 := dl_pos hL
  have hd1 := dl_le_hundredth hL
  have hδ0 : 0 < δ := lt_of_lt_of_le (div_pos two_pos hx0) hlo
  have hδ1 : δ ≤ 1 / 100 := hhi.trans hd1
  -- the two bounds on `-log δ`
  have hlogle : L - 2 * log L ≤ -log δ := by
    have h1 : log δ ≤ log (dl L) := log_le_log hδ0 hhi
    rw [log_dl hL] at h1
    linarith
  have hlogge : -log δ ≤ L - log 2 := by
    have h1 : log (2 / x) ≤ log δ := log_le_log (div_pos two_pos hx0) hlo
    rw [log_div (by norm_num) hx0.ne'] at h1
    linarith
  have hVge := Vp_ge hL
  have hV0 : 0 < Vp L := by linarith
  have hdV : dl L * exp (Vp L) < 1 := by
    rw [dl_mul_exp_Vp]
    have hu := uL_ge hL
    have hLu := L_le_two_u hL
    have hL0 := L_pos hL
    have h1 := pow_mul_exp_neg_le (k := 2) (c := 1) (u0 := 23.15) (u := uL L)
      (by norm_num) (by norm_num) hu
    have h2 := num_RT
    have hE : 0 < exp (-(1 * (23.15 : ℝ))) := exp_pos _
    have hE' : 0 ≤ exp (-(1 * uL L)) := (exp_pos _).le
    have h3 : L ^ 2 ≤ 4 * uL L ^ 2 := by nlinarith
    have h4' : L ^ 2 * exp (-(1 * uL L)) ≤ 4 * (uL L ^ 2 * exp (-(1 * uL L))) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 hE']
    have h5 : 4 * ((23.15 : ℝ) ^ 2 * exp (-(1 * 23.15))) < 1 := by nlinarith
    linarith
  have hδV : δ * exp (Vp L) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hhi (exp_pos _).le) hdV
  have hV73 : log 73.2 ≤ Vp L := by
    rw [log_le_iff_le_exp (by norm_num)]
    have := quadratic_le_exp_of_nonneg hV0.le
    nlinarith
  obtain ⟨hS1, hB1⟩ := hMn hRH δ hδ0 hδ1
  obtain ⟨hS4, hB4⟩ := h4
  obtain ⟨hA1, hA2, hA3⟩ := hAr hRH (Vp L) hV73
  set I := Finset.Icc 2 ⌊exp (Vp L)⌋₊ with hI
  have hEn' : ∀ n ∈ I, ZSummable (fun ρ => c2 δ ρ * cos (ρ.im * log n)) ∧
      |rsum (fun ρ => c2 δ ρ * cos (ρ.im * log n)) + δ * Λ n / √(n : ℝ)|
        ≤ δ ^ 2 * (√(n : ℝ) + 2.4 / √(n : ℝ)) := by
    intro n hn
    have hn' := Finset.mem_Icc.1 hn
    exact hEn hRH δ (Vp L) hδ0 hδ1 hδV n hn'.1
      ((Nat.cast_le.2 hn'.2).trans (Nat.floor_le (exp_pos _).le))
  -- the three families of real sums
  let μ : Zero → ℝ := fun ρ => (zeroMult (ρ : ℂ) : ℝ)
  have hμ : ∀ ρ, 0 ≤ μ ρ := fun ρ => Nat.cast_nonneg _
  have hc2 : ∀ ρ : Zero, 0 ≤ c2 δ ρ := fun ρ => Complex.normSq_nonneg _
  have hc2le : ∀ ρ : Zero, c2 δ ρ ≤ δ ^ 2 * (1 + δ) := fun ρ => cco_normSq_le hδ0 _
  let g1 : Zero → ℝ := fun ρ => μ ρ * (c2 δ ρ * log (|(ρ : ℂ).im| / (2 * π)))
  let g2 : Zero → ℝ := fun ρ => μ ρ * (c2 δ ρ * (1 / (ρ : ℂ).im ^ 2))
  let g3 : ℕ → Zero → ℝ := fun n ρ => μ ρ * (c2 δ ρ * cos ((ρ : ℂ).im * log n))
  have hg2le : ∀ ρ, g2 ρ ≤ δ ^ 2 * (1 + δ) * (μ ρ * (1 / (ρ : ℂ).im ^ 2)) := by
    intro ρ
    have h1 : (0 : ℝ) ≤ 1 / (ρ : ℂ).im ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (hc2le ρ) (mul_nonneg (hμ ρ) h1)
    simp only [g2]; linarith
  have hg2nn : ∀ ρ, 0 ≤ g2 ρ := fun ρ =>
    mul_nonneg (hμ ρ) (mul_nonneg (hc2 ρ) (by positivity))
  have hS2 : Summable g2 := Summable.of_nonneg_of_le hg2nn hg2le (hS4.mul_left _)
  have hB2 : ∑' ρ, g2 ρ ≤ 0.12 * (δ ^ 2 * (1 + δ)) := by
    calc ∑' ρ, g2 ρ ≤ ∑' ρ : Zero, δ ^ 2 * (1 + δ) * (μ ρ * (1 / (ρ : ℂ).im ^ 2)) :=
          hS2.tsum_le_tsum hg2le (hS4.mul_left _)
      _ = δ ^ 2 * (1 + δ) * rsum (fun ρ => 1 / ρ.im ^ 2) := by
          rw [tsum_mul_left]; rfl
      _ ≤ δ ^ 2 * (1 + δ) * 0.12 := mul_le_mul_of_nonneg_left hB4 (by positivity)
      _ = _ := by ring
  -- the bound for the whole sum
  let g : Zero → ℝ := fun ρ => μ ρ * (c2 δ ρ * Rbound (Vp L) (ρ : ℂ).im)
  have hgeq : g = fun ρ => g1 ρ + poleC (Vp L) * g2 ρ - 2 * ∑ n ∈ I, pc (Vp L) n * g3 n ρ := by
    funext ρ
    have hs : ∑ n ∈ I, pc (Vp L) n * g3 n ρ
        = μ ρ * c2 δ ρ * ∑ n ∈ I, pc (Vp L) n * cos ((ρ : ℂ).im * log n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by simp only [g3]; ring
    rw [hs]
    simp only [g, g1, g2, Rbound, ← hI]
    ring
  have hsum : HasSum g (rsum (fun ρ => c2 δ ρ * log (|ρ.im| / (2 * π)))
      + poleC (Vp L) * ∑' ρ, g2 ρ
      - 2 * ∑ n ∈ I, pc (Vp L) n * rsum (fun ρ => c2 δ ρ * cos (ρ.im * log n))) := by
    rw [hgeq]
    refine (hS1.hasSum.add (hS2.hasSum.mul_left _)).sub (HasSum.mul_left _ ?_)
    exact hasSum_sum fun n hn => ((hEn' n hn).1.hasSum).mul_left _
  have hgnn : ∀ ρ, 0 ≤ g ρ := fun ρ =>
    mul_nonneg (hμ ρ) (mul_nonneg (hc2 ρ) (hR hRH (Vp L) hV0 ρ ρ.2).1)
  -- ENNReal step
  have hT : Tsum δ (Vp L) ≤ ENNReal.ofReal (∑' ρ, g ρ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hgnn hsum.summable]
    unfold Tsum zsum
    refine ENNReal.tsum_le_tsum (f := _) (g := _) fun ρ => ?_
    have h1 := (hR hRH (Vp L) hV0 ρ ρ.2).2
    calc (zeroMult (ρ : ℂ) : ℝ≥0∞) *
          (ENNReal.ofReal (Complex.normSq (cco δ (ρ : ℂ).im)) * Rsum (Vp L) (ρ : ℂ).im)
        ≤ (zeroMult (ρ : ℂ) : ℝ≥0∞) *
          (ENNReal.ofReal (c2 δ ρ) * ENNReal.ofReal (Rbound (Vp L) (ρ : ℂ).im)) := by
          gcongr; exact le_of_eq rfl
      _ = ENNReal.ofReal (g ρ) := by
          simp only [g, μ]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (hc2 ρ),
            ENNReal.ofReal_natCast]
  refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsum.tsum_eq]
  -- the prime terms
  have hprime : -(∑ n ∈ I, pc (Vp L) n * rsum (fun ρ => c2 δ ρ * cos (ρ.im * log n)))
      ≤ δ * (∑ n ∈ I, Λ n ^ 2 / (n : ℝ) * W (Vp L) (log n))
        + δ ^ 2 * (∑ n ∈ I, Λ n + 2.4 * ∑ n ∈ I, Λ n / (n : ℝ)) := by
    have h := Finset.sum_le_sum fun n (hn : n ∈ I) =>
      prime_term hδ0 hV0 (Finset.mem_Icc.1 hn).1 (hEn' n hn).2
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hpsi : ∑ n ∈ I, Λ n ≤ Chebyshev.psi (exp (Vp L)) := by
    unfold Chebyshev.psi
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg
    intro n hn
    have := Finset.mem_Icc.1 hn
    exact Finset.mem_Ioc.2 ⟨by omega, this.2⟩
  have hEabs : δ ^ 2 * (∑ n ∈ I, Λ n + 2.4 * ∑ n ∈ I, Λ n / (n : ℝ))
      ≤ δ ^ 2 * (exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
        + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e : 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2 = 2.4 * ((Vp L ^ 2 / 2 + 0.04) / log 2) := by
      ring
    rw [e]; linarith
  have hfin := final_ineq_g hL hδ0 hδ1 hlogle hlogge hB1 hB2 hA1 hEabs
  have hpole : poleC (Vp L) = (1 / 4 + sg L ^ 2) / 2
      + 4 * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2) := by
    unfold poleC sg; rfl
  rw [hpole]
  unfold mainBound at hB1
  linarith

/-- **`TRowG` from the paper's lemmas and the cited explicit results.** -/
theorem tRowG_of_cited (hWR : WeilR) (hCh : Chandee) (hWEn : WeilEn)
    (hZ : ZeroCount) (hLow : NoLowZeros) (hMom : SincLogMoments) (h4 : L4)
    (h2 : L2) (hSch : SchoenfeldPsi) : TRowG :=
  tRowG_of_lemmas (lemmaR_of hWR (gBound_of hCh) poleBound hLow) (lemmaEn_of hWEn h4 hLow)
    (lemmaMain_of hZ hLow hMom) h4 (arithInputs_of h2 (l2W_of_l2 h2) hSch)

end LeanLab.Routes.GoldbachSub
