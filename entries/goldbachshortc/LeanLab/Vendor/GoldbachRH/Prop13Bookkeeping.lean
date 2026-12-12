module

public import LeanLab.Vendor.GoldbachRH.Main

/-!
# The `𝒯` row of Proposition 13: real-number bookkeeping

`final_ineq` takes the bounds delivered by Lemmas 9–12 as real inequalities and shows that they
add up to `δ · Tb L` for `L ≥ 42.8`. No zeros of ζ appear in this file.

## Provenance

Vendored from `lean/GoldbachRH/Prop13Bookkeeping.lean` of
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

section
variable {L : ℝ} (hL : (42.8 : ℝ) ≤ L)
include hL

lemma dl_pos : 0 < dl L := by unfold dl; have := L_pos hL; positivity

lemma dl_le_hundredth : dl L ≤ 1 / 100 := by
  have h := L2_dl_le hL
  have hL2 : (1831 : ℝ) ≤ L ^ 2 := by nlinarith
  have hd := dl_nonneg hL
  nlinarith

lemma log_dl : log (dl L) = 2 * log L - L := by
  have hL0 := L_pos hL
  unfold dl
  rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp]; push_cast; ring

lemma one_le_log_L : 1 ≤ log L := by
  rw [le_log_iff_exp_le (L_pos hL)]
  linarith [exp_one_lt_d9]

/-- `2 log L ≤ L/4 + 2.16`. -/
lemma two_log_L_le : 2 * log L ≤ L / 4 + 2.16 := by
  have hL0 := L_pos hL
  have h1 : log (L / 8) ≤ L / 8 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div hL0.ne' (by norm_num)] at h1
  have h8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring
  have := log_two_lt_d9
  linarith

end

set_option maxHeartbeats 1600000 in
/-- The bookkeeping inequality. -/
theorem final_ineq {L : ℝ} (hL : (42.8 : ℝ) ≤ L) {Smain Sinv P1 Eabs : ℝ}
    (hMain : Smain ≤ log (1 + dl L) * √(1 + dl L) *
        (log (1 / (π * log (1 + dl L))) ^ 2 + 2 * a1 * log (1 / (π * log (1 + dl L)))
          + (a1 ^ 2 + 1 + π ^ 2 / 12))
      + dl L ^ 2 * (8 / 3 * log (1 / log (1 + dl L)) ^ 3 + 33 * log (1 / log (1 + dl L)) ^ 2
          + 136 * log (1 / log (1 + dl L)) + 250)
      + 0.081 * dl L ^ 2)
    (hInv : Sinv ≤ 0.12 * (dl L ^ 2 * (1 + dl L)))
    (hP1 : P1 ≤ 0.04 + Vp L ^ 2 / π ^ 2)
    (hE : Eabs ≤ dl L ^ 2 * (exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
        + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2)) :
    Smain + ((1 / 4 + sg L ^ 2) / 2 + 4 * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2)) * Sinv
      + 2 * dl L * P1 + 2 * Eabs ≤ dl L * Tb L := by
  have hL0 := L_pos hL
  set δ := dl L with hδ
  have hδ0 : 0 < δ := dl_pos hL
  have hδ1 : δ ≤ 1 / 100 := dl_le_hundredth hL
  set ℓ := log (1 + δ) with hℓ
  have hℓ0 : 0 < ℓ := log_pos (by linarith)
  have hℓle : ℓ ≤ δ := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + δ by linarith); linarith
  have hlogδ : log δ = 2 * log L - L := log_dl hL
  -- `-log ℓ` is between `-log δ` and `-log δ + δ`
  have hlogℓ_le : log ℓ ≤ log δ := log_le_log hℓ0 hℓle
  have hlogℓ_ge : log δ - δ ≤ log ℓ := by
    have h1 : δ / (1 + δ) ≤ ℓ := by
      have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + δ by linarith)
      have e : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
      rw [e] at this; exact this
    have h2 : log (δ / (1 + δ)) ≤ log ℓ := log_le_log (by positivity) h1
    rw [log_div hδ0.ne' (by linarith)] at h2
    linarith
  have hlog1 : log (1 / ℓ) = -log ℓ := by rw [one_div, log_inv]
  have hlogπ : log (1 / (π * ℓ)) = -log π - log ℓ := by
    rw [one_div, log_inv, log_mul pi_pos.ne' hℓ0.ne']; ring
  rw [hlogπ, hlog1] at hMain
  have h1L := one_le_log_L hL
  have h2L := two_log_L_le hL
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
  set X : ℝ := L - 2 * log L - log π + a1 with hX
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
  have key : dl L * Tb L = δ * (X ^ 2 + D) + δ * (δ * (L ^ 2 + 3 * L))
      + δ * (δ * (8 / 3 * L ^ 3 + 33 * L ^ 2 + 136 * L + 250)) + 0.081 * δ ^ 2
      + C1 * (0.12 * (δ ^ 2 * (1 + δ))) + 2 * δ * (0.04 + Vp L ^ 2 / π ^ 2) + 2 * (δ ^ 2 * EE)
      + (0.019 * δ ^ 2 + 0.02 * (δ ^ 2 * EE)
          + 0.02 * (δ ^ 2 * (1 + δ)) * ((sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2))) := by
    rw [hC1, hEE, hX, hD]
    unfold Tb Tmain Tpr RT
    rw [← hδ]
    ring
  have hslack : 0 ≤ 0.019 * δ ^ 2 + 0.02 * (δ ^ 2 * EE)
      + 0.02 * (δ ^ 2 * (1 + δ)) * ((sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2)) := by
    positivity
  rw [key]
  linarith

end GoldbachRH.Prop13
