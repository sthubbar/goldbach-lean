module

public import LeanLab.Halupczok2012.Split398aMinor

/-!
Perelli and Pintz 1993 page 48 displays 25 and 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorDensity

open LeanLab.Halupczok2012.Split398aMinor

/-- PP1993 page 48 display 26. The density power at the critical height
gives a logarithmic saving on the narrower lab good rectangle. -/
theorem critical_height_power {ε A N Y σ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1 / 3) (hA : 0 < A) (hN : Real.exp 1 ≤ N)
    (hY : N ^ (7 / 12 + ε) ≤ Y) (hσ : 1 / 2 ≤ σ)
    (hgood : σ ≤ 1 - rectWidth ε A N) :
    Y ^ (2 * σ - 1) * (Y / Qs Y ε) ^ ((12 / 5 + ε / 4) * (1 - σ)) ≤
      4 * Y * Real.log N ^ (-(2 * A + 35)) := by
  let L := Real.log N
  let d := 12 / 5 + ε / 4
  let t := 1 / 6 + ε / 2
  let v := d * (1 - σ)
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hN
  have hLp : 0 < L := by linarith
  have hll : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hB : 0 < Bs ε A := by unfold Bs; positivity
  have hrect : 0 ≤ rectWidth ε A N := by unfold rectWidth; positivity
  have hs1 : σ ≤ 1 := by linarith
  have hv : 0 ≤ v := by dsimp [v, d]; positivity
  have hv2 : v ≤ 2 := by
    dsimp [v, d]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 3 - ε by linarith)
      (show 0 ≤ 1 - σ by linarith), mul_nonneg hε.le (show 0 ≤ σ - 1 / 2 by linarith)]
  have hYp : 0 < Y := (Real.rpow_pos_of_pos hNp _).trans_le hY
  have hly : (7 / 12 : ℝ) * L ≤ Real.log Y := by
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hY
    rw [Real.log_rpow hNp] at hl
    dsimp [L]
    nlinarith [mul_nonneg hε.le (show 0 ≤ Real.log N from hLp.le)]
  have hQ : Qs Y ε = Y ^ t / 2 := by
    rw [Qs, Real.sqrt_eq_rpow, Split398aMinor.Hs, ← Real.rpow_mul hYp.le]
    congr 2
    dsimp [t]
    ring
  have hratio : Y / Qs Y ε = 2 * Y ^ (1 - t) := by
    rw [hQ, Real.rpow_sub hYp, Real.rpow_one]
    ring
  have hd : 9 / 10 * ε ≤ 2 - d * (1 - t) := by
    dsimp [d, t]
    nlinarith [sq_nonneg ε]
  have hwidth : 3 * (2 * A + 25) * Real.log L ≤ ε * (1 - σ) * L := by
    have hw : rectWidth ε A N ≤ 1 - σ := by linarith
    have hp := mul_le_mul_of_nonneg_right hw (mul_nonneg hε.le hLp.le)
    convert hp using 1
    · unfold rectWidth Bs
      dsimp [L]
      field_simp [hε.ne', show Real.log N ≠ 0 from hLp.ne']
    · ring
  have ht : (2 * A + 35) * Real.log L ≤
      (2 - d * (1 - t)) * (1 - σ) * Real.log Y := by
    have hy0 : 0 ≤ Real.log Y := (by positivity : 0 ≤ (7 / 12 : ℝ) * L).trans hly
    calc
      _ ≤ (9 / 10 * (7 / 12) * (3 * (2 * A + 25))) * Real.log L :=
        mul_le_mul_of_nonneg_right (by linarith) hll
      _ ≤ (9 / 10 * (7 / 12)) * (ε * (1 - σ) * L) := by
        nlinarith only [hwidth]
      _ = (9 / 10 * ε) * (1 - σ) * ((7 / 12) * L) := by ring
      _ ≤ (9 / 10 * ε) * (1 - σ) * Real.log Y := by
        exact mul_le_mul_of_nonneg_left hly
          (mul_nonneg (by positivity) (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (by linarith)) hy0
  have hex : 2 * σ - 1 + (1 - t) * v =
      1 - (2 - d * (1 - t)) * (1 - σ) := by dsimp [v]; ring
  have hp : Y ^ (-((2 - d * (1 - t)) * (1 - σ))) ≤
      L ^ (-(2 * A + 35)) := by
    rw [Real.rpow_def_of_pos hYp, Real.rpow_def_of_pos hLp]
    exact Real.exp_le_exp.mpr (by linarith)
  have htwo : (2 : ℝ) ^ v ≤ 4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv2).trans_eq (by norm_num)
  change Y ^ (2 * σ - 1) * (Y / Qs Y ε) ^ v ≤ 4 * Y * L ^ (-(2 * A + 35))
  rw [hratio, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hYp.le _),
    ← Real.rpow_mul hYp.le]
  calc
    _ = (2 : ℝ) ^ v * Y ^ (2 * σ - 1 + (1 - t) * v) := by
      rw [Real.rpow_add hYp]
      ring
    _ = (2 : ℝ) ^ v * Y * Y ^ (-((2 - d * (1 - t)) * (1 - σ))) := by
      rw [hex, sub_eq_add_neg, Real.rpow_add hYp, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right htwo hYp.le) hp
      (Real.rpow_nonneg hYp.le _) (by positivity)

/-- PP1993 page 48 displays 25 and 26. The dyadic height loss from the
density bound is smaller than the reciprocal squared height saving. -/
theorem dyadic_height_decay {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 3)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (j : ℕ) :
    (2 : ℝ) ^ ((j : ℝ) * ((12 / 5 + ε / 4) * (1 - σ) - 2)) ≤
      (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hmul : (12 / 5 + ε / 4) * (1 - σ) ≤ (3 / 2 : ℝ) := by
    have hd : (12 / 5 + ε / 4 : ℝ) ≤ 3 := by linarith
    calc
      _ ≤ 3 * (1 - σ) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ _ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg j)]

end LeanLab.Halupczok2012.Task804MinorDensity
