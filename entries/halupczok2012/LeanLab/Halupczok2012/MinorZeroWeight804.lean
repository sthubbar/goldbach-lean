module

public import LeanLab.Halupczok2012.Split398aMinor

/-!
Perelli and Pintz 1993 page 48 displays 25 and 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorZeroWeight

open Finset
open scoped Classical
open LeanLab.Halupczok2012.Split398aMinor

/-- PP1993 page 48 before display 25. After the Gallagher normalization the
right strip zero weight has an upper bound independent of the relative
window and of the dyadic lower endpoint. -/
theorem zero_weight_scaled {M Y h θ β γ : ℝ}
    (hM : 0 < M) (hMY : M ≤ Y) (hh : 0 < h) (hθ : 0 ≤ θ)
    (hθM : θ * M ≤ 4 * h) (hβ : 1 / 2 ≤ β) :
    M / h ^ 2 * (M ^ (2 * β) * (θ ^ 2 / (1 + θ ^ 2 * γ ^ 2))) ≤
      17 * (Y ^ (2 * β - 1) / (1 + (h * γ / Y) ^ 2)) := by
  have hY : 0 < Y := hM.trans_le hMY
  let w := (M * θ / h) ^ 2
  let v := (h * γ / Y) ^ 2
  let z := θ * γ
  have hw : w ≤ 16 := by
    have h := (div_le_iff₀ hh).mpr (show M * θ ≤ 4 * h by simpa only [mul_comm M θ] using hθM)
    dsimp [w]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)
  have hwv : w * v ≤ z ^ 2 := by
    calc
      _ = (M / Y) ^ 2 * z ^ 2 := by dsimp [w, v, z]; field_simp
      _ ≤ 1 ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ((div_le_one hY).mpr hMY) 2) (sq_nonneg _)
      _ = _ := by simp
  have he : w / (1 + z ^ 2) ≤ 17 / (1 + v) := by
    apply (div_le_div_iff₀ (by positivity) (by dsimp [v]; positivity)).mpr
    nlinarith only [hw, hwv, sq_nonneg z]
  have hp : M ^ (2 * β) * M = M ^ (2 * β - 1) * M ^ 2 := by
    calc
      _ = M ^ (2 * β) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = M ^ (2 * β + 1) := (Real.rpow_add hM _ _).symm
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_add hM]
        congr 1
        ring
  have hbase : M ^ (2 * β - 1) ≤ Y ^ (2 * β - 1) :=
    Real.rpow_le_rpow hM.le hMY (by linarith)
  calc
    _ = M ^ (2 * β - 1) * (w / (1 + z ^ 2)) := by
      rw [show M / h ^ 2 * (M ^ (2 * β) * (θ ^ 2 / (1 + θ ^ 2 * γ ^ 2))) =
          (M ^ (2 * β) * M) * (θ ^ 2 / (h ^ 2 * (1 + θ ^ 2 * γ ^ 2))) by
          field_simp <;> ring]
      rw [hp]
      dsimp [w, z]
      field_simp
    _ ≤ Y ^ (2 * β - 1) * (17 / (1 + v)) :=
      mul_le_mul hbase he (by dsimp [w]; positivity) (Real.rpow_nonneg hY.le _)
    _ = _ := by dsimp [v]; ring

/-- PP1993 page 48 displays 25 and 26. A single nonnegative sum per good
character dominates its normalized right strip zero weights for every
eligible window. This lets a character sum precede the density estimate. -/
theorem uniform_zeroWeight_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {M Y h θ : ℝ} (hM : 0 < M) (hMY : M ≤ Y) (hh : 0 < h) (hθ : 0 ≤ θ)
    (hθM : θ * M ≤ 4 * h) :
    M / h ^ 2 * zeroWeight χ M θ Y ≤
      17 * ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y,
        (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2)) := by
  have hf : (zeroSet χ (1 / 2) Y).Finite :=
    (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y).subset
      (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  unfold zeroWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
    mul_sum, mul_sum]
  refine sum_le_sum fun ρ hρ => ?_
  have hz := (hf.mem_toFinset.mp hρ).2.1
  have H := mul_le_mul_of_nonneg_left (zero_weight_scaled (γ := ρ.im) hM hMY hh hθ hθM hz)
    (show 0 ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) by positivity)
  nlinarith only [H]

end LeanLab.Halupczok2012.Task804MinorZeroWeight
