module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_absolute_ramanujan728
public import LeanLab.ExceptionalSet.SPLIT_near_zero_cross_norm728

/-!
P0015 page 365 display 6.20. The mixed coefficient series has the stated
uniform norm bound, including its vanishing off coprime frequencies.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCrossSeries728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 display 6.20. Class MEDIUM.
The mixed series is absolutely convergent and has norm at most an absolute
constant times chi n norm squared times r over phi r squared times n over phi n. -/
theorem cross_series_bound728 : Lemma3MV617Integral.mv_620_statement := by
  classical
  obtain ⟨C, hC, hB⟩ := NearZeroAbsolute728.absolute_ramanujan_bound728
  refine ⟨C, hC, ?_⟩
  intro r hr χ hχ hsq hne n hn
  letI : NeZero r := hr
  have hconv := (NearZeroConvergence728.exceptional_coefficients_summable728 r χ hχ hsq n hn).2
  refine ⟨hconv, ?_⟩
  by_cases hcn : Nat.Coprime n r
  swap
  · have hz : ∀ q : ℕ, crossWeight χ q n = 0 :=
      NearZeroCross728.cross_coefficient_zero728 r χ hχ n hn hcn
    simp_rw [hz]
    simp only [tsum_zero, norm_zero]
    positivity
  have hu : IsUnit (n : ZMod r) := (ZMod.isUnit_iff_coprime _ _).mpr hcn
  have hχn : ‖χ (n : ZMod r)‖ = 1 := by
    simpa only [hu.unit_spec] using χ.unit_norm_eq_one hu.unit
  have hinj : Function.Injective (fun k : ℕ => r * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) hab
  have hcomp := hconv.comp_injective hinj
  have hsupp : ∀ q ∉ Set.range (fun k : ℕ => r * k), ‖crossWeight χ q n‖ = 0 := by
    intro q hq
    rw [crossWeight_of_tau χ n (tauInd_of_not_dvd χ (by
      rintro ⟨k, hk⟩
      exact hq ⟨k, hk.symm⟩)), norm_zero]
  have hs : HasSum ((fun q : ℕ => ‖crossWeight χ q n‖) ∘ fun k : ℕ => r * k)
      (∑' k : ℕ, ‖crossWeight χ (r * k) n‖) := hcomp.hasSum
  rw [hinj.hasSum_iff hsupp] at hs
  have hord := LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  have hmajor := hord.mul_left ((r : ℝ) / (r.totient : ℝ) ^ 2)
  have hle (k : ℕ) : ‖crossWeight χ (r * k) n‖ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ‖LeanLab.Perelli1996.Series320.coefficient n k‖ :=
    NearZeroCrossNorm728.cross_coefficient_norm728 r χ hχ n hn hcn k
  simp only [Int.cast_natCast]
  rw [hχn, one_pow, mul_one]
  calc _ ≤ ∑' q : ℕ, ‖crossWeight χ q n‖ := norm_tsum_le_tsum_norm hconv
    _ = ∑' k : ℕ, ‖crossWeight χ (r * k) n‖ := hs.tsum_eq
    _ ≤ ∑' k : ℕ, (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := Summable.tsum_le_tsum hle hcomp hmajor
    _ = (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ∑' k : ℕ, ‖LeanLab.Perelli1996.Series320.coefficient n k‖ := by rw [tsum_mul_left]
    _ ≤ (r : ℝ) / (r.totient : ℝ) ^ 2 * (C * ((n : ℝ) / n.totient)) :=
      mul_le_mul_of_nonneg_left (hB n hn) (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.NearZeroCrossSeries728
