module

public import Mathlib
public import LeanLab.Perelli1996.CharacterSampling784
public import LeanLab.PerelliPintz1992.Decomp97a

/-!
Perelli and Pintz 1992, pages 365 and 366, equations 31 to 33.
The derivative of a finite zero increment on a dyadic interval.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Perelli1996.CharacterDerivative784

open Finset Real
open LeanLab.PerelliPintz1992.Section6

/-- Perelli and Pintz 1992 pages 365 and 366 equations 31 to 33.
For a finite part of the strip, the unit ordinate count and single
weighted power sum bound the mean square of the differentiated increment. -/
theorem derivative_mean_of_local_count (Z : Finset ℂ) (m : ℂ → ℕ) {N T B : ℝ}
    (hN : 0 < N) (hB : 0 ≤ B)
    (hZ : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (1 / N) * (∫ x : ℝ in N / 2..3 * N, ‖∑ ρ ∈ Z, (m ρ : ℂ) * (x : ℂ) ^ (ρ - 1)‖ ^ 2) ≤
      40 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * N ^ (2 * ρ.re - 2) := by
  let K := ⌈2 * T⌉₊
  let w (ρ : ℂ) := N ^ (ρ.re - 1)
  have hrow (ρ : ℂ) (hρ : ρ ∈ Z) :
      (∑ z ∈ Z, (m z : ℝ) / max 1 |ρ.im - z.im|) ≤ 4 * B * (1 + Real.log (K + 1 : ℝ)) := by
    simp_rw [abs_sub_comm ρ.im]
    apply zero_kernel_row_bound Z (fun z => (m z : ℝ)) Complex.im ρ.im B K
      (fun _ _ => Nat.cast_nonneg _) hB _ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ hρ).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hpair := weighted_zero_pair_schur Z (fun z => (m z : ℝ)) w Complex.im _
    (fun _ _ => Nat.cast_nonneg _) hrow
  have hmean := finite_zero_mean_square_bound Z (fun ρ => (m ρ : ℂ)) hN
    (fun ρ hρ => ⟨(hZ ρ hρ).1, (hZ ρ hρ).2.1⟩)
  have hpow (ρ z : ℂ) : N ^ (ρ.re + z.re - 2) = w ρ * w z := by
    dsimp only [w]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hw (ρ : ℂ) : w ρ ^ 2 = N ^ (2 * ρ.re - 2) := by
    dsimp only [w]
    rw [pow_two, ← Real.rpow_add hN]
    congr 1
    ring
  simp_rw [Complex.norm_natCast, hpow] at hmean
  simp_rw [hw] at hpair
  calc
    _ ≤ 10 * ∑ ρ ∈ Z, ∑ z ∈ Z, (m ρ : ℝ) * (m z : ℝ) * (w ρ * w z) /
      max 1 |ρ.im - z.im| := hmean
    _ = 10 * ∑ ρ ∈ Z, ∑ z ∈ Z, (m ρ : ℝ) * (m z : ℝ) * w ρ * w z /
      max 1 |ρ.im - z.im| := by simp only [mul_assoc]
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hpair (by norm_num : (0 : ℝ) ≤ 10) using 1
      dsimp only [K]
      ring

example := derivative_mean_of_local_count ({1} : Finset ℂ) (fun _ => 1)
  (N := 2) (T := 1) (B := 1) (by norm_num) (by norm_num)
  (by norm_num) (fun τ => by
    simp only [Finset.filter_singleton]
    split_ifs <;> simp)


/-- Perelli and Pintz 1993 page 48 equations 22 to 25.
Integer samples on an interior block cost twice the continuous window
mean and one weighted multiplicity sum from the same dyadic interval. -/
theorem sampled_zero_increment_le_window_and_multiplicities (Z : Finset ℂ) (m : ℂ → ℕ)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (h : ℝ) (hh : 0 ≤ h) {N T B : ℝ}
    (hN : 0 < N) (hB : 0 ≤ B) (hleft : N / 2 ≤ (a : ℝ)) (hright : (b : ℝ) + h ≤ 3 * N)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (∑ n ∈ Ico a b, ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ -
      (n : ℂ) ^ ρ) / ρ‖ ^ 2) ≤ 2 * (∫ x in (a : ℝ)..(b : ℝ),
        ‖∑ ρ ∈ Z, (m ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) +
      320 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * N ^ (2 * ρ.re - 1) := by
  let D (x : ℝ) := ‖∑ ρ ∈ Z, (m ρ : ℂ) * (x : ℂ) ^ (ρ - 1)‖ ^ 2
  have hcont : ContinuousOn D (Set.Icc (N / 2) (3 * N)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    refine continuousOn_const.mul ?_
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx0)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable D MeasureTheory.volume (N / 2) (3 * N) :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hmono := intervalIntegral.integral_mono_interval (f := D) hleft
    (hab'.trans (le_add_of_nonneg_right hh)) hright (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
  have hD := derivative_mean_of_local_count Z m hN hB
    (fun ρ hρ => ⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2⟩) hunit
  change (1 / N) * (∫ x in N / 2..3 * N, D x) ≤ _ at hD
  rw [one_div, ← div_eq_inv_mul] at hD
  have hD := (div_le_iff₀ hN).mp hD
  have hpow (ρ : ℂ) : N ^ (2 * ρ.re - 2) * N = N ^ (2 * ρ.re - 1) := by
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hsum : (∑ ρ ∈ Z, (m ρ : ℝ) * N ^ (2 * ρ.re - 2)) * N =
      ∑ ρ ∈ Z, (m ρ : ℝ) * N ^ (2 * ρ.re - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun ρ _ => by rw [mul_assoc, hpow])
  rw [mul_assoc, hsum] at hD
  refine (LeanLab.Perelli1996.CharacterSampling784.sampled_zero_increment_sq_le_integrals
    Z (fun ρ => (m ρ : ℂ)) a b ha hab h hh (fun ρ hρ hzero => ?_)).trans ?_
  · have hpos := (hZ ρ hρ).1
    simp [hzero] at hpos
  · change _ + 8 * (∫ x in (a : ℝ)..((b : ℝ) + h), D x) ≤ _
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono.trans hD)
      (by norm_num : (0 : ℝ) ≤ 8))).trans_eq ?_
    ring

example := sampled_zero_increment_le_window_and_multiplicities ({1} : Finset ℂ) (fun _ => 1)
  1 3 (by decide) (by decide) 2 (by norm_num) (N := 2) (T := 1) (B := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun τ => by
    simp only [Finset.filter_singleton]
    split_ifs <;> simp)


/-- Perelli and Pintz 1993 page 48 equation 25. If the truncation height
is at most N and the window has length at least one, the weighted zero sum
used for the continuous window also controls the derivative weight. -/
theorem derivative_weight_le_window_weight (Z : Finset ℂ) (m : ℂ → ℕ) {N h T : ℝ}
    (hN : 1 ≤ N) (hh : 1 ≤ h) (hT : T ≤ N)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    (∑ ρ ∈ Z, (m ρ : ℝ) * N ^ (2 * ρ.re - 1)) ≤
      4 * N ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) *
        (min (h / N) (1 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1) := by
  have hN0 : 0 < N := by linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨hβ, hβ1, hγ⟩ := hZ ρ hρ
  have hne : ρ ≠ 0 := by
    intro hz
    simp [hz] at hβ
  have hρnorm : ‖ρ‖ ≤ 2 * N := by
    have hp := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos hβ] at hp
    linarith
  have hp : 1 / (2 * N) ≤ min (h / N) (1 / ‖ρ‖) := by
    apply le_min
    · rw [div_le_div_iff₀ (by positivity) hN0]
      nlinarith
    · exact one_div_le_one_div_of_le (norm_pos_iff.mpr hne) hρnorm
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 * N)) hp 2
  have h4 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * N ^ 2 by positivity)
  have he : 4 * N ^ 2 * (1 / (2 * N)) ^ 2 = 1 := by field_simp; norm_num
  rw [he] at h4
  calc _ ≤ (4 * N ^ 2 * (min (h / N) (1 / ‖ρ‖)) ^ 2) * ((m ρ : ℝ) * N ^ (2 * ρ.re - 1)) :=
          le_mul_of_one_le_left (by positivity) h4
    _ = _ := by ring

example := derivative_weight_le_window_weight ({1} : Finset ℂ) (fun _ => 1)
  (N := 2) (h := 1) (T := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- Perelli and Pintz 1993 page 48 equations 22 to 25. The discrete zero
increment variance is controlled by the continuous variance and the same
weighted multiplicity sum that controls the continuous estimate. -/
theorem sampled_zero_increment_le_weighted_sum (Z : Finset ℂ) (m : ℂ → ℕ)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (h : ℝ) (hh : 1 ≤ h) {N T B : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hT : T ≤ N)
    (hleft : N / 2 ≤ (a : ℝ)) (hright : (b : ℝ) + h ≤ 3 * N)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (∑ n ∈ Ico a b, ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((((n : ℝ) + h : ℝ) : ℂ) ^ ρ -
      (n : ℂ) ^ ρ) / ρ‖ ^ 2) ≤ 2 * (∫ x in (a : ℝ)..(b : ℝ),
        ‖∑ ρ ∈ Z, (m ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) +
      1280 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) * h ^ 2 *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1) := by
  have hN0 := zero_lt_one.trans_le hN
  have hh0 := zero_lt_one.trans_le hh
  let I := ∫ x in (a : ℝ)..(b : ℝ),
    ‖∑ ρ ∈ Z, (m ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2
  let L := 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)
  let W := ∑ ρ ∈ Z, (m ρ : ℝ) * (min 1 ((N / h) / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)
  have hL : 0 ≤ L := by
    have hceil : 0 ≤ (⌈2 * T⌉₊ : ℝ) := Nat.cast_nonneg _
    have hlog := Real.log_nonneg (show 1 ≤ (⌈2 * T⌉₊ + 1 : ℝ) by linarith)
    dsimp only [L]
    linarith
  have hmul : (h / N) * (N / h) = 1 := by field_simp
  have hmin (ρ : ℂ) : min (h / N) (1 / ‖ρ‖) = (h / N) * min 1 ((N / h) / ‖ρ‖) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ h / N), mul_one, ← mul_div_assoc, hmul]
  have heq : (∑ ρ ∈ Z, (m ρ : ℝ) * (min (h / N) (1 / ‖ρ‖)) ^ 2 * N ^ (2 * ρ.re - 1)) =
      (h / N) ^ 2 * W := by
    simp only [W, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hmin, mul_pow]; ring
  have hw := derivative_weight_le_window_weight Z m hN hh hT hZ
  rw [heq] at hw
  have hsample := sampled_zero_increment_le_window_and_multiplicities Z m a b ha hab h hh0.le
    hN0 hB hleft hright hZ hunit
  change _ ≤ 2 * I + 1280 * B * L * h ^ 2 * W
  refine hsample.trans ?_
  change 2 * I + 320 * B * L * (∑ ρ ∈ Z, (m ρ : ℝ) * N ^ (2 * ρ.re - 1)) ≤ _
  calc
    _ ≤ 2 * I + 320 * B * L * (4 * N ^ 2 * ((h / N) ^ 2 * W)) := by gcongr
    _ = _ := by field_simp; ring

example := sampled_zero_increment_le_weighted_sum ({1} : Finset ℂ) (fun _ => 1)
  1 3 (by decide) (by decide) 2 (by norm_num) (N := 2) (T := 1) (B := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun τ => by
    simp only [Finset.filter_singleton]
    split_ifs <;> simp)

end LeanLab.Perelli1996.CharacterDerivative784
