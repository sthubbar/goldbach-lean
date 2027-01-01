module

public import LeanLab.LPZ2007.GrahamMobiusSquare942
public import Mathlib.NumberTheory.ZetaValues

/-!
Passage from logarithmic square integrability to a discrete reciprocal sum.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- Changes in the reciprocal Möbius sum over a positive interval are bounded
by the number of integers in it times the largest inverse size. -/
theorem graham_reciprocal_mobius_variation {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖grahamReciprocalMobius y - grahamReciprocalMobius x‖ ≤ (y - x + 1) / x := by
  let a := ⌊x⌋₊
  let b := ⌊y⌋₊
  have hab : a ≤ b := Nat.floor_mono hxy
  have hsub : Ioc 0 a ⊆ Ioc 0 b := Ioc_subset_Ioc_right hab
  have hsdiff : Ioc 0 b \ Ioc 0 a = Ioc a b := by
    ext n
    simp only [mem_sdiff, mem_Ioc]
    omega
  have hsplit := sum_sdiff (f := fun n : ℕ ↦ (μ n : ℂ) / n) hsub
  rw [hsdiff] at hsplit
  change ‖(∑ n ∈ Ioc 0 b, (μ n : ℂ) / n) - (∑ n ∈ Ioc 0 a, (μ n : ℂ) / n)‖ ≤ _
  rw [← hsplit, add_sub_cancel_right]
  calc
    _ ≤ ∑ n ∈ Ioc a b, ‖(μ n : ℂ) / n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc a b, (1 / x) := by
      apply sum_le_sum
      intro n hn
      have hnpos : 0 < n := (Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1
      have hnx : x < n := (Nat.floor_lt' hnpos.ne').mp (mem_Ioc.mp hn).1
      have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right hμ (by positivity)).trans
        (one_div_le_one_div_of_le hx hnx.le)
    _ = ((b : ℝ) - a) / x := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab, mul_one_div]
    _ ≤ (y - x + 1) / x := by
      apply div_le_div_of_nonneg_right _ hx.le
      have hb := Nat.floor_le (hx.le.trans hxy)
      have ha := Nat.lt_floor_add_one x
      linarith

/-- The reciprocal Möbius square sampled at the points Y divided by j has a
uniform harmonic sum bound from its integral on the logarithmic scale. -/
theorem graham_reciprocal_mobius_sample {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ j ∈ Ioc 0 ⌊Y⌋₊, ‖grahamReciprocalMobius (Y / j)‖ ^ 2 / j) ≤
      4 * (∫ v : ℝ, ‖grahamReciprocalMobius (Real.exp v)‖ ^ 2) + 60 := by
  let N := ⌊Y⌋₊
  let k (j : ℕ) := Real.log (Y / j)
  let F (v : ℝ) := ‖grahamReciprocalMobius (Real.exp v)‖ ^ 2
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hF : Integrable F :=
    (memLp_two_iff_integrable_sq_norm graham_reciprocal_mobius_memLp.aestronglyMeasurable).mp
      graham_reciprocal_mobius_memLp
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hY)
  have hnY : (N : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hk {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : k j ≤ k i := by
    have hj : 0 < j := hi.trans_le hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact Real.log_le_log (div_pos hY0 (by exact_mod_cast hj))
      (div_le_div_of_nonneg_left hY0.le (by exact_mod_cast hi) hij')
  have hpiece (j : ℕ) (hj : j ∈ Ioc 0 N) :
      ‖grahamReciprocalMobius (Y / j)‖ ^ 2 / j ≤
        4 * (∫ v in k (j + 1)..k j, F v) + 12 * (1 / (j : ℝ) ^ 2 + 2 / Y) := by
    have hj0 := (mem_Ioc.mp hj).1
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have hjY : (j : ℝ) ≤ Y := (by exact_mod_cast (mem_Ioc.mp hj).2 : (j : ℝ) ≤ N).trans hnY
    have hkp : k (j + 1) ≤ k j := hk hj0 (Nat.le_succ _)
    let D := k j - k (j + 1)
    have hD : D = Real.log (((j : ℝ) + 1) / j) := by
      dsimp only [D, k]
      push_cast
      rw [Real.log_div hY0.ne' hjr.ne', Real.log_div hY0.ne' (by positivity),
        Real.log_div (by positivity) hjr.ne']
      ring
    have hDlo : 1 / ((j : ℝ) + 1) ≤ D := by
      have hh := Real.log_le_sub_one_of_pos (div_pos hjr (by positivity : 0 < (j : ℝ) + 1))
      rw [Real.log_div hjr.ne' (by positivity)] at hh
      rw [hD, Real.log_div (by positivity) hjr.ne']
      have heq : (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    have hDhi : D ≤ 1 / j := by
      rw [hD]
      have hh := Real.log_le_sub_one_of_pos
        (div_pos (by positivity : 0 < (j : ℝ) + 1) hjr)
      convert hh using 1
      field_simp
      ring
    have hDj : 1 / (j : ℝ) ≤ 2 * D := by
      refine (?_ : 1 / (j : ℝ) ≤ 2 * (1 / ((j : ℝ) + 1))).trans ?_
      · rw [mul_one_div, div_le_div_iff₀ hjr (by positivity)]
        linarith
      · linarith
    let δ := 1 / (j : ℝ) + ((j : ℝ) + 1) / Y
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδ₃ : δ ≤ 3 := by
      have h₁ : 1 / (j : ℝ) ≤ 1 := (div_le_one hjr).2 hj1
      have h₂ : ((j : ℝ) + 1) / Y ≤ 2 := (div_le_iff₀ hY0).2 (by linarith)
      dsimp [δ]
      linarith
    let S := ‖grahamReciprocalMobius (Y / j)‖
    have hp (v : ℝ) (hv : v ∈ Set.Icc (k (j+1)) (k j)) :
        S ^ 2 ≤ 2 * F v + 2 * δ ^ 2 := by
      have hlo : Y / ((j : ℝ) + 1) ≤ Real.exp v := by
        apply (Real.log_le_iff_le_exp (div_pos hY0 (by positivity))).1
        simpa [k, Nat.cast_add, Nat.cast_one] using hv.1
      have hhi : Real.exp v ≤ Y / (j : ℝ) := by
        rw [← Real.exp_log (div_pos hY0 hjr)]
        exact Real.exp_le_exp.mpr hv.2
      have hvary := graham_reciprocal_mobius_variation (Real.exp_pos v) hhi
      have hδ' :
          (Y / (j : ℝ) - Real.exp v + 1) / Real.exp v ≤ δ := by
        calc
          _ ≤ (Y / (j : ℝ) - Y / ((j : ℝ) + 1) + 1) / (Y / ((j : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by linarith) (div_pos hY0 (by positivity)) hlo
              |>.trans' (div_le_div_of_nonneg_right (by linarith) (Real.exp_pos v).le)
          _ = _ := by
            dsimp [δ]
            field_simp
            ring
      have hb : S ≤ ‖grahamReciprocalMobius (Real.exp v)‖ + δ :=
        (norm_sub_norm_le _ _).trans (hvary.trans hδ') |> fun h ↦ sub_le_iff_le_add'.mp h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
      dsimp [F]
      nlinarith [sq_nonneg (‖grahamReciprocalMobius (Real.exp v)‖ - δ)]
    have hi : D * S ^ 2 ≤ 2 * (∫ v in k (j+1)..k j, F v) + D * (2 * δ ^ 2) := by
      calc
        _ = ∫ _v in k (j+1)..k j, S ^ 2 := by simp [D, smul_eq_mul]
        _ ≤ ∫ v in k (j+1)..k j, 2 * F v + 2 * δ ^ 2 :=
          intervalIntegral.integral_mono_on hkp intervalIntegrable_const
            ((hF.const_mul 2).intervalIntegrable.add intervalIntegrable_const) hp
        _ = _ := by
          rw [intervalIntegral.integral_add (hF.const_mul 2).intervalIntegrable
            intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
          rfl
    change S ^ 2 / (j : ℝ) ≤ _
    have herr :
        D * δ ^ 2 ≤ 3 * (1 / (j : ℝ) ^ 2 + 2 / Y) := by
      have hδsq : δ ^ 2 ≤ 3 * δ := by nlinarith
      calc
        _ ≤ (1 / (j : ℝ)) * (3 * δ) :=
          mul_le_mul hDhi hδsq (sq_nonneg _) (by positivity)
        _ ≤ _ := by
          have hh : ((j : ℝ) + 1) / j ≤ 2 := (div_le_iff₀ hjr).2 (by linarith)
          dsimp [δ]
          have hh' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Y⁻¹)
          field_simp at hh' ⊢
          nlinarith
    have hl := mul_le_mul_of_nonneg_right hDj (sq_nonneg S)
    rw [one_div_mul_eq_div] at hl
    nlinarith
  have hparts :
      (∑ j ∈ Ioc 0 N, ∫ v in k (j+1)..k j, F v) = ∫ v in k (N+1)..k 1, F v := by
    have hs : Ioc 0 N = Ico 1 (N + 1) := by
      ext j
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hs]
    calc
      _ = -(∑ j ∈ Ico 1 (N + 1), ∫ v in k j..k (j + 1), F v) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        exact intervalIntegral.integral_symm (k j) (k (j + 1))
      _ = _ := by
        rw [intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega)
          (fun j _ ↦ hF.intervalIntegrable)]
        exact (intervalIntegral.integral_symm (k 1) (k (N + 1))).symm
  have hInt :
      (∑ j ∈ Ioc 0 N, ∫ v in k (j+1)..k j, F v) ≤ ∫ v : ℝ, F v := by
    rw [hparts, intervalIntegral.integral_of_le (hk (by omega) (by omega))]
    exact setIntegral_le_integral hF (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hZ : (∑ j ∈ Ioc 0 N, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 3 := by
    refine (hasSum_zeta_two.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans ?_
    rw [hasSum_zeta_two.tsum_eq]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hE : (∑ j ∈ Ioc 0 N, (1 / (j : ℝ) ^ 2 + 2 / Y)) ≤ 5 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have hh := mul_le_mul_of_nonneg_right hnY (by positivity : 0 ≤ 2 / Y)
    have hy : Y * (2 / Y) = 2 := by field_simp
    rw [hy] at hh
    linarith
  calc
    _ ≤ ∑ j ∈ Ioc 0 N,
          (4 * (∫ v in k (j+1)..k j, F v) + 12 * (1 / (j : ℝ) ^ 2 + 2 / Y)) :=
      sum_le_sum hpiece
    _ = 4 * (∑ j ∈ Ioc 0 N, ∫ v in k (j+1)..k j, F v) +
        12 * (∑ j ∈ Ioc 0 N, (1 / (j : ℝ) ^ 2 + 2 / Y)) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by linarith

end LeanLab.LPZ2007.SplitDensity837
