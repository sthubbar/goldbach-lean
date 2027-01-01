module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Tactic

/-!
Finite divisor counting and the floor error in Graham's logarithmic correlation.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- The finite divisor correlation counts multiples of the least common multiple.
See Graham 1978, Section 3, or Chen An 2022, display 4.1. -/
theorem graham_divisor_bilinear_floor (m D E : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (· ≤ D), f d) *
      (∑ e ∈ n.divisors.filter (· ≤ E), g e)) =
      ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E,
        f d * g e * ((m / d.lcm e : ℕ) : ℝ) := by
  classical
  have divisor_sum (n U : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
      (∑ d ∈ n.divisors.filter (· ≤ U), a d) =
        ∑ d ∈ Ioc 0 U, if d ∣ n then a d else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩,
      fun h ↦ ⟨⟨h.2, hn.ne'⟩, h.1.2⟩⟩
  calc
    _ = ∑ n ∈ Ioc 0 m, ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E,
        if d.lcm e ∣ n then f d * g e else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [divisor_sum _ _ (mem_Ioc.mp hn).1, divisor_sum _ _ (mem_Ioc.mp hn).1, sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      ring

/-- Replacing each multiple count by a real quotient costs at most the product
of the two absolute coefficient sums. See Graham 1978, Section 3. -/
theorem graham_bilinear_rounding_le (m D E : ℕ) (f g : ℕ → ℝ) :
    |(∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (· ≤ D), f d) *
      (∑ e ∈ n.divisors.filter (· ≤ E), g e)) -
      (∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 E, f d * g e * ((m : ℝ) / d.lcm e))| ≤
      (∑ d ∈ Ioc 0 D, |f d|) * (∑ e ∈ Ioc 0 E, |g e|) := by
  rw [graham_divisor_bilinear_floor, ← sum_sub_distrib, sum_mul]
  simp_rw [← sum_sub_distrib, ← mul_sub, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hlower : ((m / d.lcm e : ℕ) : ℝ) ≤ (m : ℝ) / d.lcm e := Nat.cast_div_le
  have hupper : (m : ℝ) / d.lcm e < ((m / d.lcm e : ℕ) : ℝ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((m : ℝ) / d.lcm e)
  rw [abs_of_nonpos (sub_nonpos.mpr hlower)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- The sum of the nonnegative logarithmic weights is bounded by the cutoff.
This is the integer case of the unweighted count used in Graham 1978,
Section 3, or Chen An 2022, Lemma 3.2. -/
theorem graham_log_weight_sum_le {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ Ioc 0 ⌊z⌋₊, Real.log (z / d)) ≤ z := by
  let N := ⌊z⌋₊
  have hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ z by simpa using hz))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  change (∑ d ∈ Ioc 0 N, Real.log (z / d)) ≤ z
  have hrearrange :
      (∑ d ∈ Ioc 0 N, Real.log (z / d)) =
        (N : ℝ) * Real.log (z / N) +
          ((N : ℝ) * Real.log N - ∑ d ∈ Ioc 0 N, Real.log d) := by
    calc
      _ = ∑ d ∈ Ioc 0 N, (Real.log z - Real.log d) := by
        apply sum_congr rfl
        intro d hd
        rw [Real.log_div hzpos.ne' (by exact_mod_cast (mem_Ioc.mp hd).1.ne')]
      _ = _ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero,
          Real.log_div hzpos.ne' hNr.ne']
        ring
  rw [hrearrange]
  calc
    _ ≤ (N : ℝ) * (z / N - 1) + N := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hzpos hNr)) hNr.le)
        (sub_le_comm.mp (Real.le_sum_log_nat N))
    _ = z := by
      field_simp
      ring

/-- For the logarithmic Möbius weights, Graham 1978 page 89 display 16 gives
a rounding error bounded by the product of the cutoffs. -/
theorem graham_log_bilinear_rounding_le (m : ℕ) {z₁ z₂ : ℝ} (h₁ : 1 ≤ z₁) (h₂ : 1 ≤ z₂) :
    |(∑ n ∈ Ioc 0 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ ↦ (e : ℝ) ≤ z₂),
        (ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e))) -
      (∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e)) *
        ((m : ℝ) / d.lcm e))| ≤ z₁ * z₂ := by
  let w (z : ℝ) (d : ℕ) := (ArithmeticFunction.moebius d : ℝ) * Real.log (z / d)
  have hfilter (z : ℝ) (n : ℕ) :
      n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z) =
        n.divisors.filter (· ≤ ⌊z⌋₊) := by
    ext d
    simp only [mem_filter]
    exact and_congr_right fun hd ↦
      (Nat.le_floor_iff' (Nat.pos_of_mem_divisors hd).ne').symm
  have hw (z : ℝ) (hz : 1 ≤ z) : (∑ d ∈ Ioc 0 ⌊z⌋₊, |w z d|) ≤ z := by
    refine (sum_le_sum fun d hd ↦ ?_).trans (graham_log_weight_sum_le hz)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdz : (d : ℝ) ≤ z := (Nat.le_floor_iff' (mem_Ioc.mp hd).1.ne').mp (mem_Ioc.mp hd).2
    have hlog : 0 ≤ Real.log (z / d) := Real.log_nonneg ((one_le_div hdpos).mpr hdz)
    have habs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg hlog]
    exact mul_le_of_le_one_left hlog habs
  simp_rw [hfilter]
  exact (graham_bilinear_rounding_le m ⌊z₁⌋₊ ⌊z₂⌋₊ (w z₁) (w z₂)).trans
    (mul_le_mul (hw z₁ h₁) (hw z₂ h₂) (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Dress, Iwaniec and Tenenbaum 1983, Theorem 1, divisor switching for the
sharp cutoff. Above one the full divisor sum vanishes. -/
theorem graham_sharp_cutoff_complement {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (∑ d ∈ n.divisors.filter (· ≤ t), (ArithmeticFunction.moebius d : ℝ)) =
      -∑ k ∈ n.divisors.filter (fun k ↦ t < n / k),
        (ArithmeticFunction.moebius (n / k) : ℝ) := by
  have hzero : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.one_apply_ne (show n ≠ 1 by omega),
      ArithmeticFunction.intCoe_apply] at h
    exact h
  have h := sum_filter_add_sum_filter_not n.divisors (· ≤ t)
    (fun d ↦ (ArithmeticFunction.moebius d : ℝ))
  simp only [not_le] at h
  rw [hzero] at h
  simp only [sum_filter] at h ⊢
  rw [Nat.sum_div_divisors n
    (fun d ↦ if t < d then (ArithmeticFunction.moebius d : ℝ) else 0)]
  linarith

end LeanLab.LPZ2007.SplitDensity837
