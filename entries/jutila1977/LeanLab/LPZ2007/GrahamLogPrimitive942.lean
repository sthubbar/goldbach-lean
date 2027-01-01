module

public import LeanLab.HelfgottArcs.Mobius325
public import LeanLab.LPZ2007.GrahamConvolution942
public import LeanLab.LPZ2007.GrahamFinite942
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
An elementary uniform bound for Graham's single logarithmic Möbius weight.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The harmonic number at the natural floor differs from the logarithm
plus Euler's constant by at most two over the argument. This is the
elementary harmonic smoothing error used for the zero-free independent
bound on Graham 1978, page 86 display 10 with modulus one. -/
theorem graham_harmonic_floor_error {x : ℝ} (hx : 1 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ 2 / x := by
  let n := ⌊x⌋₊
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxr : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiff : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n : ℝ) + 1) hn0)
    rw [Real.log_div (by positivity) hn0.ne'] at h
    convert h using 1
    field_simp
    ring
  have hlow := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhigh := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [Real.eulerMascheroniSeq] at hlow
  simp only [Real.eulerMascheroniSeq', (show n ≠ 0 by omega), ite_false] at hhigh
  have hlog₁ := Real.log_le_log hn0 hnr
  have hlog₂ := Real.log_le_log hx0 hxr.le
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv : 1 / (n : ℝ) ≤ 2 / x := by
    rw [div_le_div_iff₀ hn0 hx0]
    linarith
  change |(harmonic n : ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- Graham 1978 page 86 display 10 implies a uniform bound for the
logarithmically weighted reciprocal Möbius sum at modulus one. The weaker
bound of four follows just from harmonic smoothing and Möbius inversion. -/
theorem graham_moebius_log_weight_uniform {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊x⌋₊, ((μ d : ℤ) : ℝ) / d * Real.log (x / d)| ≤ 4 := by
  let N := ⌊x⌋₊
  let γ := Real.eulerMascheroniConstant
  let a (d : ℕ) : ℝ := (μ d : ℝ) / d
  let L := ∑ d ∈ Ioc 0 N, a d * Real.log (x / d)
  let F := ∑ d ∈ Ioc 0 N, a d
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hI (M : ℕ) : Ioc 0 M = Icc 1 M := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hH (M : ℕ) : (∑ b ∈ Ioc 0 M, (ζ : ArithmeticFunction ℂ) b / b) =
      (harmonic M : ℂ) := by
    have he : (∑ b ∈ Ioc 0 M, (ζ : ArithmeticFunction ℂ) b / b) =
        ∑ b ∈ Ioc 0 M, (b : ℂ)⁻¹ := by
      apply sum_congr rfl
      intro b hb
      rw [natCoe_apply, zeta_apply_ne (mem_Ioc.mp hb).1.ne', Nat.cast_one, one_div]
    rw [he, hI, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp
  have hs : (∑ d ∈ Ioc 0 N, a d * (harmonic (N / d) : ℝ)) = 1 := by
    have hc := graham_reciprocal_convolution N (μ : ArithmeticFunction ℂ) (ζ : ArithmeticFunction ℂ)
    rw [coe_moebius_mul_coe_zeta,
      sum_eq_single_of_mem 1 (mem_Ioc.mpr ⟨Nat.zero_lt_one, hN⟩)] at hc
    · simp only [one_apply, Nat.cast_one, div_one, hH, intCoe_apply] at hc
      apply Complex.ofReal_injective
      dsimp only [a]
      push_cast
      exact hc.symm
    · intro i _ hi
      simp [one_apply_ne hi]
  have hF : |F| ≤ 1 := by
    have h := LeanLab.HelfgottArcs.Mobius325.granville_ramare_10_2 x 1
    simpa [F, a, N, hI] using h
  have heq : L + γ * F - 1 =
      ∑ d ∈ Ioc 0 N, a d * (Real.log (x / d) + γ - harmonic (N / d)) := by
    rw [← hs, show L = _ from rfl, show F = _ from rfl, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have herr : |L + γ * F - 1| ≤ 2 := by
    rw [heq]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, |a d * (Real.log (x / d) + γ - harmonic (N / d))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Ioc 0 N, (2 / x) := by
        apply sum_le_sum
        intro d hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
        have hdx : (d : ℝ) ≤ x :=
          (Nat.le_floor_iff' (mem_Ioc.mp hd).1.ne').mp (mem_Ioc.mp hd).2
        have h := graham_harmonic_floor_error ((one_le_div hd0).mpr hdx)
        rw [Nat.floor_div_natCast] at h
        have hs : Real.log (x / d) + γ - harmonic (N / d) =
            -((harmonic (N / d) : ℝ) - Real.log (x / d) - γ) := by ring
        have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        dsimp only [a]
        rw [abs_mul, abs_div, abs_of_pos hd0, hs, abs_neg]
        refine (mul_le_mul ((div_le_div_of_nonneg_right hμ hd0.le)) h
          (abs_nonneg _) (by positivity)).trans_eq ?_
        field_simp
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
        have hNx := Nat.floor_le hx0.le
        calc
          _ ≤ x * (2 / x) := mul_le_mul_of_nonneg_right hNx (by positivity)
          _ = _ := by field_simp
  have hγ : |γ| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [γ]; linarith [Real.one_half_lt_eulerMascheroniConstant])]
    dsimp [γ]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hγF : |γ * F| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hγ hF (abs_nonneg _) zero_le_one
  change |L| ≤ _
  rw [abs_le] at herr hγF ⊢
  constructor <;> linarith

/-- The Graham correlation has a linear error in both product regimes
when the lower cutoff is strictly between one and two. See Graham 1978,
page 84 Theorem and page 89 display 16. -/
theorem graham_bilinear_lower_cutoff_below_two {z₁ z₂ : ℝ}
    (h₁ : 1 < z₁) (h₁₂ : z₁ ≤ z₂) (h₂ : z₁ < 2) {m : ℕ} (hm : z₂ ≤ (m : ℝ)) :
    |(∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁),
        (μ d : ℝ) * Real.log (z₁ / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ ↦ (e : ℝ) ≤ z₂),
        (μ e : ℝ) * Real.log (z₂ / e))) -
      (m : ℝ) * Real.log z₁| ≤ 9 * (m : ℝ) := by
  let W (z : ℝ) (n : ℕ) :=
    ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)
  let S := ∑ n ∈ Icc 2 m, W z₁ n * W z₂ n
  let H := ∑ e ∈ Ioc 0 ⌊z₂⌋₊, (μ e : ℝ) / e * Real.log (z₂ / e)
  let R := ∑ d ∈ Ioc 0 ⌊z₁⌋₊, ∑ e ∈ Ioc 0 ⌊z₂⌋₊,
    ((μ d : ℝ) * Real.log (z₁ / d)) * ((μ e : ℝ) * Real.log (z₂ / e)) *
      ((m : ℝ) / d.lcm e)
  have hz₂ : 1 ≤ z₂ := h₁.le.trans h₁₂
  have hlog : 0 ≤ Real.log z₁ := Real.log_nonneg h₁.le
  have hlog₁ : Real.log z₁ ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h₁)]
  have hm₁ : 1 ≤ m := by exact_mod_cast hz₂.trans hm
  have hfloor : ⌊z₁⌋₊ = 1 := by
    have hn₁ : 1 ≤ ⌊z₁⌋₊ := Nat.le_floor (by simpa using h₁.le)
    have hn₂ : ⌊z₁⌋₊ < 2 :=
      (Nat.floor_lt (zero_le_one.trans h₁.le)).mpr (by exact_mod_cast h₂)
    omega
  have hsingle : Finset.Ioc 0 (1 : ℕ) = {1} := by decide
  have hMain : R = (m : ℝ) * Real.log z₁ * H := by
    dsimp only [R, H]
    rw [hfloor, hsingle, sum_singleton, moebius_apply_one]
    simp only [Int.cast_one, Nat.cast_one, div_one, one_mul, Nat.lcm_one_left, mul_sum]
    exact sum_congr rfl (fun _ _ ↦ by ring)
  have hsplit : (∑ n ∈ Ioc 0 m, W z₁ n * W z₂ n) = Real.log z₁ * Real.log z₂ + S := by
    have hset : insert 1 (Icc 2 m) = Ioc 0 m := by
      ext n
      simp only [mem_insert, mem_Icc, mem_Ioc]
      omega
    rw [← hset, sum_insert (by simp)]
    simp [S, W, sum_filter, h₁.le, hz₂]
  have hbudget : z₁ * z₂ ≤ 2 * (m : ℝ) :=
    mul_le_mul h₂.le hm (by linarith) (by norm_num)
  have hw := graham_log_bilinear_rounding_le m h₁.le hz₂
  change |(∑ n ∈ Ioc 0 m, W z₁ n * W z₂ n) - R| ≤ _ at hw
  rw [hsplit] at hw
  have hv : |Real.log z₁ * Real.log z₂| ≤ 2 * (m : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hlog (Real.log_nonneg hz₂))]
    exact (mul_le_mul (Real.log_le_self (by linarith)) (Real.log_le_self (by linarith))
      (Real.log_nonneg hz₂) (by linarith)).trans hbudget
  have hR : |S - R| ≤ 4 * (m : ℝ) := by
    rw [show S - R =
      (Real.log z₁ * Real.log z₂ + S - R) - Real.log z₁ * Real.log z₂ by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hH : |H - 1| ≤ 5 := by
    have hh := graham_moebius_log_weight_uniform hz₂
    change |H| ≤ 4 at hh
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have hM : |R - (m : ℝ) * Real.log z₁| ≤ 5 * (m : ℝ) := by
    rw [hMain, show (m : ℝ) * Real.log z₁ * H - (m : ℝ) * Real.log z₁ =
      ((m : ℝ) * Real.log z₁) * (H - 1) by ring, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog₁) hH
      (abs_nonneg _) (Nat.cast_nonneg m)).trans_eq (mul_comm _ _)
  change |S - (m : ℝ) * Real.log z₁| ≤ _
  exact (abs_sub_le S R _).trans (by linarith)

end LeanLab.LPZ2007.SplitDensity837
