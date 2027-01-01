module

public import LeanLab.LPZ2007.GrahamFinite939
public import LeanLab.PNTPort.BV.Helpers
public import LeanLab.PNTPort.StrongPNT.Bridge
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
The von Mangoldt part of the Graham bilinear estimate.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- Abel summation of the logarithmic cutoff. A linear bound for the partial sums
gives the same linear bound after the logarithmic weighting. This is the weighted prime
sum used in Graham 1978, page 91, before display 20. -/
theorem sum_log_weight_le_of_summatory_le_t939 (c : ℕ → ℝ) (hc : c 0 = 0)
    {z A : ℝ} (hz : 1 ≤ z)
    (hs : ∀ t ∈ Set.Ioc (1 : ℝ) z, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) ≤ A * t) :
    (∑ n ∈ Ioc 0 ⌊z⌋₊, c n * Real.log (z / (n : ℝ))) ≤ A * (z - 1) := by
  let F (t : ℝ) : ℝ := Real.log z - Real.log t
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt F (-(t⁻¹)) t := by
    change HasDerivAt ((fun _ : ℝ => Real.log z) - Real.log) (-(t⁻¹)) t
    simpa only [zero_sub] using
      (hasDerivAt_const t (Real.log z)).sub (Real.hasDerivAt_log ht.ne')
  have hcontinuous : ContinuousOn (fun t : ℝ => -(t⁻¹)) (Set.Icc 1 z) :=
    (continuousOn_id.inv₀ (fun t ht => (zero_lt_one.trans_le ht.1).ne')).neg
  have hJ : MeasureTheory.IntegrableOn (deriv F) (Set.Icc 1 z) :=
    (hcontinuous.integrableOn_compact isCompact_Icc).congr_fun
      (fun t ht => (hderiv t (zero_lt_one.trans_le ht.1)).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ (f := F) c hc z
    (fun t ht => (hderiv t (zero_lt_one.trans_le ht.1)).differentiableAt) hJ
  have hFz : F z = 0 := sub_self _
  rw [hFz, zero_mul, zero_sub] at habel
  have hlhs : (∑ n ∈ Ioc 0 ⌊z⌋₊, c n * Real.log (z / (n : ℝ))) =
      ∑ n ∈ Icc 0 ⌊z⌋₊, F n * c n := by
    rw [← add_sum_Ioc_eq_sum_Icc (f := fun n : ℕ => F n * c n) (Nat.zero_le _), hc,
      mul_zero, zero_add]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
    rw [Real.log_div (by linarith : z ≠ 0) hn0, mul_comm]
  have hI : MeasureTheory.IntegrableOn
      (fun t => deriv F t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) (Set.Ioc 1 z) :=
    (integrableOn_mul_sum_Icc c zero_le_one hJ).mono_set Set.Ioc_subset_Icc_self
  rw [hlhs, habel, ← MeasureTheory.integral_neg]
  have hconstant : MeasureTheory.IntegrableOn (fun _ : ℝ => A) (Set.Ioc 1 z) :=
    MeasureTheory.integrableOn_const measure_Ioc_lt_top.ne
  calc
    _ ≤ ∫ _t in Set.Ioc (1 : ℝ) z, A := by
      refine MeasureTheory.setIntegral_mono_on hI.neg hconstant measurableSet_Ioc ?_
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [(hderiv t ht0).deriv, neg_mul, neg_neg, ← div_eq_inv_mul]
      exact (div_le_iff₀ ht0).mpr (hs t ht)
    _ = A * (z - 1) := by
      rw [← intervalIntegral.integral_of_le hz, intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- On a prime power the truncated logarithmic Möbius sum is the smaller of
the cutoff logarithm and the prime logarithm. Graham 1978, page 91, before display 20. -/
theorem sum_log_moebius_cutoff_prime_pow_t939 {p k : ℕ} (hp : Nat.Prime p)
    (hk : 0 < k) {z : ℝ} (hz : 1 ≤ z) :
    (∑ d ∈ (p ^ k).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
        min (Real.log z) (Real.log (p : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sum_filter, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hrest : (∑ i ∈ range j, if ((p ^ (i + 1 + 1) : ℕ) : ℝ) ≤ z then
      (ArithmeticFunction.moebius (p ^ (i + 1 + 1)) : ℝ) *
        Real.log (z / ((p ^ (i + 1 + 1) : ℕ) : ℝ)) else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hμ := ArithmeticFunction.moebius_apply_prime_pow hp
      (by omega : i + 1 + 1 ≠ 0)
    simp [hμ]
  rw [hrest]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hz0 : 0 < z := by linarith
  by_cases hpz : (p : ℝ) ≤ z
  · have hlog := Real.log_le_log hp0 hpz
    simp [hpz, hz, ArithmeticFunction.moebius_apply_prime hp, min_eq_right hlog,
      Real.log_div hz0.ne' hp0.ne']
  · have hlog := Real.log_le_log hz0 (le_of_not_ge hpz)
    simp [hpz, hz, min_eq_left hlog]

/-- The von Mangoldt part of the large-product sum lies between the two
Chebyshev contributions, up to a linear lower error. Graham 1978, page 91. -/
theorem graham_log_vonMangoldt_bracket_t939 {m : ℕ} {z : ℝ} (hz : 1 ≤ z) (hzm : z ≤ m) :
    let W (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))
    Real.log z * Chebyshev.theta m - Real.log 4 * (z - 1) ≤
        (∑ n ∈ Icc 2 m, W n * ArithmeticFunction.vonMangoldt n) ∧
      (∑ n ∈ Icc 2 m, W n * ArithmeticFunction.vonMangoldt n) ≤
        Real.log z * Chebyshev.psi m := by
  dsimp only
  let W (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
    (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))
  let c (n : ℕ) := if n.Prime then Real.log (n : ℝ) else 0
  change Real.log z * Chebyshev.theta m - Real.log 4 * (z - 1) ≤
      (∑ n ∈ Icc 2 m, W n * ArithmeticFunction.vonMangoldt n) ∧
    (∑ n ∈ Icc 2 m, W n * ArithmeticFunction.vonMangoldt n) ≤
      Real.log z * Chebyshev.psi m
  have hz0 : 0 < z := by linarith
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hθ (t : ℝ) : (∑ n ∈ Ioc 0 ⌊t⌋₊, c n) = Chebyshev.theta t := by
    rw [Chebyshev.theta, sum_filter]
  have hweighted := sum_log_weight_le_of_summatory_le_t939 c hc0 hz
    (fun t ht => by
      rw [← add_sum_Ioc_eq_sum_Icc (f := c) (Nat.zero_le _), hc0, zero_add, hθ]
      exact Chebyshev.theta_le_log4_mul_x (by linarith [ht.1]))
  have hm : 1 ≤ m := by exact_mod_cast (hz.trans hzm)
  have hzfloor1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
  have hzfloorM : ⌊z⌋₊ ≤ m := by
    simpa using Nat.floor_le_floor hzm
  have hsplit (a : ℕ) (ha : 1 ≤ a) : Ioc 0 a = insert 1 (Icc 2 a) := by
    ext n
    simp only [mem_insert, mem_Icc, mem_Ioc]
    omega
  have hθm := hθ (m : ℝ)
  rw [Nat.floor_natCast, hsplit m hm, sum_insert (by simp), hc1, zero_add] at hθm
  have hψm : (∑ n ∈ Icc 2 m, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi m := by
    rw [Chebyshev.psi, Nat.floor_natCast, hsplit m hm, sum_insert (by simp)]
    simp
  have hWprime (p : ℕ) (hp : p.Prime) : W p = min (Real.log z) (Real.log (p : ℝ)) := by
    simpa [W] using
      (sum_log_moebius_cutoff_prime_pow_t939 (k := 1) hp (by decide) hz)
  have hWV (n : ℕ) : 0 ≤ W n * ArithmeticFunction.vonMangoldt n ∧
      W n * ArithmeticFunction.vonMangoldt n ≤ Real.log z * ArithmeticFunction.vonMangoldt n := by
    by_cases hn : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      rw [show W (p ^ k) = min (Real.log z) (Real.log (p : ℝ)) from
        sum_log_moebius_cutoff_prime_pow_t939 hp hk hz]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      exact ⟨mul_nonneg (le_min (Real.log_nonneg hz) (Real.log_nonneg hp1))
        ArithmeticFunction.vonMangoldt_nonneg,
        mul_le_mul_of_nonneg_right (min_le_left _ _) ArithmeticFunction.vonMangoldt_nonneg⟩
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  constructor
  · have hpcomp : ∀ n, W n * c n ≤ W n * ArithmeticFunction.vonMangoldt n := by
      intro n
      by_cases hp : n.Prime
      · simp [c, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simpa [c, hp] using (hWV n).1
    refine le_trans ?_ (sum_le_sum fun n _ => hpcomp n)
    have hprime : ∀ n, W n * c n =
        Real.log z * c n - if (n : ℝ) ≤ z then c n * Real.log (z / (n : ℝ)) else 0 := by
      intro n
      by_cases hp : n.Prime
      · rw [hWprime n hp]
        have hn0 : 0 < (n : ℝ) := by exact_mod_cast hp.pos
        by_cases hnz : (n : ℝ) ≤ z
        · rw [ite_eq_left hnz, min_eq_right (Real.log_le_log hn0 hnz), Real.log_div hz0.ne' hn0.ne']
          ring
        · simp [hnz, min_eq_left (Real.log_le_log hz0 (le_of_not_ge hnz))]
      · simp [c, hp]
    simp_rw [hprime]
    rw [sum_sub_distrib, ← mul_sum, hθm, ← sum_filter]
    have heq : (Icc 2 m).filter (fun n : ℕ => (n : ℝ) ≤ z) = Icc 2 ⌊z⌋₊ := by
      ext n
      simp only [mem_filter, mem_Icc, ← Nat.le_floor_iff hz0.le]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hzfloorM⟩, h.2⟩⟩
    rw [heq]
    rw [hsplit ⌊z⌋₊ hzfloor1, sum_insert (by simp), hc1, zero_mul, zero_add] at hweighted
    linarith only [hweighted]
  · exact (sum_le_sum fun n _ => (hWV n).2).trans (by rw [← mul_sum, hψm])

/-- Prime number theorem input with an arbitrary fixed natural logarithmic power.
This is the Chebyshev form used in Graham 1978, page 85, display 9. -/
theorem abs_psi_sub_le_log_pow_t939 (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      |Chebyshev.psi x - x| ≤ K * x / (Real.log (2 * x)) ^ A := by
  obtain ⟨c, hc, P, hP⟩ := LeanLab.PNTPort.psi_explicit_strong
  obtain ⟨Q, hQ, hE⟩ := LeanLab.PNTPort.BV.exp_neg_sqrt_log_le c hc (A : ℝ)
  let B := max P 0 * Q
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) hQ.le
  refine ⟨(B + 1) * 2 ^ A, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hD0 := pow_pos hlog A
  have hlog2 : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx0.ne'
  by_cases hx2 : 2 ≤ x
  · have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hD : (Real.log (2 * x)) ^ A ≤ 2 ^ A * (Real.log x) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlog.le (by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2]) _
    have hE' := hE x hx2
    rw [Real.rpow_natCast] at hE'
    calc
      _ ≤ P * x * Real.exp (-c * Real.sqrt (Real.log x)) := hP x hx2
      _ ≤ max P 0 * x * (Q / (Real.log x) ^ A) := by
        gcongr
        exact le_max_left _ _
      _ = (B * x * 2 ^ A) / (2 ^ A * (Real.log x) ^ A) := by
        dsimp [B]
        field_simp
      _ ≤ (B * x * 2 ^ A) / (Real.log (2 * x)) ^ A :=
        div_le_div_of_nonneg_left (by positivity) hD0 hD
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hD0.le
        rw [show B * x * 2 ^ A = B * 2 ^ A * x by ring]
        gcongr
        linarith
  · rw [Chebyshev.psi_eq_zero_of_lt_two (lt_of_not_ge hx2), zero_sub, abs_neg,
      abs_of_pos hx0, le_div_iff₀ hD0]
    have hD : (Real.log (2 * x)) ^ A ≤ (2 : ℝ) ^ A := by
      refine pow_le_pow_left₀ hlog.le ?_ _
      linarith [Real.log_le_sub_one_of_pos hx0,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ x * 2 ^ A := mul_le_mul_of_nonneg_left hD hx0.le
      _ = 1 * 2 ^ A * x := by ring
      _ ≤ _ := by gcongr; linarith

/-- The von Mangoldt main term has a uniform linear error in the full cutoff range.
Graham 1978, page 91, the terms surrounding display 20. -/
theorem graham_log_vonMangoldt_main_t939 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z : ℝ), 1 ≤ z → z ≤ m →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) *
            ArithmeticFunction.vonMangoldt n) - (m : ℝ) * Real.log z| ≤ C * (m : ℝ) := by
  obtain ⟨K, hK, hP⟩ := abs_psi_sub_le_log_pow_t939 1
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K + 2 * E + Real.log 4 + 1, by positivity, fun m z hz hzm => ?_⟩
  obtain ⟨hlower, hupper⟩ := graham_log_vonMangoldt_bracket_t939 hz hzm
  have hm : (1 : ℝ) ≤ m := hz.trans hzm
  have hm0 : (0 : ℝ) < m := by positivity
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hlogm : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlogzm : Real.log z ≤ Real.log (m : ℝ) := Real.log_le_log (by linarith) hzm
  have hlogz2m : Real.log z ≤ Real.log (2 * (m : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hPerr : |Chebyshev.psi (m : ℝ) - (m : ℝ)| * Real.log z ≤ K * (m : ℝ) := by
    calc
      _ ≤ (K * (m : ℝ) / Real.log (2 * (m : ℝ))) * Real.log (2 * (m : ℝ)) :=
        mul_le_mul (by simpa using hP (m : ℝ) hm) hlogz2m hlogz (by positivity)
      _ = _ := div_mul_cancel₀ _ hlogm.ne'
  have hψθ : Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ) ≤ E * Real.sqrt (m : ℝ) :=
    (hD (m : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hlogsqrt : Real.log z ≤ 2 * Real.sqrt (m : ℝ) := by
    have h := Real.log_le_rpow_div hm0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hgap : (Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ)) * Real.log z ≤
      (2 * E) * (m : ℝ) := by
    calc
      _ ≤ (E * Real.sqrt (m : ℝ)) * (2 * Real.sqrt (m : ℝ)) :=
        mul_le_mul hψθ hlogsqrt hlogz (by positivity)
      _ = _ := by
        rw [show E * Real.sqrt (m : ℝ) * (2 * Real.sqrt (m : ℝ)) =
          (2 * E) * (Real.sqrt (m : ℝ)) ^ 2 by ring, Real.sq_sqrt hm0.le]
  have hh : (Chebyshev.psi (m : ℝ) - (m : ℝ)) * Real.log z ≤ K * (m : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hlogz).trans hPerr
  have hl : ((m : ℝ) - Chebyshev.theta (m : ℝ)) * Real.log z ≤ (K + 2 * E) * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (neg_le_abs (Chebyshev.psi (m : ℝ) - (m : ℝ))) hlogz
    linarith only [h, hPerr, hgap]
  have hzerr : Real.log 4 * (z - 1) ≤ Real.log 4 * (m : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) h4
  have hextra : 0 ≤ (2 * E + Real.log 4 + 1) * (m : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith only [hlower, hupper, hh, hl, hzerr, hextra, hm0]

/-- After extracting the von Mangoldt main term, the remaining error is the
bilinear complementary-divisor term. Graham 1978, pages 90 and 91, displays 19 and 20. -/
theorem graham_bilinear_reduce_complement_t939 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z₁ z₂ : ℝ), 1 ≤ z₁ → z₁ ≤ m → 0 < z₂ →
      let W (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))
      let T (n : ℕ) := ∑ k ∈ n.divisors.filter (fun k : ℕ => z₂ < ((n / k : ℕ) : ℝ)),
        (ArithmeticFunction.moebius (n / k) : ℝ) * Real.log (((n / k : ℕ) : ℝ) / z₂)
      |(∑ n ∈ Icc 2 m, W z₁ n * W z₂ n) - (m : ℝ) * Real.log z₁| ≤
        C * (m : ℝ) + |∑ n ∈ Icc 2 m, W z₁ n * T n| := by
  obtain ⟨C, hC, hmain⟩ := graham_log_vonMangoldt_main_t939
  refine ⟨C, hC, fun m z₁ z₂ hz₁ hz₁m hz₂ => ?_⟩
  let W (z : ℝ) (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
    (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))
  let T (n : ℕ) := ∑ k ∈ n.divisors.filter (fun k : ℕ => z₂ < ((n / k : ℕ) : ℝ)),
    (ArithmeticFunction.moebius (n / k) : ℝ) * Real.log (((n / k : ℕ) : ℝ) / z₂)
  have hsplit : (∑ n ∈ Icc 2 m, W z₁ n * W z₂ n) =
      (∑ n ∈ Icc 2 m, W z₁ n * ArithmeticFunction.vonMangoldt n) +
        ∑ n ∈ Icc 2 m, W z₁ n * T n := by
    calc
      _ = ∑ n ∈ Icc 2 m, W z₁ n * (ArithmeticFunction.vonMangoldt n + T n) := by
        refine sum_congr rfl fun n hn => congrArg (W z₁ n * ·) ?_
        exact sum_log_moebius_cutoff_eq_vonMangoldt_add_complement_t939 (mem_Icc.mp hn).1 hz₂
      _ = _ := by simp_rw [mul_add, sum_add_distrib]
  change |(∑ n ∈ Icc 2 m, W z₁ n * W z₂ n) - (m : ℝ) * Real.log z₁| ≤
    C * (m : ℝ) + |∑ n ∈ Icc 2 m, W z₁ n * T n|
  rw [hsplit, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (hmain m z₁ hz₁ hz₁m) le_rfl)

/-- Divide a finite hyperbola at a chosen first factor. This is used to isolate
the Chebyshev terms in the quantitative Möbius bound of Graham 1978, page 85,
display 6. -/
theorem sum_hyperbola_split_t939 {m y : ℕ} (hy : y ≤ m) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Ioc 0 m, ∑ k ∈ Ioc 0 (m / d), f d k) =
      (∑ d ∈ Ioc 0 y, ∑ k ∈ Ioc 0 (m / d), f d k) +
        ∑ k ∈ Ioc 0 (m / (y + 1)), ∑ d ∈ Ioc y (m / k), f d k := by
  rw [← sum_Ioc_consecutive (fun d => ∑ k ∈ Ioc 0 (m / d), f d k) (Nat.zero_le y) hy]
  congr 1
  apply sum_comm'
  intro d k
  simp only [mem_Ioc]
  constructor
  · rintro ⟨⟨hyd, _⟩, hk0, hkd⟩
    have hd0 : 0 < d := by omega
    have hmul := (Nat.le_div_iff_mul_le hd0).mp hkd
    exact ⟨⟨hyd, (Nat.le_div_iff_mul_le hk0).mpr (mul_comm k d ▸ hmul)⟩, hk0,
      (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr
        ((Nat.mul_le_mul_left k (Nat.succ_le_of_lt hyd)).trans hmul)⟩
  · rintro ⟨⟨hyd, hdk⟩, hk0, _⟩
    have hmul := (Nat.le_div_iff_mul_le hk0).mp hdk
    have hd0 : 0 < d := by omega
    exact ⟨⟨hyd, (Nat.le_mul_of_pos_right _ hk0).trans hmul⟩, hk0,
      (Nat.le_div_iff_mul_le hd0).mpr (mul_comm d k ▸ hmul)⟩

/-- Harmonic von Mangoldt weights grow at most logarithmically. This follows
from the floor-weighted divisor identity and the linear Chebyshev bound. It is used
for the quantitative Möbius input in Graham 1978, page 85, display 6. -/
theorem sum_vonMangoldt_div_le_t939 {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤
      Real.log (m : ℝ) + Real.log 4 + 4 := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hset (N : ℕ) :
      (∑ n ∈ Ioc 0 N, (ArithmeticFunction.zeta n : ℝ)) = (N : ℝ) := by
    calc
      _ = ∑ _n ∈ Ioc 0 N, (1 : ℝ) := by
        refine sum_congr rfl fun n hn => ?_
        simp [ArithmeticFunction.zeta_apply, (mem_Ioc.mp hn).1.ne']
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
  have hconv := sum_convolution_Ioc_eq_t939 m ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
  rw [ArithmeticFunction.vonMangoldt_mul_zeta] at hconv
  simp only [ArithmeticFunction.log_apply, ArithmeticFunction.natCoe_apply, hset] at hconv
  have hlog :
      (∑ n ∈ Ioc 0 m, Real.log (n : ℝ)) ≤ (m : ℝ) * Real.log (m : ℝ) := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simpa only [Nat.floor_natCast] using Real.sum_log_le' hmR
  have hfloor (n : ℕ) :
      (m : ℝ) / (n : ℝ) ≤ ((m / n : ℕ) : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((m : ℝ) / (n : ℝ))
    rw [Nat.floor_div_eq_div] at h
    exact h.le
  have hsum :
      (∑ n ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt n * ((m : ℝ) / (n : ℝ))) ≤
        (∑ n ∈ Ioc 0 m, Real.log (n : ℝ)) + Chebyshev.psi (m : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt n * (((m / n : ℕ) : ℝ) + 1) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hfloor n) ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by
        simp_rw [mul_add, mul_one, sum_add_distrib]
        rw [← hconv, Chebyshev.psi, Nat.floor_natCast]
  have hCheb := Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ m by positivity)
  have hsum' :
      (∑ n ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt n * ((m : ℝ) / (n : ℝ))) ≤
        (m : ℝ) * (Real.log (m : ℝ) + Real.log 4 + 4) := by
    linarith
  apply (mul_le_mul_iff_of_pos_left hm0).mp
  rw [mul_sum]
  convert hsum' using 1
  refine sum_congr rfl fun n _ => ?_
  ring

/-- The absolute Chebyshev increment has a logarithmic harmonic bound and
a linear unweighted bound. These bounds support Graham 1978, page 85, display 6. -/
theorem sum_abs_vonMangoldt_sub_one_bounds_t939 {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 0 m, |ArithmeticFunction.vonMangoldt n - 1| / (n : ℝ)) ≤
      2 * Real.log (m : ℝ) + Real.log 4 + 5 ∧
    (∑ n ∈ Ioc 0 m, |ArithmeticFunction.vonMangoldt n - 1|) ≤
      (Real.log 4 + 5) * (m : ℝ) := by
  have hpoint (n : ℕ) : |ArithmeticFunction.vonMangoldt n - 1| ≤
      ArithmeticFunction.vonMangoldt n + 1 := by
    simpa [abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
      using abs_sub (ArithmeticFunction.vonMangoldt n) (1 : ℝ)
  constructor
  · have hI : Ioc 0 m = Icc 1 m := by ext n; simp; omega
    have hsum : (∑ n ∈ Ioc 0 m, 1 / (n : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
      rw [hI]
      simpa [harmonic_eq_sum_Icc, one_div] using harmonic_le_one_add_log m
    calc
      _ ≤ ∑ n ∈ Ioc 0 m, (ArithmeticFunction.vonMangoldt n + 1) / (n : ℝ) :=
        sum_le_sum fun n _ => div_le_div_of_nonneg_right (hpoint n) (by positivity)
      _ = (∑ n ∈ Ioc 0 m, ArithmeticFunction.vonMangoldt n / (n : ℝ)) +
          (∑ n ∈ Ioc 0 m, 1 / (n : ℝ)) := by simp_rw [add_div, sum_add_distrib]
      _ ≤ _ := by linarith only [sum_vonMangoldt_div_le_t939 hm, hsum]
  · calc
      _ ≤ ∑ n ∈ Ioc 0 m, (ArithmeticFunction.vonMangoldt n + 1) :=
        sum_le_sum fun n _ => hpoint n
      _ = Chebyshev.psi (m : ℝ) + (m : ℝ) := by
        rw [sum_add_distrib, Chebyshev.psi, Nat.floor_natCast, sum_const,
          nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
      _ ≤ _ := by linarith [Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) m)]

/-- Finite partial summation with a logarithmic weight. This is the discrete
remainder term in the quantitative Möbius input, Graham 1978, page 85, display 6. -/
theorem sum_log_ratio_eq_partial_sums_t939 (c : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 0 m, c n * Real.log ((m : ℝ) / (n : ℝ))) =
      ∑ j ∈ Ico 1 m, (∑ n ∈ Ioc 0 j, c n) *
        (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm' : 1 ≤ m
    · have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm'
      have hms0 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le m), sum_insert (by simp),
        Real.log_div_self, mul_zero, zero_add, sum_Ico_succ_top hm', ← ih hm', sum_mul,
        ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
      rw [Real.log_div hms0.ne' hn0, Real.log_div hm0.ne' hn0]
      ring
    · have : m = 0 := by omega
      subst m
      simp [Nat.Ioc_succ_singleton]

/-- The floor sum of the Chebyshev discrepancies splits into a short Möbius
sum and a complementary sum over von Mangoldt weights. This is the finite
hyperbola step for Graham 1978, page 85, display 6. -/
theorem sum_moebius_psi_discrepancies_split_t939 {m y : ℕ} (hy : y ≤ m) :
    let E (k : ℕ) := Chebyshev.psi (k : ℝ) - (k : ℝ)
    let M (k : ℕ) := ∑ d ∈ Ioc 0 k, (ArithmeticFunction.moebius d : ℝ)
    (∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) * E (m / d)) =
      (∑ d ∈ Ioc 0 y, (ArithmeticFunction.moebius d : ℝ) * E (m / d)) +
        ∑ k ∈ Ioc 0 (m / (y + 1)), (ArithmeticFunction.vonMangoldt k - 1) *
          (M (m / k) - M y) := by
  dsimp only
  let E (k : ℕ) := Chebyshev.psi (k : ℝ) - (k : ℝ)
  let M (k : ℕ) := ∑ d ∈ Ioc 0 k, (ArithmeticFunction.moebius d : ℝ)
  change (∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) * E (m / d)) =
    (∑ d ∈ Ioc 0 y, (ArithmeticFunction.moebius d : ℝ) * E (m / d)) +
      ∑ k ∈ Ioc 0 (m / (y + 1)), (ArithmeticFunction.vonMangoldt k - 1) *
        (M (m / k) - M y)
  have hE (N : ℕ) : E N = ∑ k ∈ Ioc 0 N, (ArithmeticFunction.vonMangoldt k - 1) := by
    dsimp [E, Chebyshev.psi]
    rw [Nat.floor_natCast, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ioc, Nat.sub_zero]
  simp_rw [hE, mul_sum]
  rw [sum_hyperbola_split_t939 hy]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk0 := (mem_Ioc.mp hk).1
  have hky := (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mp (mem_Ioc.mp hk).2
  have hymk : y ≤ m / k :=
    (Nat.le_div_iff_mul_le hk0).mpr ((Nat.mul_le_mul_right k (Nat.le_succ y)).trans
      (mul_comm k (y + 1) ▸ hky))
  rw [← show (∑ d ∈ Ioc y (m / k), (ArithmeticFunction.moebius d : ℝ)) =
    M (m / k) - M y by
      dsimp [M]
      linarith only [sum_Ioc_consecutive (fun d => (ArithmeticFunction.moebius d : ℝ))
        (Nat.zero_le y) hymk]]
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  ring

/-- Geometry of the subpower cutoff in the hyperbola argument for the
logarithmic Möbius saving. This supports Graham 1978, page 85, display 6. -/
theorem moebius_hyperbola_cutoff_geometry_t939 {m : ℕ}
    (hm : 16 ≤ Real.log (2 * (m : ℝ))) :
    let L := Real.log (2 * (m : ℝ))
    let v := Real.sqrt L
    let b := ⌊Real.exp v⌋₊
    let y := m / (b + 1)
    let B := m / (y + 1)
    1 ≤ y ∧ y < m ∧ 1 ≤ B ∧ Real.log (B : ℝ) ≤ v ∧
      (y : ℝ) * (B : ℝ) ≤ (m : ℝ) ∧ L / 2 ≤ Real.log (2 * (y : ℝ)) ∧
      (∀ d ∈ Ioc 0 y, v ≤ Real.log (2 * ((m / d : ℕ) : ℝ))) ∧
      (∀ k ∈ Ioc 0 B, L / 2 ≤ Real.log (2 * ((m / k : ℕ) : ℝ))) := by
  let L := Real.log (2 * (m : ℝ))
  let v := Real.sqrt L
  let b := ⌊Real.exp v⌋₊
  let y := m / (b + 1)
  let B := m / (y + 1)
  change 1 ≤ y ∧ y < m ∧ 1 ≤ B ∧ Real.log (B : ℝ) ≤ v ∧
    (y : ℝ) * (B : ℝ) ≤ (m : ℝ) ∧ L / 2 ≤ Real.log (2 * (y : ℝ)) ∧
    (∀ d ∈ Ioc 0 y, v ≤ Real.log (2 * ((m / d : ℕ) : ℝ))) ∧
    (∀ k ∈ Ioc 0 B, L / 2 ≤ Real.log (2 * ((m / k : ℕ) : ℝ)))
  have hL : 16 ≤ L := hm
  have hm0 : 0 < m := by
    by_contra! hn
    have hmz : m = 0 := by omega
    simp [hmz] at hm
    linarith
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hlogm : L = Real.log 2 + Real.log (m : ℝ) := Real.log_mul (by norm_num) hmR.ne'
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = L := Real.sq_sqrt (by linarith)
  have hv4 : 4 ≤ v := by
    by_contra! hv
    nlinarith [mul_pos (by linarith : 0 < 4 - v) (by linarith : 0 < 4 + v)]
  have hvL : v ≤ L / 4 := by nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv4)]
  have hev : 1 ≤ Real.exp v := (Real.one_le_exp_iff.mpr hv0)
  have hb1 : 1 ≤ b := Nat.le_floor (by simpa using hev)
  have hbL : (b : ℝ) ≤ Real.exp v := Nat.floor_le (by positivity)
  have hbU : Real.exp v < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb2 : ((b + 1 : ℕ) : ℝ) ≤ 2 * Real.exp v := by push_cast; linarith
  have hblog : Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log 2 + v := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((b + 1 : ℕ) : ℝ)) hb2
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  have hbmR : ((b + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    apply (Real.log_le_log_iff (by positivity) hmR).mp
    linarith
  have hbm : b + 1 ≤ m := by exact_mod_cast hbmR
  have hy1 : 1 ≤ y := Nat.div_pos hbm (Nat.succ_pos _)
  have hym : y < m := Nat.div_lt_self hm0 (by omega)
  have hyM : y ≤ m := hym.le
  have hB1 : 1 ≤ B := Nat.div_pos (Nat.succ_le_of_lt hym) (Nat.succ_pos _)
  have hBb : B ≤ b := by
    have hylt : m < (y + 1) * (b + 1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mp (show m / (b + 1) < y + 1 by omega)
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos y)).mpr
      (mul_comm (y + 1) (b + 1) ▸ hylt))
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast hB1
  have hBlog : Real.log (B : ℝ) ≤ v := by
    have := Real.log_le_log hBpos
      ((show (B : ℝ) ≤ b by exact_mod_cast hBb).trans hbL)
    rwa [Real.log_exp] at this
  have hyB : (y : ℝ) * (B : ℝ) ≤ (m : ℝ) := by
    have hB := Nat.div_mul_le_self m (y + 1)
    have hyB' : y * B ≤ m := by
      calc
        y * B ≤ (y + 1) * B := Nat.mul_le_mul_right B (Nat.le_succ y)
        _ = B * (y + 1) := Nat.mul_comm _ _
        _ ≤ m := hB
    exact_mod_cast hyB'
  have hquot (k : ℕ) (hk0 : 0 < k) (hkm : k ≤ m) :
      Real.log (m : ℝ) - Real.log (k : ℝ) ≤ Real.log (2 * ((m / k : ℕ) : ℝ)) := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hq : 1 ≤ m / k := Nat.div_pos hkm hk0
    have hqR : (1 : ℝ) ≤ (m / k : ℕ) := by exact_mod_cast hq
    have hright := Nat.lt_floor_add_one ((m : ℝ) / (k : ℝ))
    rw [Nat.floor_div_eq_div] at hright
    have h := Real.log_le_log (div_pos hmR hkR)
      (show (m : ℝ) / (k : ℝ) ≤ 2 * ((m / k : ℕ) : ℝ) by linarith)
    rwa [Real.log_div hmR.ne' hkR.ne'] at h
  refine ⟨hy1, hym, hB1, hBlog, hyB, ?_, ?_, ?_⟩
  · have h := hquot (b + 1) (Nat.succ_pos b) hbm
    change _ ≤ Real.log (2 * (y : ℝ)) at h
    linarith
  · intro d hd
    obtain ⟨hd0, hdy⟩ := mem_Ioc.mp hd
    have hyb : (b + 1) * y ≤ m := by
      simpa [y, mul_comm] using Nat.div_mul_le_self m (b + 1)
    have hqd : b + 1 ≤ m / d := (Nat.le_div_iff_mul_le hd0).mpr
      ((Nat.mul_le_mul_left (b + 1) hdy).trans hyb)
    have hqdR : ((b + 1 : ℕ) : ℝ) ≤ ((m / d : ℕ) : ℝ) := by exact_mod_cast hqd
    have hl := Real.log_le_log (Real.exp_pos v)
      (show Real.exp v ≤ 2 * ((m / d : ℕ) : ℝ) by push_cast at hqdR; linarith)
    rwa [Real.log_exp] at hl
  · intro k hk
    obtain ⟨hk0, hkB⟩ := mem_Ioc.mp hk
    have hkm : k ≤ m := hkB.trans (Nat.div_le_self _ _)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hlogk := Real.log_le_log hkR (show (k : ℝ) ≤ B by exact_mod_cast hkB)
    linarith [hquot k hk0 hkm]

/-- Control the logarithmic smoothing correction by the previous partial-sum
bound. This is used to increase the logarithmic saving in Graham 1978, page 85,
display 6. -/
theorem abs_sum_log_ratio_le_of_partial_sum_t939 (c : ℕ → ℝ) (k : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ n, |c n| ≤ 1)
    (hM : ∀ n : ℕ, 1 ≤ n →
      |∑ d ∈ Ioc 0 n, c d| ≤ C * (n : ℝ) / (Real.sqrt (Real.log (2 * (n : ℝ)))) ^ k)
    {m : ℕ} (hm : 1 ≤ m) :
    |∑ n ∈ Ioc 0 m, c n * Real.log ((m : ℝ) / (n : ℝ))| ≤
      Real.sqrt (m : ℝ) + (C * 2 ^ k * (m : ℝ)) /
        (Real.sqrt (Real.log (2 * (m : ℝ)))) ^ k := by
  let M (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, c d
  let v (n : ℕ) : ℝ := Real.sqrt (Real.log (2 * (n : ℝ)))
  let D (n : ℕ) : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)
  let r := ⌊Real.sqrt (m : ℝ)⌋₊
  let A : ℝ := C * 2 ^ k / v m ^ k
  have hmv : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hrm : r ≤ m := by
    have h : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
      (Real.sqrt_le_left hm0.le).mpr (by nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr hmv)])
    simpa only [r, Nat.floor_natCast] using Nat.floor_le_floor h
  have hA : 0 ≤ A := by positivity
  have hδ (n : ℕ) (hn : 1 ≤ n) : 0 ≤ D n ∧ D n ≤ 1 / (n : ℝ) := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hs0 : 0 < ((n + 1 : ℕ) : ℝ) := hn0.trans_le hn1
    have h := Real.log_le_sub_one_of_pos (div_pos hs0 hn0)
    rw [Real.log_div hs0.ne' hn0.ne', Nat.cast_add, Nat.cast_one, add_div,
      div_self hn0.ne'] at h
    exact ⟨sub_nonneg.mpr (Real.log_le_log hn0 hn1), by
      simpa only [D, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] using h⟩
  have hsmall (n : ℕ) (hn : 1 ≤ n) : |M n * D n| ≤ 1 := by
    have hMn : |M n| ≤ (n : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => hc d).trans ?_)
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [abs_mul, abs_of_nonneg (hδ n hn).1]
    calc
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul hMn (hδ n hn).2 (hδ n hn).1 hn0.le
      _ = _ := by field_simp
  have hlarge (n : ℕ) (hn : r < n) : |M n * D n| ≤ A := by
    have hn1 : 1 ≤ n := by omega
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hnr : Real.sqrt (m : ℝ) < (n : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hn))
    have hlog := Real.log_le_log (Real.sqrt_pos.mpr hm0) hnr.le
    rw [Real.log_sqrt hm0.le] at hlog
    have hLm : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hLn : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith)
    have hvn0 : 0 < v n := Real.sqrt_pos.mpr hLn
    have hvmn : v m ≤ 2 * v n := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [show (2 * v n) ^ 2 = 4 * Real.log (2 * (n : ℝ)) by
        rw [mul_pow, show v n ^ 2 = Real.log (2 * (n : ℝ)) from Real.sq_sqrt hLn.le]
        norm_num, Real.log_mul (by norm_num) hm0.ne', Real.log_mul (by norm_num) hn0.ne']
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [Real.log_nonneg hmv]
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvmn k
    rw [mul_pow] at hpow
    rw [abs_mul, abs_of_nonneg (hδ n hn1).1]
    calc
      _ ≤ (C * (n : ℝ) / v n ^ k) * (1 / (n : ℝ)) :=
        mul_le_mul (hM n hn1) (hδ n hn1).2 (hδ n hn1).1 (by positivity)
      _ = C * 2 ^ k / (2 ^ k * v n ^ k) := by field_simp
      _ ≤ A := by
        exact div_le_div_of_nonneg_left (by positivity)
          (pow_pos (Real.sqrt_pos.mpr (Real.log_pos (by linarith))) _) hpow
  rw [sum_log_ratio_eq_partial_sums_t939 c hm]
  change |∑ n ∈ Ico 1 m, M n * D n| ≤ Real.sqrt (m : ℝ) + (C * 2 ^ k * (m : ℝ)) / v m ^ k
  have hsub : Ico 1 m ⊆ Ioc 0 m := by
    intro n hn
    exact mem_Ioc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩
  have htail :
      (∑ n ∈ Ioc 0 m, |M n * D n|) ≤ Real.sqrt (m : ℝ) + (m : ℝ) * A := by
    rw [← sum_Ioc_consecutive (fun n => |M n * D n|) (Nat.zero_le r) hrm]
    apply add_le_add
    · calc
        _ ≤ ∑ _n ∈ Ioc 0 r, (1 : ℝ) := sum_le_sum fun n hn => hsmall n (mem_Ioc.mp hn).1
        _ = (r : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
        _ ≤ _ := Nat.floor_le (by positivity)
    · calc
        _ ≤ ∑ _n ∈ Ioc r m, A := sum_le_sum fun n hn => hlarge n (mem_Ioc.mp hn).1
        _ = ((m - r : ℕ) : ℝ) * A := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m r) hA
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans (htail.trans ?_))
  dsimp [A]
  ring_nf
  exact le_rfl

/-- Quantitative Möbius cancellation for every fixed logarithmic power.
Graham 1978, page 85, display 6. The hyperbola cutoff increases the saving
by one half of a logarithmic power at each induction step. -/
theorem abs_moebius_sum_le_sqrt_log_pow_t939 (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ)| ≤
        C * (m : ℝ) / (Real.sqrt (Real.log (2 * (m : ℝ)))) ^ k := by
  let M (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, (ArithmeticFunction.moebius d : ℝ)
  let v (n : ℕ) : ℝ := Real.sqrt (Real.log (2 * (n : ℝ)))
  change ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → |M m| ≤ C * (m : ℝ) / (v m) ^ k
  have htriv (n : ℕ) : |M n| ≤ (n : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ : ℕ => (1 : ℝ)) fun d _ => ?_).trans ?_)
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    · rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
  induction k with
  | zero =>
    exact ⟨1, by norm_num, fun m _ => by simpa using htriv m⟩
  | succ k ih =>
    obtain ⟨C, hC, hM⟩ := ih
    obtain ⟨P, hP0, hP⟩ := abs_psi_sub_le_log_pow_t939 (k + 1)
    obtain ⟨U, hU0, hU⟩ := LeanLab.PNTPort.BV.log_rpow_le_sqrt ((k : ℝ) / 2)
    let A := C * 2 ^ k
    let G := Real.log 4 + 5
    let J := 2 * U
    let R := 2 * P + A * (2 + 2 * G) + A + 2 * J
    have hG : 0 ≤ G := by dsimp [G]; positivity
    have hA : 0 ≤ A := by positivity
    have hJ : 0 ≤ J := by positivity
    have hR : 0 < R := by
      dsimp [R]
      positivity
    refine ⟨2 * R + (4 : ℝ) ^ (k + 1), by positivity, fun m hm => ?_⟩
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : 0 < (m : ℝ) := by linarith
    let L := Real.log (2 * (m : ℝ))
    have hL0 : 0 < L := Real.log_pos (by linarith)
    have hv0 : 0 < v m := Real.sqrt_pos.mpr hL0
    have hv2 : v m ^ 2 = L := Real.sq_sqrt hL0.le
    by_cases hL : 16 ≤ L
    · let b := ⌊Real.exp (v m)⌋₊
      let y := m / (b + 1)
      let B := m / (y + 1)
      have hgeo := moebius_hyperbola_cutoff_geometry_t939 hL
      change 1 ≤ y ∧ y < m ∧ 1 ≤ B ∧ Real.log (B : ℝ) ≤ v m ∧
        (y : ℝ) * (B : ℝ) ≤ (m : ℝ) ∧ L / 2 ≤ Real.log (2 * (y : ℝ)) ∧
        (∀ d ∈ Ioc 0 y, v m ≤ Real.log (2 * ((m / d : ℕ) : ℝ))) ∧
        (∀ n ∈ Ioc 0 B, L / 2 ≤ Real.log (2 * ((m / n : ℕ) : ℝ))) at hgeo
      obtain ⟨hy, hym, hB, hBlog, hyB, hylog, hdlog, hqlog⟩ := hgeo
      have hBm : B ≤ m := Nat.div_le_self _ _
      have hv1 : 1 ≤ v m := (Real.le_sqrt (by norm_num) hL0.le).mpr (by linarith)
      let Z := (m : ℝ) / v m ^ k
      let W := Z * v m
      have hZ : 0 ≤ Z := by positivity
      have hW : 0 ≤ W := by positivity
      have hZW : Z ≤ W := le_mul_of_one_le_right hZ hv1
      have hscale : W = (m : ℝ) * (v m) ^ 2 / v m ^ (k + 1) := by
        dsimp [W, Z]
        rw [pow_succ]
        field_simp
        ring
      have hlogm : Real.log (m : ℝ) = L - Real.log 2 := by
        dsimp [L]
        rw [Real.log_mul (by norm_num) hm0.ne']
        ring
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have hlogLower : v m ^ 2 / 2 ≤ Real.log (m : ℝ) := by
        rw [hv2, hlogm]
        linarith
      have hharm (n : ℕ) :
          (∑ i ∈ Ioc 0 n, 1 / (i : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
        have hr : Ioc 0 n = Icc 1 n := by ext i; simp; omega
        rw [hr]
        simpa [harmonic_eq_sum_Icc, one_div] using harmonic_le_one_add_log n
      let E (n : ℕ) := Chebyshev.psi (n : ℝ) - (n : ℝ)
      let F (n : ℕ) := ArithmeticFunction.vonMangoldt n - 1
      have hsmall : |∑ d ∈ Ioc 0 y, (ArithmeticFunction.moebius d : ℝ) * E (m / d)| ≤
          (2 * P) * W := by
        have hpoint (d : ℕ) (hd : d ∈ Ioc 0 y) :
            |(ArithmeticFunction.moebius d : ℝ) * E (m / d)| ≤
              (P * (m : ℝ) / v m ^ (k + 1)) * (1 / (d : ℝ)) := by
          obtain ⟨hd0, hdy⟩ := mem_Ioc.mp hd
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
          have hq : (1 : ℝ) ≤ (m / d : ℕ) := by
            exact_mod_cast (Nat.div_pos (hdy.trans hym.le) hd0)
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          calc
            _ ≤ |E (m / d)| := by
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) hμ
            _ ≤ P * ((m / d : ℕ) : ℝ) / Real.log (2 * ((m / d : ℕ) : ℝ)) ^ (k + 1) :=
              hP _ hq
            _ ≤ P * ((m : ℝ) / (d : ℝ)) / v m ^ (k + 1) := by
              gcongr
              · exact Nat.cast_div_le
              · exact hdlog d hd
            _ = _ := by ring
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpoint).trans ?_)
        rw [← mul_sum]
        have hlogy : Real.log (y : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log
          (by exact_mod_cast hy) (by exact_mod_cast hym.le)
        have hsum : (∑ i ∈ Ioc 0 y, 1 / (i : ℝ)) ≤ 2 * L := by
          linarith [hharm y, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        calc
          _ ≤ (P * (m : ℝ) / v m ^ (k + 1)) * (2 * L) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = _ := by rw [hscale, ← hv2]; ring
      have hreduce (n : ℕ) (hn : 1 ≤ n) (hnlog : L / 2 ≤ Real.log (2 * (n : ℝ))) :
          |M n| ≤ A * (n : ℝ) / v m ^ k := by
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hvn0 : 0 < v n := Real.sqrt_pos.mpr (Real.log_pos (by linarith))
        have hr : v m ≤ 2 * v n := by
          apply (Real.sqrt_le_left (by positivity)).mpr
          have hLn0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
          rw [mul_pow, show v n ^ 2 = _ from Real.sq_sqrt hLn0]
          norm_num
          linarith
        have hp := pow_le_pow_left₀ hv0.le hr k
        rw [mul_pow] at hp
        calc
          _ ≤ C * (n : ℝ) / v n ^ k := hM n hn
          _ = A * (n : ℝ) / ((2 : ℝ) ^ k * v n ^ k) := by
            dsimp [A]
            field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      have hlarge : |∑ n ∈ Ioc 0 B, F n * (M (m / n) - M y)| ≤
          A * (2 + 2 * G) * W := by
        have hpoint (n : ℕ) (hn : n ∈ Ioc 0 B) :
            |F n * (M (m / n) - M y)| ≤ (A * Z) * (|F n| / (n : ℝ)) +
              (A * (y : ℝ) / v m ^ k) * |F n| := by
          obtain ⟨hn0, hnB⟩ := mem_Ioc.mp hn
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
          have hq : 1 ≤ m / n := Nat.div_pos (hnB.trans hBm) hn0
          calc
            _ ≤ |F n| * (|M (m / n)| + |M y|) := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
            _ ≤ |F n| * (A * ((m / n : ℕ) : ℝ) / v m ^ k + A * (y : ℝ) / v m ^ k) :=
              mul_le_mul_of_nonneg_left (add_le_add (hreduce _ hq (hqlog n hn))
                (hreduce _ hy hylog)) (abs_nonneg _)
            _ ≤ |F n| * (A * ((m : ℝ) / (n : ℝ)) / v m ^ k + A * (y : ℝ) / v m ^ k) := by
              gcongr
              exact Nat.cast_div_le
            _ = _ := by dsimp [Z]; ring
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpoint).trans ?_)
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        obtain ⟨hH, hU⟩ := sum_abs_vonMangoldt_sub_one_bounds_t939 hB
        have hH' : (∑ n ∈ Ioc 0 B, |F n| / (n : ℝ)) ≤ 2 * v m + G := by
          dsimp [F, G]
          linarith
        have hU' : (∑ n ∈ Ioc 0 B, |F n|) ≤ G * (B : ℝ) := hU
        have hyU : (A * (y : ℝ) / v m ^ k) * (G * (B : ℝ)) ≤ A * Z * G := by
          dsimp [Z]
          calc
            _ = (A * G / v m ^ k) * ((y : ℝ) * (B : ℝ)) := by ring
            _ ≤ (A * G / v m ^ k) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hyB (by positivity)
            _ = _ := by ring
        calc
          _ ≤ (A * Z) * (2 * v m + G) + (A * (y : ℝ) / v m ^ k) * (G * (B : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hH' (by positivity))
              (mul_le_mul_of_nonneg_left hU' (by positivity))
          _ ≤ (A * Z) * (2 * v m + G) + A * Z * G := add_le_add le_rfl hyU
          _ ≤ _ := by
            dsimp [W]
            have h := mul_nonneg (show 0 ≤ A * Z * G by positivity) (sub_nonneg.mpr hv1)
            linarith only [h]
      have hvU : v m ^ k ≤ J * Real.sqrt (m : ℝ) := by
        have hrpow : v m ^ k = L ^ ((k : ℝ) / 2) := by
          dsimp [v, L]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
          congr 1
          ring
        have hsqrt : Real.sqrt (2 * (m : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) :=
          (Real.sqrt_le_left (by positivity)).mpr (by
            rw [mul_pow, Real.sq_sqrt hm0.le]
            linarith)
        rw [hrpow]
        refine (hU (2 * (m : ℝ)) (by linarith)).trans ?_
        dsimp [J]
        linarith [mul_le_mul_of_nonneg_left hsqrt hU0.le]
      have hsqrtZ : Real.sqrt (m : ℝ) ≤ J * Z := by
        dsimp [Z]
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (pow_pos hv0 k)).mpr
        calc
          _ ≤ Real.sqrt (m : ℝ) * (J * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hvU (Real.sqrt_nonneg _)
          _ = _ := by
            rw [show Real.sqrt (m : ℝ) * (J * Real.sqrt (m : ℝ)) =
              J * (Real.sqrt (m : ℝ)) ^ 2 by ring, Real.sq_sqrt hm0.le]
      have hOne : 1 ≤ J * Z := by
        have h := Real.sqrt_le_sqrt hmR
        rw [Real.sqrt_one] at h
        exact h.trans hsqrtZ
      let S : ℝ := ∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ)
      let D : ℝ := ∑ n ∈ Ioc 0 m,
        (ArithmeticFunction.moebius n : ℝ) * Real.log ((m : ℝ) / (n : ℝ))
      have hD : |D| ≤ (J + A) * Z := by
        have h := abs_sum_log_ratio_le_of_partial_sum_t939
          (fun n => (ArithmeticFunction.moebius n : ℝ)) k hC.le
          (fun n => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) hM hm
        change |D| ≤ Real.sqrt (m : ℝ) + (A * (m : ℝ)) / v m ^ k at h
        have hId : (A * (m : ℝ)) / v m ^ k = A * Z := by dsimp [Z]; ring
        rw [hId] at h
        linarith only [h, hsqrtZ]
      have hS : |S| ≤ ((2 * P) * W + A * (2 + 2 * G) * W) + 1 := by
        dsimp only [S]
        rw [sum_moebius_log_eq_neg_psi_discrepancies_t939 (Nat.ne_zero_of_lt (by omega : 0 < m)),
          sum_moebius_psi_discrepancies_split_t939 (y := y) hym.le]
        dsimp only
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_one]
        exact add_le_add (abs_add_le _ _ |>.trans (add_le_add hsmall hlarge)) le_rfl
      have hsplit : M m * Real.log (m : ℝ) = S + D := by
        dsimp only [M, S, D]
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun n hn => ?_
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
        rw [Real.log_div hm0.ne' hn0]
        ring
      have hMerr : |M m| * Real.log (m : ℝ) ≤ R * W := by
        rw [← abs_of_pos (by linarith : 0 < Real.log (m : ℝ)), ← abs_mul, hsplit]
        refine (abs_add_le _ _).trans ?_
        have hZA := mul_le_mul_of_nonneg_left hZW (show 0 ≤ A + 2 * J by positivity)
        dsimp [R]
        linarith only [hS, hD, hOne, hZA]
      have hfinal : |M m| ≤ (2 * R) * (m : ℝ) / v m ^ (k + 1) := by
        apply (mul_le_mul_iff_of_pos_right (show 0 < v m ^ 2 / 2 by positivity)).mp
        calc
          _ ≤ |M m| * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_left hlogLower (abs_nonneg _)
          _ ≤ R * W := hMerr
          _ = _ := by rw [hscale]; ring
      exact hfinal.trans (by gcongr; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (k + 1)])
    · have hv4 : v m ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
      apply (le_div_iff₀ (pow_pos hv0 _)).mpr
      calc
        _ ≤ (m : ℝ) * (4 : ℝ) ^ (k + 1) :=
          mul_le_mul (htriv m) (pow_le_pow_left₀ hv0.le hv4 _) (by positivity) hm0.le
        _ = (4 : ℝ) ^ (k + 1) * (m : ℝ) := by ring
        _ ≤ _ := by gcongr; linarith only [hR]

/-- The Möbius summatory function saves any fixed natural power of the logarithm.
This is Graham 1978, page 85, display 6 for natural logarithmic powers. -/
theorem abs_moebius_sum_le_log_pow_t939 (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ)| ≤
        C * (m : ℝ) / (Real.log (2 * (m : ℝ))) ^ A := by
  obtain ⟨C, hC, h⟩ := abs_moebius_sum_le_sqrt_log_pow_t939 (2 * A)
  refine ⟨C, hC, fun m hm => ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
  simpa only [pow_mul, Real.sq_sqrt hlog] using h m hm

/-- Discrete Abel summation on positive indices. It is used with reciprocal
and logarithmic weights for Graham 1978, page 85, displays 7 and 8. -/
theorem sum_Ioc_weighted_partial_t939 (c w : ℕ → ℝ) (hc : c 0 = 0) {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 0 m, w n * c n) =
      w m * (∑ n ∈ Ioc 0 m, c n) -
        ∑ n ∈ Ico 1 m, (w (n + 1) - w n) * (∑ d ∈ Ioc 0 n, c d) := by
  have hR (n : ℕ) : (∑ i ∈ range (n + 1), c i) = ∑ i ∈ Ioc 0 n, c i := by
    rw [range_eq_Ico, Ico_add_one_right_eq_Icc, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n), hc, zero_add]
  have h := Finset.sum_Ico_by_parts w c (m := 1) (n := m + 1) (by omega)
  simp only [smul_eq_mul, Nat.add_sub_cancel, range_one, sum_singleton, hc,
    mul_zero, sub_zero] at h
  have hI : Icc 1 m = Ioc 0 m := by ext n; simp; omega
  rw [Ico_add_one_right_eq_Icc, hI] at h
  simpa only [hR] using h

end LeanLab.LPZ2007.SplitDensity837
