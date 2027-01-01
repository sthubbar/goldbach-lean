module

public import LeanLab.LPZ2007.GrahamSharpPairDensity942
public import LeanLab.LPZ2007.GrahamKernelSubsets942
public import LeanLab.LPZ2007.GrahamSqrtPairWeights942
public import LeanLab.LPZ2007.GrahamRadicalAverage942

/-!
The uniform large-cutoff sharp Möbius energy.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

/-- The least common multiple of two squarefree natural numbers is
squarefree. This checks the modulus in display 2.7. -/
theorem graham_squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (d.lcm e) := by
  have hn : d * e ≠ 0 := mul_ne_zero hd.ne_zero he.ne_zero
  apply squarefree_radical.squarefree_of_dvd (y := radical (d * e))
  exact Nat.lcm_dvd
    ((dvd_radical_iff hd.isRadical hn).mpr (dvd_mul_right _ _))
    ((dvd_radical_iff he.isRadical hn).mpr (dvd_mul_left _ _))

/-- The continuous interval lengths in the squarefree pair main term
can be grouped as a finite sum of kernels. This is the discrete form of
the integral in display 2.9 on page 4. -/
theorem graham_squarefree_kernel_length_sum (a b t : ℕ) (ht : 1 ≤ t) :
    (∑ d ∈ (Ioc 0 (b / t)).filter Squarefree, ∑ e ∈ (Ioc 0 (b / t)).filter Squarefree,
      ((b : ℝ) - (t : ℝ) * (max d e : ℕ)) *
        ((μ d : ℝ) * (μ e : ℝ) / grahamPsi (((radical a).lcm d).lcm e))) =
      ∑ k ∈ Ioc 0 b, grahamSquarefreeKernel a ((k - 1) / t) := by
  classical
  let D := Ioc 0 (b / t)
  let K (d e : ℕ) := (μ d : ℝ) * (μ e : ℝ) / grahamPsi (((radical a).lcm d).lcm e)
  have hgate (d e k : ℕ) (hk : k ∈ Ioc 0 b) :
      t * max d e < k ↔ d ≤ (k - 1) / t ∧ e ≤ (k - 1) / t := by
    rw [← Nat.mul_max_mul_left, max_lt_iff]
    have hk0 := (mem_Ioc.mp hk).1
    simp only [Nat.le_div_iff_mul_le ht]
    constructor <;> intro h <;> constructor <;>
      first | have := h.1; rw [Nat.mul_comm] at this; omega
            | have := h.2; rw [Nat.mul_comm] at this; omega
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ k ∈ Ioc 0 b, if t * max d e < k then K d e else 0 := by
      simp_rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases hdS : Squarefree d
      · rw [ite_eq_left hdS]
        apply sum_congr rfl
        intro e he
        by_cases heS : Squarefree e
        · rw [ite_eq_left heS, ← sum_filter, sum_const, nsmul_eq_mul]
          have hs : (Ioc 0 b).filter (fun k ↦ t * max d e < k) = Ioc (t * max d e) b := by
            ext k
            simp only [mem_filter, mem_Ioc]
            omega
          have hmax : t * max d e ≤ b := by
            rw [Nat.mul_comm]
            exact (Nat.le_div_iff_mul_le ht).mp (max_le (mem_Ioc.mp hd).2 (mem_Ioc.mp he).2)
          rw [hs, Nat.card_Ioc, Nat.cast_sub hmax, Nat.cast_mul]
        · simp [heS, K, ArithmeticFunction.moebius_eq_zero_of_not_squarefree heS]
      · simp [hdS, K, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdS]
    _ = _ := by
      conv_lhs =>
        enter [2, d]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have hsub : Ioc 0 ((k - 1) / t) ⊆ D := by
        intro d hd
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans
          (Nat.div_le_div_right (by have := (mem_Ioc.mp hk).2; omega))⟩
      have hI : D.filter (· ≤ (k - 1) / t) = Ioc 0 ((k - 1) / t) := by
        ext d
        simp only [mem_filter, mem_Ioc, D]
        have hle : (k - 1) / t ≤ b / t :=
          Nat.div_le_div_right (by have := (mem_Ioc.mp hk).2; omega)
        omega
      dsimp only [grahamSquarefreeKernel]
      change (∑ d ∈ D, ∑ e ∈ D, if t * max d e < k then K d e else 0) =
        ∑ d ∈ Ioc 0 ((k - 1) / t), ∑ e ∈ Ioc 0 ((k - 1) / t), K d e
      rw [← hI]
      simp only [sum_filter, hgate _ _ _ hk]
      apply sum_congr rfl
      intro d _
      by_cases hd : d ≤ (k - 1) / t <;> simp [hd]

/-- The complementary radical energy for one cofactor is bounded by
its continuous kernel main term plus a multiple of the three halves
power of its upper endpoint divided by the cutoff. This sums the
errors in displays 2.7 and 2.8 on page 4. -/
theorem graham_sharp_complement_error :
    ∃ C : ℝ, 0 < C ∧ ∀ a b t : ℕ, 1 ≤ t →
      (∑ k ∈ (Ioc t b).filter (fun k ↦ Squarefree k ∧ radical a ∣ k),
        (∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ d : ℝ)) ^ 2) ≤
        (6 / Real.pi ^ 2) * (∑ k ∈ Ioc 0 b, grahamSquarefreeKernel a ((k - 1) / t)) +
          C * Real.sqrt (b : ℝ) * ((b / t : ℕ) : ℝ) := by
  classical
  obtain ⟨C, hC, hLCM⟩ := graham_lcm_sqrt_weight_average
  refine ⟨8 * C, by positivity, ?_⟩
  intro a b t ht
  let D := (Ioc 0 (b / t)).filter Squarefree
  let H (d e : ℕ) := ((radical a).lcm d).lcm e
  let A (d e : ℕ) := t * max d e
  let F (d e : ℕ) : ℝ := (((Ioc (A d e) b).filter (fun k ↦ Squarefree k ∧ H d e ∣ k)).card : ℝ)
  let M (d e : ℕ) := ((b : ℝ) - (A d e : ℕ)) * (6 / (Real.pi ^ 2 * grahamPsi (H d e)))
  have hpair (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      (μ d : ℝ) * (μ e : ℝ) * F d e ≤
        (μ d : ℝ) * (μ e : ℝ) * M d e + 8 * Real.sqrt (b : ℝ) *
          (grahamSqrtWeight (d.lcm e) / Real.sqrt (d.lcm e : ℕ)) := by
    have hdS := (mem_filter.mp hd).2
    have heS := (mem_filter.mp he).2
    have hH : Squarefree (H d e) := graham_squarefree_lcm (graham_squarefree_lcm squarefree_radical hdS) heS
    have hA : A d e ≤ b := by
      dsimp only [A]
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ht).mp
        (max_le (mem_Ioc.mp (mem_filter.mp hd).1).2 (mem_Ioc.mp (mem_filter.mp he).1).2)
    have hW : (∑ p ∈ (H d e).divisors, (Real.sqrt (p : ℝ))⁻¹) = grahamSqrtWeight (H d e) := by
      rw [graham_sqrt_weight_sum hH.ne_zero, Nat.divisors_filter_squarefree_of_squarefree hH]
    have hdiff : |F d e - M d e| ≤ 4 * Real.sqrt (b : ℝ) *
        (grahamSqrtWeight (H d e) / Real.sqrt (H d e : ℕ)) := by
      have h := graham_squarefree_multiple_density (A d e) b hA hH
      change |F d e - M d e| ≤ _ at h
      rw [hW, Real.sqrt_div (Nat.cast_nonneg b)] at h
      convert h using 1
      ring
    have hdiv : d.lcm e ∣ H d e :=
      Nat.lcm_dvd ((Nat.dvd_lcm_right (radical a) d).trans (Nat.dvd_lcm_left _ _))
        (Nat.dvd_lcm_right _ _)
    have hdom := graham_sqrt_weight_div_sqrt_dvd (graham_squarefree_lcm hdS heS) hH hdiv
    have hμ (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hμ' : |(μ d : ℝ) * (μ e : ℝ)| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (hμ d) (hμ e) (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    have hterm := (le_abs_self ((μ d : ℝ) * (μ e : ℝ) * (F d e - M d e))).trans
      (show |(μ d : ℝ) * (μ e : ℝ) * (F d e - M d e)| ≤
        4 * Real.sqrt (b : ℝ) * (grahamSqrtWeight (H d e) / Real.sqrt (H d e : ℕ)) by
      rw [abs_mul]
      simpa using mul_le_mul hμ' hdiff (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1))
    have hh := mul_le_mul_of_nonneg_left hdom (show 0 ≤ 4 * Real.sqrt (b : ℝ) by positivity)
    nlinarith
  rw [graham_sharp_complement_pairs a b t ht]
  change (∑ d ∈ D, ∑ e ∈ D, (μ d : ℝ) * (μ e : ℝ) * F d e) ≤ _
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((μ d : ℝ) * (μ e : ℝ) * M d e +
        8 * Real.sqrt (b : ℝ) *
          (grahamSqrtWeight (d.lcm e) / Real.sqrt (d.lcm e : ℕ))) :=
      sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦ hpair d e hd he
    _ = (6 / Real.pi ^ 2) * (∑ k ∈ Ioc 0 b, grahamSquarefreeKernel a ((k - 1) / t)) +
        8 * Real.sqrt (b : ℝ) * (∑ d ∈ D, ∑ e ∈ D,
          (grahamSqrtWeight (d.lcm e) / Real.sqrt (d.lcm e : ℕ))) := by
      simp_rw [sum_add_distrib, ← mul_sum]
      congr 1
      rw [← graham_squarefree_kernel_length_sum a b t ht]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      dsimp only [M, H, A]
      rw [Nat.cast_mul]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      have hpos (d e : ℕ) : 0 ≤ grahamSqrtWeight (d.lcm e) / Real.sqrt (d.lcm e : ℕ) := by
        dsimp [grahamSqrtWeight]
        positivity
      have hsum : (∑ d ∈ D, ∑ e ∈ D, grahamSqrtWeight (d.lcm e) / Real.sqrt (d.lcm e : ℕ)) ≤
          C * ((b / t : ℕ) : ℝ) := by
        refine le_trans ?_ (hLCM (b / t))
        refine (sum_le_sum fun d _ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun d _ _ ↦ sum_nonneg fun e _ ↦ hpos d e)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ ↦ hpos d e
      have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 8 * Real.sqrt (b : ℝ) by positivity)
      nlinarith

/-- The sharp Möbius cutoff has a uniform second moment in the
complementary range. This uses the switched squarefree count on page 4
to give the large-cutoff part of display 1.5. -/
theorem graham_sharp_energy_large_product :
    ∃ C : ℝ, 0 < C ∧ ∀ t m : ℕ, 1 ≤ t → m ≤ t ^ 2 →
      (∑ n ∈ Icc 2 m, (∑ d ∈ n.divisors.filter (· ≤ t), (μ d : ℝ)) ^ 2) ≤ C * (m : ℝ) := by
  classical
  obtain ⟨B, hB, hkernel⟩ := graham_squarefree_kernel_radical_uniform
  obtain ⟨D, hD, herr⟩ := graham_sharp_complement_error
  let E := (Real.exp (Real.pi ^ 2 / 3)) ^ 6
  let Z := ∑' a : ℕ, ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hZ₀ : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  have hZ : Summable (fun a : ℕ ↦ ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 / 2 : ℝ)))
  let Q : ℝ := (6 / Real.pi ^ 2) * B
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q * E + D * Z, by positivity, ?_⟩
  intro t m ht hmt
  let S := Ioc 0 (m / t)
  let R (a : ℕ) : ℝ := ((radical a).divisors.card : ℝ) ^ 2 / (↑(radical a : ℕ) : ℝ)
  have hR (a : ℕ) : 0 ≤ R a := by dsimp only [R]; positivity
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hmR : Real.sqrt (m : ℝ) ≤ t := by
    have h := Real.sqrt_le_sqrt (show (m : ℝ) ≤ (t : ℝ) ^ 2 by exact_mod_cast hmt)
    rwa [Real.sqrt_sq (Nat.cast_nonneg t)] at h
  have hmain (a : ℕ) (ha : 0 < a) :
      (6 / Real.pi ^ 2) * (∑ k ∈ Ioc 0 (m / a), grahamSquarefreeKernel a ((k - 1) / t)) ≤
        Q * (m : ℝ) * (R a / a) := by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    calc
      _ ≤ (6 / Real.pi ^ 2) * ∑ _k ∈ Ioc 0 (m / a), B * R a := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum fun k _ ↦ (hkernel a ((k - 1) / t)).2
      _ = Q * ((↑(m / a) : ℝ) * R a) := by
        simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, Q]
        ring
      _ ≤ Q * (((m : ℝ) / a) * R a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Nat.cast_div_le (hR a)) hQ.le
      _ = _ := by ring
  have herror (a : ℕ) (ha : 0 < a) :
      D * Real.sqrt (↑(m / a) : ℝ) * (↑(m / a / t) : ℝ) ≤
        D * (m : ℝ) * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hdiv : (↑(m / a / t) : ℝ) ≤ ((m : ℝ) / a) / t := by
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right Nat.cast_div_le htR.le)
    calc
      _ ≤ D * Real.sqrt ((m : ℝ) / a) * (((m : ℝ) / a) / t) := by
        have hh := Real.sqrt_le_sqrt (Nat.cast_div_le (m := m) (n := a) (α := ℝ))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hh hD.le) hdiv (Nat.cast_nonneg _)
          (by positivity)
      _ = (Real.sqrt (m : ℝ) / t) * (D * (m : ℝ) * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        rw [Real.sqrt_div (Nat.cast_nonneg m), Real.sqrt_eq_rpow (a : ℝ),
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add haR, Real.rpow_one, mul_inv]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one htR).mpr hmR)
  rw [graham_sharp_energy_radical_decomposition m t ht]
  calc
    _ ≤ ∑ a ∈ S, (Q * (m : ℝ) * (R a / a) +
        D * (m : ℝ) * ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
      refine sum_le_sum fun a ha ↦ (herr a (m / a) t ht).trans ?_
      exact add_le_add (hmain a (mem_Ioc.mp ha).1) (herror a (mem_Ioc.mp ha).1)
    _ = Q * (m : ℝ) * (∑ a ∈ S, R a / a) +
        D * (m : ℝ) * ∑ a ∈ S, ((a : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ Q * (m : ℝ) * E + D * (m : ℝ) * Z := by
      exact add_le_add (mul_le_mul_of_nonneg_left (graham_radical_divisor_average (m / t)) (by positivity))
        (mul_le_mul_of_nonneg_left (hZ.sum_le_tsum S (fun _ _ ↦ by positivity)) (by positivity))
    _ = _ := by ring

end LeanLab.LPZ2007.SplitDensity837
