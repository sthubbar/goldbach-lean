module

public import LeanLab.LPZ2007.GrahamDefectSampling942
public import LeanLab.LPZ2007.GrahamSquarefreeDiagonal942

/-!
Uniform squarefree kernel energy at the trivial modulus.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- The squarefree kernel at the trivial modulus is nonnegative and
bounded by an absolute constant. The diagonal in display 2.3 is
controlled by the sampled logarithmic square integral. -/
theorem graham_squarefree_kernel_one_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 ≤ grahamSquarefreeKernel 1 N ∧
      grahamSquarefreeKernel 1 N ≤ C := by
  classical
  let E := Real.exp (Real.pi ^ 2 / 3)
  let J := ∫ v : ℝ, ‖grahamReciprocalMobius (Real.exp v)‖ ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨E ^ 2 * (4 * J + 60), by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · simp [hN, grahamSquarefreeKernel, show 0 ≤ E ^ 2 * (4 * J + 60) by positivity]
  let S := Ioc 0 N
  let F (j : ℕ) := ‖grahamReciprocalMobius ((N : ℝ) / j)‖ ^ 2 / (j : ℝ)
  let A (c : ℕ) := ∑ n ∈ (Ioc 0 (N / c)).filter (·.Coprime c), (μ n : ℝ) / grahamPsi n
  let α (c : ℕ) := (c : ℝ) ^ 3 / (grahamPsi c ^ 2 * c.totient)
  let β (c n : ℕ) := ∏ p ∈ n.primeFactors \ c.primeFactors, ((p : ℝ) + 1)⁻¹
  have hdiag : grahamSquarefreeKernel 1 N =
      ∑ c ∈ S.filter Squarefree, ((c : ℝ) / grahamPsi c ^ 2) * A c ^ 2 := by
    simpa [S, A, grahamPsiAway, grahamPsi, Nat.coprime_one_right] using
      graham_squarefree_kernel_diagonal (a := 1) Nat.one_ne_zero N
  constructor
  · rw [hdiag]
    exact sum_nonneg fun c _ ↦ by positivity
  have hlocal (c : ℕ) (hc : c ∈ S.filter Squarefree) :
      ((c : ℝ) / grahamPsi c ^ 2) * A c ^ 2 ≤
        E * ∑ n ∈ Ioc 0 (N / c), α c * β c n * F (c * n) := by
    have hc₀ := (mem_Ioc.mp (mem_filter.mp hc).1).1
    let r (p : ℕ) : ℝ := if p ∈ c.primeFactors then 0 else (p : ℝ) / ((p : ℝ) + 1)
    have hr₀ (p : ℕ) : 0 ≤ r p := by dsimp [r]; split_ifs <;> positivity
    have hr₁ (p : ℕ) : r p ≤ 1 := by
      dsimp only [r]
      split_ifs
      · norm_num
      · exact (div_le_one (by positivity)).mpr (by linarith)
    have hr (p : ℕ) (_ : Nat.Prime p) (hp : p ∉ c.primeFactors) :
        1 - r p ≤ ((p : ℝ) + 1)⁻¹ := by
      dsimp only [r]
      rw [ite_eq_right hp]
      have h : 0 < (p : ℝ) + 1 := by positivity
      field_simp
      linarith
    have hsum : (∑ n ∈ Ioc 0 (N / c), (μ n : ℂ) * (∏ p ∈ n.primeFactors, (r p : ℂ)) / (n : ℂ)) =
        (A c : ℂ) := by
      dsimp only [A]
      push_cast
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have hn₀ := (mem_Ioc.mp hn).1
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
      by_cases hC : n.Coprime c
      · rw [ite_eq_left hC]
        by_cases hsf : Squarefree n
        · have hprod : (∏ p ∈ n.primeFactors, (r p : ℂ)) = (n : ℂ) / (grahamPsi n : ℂ) := by
            rw [grahamPsi]
            push_cast
            have hNprod : (n : ℂ) = ∏ p ∈ n.primeFactors, (p : ℂ) := by
              rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
            rw [hNprod, ← prod_div_distrib]
            apply prod_congr rfl
            intro p hp
            dsimp only [r]
            rw [ite_eq_right (disjoint_left.mp hC.disjoint_primeFactors hp)]
            push_cast
            rfl
          rw [hprod]
          field_simp
        · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      · rw [ite_eq_right hC]
        have hh : ¬ Disjoint n.primeFactors c.primeFactors := by
          rwa [Nat.disjoint_primeFactors hn₀.ne' hc₀.ne']
        obtain ⟨p, hp, hpC⟩ := not_disjoint_iff.mp hh
        rw [prod_eq_zero hp (show (r p : ℂ) = 0 by dsimp only [r]; rw [ite_eq_left hpC, Complex.ofReal_zero]), mul_zero, zero_div]
    have hb := graham_weighted_reciprocal_sq hc₀ (N / c) r hr₀ hr₁ hr
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hb
    refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ ((c : ℝ) / grahamPsi c ^ 2) by positivity)).trans_eq ?_
    change ((c : ℝ) / grahamPsi c ^ 2) *
      (((c : ℝ) / c.totient) * E *
        ∑ n ∈ Ioc 0 (N / c), (β c n / n) * ‖grahamReciprocalMobius (((N / c : ℕ) : ℝ) / n)‖ ^ 2) = _
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc₀.ne'
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
    have harg : grahamReciprocalMobius (((N / c : ℕ) : ℝ) / n) =
        grahamReciprocalMobius ((N : ℝ) / (c * n : ℕ)) := by
      simp only [grahamReciprocalMobius, Nat.floor_div_eq_div, Nat.div_div_eq_div_mul]
    rw [harg]
    dsimp only [α, F]
    push_cast
    field_simp
  have hcollect :
      (∑ c ∈ S.filter Squarefree, ∑ n ∈ Ioc 0 (N / c), α c * β c n * F (c * n)) =
        ∑ j ∈ S, (∑ c ∈ j.divisors.filter Squarefree, α c * β c (j / c)) * F j := by
    have hin (c : ℕ) :
        (if Squarefree c then ∑ n ∈ Ioc 0 (N / c), α c * β c n * F (c * n) else 0) =
          ∑ n ∈ Ioc 0 (N / c), if Squarefree c then α c * β c n * F (c * n) else 0 := by
      by_cases hc : Squarefree c <;> simp [hc]
    rw [sum_filter]
    simp_rw [hin]
    rw [graham_hyperbolic_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_filter, sum_mul]
    apply sum_congr rfl
    intro c hc
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hc), ite_mul, zero_mul]
  calc
    _ = _ := hdiag
    _ ≤ ∑ c ∈ S.filter Squarefree, E * ∑ n ∈ Ioc 0 (N / c), α c * β c n * F (c * n) :=
      sum_le_sum hlocal
    _ = E * ∑ j ∈ S, (∑ c ∈ j.divisors.filter Squarefree, α c * β c (j / c)) * F j := by
      rw [← mul_sum, hcollect]
    _ ≤ E * ∑ j ∈ S, E * F j := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (graham_squarefree_diagonal_coefficient (mem_Ioc.mp hj).1.ne')
        (by dsimp [F]; positivity)
    _ = E ^ 2 * ∑ j ∈ S, F j := by rw [← mul_sum]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
      simpa only [S, F, J, Nat.floor_natCast] using graham_reciprocal_mobius_sample (Y := (N : ℝ)) hn

end LeanLab.LPZ2007.SplitDensity837
