module

public import LeanLab.LPZ2007.GrahamDefectMass942
public import LeanLab.LPZ2007.GrahamMobiusSampling942

/-!
Collecting the prime defect weights by the product of the two cutoffs.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

/-- A sum over squarefree divisors assigns each prime either to the
divisor or to the remaining distinct primes. This is the regrouping of
prime defect factors in display 2.3 on page 2. -/
theorem graham_squarefree_divisor_product_choice {n : ℕ} (hn : n ≠ 0)
    (α β : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter Squarefree,
      (∏ p ∈ d.primeFactors, α p) *
        ∏ p ∈ (n / d).primeFactors \ d.primeFactors, β p) =
      ∏ p ∈ n.primeFactors, (α p + β p) := by
  classical
  have hdiv (d : ℕ) (hd : d ∈ n.divisors.filter Squarefree) :
      (n / d).primeFactors \ d.primeFactors = n.primeFactors \ d.primeFactors := by
    have hdn := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have hm : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hz : n / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hm
      exact hn hm.symm
    have hD : d ≠ 0 := (mem_filter.mp hd).2.ne_zero
    conv_rhs => rw [← hm, Nat.primeFactors_mul hD hz, union_sdiff_left]
  calc
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        (∏ p ∈ d.primeFactors, α p) * ∏ p ∈ n.primeFactors \ d.primeFactors, β p :=
      sum_congr rfl fun d hd ↦ by rw [hdiv d hd]
    _ = _ := by
      rw [Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq, prod_add]
      apply sum_congr rfl
      intro t ht
      rw [t.prod_val, Function.id_def, Nat.primeFactors_prod
        (fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp))]

/-- A normalized weighted reciprocal Möbius square is bounded by the
unrestricted sampled squares with one defect for each prime outside the
modulus. This is a Cauchy bound for the inner square in display 2.3. -/
theorem graham_weighted_reciprocal_sq {c : ℕ} (hc : 0 < c) (N : ℕ) (r : ℕ → ℝ)
    (hr₀ : ∀ p, 0 ≤ r p) (hr₁ : ∀ p, r p ≤ 1)
    (hr : ∀ p, Nat.Prime p → p ∉ c.primeFactors → 1 - r p ≤ ((p : ℝ) + 1)⁻¹) :
    ‖∑ n ∈ Ioc 0 N, (μ n : ℂ) * (∏ p ∈ n.primeFactors, (r p : ℂ)) / (n : ℂ)‖ ^ 2 ≤
      (((c : ℝ) / c.totient) * Real.exp (Real.pi ^ 2 / 3)) *
        ∑ n ∈ Ioc 0 N, ((∏ p ∈ n.primeFactors \ c.primeFactors, ((p : ℝ) + 1)⁻¹) / n) *
          ‖grahamReciprocalMobius ((N : ℝ) / n)‖ ^ 2 := by
  classical
  let v (p : ℕ) := 1 - r p
  let V (n : ℕ) : ℝ := (∏ p ∈ n.primeFactors, v p) / (n : ℝ)
  let W (n : ℕ) : ℝ := (∏ p ∈ n.primeFactors \ c.primeFactors, ((p : ℝ) + 1)⁻¹) / (n : ℝ)
  let f (n : ℕ) := grahamReciprocalMobius ((N : ℝ) / n)
  have hv₀ (p : ℕ) : 0 ≤ v p := sub_nonneg.mpr (hr₁ p)
  have hv₁ (p : ℕ) : v p ≤ 1 := sub_le_self _ (hr₀ p)
  have hV (n : ℕ) : 0 ≤ V n := div_nonneg (prod_nonneg fun p _ ↦ hv₀ p) (Nat.cast_nonneg n)
  have hVW (n : ℕ) : V n ≤ W n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    calc
      _ ≤ ∏ p ∈ n.primeFactors \ c.primeFactors, v p :=
        prod_le_prod_of_subset_of_le_one₀ sdiff_subset (fun p _ ↦ hv₀ p) (fun p _ _ ↦ hv₁ p)
      _ ≤ _ := prod_le_prod₀ (fun p _ ↦ hv₀ p) fun p hp ↦
        hr p (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2
  have hsum :
      (∑ n ∈ Ioc 0 N, (μ n : ℂ) * (∏ p ∈ n.primeFactors, (r p : ℂ)) / (n : ℂ)) =
        ∑ n ∈ Ioc 0 N, (V n : ℂ) * f n := by
    let R (p : ℕ) : ℂ := r p
    calc
      _ = ∑ n ∈ Ioc 0 N, ((μ : ArithmeticFunction ℂ).pmul (prodPrimeFactors R)) n / n := by
        apply sum_congr rfl
        intro n hn
        rw [pmul_apply, prodPrimeFactors_apply (mem_Ioc.mp hn).1.ne', intCoe_apply]
      _ = ∑ n ∈ Ioc 0 N, ((prodPrimeFactors (fun p ↦ 1 - R p)) n / n) *
          (∑ j ∈ Ioc 0 (N / n), (μ j : ℂ) / j) := by
        rw [graham_weighted_moebius_convolution R, graham_reciprocal_convolution]
        simp only [intCoe_apply]
      _ = _ := by
        apply sum_congr rfl
        intro n hn
        dsimp only [V, v, f, R]
        rw [grahamReciprocalMobius, Nat.floor_div_eq_div, prodPrimeFactors_apply (mem_Ioc.mp hn).1.ne']
        push_cast
        rfl
  rw [hsum]
  have htriangle : ‖∑ n ∈ Ioc 0 N, (V n : ℂ) * f n‖ ≤ ∑ n ∈ Ioc 0 N, V n * ‖f n‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hV n)]
  have hcs : (∑ n ∈ Ioc 0 N, V n * ‖f n‖) ^ 2 ≤
      (∑ n ∈ Ioc 0 N, V n) * ∑ n ∈ Ioc 0 N, V n * ‖f n‖ ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro n _
      exact hV n
    · intro n _
      exact mul_nonneg (hV n) (sq_nonneg _)
    · intro n _
      ring_nf
      exact le_rfl
  calc
    _ ≤ _ := (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans hcs
    _ ≤ _ := by
      apply mul_le_mul
      · exact graham_prime_defect_mass hc N v hv₀ hv₁ hr
      · exact sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hVW n) (sq_nonneg _)
      · exact sum_nonneg fun n _ ↦ mul_nonneg (hV n) (sq_nonneg _)
      · positivity

/-- A finite sum over pairs with product at most the cutoff can be
collected by the product and its positive divisors. This is the
interchange used with display 2.3 on page 2. -/
theorem graham_hyperbolic_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 (N / d), f d a) =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d (n / d) := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ ↦ ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hd, ha⟩ := mem_sigma.mp hx
    have hd₀ := (mem_Ioc.mp hd).1
    have ha₀ := (mem_Ioc.mp ha).1
    have hn₀ := Nat.mul_pos hd₀ ha₀
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hn₀, ?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hn₀.ne'⟩⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd₀).mp (mem_Ioc.mp ha).2
  · rintro ⟨d, a⟩ hx ⟨e, b⟩ _ h
    have hd : d = e := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) h
    have hprod : d * a = e * b := congrArg Sigma.fst h
    subst e
    have hd₀ := (mem_Ioc.mp (mem_sigma.mp hx).1).1
    exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hd₀ hprod))
  · rintro ⟨n, d⟩ hy
    obtain ⟨hn, hd⟩ := mem_sigma.mp hy
    have hn₀ := (mem_Ioc.mp hn).1
    have hd₀ := Nat.pos_of_mem_divisors hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hdm := (Nat.le_of_dvd hn₀ hdn).trans (mem_Ioc.mp hn).2
    have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn₀ hdn) hd₀
    refine ⟨⟨d, n / d⟩, ?_, Sigma.ext hmul (heq_of_eq rfl)⟩
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd₀, hdm⟩,
      mem_Ioc.mpr ⟨hpos, Nat.div_le_div_right (mem_Ioc.mp hn).2⟩⟩
  · intro x hx
    have hd₀ := (mem_Ioc.mp (mem_sigma.mp hx).1).1
    change f x.1 x.2 = f x.1 (x.1 * x.2 / x.1)
    rw [Nat.mul_comm, Nat.mul_div_cancel _ hd₀]

/-- The normalization of a diagonal entry is a product over its distinct
primes. In display 2.3 this combines the diagonal coefficient with the
totient ratio from weighted Cauchy. -/
theorem graham_squarefree_diagonal_normalization {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) ^ 3 / (grahamPsi d ^ 2 * d.totient) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) ^ 3 / (((p : ℝ) + 1) ^ 2 * ((p : ℝ) - 1))) := by
  have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  have hφ : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hh := congrArg (fun r : ℚ ↦ (r : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at hh
    rw [hh]
    rw [hdprod]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp
  rw [hφ, grahamPsi]
  rw [hdprod]
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_div_distrib]

/-- The collected diagonal coefficient for each sample index has a
uniform prime product bound. This controls the regrouped inner squares
in display 2.3 on page 2. -/
theorem graham_squarefree_diagonal_coefficient {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors.filter Squarefree,
      ((d : ℝ) ^ 3 / (grahamPsi d ^ 2 * d.totient)) *
      (∏ p ∈ (n / d).primeFactors \ d.primeFactors, ((p : ℝ) + 1)⁻¹)) ≤
      Real.exp (Real.pi ^ 2 / 3) := by
  classical
  let α (p : ℕ) : ℝ := (p : ℝ) ^ 3 / (((p : ℝ) + 1) ^ 2 * ((p : ℝ) - 1))
  let β (p : ℕ) : ℝ := ((p : ℝ) + 1)⁻¹
  calc
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        (∏ p ∈ d.primeFactors, α p) * ∏ p ∈ (n / d).primeFactors \ d.primeFactors, β p := by
      exact sum_congr rfl fun d hd ↦ by rw [graham_squarefree_diagonal_normalization (mem_filter.mp hd).2]
    _ = ∏ p ∈ n.primeFactors, (α p + β p) := graham_squarefree_divisor_product_choice hn α β
    _ ≤ ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) ^ 2 - 1)⁻¹) := by
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
        dsimp only [α, β]
        positivity
      · intro p hp
        have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
        have hp₀ : (0 : ℝ) < p := zero_lt_one.trans h
        have h₁ : 0 < (p : ℝ) - 1 := sub_pos.mpr h
        have h₂ : 0 < (p : ℝ) + 1 := by positivity
        have h₃ : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
        dsimp only [α, β]
        rw [← one_div, ← one_div]
        field_simp [h₁.ne', h₂.ne', h₃.ne']
        nlinarith
    _ ≤ _ := graham_prime_factor_budget _ fun _ ↦ Nat.prime_of_mem_primeFactors

end LeanLab.LPZ2007.SplitDensity837
