module

public import LeanLab.LPZ2007.GrahamCoprime942
public import LeanLab.LPZ2007.GrahamPsiDensity942

/-!
Bounds for the prime factors in the squarefree diagonal.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction

/-- A finite product of the prime factors one plus the inverse of p
squared minus one is bounded by a single absolute constant. This is the
Euler majorant used with the diagonal in display 2.3 on page 2. -/
theorem graham_prime_factor_budget (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, (1 + ((p : ℝ) ^ 2 - 1)⁻¹)) ≤ Real.exp (Real.pi ^ 2 / 3) := by
  have hp (p : ℕ) (h : p ∈ s) : (2 : ℝ) ≤ p := by exact_mod_cast (hs p h).two_le
  have hn (p : ℕ) (h : p ∈ s) : 0 ≤ ((p : ℝ) ^ 2 - 1)⁻¹ := by
    exact inv_nonneg.mpr (by nlinarith [hp p h])
  have hprod : (∏ p ∈ s, (1 + ((p : ℝ) ^ 2 - 1)⁻¹)) ≤
      Real.exp (∑ p ∈ s, ((p : ℝ) ^ 2 - 1)⁻¹) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun p h ↦ add_nonneg zero_le_one (hn p h))
      (fun p _ ↦ (add_comm 1 _).le.trans (Real.add_one_le_exp _))
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ p ∈ s, 2 * ((p : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro p h
      have h₂ := hp p h
      rw [← one_div, ← one_div, ← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (by nlinarith : 0 < (p : ℝ) ^ 2 - 1) (by positivity)).mpr
      nlinarith
    _ = 2 * ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ 2 * (Real.pi ^ 2 / 6) := by
      gcongr
      have h := hasSum_zeta_two
      simp only [one_div] at h
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum _ (fun p _ ↦ by positivity)
    _ = _ := by ring

/-- The reciprocal mass of a nonnegative product of prime factors is
bounded by the corresponding finite Euler product. This is the mass
calculation used for the diagonal in display 2.3 on page 2. -/
theorem graham_prime_weight_euler (N : ℕ) (v : ℕ → ℝ) (hv₀ : ∀ p, 0 ≤ v p) :
    (∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, v p) / (n : ℝ)) ≤
      ∏ p ∈ (Ioc 0 N).biUnion Nat.primeFactors, (1 + v p / ((p : ℝ) - 1)) := by
  classical
  let s := (Ioc 0 N).biUnion Nat.primeFactors
  let f (n : ℕ) := prodPrimeFactors v n / (n : ℝ)
  have hf₀ (n : ℕ) : 0 ≤ f n := by
    by_cases hn : n = 0
    · simp [f, hn]
    · exact div_nonneg (by rw [prodPrimeFactors_apply hn]; exact prod_nonneg fun p _ ↦ hv₀ p)
        (Nat.cast_nonneg _)
  have hf₁ : f 1 = 1 := by simp [f, prodPrimeFactors_apply]
  have hfMul {x y : ℕ} (h : x.Coprime y) : f (x * y) = f x * f y := by
    simp only [f, (IsMultiplicative.prodPrimeFactors v).map_mul_of_coprime h,
      Nat.cast_mul, div_mul_div_comm]
  have hp (p : ℕ) (h : p.Prime) : (1 : ℝ) < p := by exact_mod_cast h.one_lt
  have hpow {p : ℕ} (h : p.Prime) (j : ℕ) :
      f (p ^ (j + 1)) = (v p * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j := by
    dsimp only [f]
    rw [prodPrimeFactors_apply (pow_ne_zero _ h.ne_zero), Nat.primeFactors_prime_pow
      (Nat.succ_ne_zero j) h, prod_singleton, Nat.cast_pow, div_eq_mul_inv, ← inv_pow,
      pow_succ', mul_assoc]
  have hprime {p : ℕ} (h : p.Prime) :
      Summable (fun j : ℕ ↦ f (p ^ j)) ∧
      (∑' j : ℕ, f (p ^ j)) = 1 + v p / ((p : ℝ) - 1) := by
    have hpos : (0 : ℝ) < p := zero_lt_one.trans (hp p h)
    have hinv := inv_lt_one_of_one_lt₀ (hp p h)
    have hg₀ := hasSum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) hinv
    have hg := hg₀.mul_left (v p * (p : ℝ)⁻¹)
    have ht : HasSum (fun j : ℕ ↦ f (p ^ (j + 1)))
        ((v p * (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹) := by simpa only [hpow h] using hg
    have hsum : Summable (fun j : ℕ ↦ f (p ^ j)) := (summable_nat_add_iff (f := fun j : ℕ ↦ f (p ^ j)) 1).mp ht.summable
    refine ⟨hsum, ?_⟩
    rw [hsum.tsum_eq_zero_add, ht.tsum_eq, pow_zero, hf₁]
    congr 1
    field_simp [hpos.ne', (sub_pos.mpr (hp p h)).ne']
  have hEuler := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf₁ (@hfMul) (fun h ↦ by simpa only [Real.norm_of_nonneg (hf₀ _)] using (hprime h).1) s).2
  have hs (p : ℕ) (h : p ∈ s) : p.Prime := by
    obtain ⟨n, _, hp⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors hp
  rw [filter_true_of_mem hs] at hEuler
  let E : {n // n ∈ Ioc 0 N} ↪ Nat.factoredNumbers s :=
    ⟨fun n ↦ ⟨n, Nat.mem_factoredNumbers_of_primeFactors_subset
        (mem_Ioc.mp n.2).1.ne' (fun p hp ↦ mem_biUnion.mpr ⟨n, n.2, hp⟩)⟩,
      fun n m h ↦ Subtype.ext (congrArg (fun k : Nat.factoredNumbers s ↦ k.1) h)⟩
  calc
    _ = ∑ n ∈ Ioc 0 N, f n := by
      exact sum_congr rfl fun n hn ↦ by
        dsimp only [f]
        rw [prodPrimeFactors_apply (mem_Ioc.mp hn).1.ne']
    _ = ∑ n ∈ (Ioc 0 N).attach.map E, f n := by rw [sum_map]; exact (sum_attach _ _).symm
    _ ≤ ∑' n : Nat.factoredNumbers s, f n := hEuler.summable.sum_le_tsum _ (fun n _ ↦ hf₀ n)
    _ = ∏ p ∈ s, (1 + v p / ((p : ℝ) - 1)) := by
      rw [hEuler.tsum_eq]
      exact prod_congr rfl fun p h ↦ (hprime (hs p h)).2

/-- The reciprocal mass of nonnegative prime defects is at most an
absolute constant times the modulus over its totient if defects off the
modulus are at most the inverse of one plus the prime. This controls the
Cauchy factor for display 2.3 on page 2. -/
theorem graham_prime_defect_mass {c : ℕ} (hc : 0 < c) (N : ℕ) (v : ℕ → ℝ)
    (hv₀ : ∀ p, 0 ≤ v p) (hv₁ : ∀ p, v p ≤ 1)
    (hsmall : ∀ p, Nat.Prime p → p ∉ c.primeFactors → v p ≤ ((p : ℝ) + 1)⁻¹) :
    (∑ n ∈ Ioc 0 N, (∏ p ∈ n.primeFactors, v p) / (n : ℝ)) ≤
      ((c : ℝ) / c.totient) * Real.exp (Real.pi ^ 2 / 3) := by
  classical
  let s := (Ioc 0 N).biUnion Nat.primeFactors
  let u (p : ℕ) : ℝ := if p ∈ c.primeFactors then (1 - (p : ℝ)⁻¹)⁻¹ else 1
  have hp (p : ℕ) (h : p.Prime) : (1 : ℝ) < p := by exact_mod_cast h.one_lt
  have hs (p : ℕ) (h : p ∈ s) : p.Prime := by
    obtain ⟨n, _, hp⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors hp
  have hlocal (p : ℕ) (h : p.Prime) :
      1 + v p / ((p : ℝ) - 1) ≤ u p * (1 + ((p : ℝ) ^ 2 - 1)⁻¹) := by
    have h₁ := hp p h
    have h₀ : (0 : ℝ) < p := zero_lt_one.trans h₁
    have hden : 0 < (p : ℝ) - 1 := sub_pos.mpr h₁
    have hbudget : (1 : ℝ) ≤ 1 + ((p : ℝ) ^ 2 - 1)⁻¹ := by
      have h₂ : 0 ≤ ((p : ℝ) ^ 2 - 1)⁻¹ := inv_nonneg.mpr (by nlinarith)
      linarith
    by_cases hpC : p ∈ c.primeFactors
    · have hu : u p = 1 + 1 / ((p : ℝ) - 1) := by
        dsimp only [u]
        rw [ite_eq_left hpC]
        field_simp [hden.ne', h₀.ne']
        ring
      have hup : 0 ≤ u p := by rw [hu]; positivity
      calc
        _ ≤ 1 + 1 / ((p : ℝ) - 1) := by gcongr; exact hv₁ p
        _ = u p := hu.symm
        _ ≤ _ := le_mul_of_one_le_right hup hbudget
    · dsimp only [u]
      rw [ite_eq_right hpC, one_mul]
      have hbound := div_le_div_of_nonneg_right (hsmall p h hpC) hden.le
      have heq : ((p : ℝ) + 1)⁻¹ / ((p : ℝ) - 1) = ((p : ℝ) ^ 2 - 1)⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv]
        ring_nf
      linarith
  have hprodU : (∏ p ∈ s, u p) ≤ (c : ℝ) / c.totient := by
    rw [show (∏ p ∈ s, u p) =
        ∏ p ∈ s.filter (· ∈ c.primeFactors), (1 - (p : ℝ)⁻¹)⁻¹ by rw [prod_filter]]
    refine (prod_le_prod_of_subset_of_one_le₀ (fun p hp ↦ (mem_filter.mp hp).2) ?_ ?_).trans_eq ?_
    · intro p hpC
      have h₁ := hp p (Nat.prime_of_mem_primeFactors (mem_filter.mp hpC).2)
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h₁).le)
    · intro p hpC _
      have h₁ := hp p (Nat.prime_of_mem_primeFactors hpC)
      exact one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁)) |>.mpr
        (sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans h₁).le))
    · have ht : (c.totient : ℝ) = (c : ℝ) * ∏ p ∈ c.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have h := congrArg (fun r : ℚ ↦ (r : ℝ)) (Nat.totient_eq_mul_prod_factors c)
        push_cast at h
        exact h
      rw [prod_inv_distrib, ht, div_mul_eq_div_div, div_self (by exact_mod_cast hc.ne'), one_div]
  exact (graham_prime_weight_euler N v hv₀).trans (show
    (∏ p ∈ s, (1 + v p / ((p : ℝ) - 1))) ≤ _ by
    calc
      _ ≤ ∏ p ∈ s, u p * (1 + ((p : ℝ) ^ 2 - 1)⁻¹) := by
        refine prod_le_prod₀ (fun p h ↦ ?_) (fun p h ↦ hlocal p (hs p h))
        exact add_nonneg zero_le_one (div_nonneg (hv₀ p) (sub_nonneg.mpr (hp p (hs p h)).le))
      _ ≤ _ := by
        rw [prod_mul_distrib]
        refine mul_le_mul hprodU (graham_prime_factor_budget s hs) ?_ (by positivity)
        exact prod_nonneg fun p h ↦ by
          have h₁ := hp p (hs p h)
          exact add_nonneg zero_le_one (inv_nonneg.mpr (by nlinarith)))

end LeanLab.LPZ2007.SplitDensity837
