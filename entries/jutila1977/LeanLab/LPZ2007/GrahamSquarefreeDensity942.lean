module

public import LeanLab.LiuWang2002.Decomp1543a

/-!
The continuous density term for the coprime squarefree interval count.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The inner coprimality sieve factor in the squarefree interval count
is the totient ratio divided by the square of the divisor, and vanishes
when the divisor shares a prime with the squarefree modulus.
See de la Bretèche, Dress and Tenenbaum, page 2 display 2.1. -/
theorem graham_squarefree_coprime_density_factor {d c : ℕ} (hd : 0 < d) (hc : Squarefree c) :
    (∑ e ∈ c.divisors, (μ e : ℝ) / ((d ^ 2).lcm e : ℝ)) =
      if d.Coprime c then ((c.totient : ℝ) / c) / (d : ℝ) ^ 2 else 0 := by
  classical
  let g : ArithmeticFunction ℝ :=
    ⟨fun e ↦ ((d ^ 2).gcd e : ℝ) / e, by simp⟩
  have hge (e : ℕ) : g e = ((d ^ 2).gcd e : ℝ) / e := rfl
  have hgm : g.IsMultiplicative := by
    refine ⟨by simp [hge], ?_⟩
    intro a b hab
    simp only [hge, hab.gcd_mul (d ^ 2), Nat.cast_mul, div_mul_div_comm]
  have ht : (c.totient : ℝ) = (c : ℝ) * ∏ p ∈ c.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun r : ℚ ↦ (r : ℝ)) (Nat.totient_eq_mul_prod_factors c)
    push_cast at h
    exact h
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne_zero
  calc
    _ = ((d : ℝ) ^ 2)⁻¹ * (∑ e ∈ c.divisors, (μ e : ℝ) * g e) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e he
      rw [hge]
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
      have hmul : ((d ^ 2).gcd e : ℝ) * ((d ^ 2).lcm e : ℝ) = (d : ℝ) ^ 2 * (e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm (d ^ 2) e
      have hk0 : ((d ^ 2).lcm e : ℝ) ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hmul
        exact mul_ne_zero (pow_ne_zero _ hd0) he0 hmul.symm
      field_simp
      linear_combination - (μ e : ℝ) * hmul
    _ = ((d : ℝ) ^ 2)⁻¹ * (∏ p ∈ c.primeFactors, (1 - g p)) := by
      rw [← hgm.prodPrimeFactors_one_sub_of_squarefree g hc]
    _ = _ := by
      by_cases hdc : d.Coprime c
      · rw [ite_eq_left hdc, ht]
        have hprod :
            (∏ p ∈ c.primeFactors, (1 - g p)) = ∏ p ∈ c.primeFactors, (1 - (p : ℝ)⁻¹) := by
          apply prod_congr rfl
          intro p hp
          have hcp := hdc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)
          rw [hge, (hcp.pow_left 2).gcd_eq_one, Nat.cast_one, one_div]
        rw [hprod]
        field_simp
      · rw [ite_eq_right hdc]
        obtain ⟨p, hp, hpd, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hdc
        have hp' : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, hc.ne_zero⟩
        have hgp : g p = 1 := by
          rw [hge, Nat.gcd_eq_right (dvd_pow hpd (by decide : 2 ≠ 0)),
            div_self (by exact_mod_cast hp.ne_zero)]
        rw [prod_eq_zero hp' (by rw [hgp, sub_self]), mul_zero]

/-- The reciprocal-square density of squarefree integers coprime to c.
The totient factor is the main term for the inner coprime progression count. -/
noncomputable def grahamSquarefreeCoprimeDensity (c : ℕ) : ℝ :=
  ((c.totient : ℝ) / c) *
    ∑' d : ℕ, if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0

/-- The tail beyond a positive integer of the reciprocal-square Möbius
sum restricted by coprimality is at most the inverse of the cutoff.
This controls the replacement of the finite density factor in display 2.1
by its convergent series. -/
theorem graham_squarefree_density_series_tail (c : ℕ) {N : ℕ} (hN : 0 < N) :
    |(∑' d : ℕ, if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0) -
      ∑ d ∈ (Icc 1 N).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2| ≤ (N : ℝ)⁻¹ := by
  classical
  let f (d : ℕ) : ℝ := if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  let S := Finset.range (N + 1)
  let T := (↑S : Set ℕ)ᶜ
  have hterm (d : ℕ) : ‖f d‖ ≤ ((d : ℝ) ^ 2)⁻¹ := by
    dsimp only [f]
    by_cases h : d.Coprime c
    · rw [ite_eq_left h, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := d))) (sq_nonneg _)
    · simp [h, inv_nonneg.mpr (sq_nonneg (d : ℝ))]
  have hf : Summable (fun d ↦ ‖f d‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    simpa only [one_div] using hasSum_zeta_two.summable
  have hsplit : (∑' d, f d) =
      (∑ d ∈ (Icc 1 N).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2) +
        ∑' d : T, f d := by
    rw [← hf.of_norm.sum_add_tsum_subtype_compl S]
    congr 1
    have hS : insert 0 (Icc 1 N) = S := by
      ext n
      simp only [S, mem_insert, mem_Icc, mem_range]
      omega
    rw [← hS, sum_insert (by simp), sum_filter]
    simp [f]
  rw [hsplit, add_sub_cancel_left]
  change ‖∑' d : T, f d‖ ≤ _
  refine (norm_tsum_le_tsum_norm (hf.subtype (· ∈ T))).trans ?_
  apply Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
  intro s
  let t := s.image (fun d : T ↦ d.1)
  have hsub : t ⊆ Ioc N (max N (t.sup id)) := by
    intro d hd
    obtain ⟨k, _, rfl⟩ := mem_image.mp hd
    have hk := k.2
    change ¬ k.1 ∈ S at hk
    exact mem_Ioc.mpr ⟨by simpa only [S, mem_range, not_lt, Nat.add_one_le_iff] using hk,
      (Finset.le_sup (f := id) hd).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ d ∈ s, ((d.1 : ℝ) ^ 2)⁻¹ := sum_le_sum fun _ _ ↦ hterm _
    _ = ∑ d ∈ t, ((d : ℝ) ^ 2)⁻¹ := by
      rw [sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    _ ≤ ∑ d ∈ Ioc N (max N (t.sup id)), ((d : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (N : ℝ)⁻¹ - ((max N (t.sup id) : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hN.ne' (le_max_left _ _)
    _ ≤ _ := sub_le_self _ (by positivity)

end LeanLab.LPZ2007.SplitDensity837
