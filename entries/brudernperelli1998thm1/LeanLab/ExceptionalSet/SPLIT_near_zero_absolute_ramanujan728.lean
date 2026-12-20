module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_cross_support728

/-!
P0015 pages 360 and 365, the absolute ordinary Ramanujan coefficient bound
used with the mixed exceptional coefficient estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroAbsolute728
open Real Finset Filter
open LeanLab.Perelli1996.Series320

/-- LEAF. P0015 page 360 Lemma 5.5 and page 365 display 6.20. Class MEDIUM.
The sum of the absolute ordinary Ramanujan coefficients is at most an
absolute constant times n divided by phi n, uniformly for positive n. -/
theorem absolute_ramanujan_bound728 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∑' q : ℕ, ‖coefficient n q‖) ≤ C * ((n : ℝ) / n.totient) := by
  classical
  let a : Nat.Primes → ℝ := fun p => 1 / ((p.1 : ℝ) - 1) ^ 2
  have ha : Summable a := by
    have hs : Summable (fun p : Nat.Primes => 1 / (p.1 : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective
    refine (hs.mul_left 4).of_nonneg_of_le (fun p => by dsimp [a]; positivity) (fun p => ?_)
    have hp : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1 : ℝ) - 1 := by linarith
    dsimp [a]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hA : Multipliable (fun p => 1 + a p) := Real.multipliable_one_add_of_summable ha
  let A : ℝ := ∏' p : Nat.Primes, (1 + a p)
  refine ⟨|A| + 1, by positivity, fun n hn => ?_⟩
  let f : ℕ → ℝ := fun q => ‖coefficient n q‖
  have hf0 : f 0 = 0 := by simp [f, coefficient_zero]
  have hf1 : f 1 = 1 := by simp [f, coefficient_one]
  have hfm : ∀ {q k : ℕ}, Nat.Coprime q k → f (q * k) = f q * f k := by
    intro q k hqk
    simp only [f, coefficient_mul n q k hqk, norm_mul]
  have hfs : Summable (fun q => ‖f q‖) := by
    simpa only [f, norm_norm] using summable_norm_coefficient n (by omega)
  have heuler := EulerProduct.eulerProduct_hasProd (f := f) hf1 hfm hfs hf0
  have hfactor (p : Nat.Primes) : (∑' e : ℕ, f (p.1 ^ e)) = 1 + f p.1 := by
    have hz (e : ℕ) (he : e ∉ ({0, 1} : Finset ℕ)) : f (p.1 ^ e) = 0 := by
      have hc : coefficient n (p.1 ^ e) = 0 := by
        apply coefficient_nonsquarefree
        have he2 : 2 ≤ e := by simp only [mem_insert, mem_singleton] at he; omega
        rw [Nat.squarefree_pow_iff p.2.ne_one (by omega)]
        simp only [not_and]
        omega
      simp [f, hc]
    rw [tsum_eq_sum hz, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hf1]
  have hF : HasProd (fun p : Nat.Primes => 1 + f p.1) (∑' q, f q) := by
    convert heuler using 1
    funext p
    exact (hfactor p).symm
  let b : Nat.Primes → ℝ := fun p => if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1
  let s : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime
  have hout (p : Nat.Primes) (hp : p ∉ s) : ¬ p.1 ∣ n := by
    intro hd
    apply hp
    exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, by omega⟩)
  have hB : Multipliable b := multipliable_of_ne_finset_one (s := s) (fun p hp => by simp [b, hout p hp])
  have hbp : (∏' p : Nat.Primes, b p) = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [tprod_eq_prod (s := s) (fun p hp => by simp [b, hout p hp])]
    refine (Finset.prod_subtype_eq_prod_filter (s := n.primeFactors) (p := Nat.Prime)
      (fun p => if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1)).trans ?_
    rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    exact Finset.prod_congr rfl fun p hp => by simp [Nat.dvd_of_mem_primeFactors hp]
  have hphiProd : (∏' p : Nat.Primes, b p) = (n : ℝ) / n.totient := by
    rw [hbp]
    have hbase := Lemma2MVSplit.lem55_prod_combine 1 (by norm_num) (n : ℤ) (by omega)
    have hfilter : n.primeFactors.filter (fun p => ¬ p ∣ 1) = n.primeFactors :=
      Finset.filter_true_of_mem (fun p hp => by simp [Nat.dvd_one, (Nat.prime_of_mem_primeFactors hp).ne_one])
    have hb' : (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))⁻¹) = (n : ℝ) / n.totient := by
      simpa only [Int.natAbs_natCast, Nat.gcd_one_left, Nat.primeFactors_one,
        Finset.prod_empty, mul_one, hfilter] using hbase
    rw [← hb']
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1] <;> ring
  have hpoint (p : Nat.Primes) : 1 + f p.1 ≤ (1 + a p) * b p := by
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1 : ℝ) - 1 := by linarith
    have hbound := LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le p.1 n p.2.pos
    change ‖coefficient n p.1‖ ≤ _ at hbound
    by_cases hd : p.1 ∣ n
    · have hg : Nat.gcd p.1 n = p.1 := Nat.gcd_eq_left_iff_dvd.mpr hd
      rw [hg, Nat.div_self p.2.pos, Nat.totient_one, Nat.totient_prime p.2] at hbound
      push_cast [Nat.cast_sub p.2.one_le] at hbound
      dsimp [f, a, b]
      rw [if_pos hd]
      have hu : 0 ≤ 1 / ((p.1 : ℝ) - 1) := by positivity
      have ha0 : 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 := by positivity
      calc _ ≤ 1 + 1 / ((p.1 : ℝ) - 1) := by simpa only [mul_one, add_comm] using add_le_add_left hbound 1
        _ = 1 * (1 + 1 / ((p.1 : ℝ) - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hg : Nat.gcd p.1 n = 1 := (p.2.coprime_iff_not_dvd.mpr hd).gcd_eq_one
      rw [hg, Nat.div_one, Nat.totient_prime p.2] at hbound
      push_cast [Nat.cast_sub p.2.one_le] at hbound
      dsimp [f, a, b]
      rw [if_neg hd, mul_one]
      have he : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      simpa only [pow_two, add_comm] using add_le_add_left hbound 1
  have hbound : (∑' q, f q) ≤ A * (∏' p : Nat.Primes, b p) := by
    apply le_of_tendsto_of_tendsto' hF (hA.hasProd.mul hB.hasProd)
    intro t
    exact Finset.prod_le_prod₀ (fun p hp => by positivity) (fun p hp => hpoint p)
  rw [hphiProd] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (by have := le_abs_self A; linarith) (by positivity))

end LeanLab.ExceptionalSet.UpJ200.NearZeroAbsolute728
