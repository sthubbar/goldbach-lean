module

public import LeanLab.LPZ2007.GrahamPrimeMain939
public import LeanLab.HelfgottArcs.Mobius325

/-!
Coprime Möbius identities for Graham 1978, page 86.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

set_option maxHeartbeats 1000000

/-- Removing Euler factors amounts to convolution with the integers supported on
the removed primes. Graham 1978, page 86, display 13 and the argument for display 10. -/
theorem sum_moebius_over_supported_divisors_t939 {q n : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ n.divisors.filter (fun d => d.primeFactors ⊆ q.primeFactors),
      (ArithmeticFunction.moebius (n / d) : ℝ)) =
      if n.Coprime q then (ArithmeticFunction.moebius n : ℝ) else 0 := by
  classical
  let S : ArithmeticFunction ℝ := ⟨fun d =>
    if d = 0 then 0 else if d.primeFactors ⊆ q.primeFactors then 1 else 0, by simp⟩
  let R := LeanLab.HelfgottArcs.Mobius325.coprimeMu q
  let μR : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let ζR : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  have hS : S.IsMultiplicative := ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [S], by
      intro a b ha hb _
      change (if a * b = 0 then 0 else if (a * b).primeFactors ⊆ q.primeFactors then 1 else 0) =
        (if a = 0 then 0 else if a.primeFactors ⊆ q.primeFactors then 1 else 0) *
          (if b = 0 then 0 else if b.primeFactors ⊆ q.primeFactors then 1 else 0)
      rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
        Nat.primeFactors_mul ha hb]
      simp only [Finset.union_subset_iff]
      by_cases h₁ : a.primeFactors ⊆ q.primeFactors <;>
        by_cases h₂ : b.primeFactors ⊆ q.primeFactors <;> simp [h₁, h₂]⟩
  have hR := LeanLab.HelfgottArcs.Mobius325.coprimeMu_multiplicative q
  have hSz : S = R * ζR := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hS _
      (hR.mul ArithmeticFunction.isMultiplicative_zeta.natCast)).mpr
    intro p k hp
    cases k with
    | zero =>
      rw [pow_zero, hS.map_one, (hR.mul ArithmeticFunction.isMultiplicative_zeta.natCast).map_one]
    | succ k =>
      rw [LeanLab.HelfgottArcs.Mobius325.coprimeMu_zeta_prime_pow q p k hp]
      change (if p ^ (k + 1) = 0 then 0 else
        if (p ^ (k + 1)).primeFactors ⊆ q.primeFactors then 1 else 0) =
          if p ∣ q then 1 else 0
      rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]
      simp [Nat.mem_primeFactors, hp, hq]
  have hSm : S * μR = R := by
    rw [hSz, mul_assoc]
    change R * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) = R
    rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
  have hfold : (S * μR) n =
      ∑ d ∈ n.divisors.filter (fun d => d.primeFactors ⊆ q.primeFactors),
        (ArithmeticFunction.moebius (n / d) : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun d k =>
      S d * μR k, sum_filter]
    refine sum_congr rfl fun d hd => ?_
    change (if d = 0 then 0 else if d.primeFactors ⊆ q.primeFactors then 1 else 0) *
      (ArithmeticFunction.moebius (n / d) : ℝ) = _
    rw [ite_eq_right (Nat.pos_of_mem_divisors hd).ne']
    split_ifs <;> simp
  rw [← hfold, hSm]
  rfl

/-- Exact summation of the coprime Möbius function from ordinary Möbius sums.
The outer summation runs over integers supported on primes of the modulus.
Graham 1978, page 86, display 13 and the argument for display 10. -/
theorem sum_coprime_moebius_eq_supported_sums_t939 {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, if n.Coprime q then (ArithmeticFunction.moebius n : ℝ) else 0) =
      ∑ d ∈ (Ioc 0 m).filter (fun d => d.primeFactors ⊆ q.primeFactors),
        ∑ k ∈ Ioc 0 (m / d), (ArithmeticFunction.moebius k : ℝ) := by
  classical
  let S : ArithmeticFunction ℝ := ⟨fun d =>
    if d = 0 then 0 else if d.primeFactors ⊆ q.primeFactors then 1 else 0, by simp⟩
  let μR : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  have hval (n : ℕ) : (S * μR) n =
      if n.Coprime q then (ArithmeticFunction.moebius n : ℝ) else 0 := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun d k => S d * μR k,
      ← sum_moebius_over_supported_divisors_t939 hq, sum_filter]
    refine sum_congr rfl fun d hd => ?_
    change (if d = 0 then 0 else if d.primeFactors ⊆ q.primeFactors then 1 else 0) *
      (ArithmeticFunction.moebius (n / d) : ℝ) = _
    rw [ite_eq_right (Nat.pos_of_mem_divisors hd).ne']
    split_ifs <;> simp
  simp_rw [← hval]
  rw [sum_convolution_Ioc_eq_t939, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  change (if d = 0 then 0 else if d.primeFactors ⊆ q.primeFactors then 1 else 0) *
    (∑ k ∈ Ioc 0 (m / d), (ArithmeticFunction.moebius k : ℝ)) = _
  rw [ite_eq_right (mem_Ioc.mp hd).1.ne']
  split_ifs <;> simp

/-- An unweighted coprime Möbius estimate with a finite Euler factor.
Graham 1978, page 86, display 10 and its proof by removing Euler factors. -/
theorem abs_coprime_moebius_sum_le_log_pow_t939 (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q m : ℕ, q ≠ 0 → 1 ≤ m →
      |∑ n ∈ Ioc 0 m, if n.Coprime q then (ArithmeticFunction.moebius n : ℝ) else 0| ≤
        C * (m : ℝ) / Real.log (2 * (m : ℝ)) ^ A *
          ∑ d ∈ (Ioc 0 m).filter (fun d => d.primeFactors ⊆ q.primeFactors),
            1 / (d : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := abs_moebius_sum_le_log_pow_t939 A
  obtain ⟨K, hK, hL⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (A : ℝ) (1 / 4) (by norm_num)
  let D := 4 ^ A * (K * (2 : ℝ) ^ (1 / 4 : ℝ))
  have hD : 0 < D := by positivity
  refine ⟨C * D, by positivity, fun q m hq hm => ?_⟩
  let L (j : ℕ) := Real.log (2 * (j : ℝ))
  have hhalf {j : ℕ} (hj : 1 ≤ j) : 1 / 2 ≤ L j := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ 2 * j)
    dsimp [L]
    linarith only [hlog, Real.log_two_gt_d9]
  have hterm {d : ℕ} (hd0 : 0 < d) (hdm : d ≤ m) :
      |∑ k ∈ Ioc 0 (m / d), (ArithmeticFunction.moebius k : ℝ)| ≤
        (C * D * (m : ℝ) / L m ^ A) * (1 / (d : ℝ) ^ (3 / 4 : ℝ)) := by
    let j := m / d
    have hj : 1 ≤ j := Nat.div_pos hdm hd0
    have hd : 1 ≤ d := hd0
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd0
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hLj : 0 < L j := lt_of_lt_of_le (by norm_num) (hhalf hj)
    have hLd : 0 < L d := lt_of_lt_of_le (by norm_num) (hhalf hd)
    have hLm : 0 < L m := lt_of_lt_of_le (by norm_num) (hhalf hm)
    have hmdj : (m : ℝ) ≤ (d : ℝ) * (2 * (j : ℝ)) := by
      have h := Nat.lt_mul_div_succ m hd0
      have h' : (m : ℝ) < (d : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast h
      exact h'.le.trans (mul_le_mul_of_nonneg_left (by linarith) hd'.le)
    have hlog : L m ≤ L d + L j := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 * m)
        (show 2 * (m : ℝ) ≤ (2 * (d : ℝ)) * (2 * (j : ℝ)) by linarith)
      rw [Real.log_mul (by positivity : (2 : ℝ) * d ≠ 0)
        (by positivity : (2 : ℝ) * j ≠ 0)] at h
      exact h
    have hprod : L m ≤ 4 * L d * L j := by
      have hd2 := hhalf hd
      have hj2 := hhalf hj
      nlinarith only [hlog, hd2, hj2,
        mul_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hj2)]
    have hLdA : L d ^ A ≤ K * (2 : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h := hL (2 * (d : ℝ)) (by linarith)
      rw [Real.rpow_natCast, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd'.le, ← mul_assoc] at h
      exact h
    have hp : L m ^ A ≤ D * (d : ℝ) ^ (1 / 4 : ℝ) * L j ^ A := by
      have h := pow_le_pow_left₀ hLm.le hprod A
      rw [mul_pow, mul_pow] at h
      have h' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLdA (by positivity : (0 : ℝ) ≤ 4 ^ A))
        (by positivity : 0 ≤ L j ^ A)
      exact h.trans (by
        convert h' using 1
        unfold D
        ring)
    have hf : (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) = (d : ℝ) := by
      rw [← Real.rpow_add hd', show 1 / 4 + 3 / 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    have hpow : L m ^ A * (d : ℝ) ^ (3 / 4 : ℝ) ≤ D * ((d : ℝ) * L j ^ A) := by
      have h := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hd'.le (3 / 4 : ℝ))
      calc
        _ ≤ _ := h
        _ = _ := by
          rw [show D * (d : ℝ) ^ (1 / 4 : ℝ) * L j ^ A * (d : ℝ) ^ (3 / 4 : ℝ) =
            D * ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ)) * L j ^ A by ring, hf]
          ring
    have hjm : (j : ℝ) * (d : ℝ) ≤ m := by exact_mod_cast (Nat.div_mul_le_self m d)
    calc
      _ ≤ C * (j : ℝ) / L j ^ A := hM j hj
      _ ≤ C * (m : ℝ) / ((d : ℝ) * L j ^ A) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hjm (by positivity : 0 ≤ C * L j ^ A)]
      _ ≤ _ := by
        rw [← mul_div_assoc, mul_one, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C * (m : ℝ))]
  rw [sum_coprime_moebius_eq_supported_sums_t939 hq, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun d hd => hterm (mem_Ioc.mp (mem_filter.mp hd).1).1
      (mem_Ioc.mp (mem_filter.mp hd).1).2)

/-- The mean cost of removing Euler factors is finite. A square times a
squarefree part gives a product of two convergent power sums. This supports
the coprime divisor summation in Graham 1978, pages 86 and 91. -/
theorem sum_inv_rpow_mul_radical_le_t939 :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ,
      (∑ n ∈ Ioc 0 M,
        1 / ((n : ℝ) ^ (3 / 4 : ℝ) * (UniqueFactorizationMonoid.radical n : ℕ))) ≤ K := by
  classical
  let F (n : ℕ) : ℝ := 1 / ((n : ℝ) ^ (3 / 4 : ℝ) * (UniqueFactorizationMonoid.radical n : ℕ))
  let U (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  let V (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (7 / 4 : ℝ)
  have hU : Summable U := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hV : Summable V := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hU0 (n : ℕ) : 0 ≤ U n := by positivity
  have hV0 (n : ℕ) : 0 ≤ V n := by positivity
  have hUall : 0 ≤ ∑' n, U n := tsum_nonneg hU0
  have hVall : 0 ≤ ∑' n, V n := tsum_nonneg hV0
  refine ⟨1 + (∑' n, U n) * (∑' n, V n), by positivity, ?_⟩
  intro M
  change (∑ n ∈ Ioc 0 M, F n) ≤ 1 + (∑' n, U n) * (∑' n, V n)
  have hn (n : ℕ) := exists_sq_mul_squarefree n
  choose e d hd using hn
  let E (n : ℕ) : ℕ × ℕ := (e n, d n)
  have hE (n : ℕ) : (E n).1 ^ 2 * (E n).2 = n := (hd n).1
  have hdvd (n : ℕ) : d n ∣ n :=
    ⟨e n ^ 2, by rw [mul_comm]; exact (hd n).1.symm⟩
  have hevd (n : ℕ) : e n ∣ n := by
    refine ⟨e n * d n, ?_⟩
    calc
      n = e n ^ 2 * d n := (hd n).1.symm
      _ = _ := by rw [pow_two, mul_assoc]
  have hterm {n : ℕ} (hn0 : 0 < n) : F n ≤ U (e n) * V (d n) := by
    have he0 : 0 < e n := Nat.pos_of_dvd_of_pos (hevd n) hn0
    have hd0 : 0 < d n := Nat.pos_of_dvd_of_pos (hdvd n) hn0
    have he' : 0 < (e n : ℝ) := by exact_mod_cast he0
    have hd' : 0 < (d n : ℝ) := by exact_mod_cast hd0
    have hr : d n ≤ UniqueFactorizationMonoid.radical n :=
      Nat.le_of_dvd (Nat.radical_pos _)
        ((UniqueFactorizationMonoid.dvd_radical_iff (hd n).2.isRadical hn0.ne').mpr (hdvd n))
    have hr' : (d n : ℝ) ≤ (UniqueFactorizationMonoid.radical n : ℕ) := by exact_mod_cast hr
    have hs : (n : ℝ) ^ (3 / 4 : ℝ) =
        (e n : ℝ) ^ (3 / 2 : ℝ) * (d n : ℝ) ^ (3 / 4 : ℝ) := by
      have hcast : (n : ℝ) = (e n : ℝ) ^ 2 * (d n : ℝ) := by exact_mod_cast (hd n).1.symm
      rw [hcast, Real.mul_rpow (by positivity : 0 ≤ (e n : ℝ) ^ 2) hd'.le,
        ← Real.rpow_natCast, ← Real.rpow_mul he'.le]
      norm_num
    dsimp [F, U, V]
    rw [one_div_mul_one_div, ← show (d n : ℝ) ^ (3 / 4 : ℝ) * (d n : ℝ) =
        (d n : ℝ) ^ (7 / 4 : ℝ) by
      calc
        _ = (d n : ℝ) ^ (3 / 4 : ℝ) * (d n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd']; norm_num, ← mul_assoc, ← hs]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hr' (by positivity)
  calc
    _ ≤ ∑ x ∈ (Ioc 0 M) ×ˢ (Ioc 0 M), U x.1 * V x.2 := by
      refine sum_le_sum_of_injOn E ?_ ?_ ?_ (fun x _ _ => mul_nonneg (hU0 x.1) (hV0 x.2))
      · intro a _ b _ hab
        rw [← hE a, ← hE b, hab]
      · intro x hx
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
        have hn0 := (mem_Ioc.mp hn).1
        have hnm := (mem_Ioc.mp hn).2
        exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos (hevd n) hn0,
          (Nat.le_of_dvd hn0 (hevd n)).trans hnm⟩,
          mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos (hdvd n) hn0,
          (Nat.le_of_dvd hn0 (hdvd n)).trans hnm⟩⟩
      · intro n hn
        exact hterm (mem_Ioc.mp hn).1
    _ = (∑ n ∈ Ioc 0 M, U n) * ∑ n ∈ Ioc 0 M, V n := by
      simp_rw [sum_product, ← mul_sum, ← sum_mul]
    _ ≤ (∑' n, U n) * (∑' n, V n) :=
      mul_le_mul (hU.sum_le_tsum _ (fun n _ => hU0 n)) (hV.sum_le_tsum _ (fun n _ => hV0 n))
        (sum_nonneg fun n _ => hV0 n) hUall
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- A harmonic sum over a positive interval is controlled by its endpoint
ratio. This is the interval sum in Graham 1978, page 91, after divisor switching. -/
theorem sum_inv_Icc_le_one_add_log_ratio_t939 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ j ∈ Icc a b, 1 / (j : ℝ)) ≤ 1 + Real.log ((b : ℝ) / a) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : 0 < (a : ℝ) := by positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hs :
      (∑ j ∈ Icc a b, 1 / (j : ℝ)) =
        1 / (a : ℝ) + ∑ j ∈ Ico a b, 1 / ((j : ℝ) + 1) := by
    rw [← sum_erase_add (Icc a b) _ (left_mem_Icc.mpr hab), add_comm, Icc_erase_left]
    have hI : Ioc a b = Ico (a + 1) (b + 1) := by ext j; simp
    rw [hI, ← sum_Ico_add' (fun j : ℕ => 1 / (j : ℝ)) a b (c := 1)]
    simp_rw [Nat.cast_add, Nat.cast_one]
  have hi : (∑ j ∈ Ico a b, 1 / ((j : ℝ) + 1)) ≤ Real.log ((b : ℝ) / a) := by
    have h := (inv_antitoneOn_Icc_right (show 0 < (a : ℝ) from ha0)).sum_le_integral_Ico hab
    rw [integral_inv] at h
    · simpa only [Nat.cast_add, Nat.cast_one, one_div] using h
    · simp [Set.uIcc_of_le hab', ha0.not_ge]
  rw [hs]
  exact add_le_add ((div_le_one ha0).mpr ha') hi

/-- The reciprocal sum of multiples on a positive interval costs the inverse
modulus and the logarithm of the endpoint ratio. Graham 1978, page 91. -/
theorem sum_inv_multiples_Icc_le_t939 {a b r : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hr : 0 < r) :
    (∑ j ∈ (Icc a b).filter (r ∣ ·), 1 / (j : ℝ)) ≤
      (1 + Real.log ((b : ℝ) / a)) / (r : ℝ) := by
  let l := ⌈(a : ℝ) / r⌉₊
  let u := b / r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hl : 0 < l := Nat.ceil_pos.mpr (div_pos ha' hr')
  have hlr : (a : ℝ) ≤ (r : ℝ) * (l : ℝ) := by
    have h := (div_le_iff₀ hr').mp (Nat.le_ceil ((a : ℝ) / r))
    simpa only [mul_comm] using h
  have hur : (r : ℝ) * (u : ℝ) ≤ b := by exact_mod_cast Nat.mul_div_le b r
  have hs :
      (∑ j ∈ (Icc a b).filter (r ∣ ·), 1 / (j : ℝ)) =
        (∑ j ∈ Icc l u, 1 / (j : ℝ)) / (r : ℝ) := by
    rw [sum_div]
    refine sum_nbij' (· / r) (r * ·) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rcases mem_filter.mp hj with ⟨hj, hjr⟩
      have hmul : (r : ℝ) * ((j / r : ℕ) : ℝ) = j := by
        exact_mod_cast Nat.mul_div_cancel_left' hjr
      refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀ hr').mpr ?_),
        Nat.div_le_div_right (mem_Icc.mp hj).2⟩
      rw [mul_comm, hmul]
      exact_mod_cast (mem_Icc.mp hj).1
    · intro j hj
      have hlow : (a : ℝ) ≤ (r : ℝ) * (j : ℝ) :=
        hlr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp hj).1) hr'.le)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hlow,
        mul_comm j r ▸ (Nat.le_div_iff_mul_le hr).mp (mem_Icc.mp hj).2⟩, dvd_mul_right _ _⟩
    · intro j hj
      exact Nat.mul_div_cancel_left' (mem_filter.mp hj).2
    · intro j _
      exact Nat.mul_div_cancel_left j hr
    · intro j hj
      have hmul : (((j / r : ℕ)) : ℝ) * (r : ℝ) = j := by
        exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hj).2
      rw [div_div, hmul]
  rw [hs]
  apply div_le_div_of_nonneg_right _ hr'.le
  by_cases hlu : l ≤ u
  · refine (sum_inv_Icc_le_one_add_log_ratio_t939 hl hlu).trans ?_
    have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
    have hu' : 0 < (u : ℝ) := by exact_mod_cast hl.trans_le hlu
    have hrat : (u : ℝ) / l ≤ (b : ℝ) / a := by
      rw [div_le_div_iff₀ hl' ha']
      nlinarith only [mul_le_mul_of_nonneg_left hlr hu'.le,
        mul_le_mul_of_nonneg_right hur hl'.le]
    exact add_le_add_right (Real.log_le_log (div_pos hu' hl') hrat) _
  · have he : Icc l u = ∅ := Icc_eq_empty hlu
    simp only [he, sum_empty]
    have hrat : 1 ≤ (b : ℝ) / a := (one_le_div ha').mpr hab'
    linarith only [Real.log_nonneg hrat]

/-- The finite Euler factors for coprime Möbius cancellation have a uniform
harmonic mean over every positive interval. Graham 1978, page 91. -/
theorem sum_supported_inv_rpow_weighted_Icc_le_t939 :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b M : ℕ), 1 ≤ a → a ≤ b →
      (∑ q ∈ Icc a b, (1 / (q : ℝ)) *
        (∑ s ∈ (Ioc 0 M).filter (fun s => s.primeFactors ⊆ q.primeFactors),
          1 / (s : ℝ) ^ (3 / 4 : ℝ))) ≤ K * (1 + Real.log ((b : ℝ) / a)) := by
  obtain ⟨K, hK, hrad⟩ := sum_inv_rpow_mul_radical_le_t939
  refine ⟨K, hK, fun a b M ha hab => ?_⟩
  let R (s : ℕ) := UniqueFactorizationMonoid.radical s
  let W (s : ℕ) : ℝ := 1 / (s : ℝ) ^ (3 / 4 : ℝ)
  let L := 1 + Real.log ((b : ℝ) / a)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hL : 0 ≤ L := by
    have hlog := Real.log_nonneg ((one_le_div ha').mpr hab')
    dsimp [L]
    linarith
  calc
    _ = ∑ s ∈ Ioc 0 M, W s * (∑ q ∈ (Icc a b).filter (R s ∣ ·), 1 / (q : ℝ)) := by
      simp_rw [sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun q hq => ?_
      have hq0 : q ≠ 0 := (lt_of_lt_of_le ha (mem_Icc.mp hq).1).ne'
      have h : R s ∣ q ↔ s.primeFactors ⊆ q.primeFactors := Nat.radical_dvd_iff hq0
      simp only [h]
      change (1 / (q : ℝ)) * (if s.primeFactors ⊆ q.primeFactors then W s else 0) =
        W s * (if s.primeFactors ⊆ q.primeFactors then 1 / (q : ℝ) else 0)
      split_ifs <;> ring
    _ ≤ ∑ s ∈ Ioc 0 M, W s * (L / (R s : ℝ)) := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact sum_inv_multiples_Icc_le_t939 ha hab (Nat.radical_pos s)
    _ = L * ∑ s ∈ Ioc 0 M, 1 / ((s : ℝ) ^ (3 / 4 : ℝ) * (R s : ℝ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      dsimp [W]
      ring
    _ ≤ _ := by
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hrad M) hL

/-- Abel's formula controls a nonnegative increasing weight by its endpoint
value and a uniform bound for the partial sums. Graham 1978, page 91. -/
theorem abs_sum_monotone_weight_le_t939 (c w : ℕ → ℝ) (hc : c 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ j, 0 ≤ w j)
    (hmon : ∀ j : ℕ, 1 ≤ j → w j ≤ w (j + 1))
    (hb : ∀ j ∈ Ioc 0 m, |∑ i ∈ Ioc 0 j, c i| ≤ B) :
    |∑ j ∈ Ioc 0 m, w j * c j| ≤ 2 * B * w m := by
  rw [sum_Ioc_weighted_partial_t939 c w hc hm]
  let S (j : ℕ) := ∑ i ∈ Ioc 0 j, c i
  have hm' : m ∈ Ioc 0 m := mem_Ioc.mpr ⟨hm, le_rfl⟩
  have hE : |∑ j ∈ Ico 1 m, (w (j + 1) - w j) * S j| ≤ B * (w m - w 1) := by
    calc
      _ ≤ ∑ j ∈ Ico 1 m, |(w (j + 1) - w j) * S j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Ico 1 m, B * (w (j + 1) - w j) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_Ico.mp hj
        have hs := sub_nonneg.mpr (hmon j hj'.1)
        rw [abs_mul, abs_of_nonneg hs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb j (mem_Ioc.mpr ⟨hj'.1, hj'.2.le⟩)) hs
      _ = _ := by rw [← mul_sum, sum_Ico_sub _ hm]
  calc
    _ ≤ |w m * S m| + |∑ j ∈ Ico 1 m, (w (j + 1) - w j) * S j| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (w m * S m) (0 : ℝ) (∑ j ∈ Ico 1 m, (w (j + 1) - w j) * S j)
    _ ≤ w m * B + B * (w m - w 1) := by
      rw [abs_mul, abs_of_nonneg (hw m)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb m hm') (hw m)) hE
    _ ≤ _ := by nlinarith only [mul_nonneg hB (hw 1)]

/-- The function cutoff divided by a fixed logarithmic power is uniformly
bounded by its value at any larger positive cutoff up to a constant. -/
theorem nat_div_log_pow_le_max_cutoff_t939 (A : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j m : ℕ, 1 ≤ j → j ≤ m →
      (j : ℝ) / Real.log (2 * (j : ℝ)) ^ A ≤
        D * (m : ℝ) / Real.log (2 * (m : ℝ)) ^ A := by
  obtain ⟨K, hK, hlog⟩ := LeanLab.PNTPort.BV.log_rpow_le_rpow (A : ℝ) 1 (by norm_num)
  refine ⟨4 ^ A * (2 * K), by positivity, fun j m hj hjm => ?_⟩
  let a := Real.log (2 * (j : ℝ))
  let b := Real.log (2 * (m : ℝ))
  let y := 2 * (m : ℝ) / j
  let c := Real.log y
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hj0 : 0 < (j : ℝ) := by positivity
  have hm0 : 0 < (m : ℝ) := by linarith
  have hy : 2 ≤ y := (le_div_iff₀ hj0).mpr (by linarith)
  have hy0 : 0 < y := by linarith
  have ha : 1 / 2 ≤ a := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ 2 * j)
    dsimp [a]
    linarith only [h, Real.log_two_gt_d9]
  have hc : 1 / 2 ≤ c := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy
    dsimp [c]
    linarith only [h, Real.log_two_gt_d9]
  have hb0 : 0 < b := Real.log_pos (by linarith)
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hsum : b ≤ a + c := by
    dsimp [a, b, c]
    rw [← Real.log_mul (by positivity : (2 : ℝ) * j ≠ 0) hy0.ne']
    apply Real.log_le_log (by positivity)
    dsimp [y]
    rw [← mul_div_assoc, le_div_iff₀ hj0]
    nlinarith only [mul_nonneg hj0.le hm0.le]
  have hprod : b ≤ 4 * a * c := by
    nlinarith only [ha, hc, hsum, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  have hs : c ^ A ≤ K * y := by
    simpa only [c, Real.rpow_natCast, Real.rpow_one] using hlog y hy
  have hp : b ^ A ≤ 4 ^ A * a ^ A * (K * y) := by
    have h := pow_le_pow_left₀ hb0.le hprod A
    rw [mul_pow, mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  change (j : ℝ) / a ^ A ≤ (4 ^ A * (2 * K)) * (m : ℝ) / b ^ A
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left hp hj0.le).trans
  dsimp [y]
  field_simp
  ring_nf
  rfl

/-- Uniform weighted coprime cancellation with an increasing nonnegative
weight. The logarithmic weight in Graham 1978, page 91 is one instance. -/
theorem abs_coprime_moebius_monotone_weight_le_t939 (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q m M : ℕ) (w : ℕ → ℝ),
      q ≠ 0 → 1 ≤ m → m ≤ M → (∀ j, 0 ≤ w j) →
      (∀ j : ℕ, 1 ≤ j → w j ≤ w (j + 1)) →
      |∑ n ∈ Ioc 0 m, w n * (if n.Coprime q then (ArithmeticFunction.moebius n : ℝ) else 0)| ≤
        C * (m : ℝ) / Real.log (2 * (m : ℝ)) ^ A *
          (∑ d ∈ (Ioc 0 M).filter (fun d => d.primeFactors ⊆ q.primeFactors),
            1 / (d : ℝ) ^ (3 / 4 : ℝ)) * w m := by
  obtain ⟨C, hC, hM⟩ := abs_coprime_moebius_sum_le_log_pow_t939 A
  obtain ⟨D, hD, hE⟩ := nat_div_log_pow_le_max_cutoff_t939 A
  refine ⟨2 * C * D, by positivity, fun q m M w hq hm hmM hw hmon => ?_⟩
  let S (j : ℕ) := ∑ d ∈ (Ioc 0 j).filter (fun d => d.primeFactors ⊆ q.primeFactors),
    1 / (d : ℝ) ^ (3 / 4 : ℝ)
  let F (n : ℕ) : ℝ := if n.Coprime q then (ArithmeticFunction.moebius n : ℝ) else 0
  let B := C * (D * (m : ℝ) / Real.log (2 * (m : ℝ)) ^ A) * S M
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hSM : 0 ≤ S M := sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := by positivity
  have hF0 : F 0 = 0 := by simp [F]
  have hb (j : ℕ) (hj : j ∈ Ioc 0 m) : |∑ n ∈ Ioc 0 j, F n| ≤ B := by
    have hj' := mem_Ioc.mp hj
    have hSj : 0 ≤ S j := sum_nonneg fun _ _ => by positivity
    have hsub : S j ≤ S M := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro d hd
      simp only [mem_filter, mem_Ioc] at hd ⊢
      exact ⟨⟨hd.1.1, hd.1.2.trans (hj'.2.trans hmM)⟩, hd.2⟩
    calc
      _ ≤ C * (j : ℝ) / Real.log (2 * (j : ℝ)) ^ A * S j := hM q j hq hj'.1
      _ = C * ((j : ℝ) / Real.log (2 * (j : ℝ)) ^ A) * S j := by ring
      _ ≤ B := mul_le_mul (mul_le_mul_of_nonneg_left (hE j m hj'.1 hj'.2) hC.le)
        hsub hSj (by positivity)
  convert abs_sum_monotone_weight_le_t939 F w hF0 hm hB hw hmon hb using 1
  dsimp [B]
  ring

/-- The pairs contributing to one dyadic interval of complementary quotients
have a weighted count of order m divided by the dyadic cutoff, with two
logarithmic factors. Graham 1978, page 91, after display 20. -/
theorem graham_divisor_pair_shell_le_t939 :
    ∃ K : ℝ, 0 < K ∧ ∀ (m t : ℕ) (z₁ z₂ : ℝ), 1 ≤ t → 1 ≤ z₁ → z₁ ≤ z₂ →
      let P := ((Ioc 0 m) ×ˢ (Ioc 0 m)).filter fun p : ℕ × ℕ =>
        (p.1 : ℝ) ≤ z₁ ∧ (p.2 : ℝ) * z₂ ≤ (m : ℝ) ∧
          t ≤ m / p.1.lcm p.2 ∧ m / p.1.lcm p.2 < 2 * t ∧
          z₂ < ((p.1 / p.1.gcd p.2 : ℕ) : ℝ) * ((m / p.1.lcm p.2 : ℕ) : ℝ)
      let H (a : ℕ) := ∑ s ∈ (Ioc 0 m).filter (fun s => s.primeFactors ⊆ a.primeFactors),
        1 / (s : ℝ) ^ (3 / 4 : ℝ)
      (∑ p ∈ P, H (p.1 / p.1.gcd p.2)) ≤
        K * ((m : ℝ) / t) * (1 + Real.log (2 * (t : ℝ))) ^ 2 := by
  classical
  obtain ⟨K, hK, hH⟩ := sum_supported_inv_rpow_weighted_Icc_le_t939
  refine ⟨K, hK, fun m t z₁ z₂ ht hz₁ hz₁₂ => ?_⟩
  let P := ((Ioc 0 m) ×ˢ (Ioc 0 m)).filter fun p : ℕ × ℕ =>
    (p.1 : ℝ) ≤ z₁ ∧ (p.2 : ℝ) * z₂ ≤ (m : ℝ) ∧
      t ≤ m / p.1.lcm p.2 ∧ m / p.1.lcm p.2 < 2 * t ∧
      z₂ < ((p.1 / p.1.gcd p.2 : ℕ) : ℝ) * ((m / p.1.lcm p.2 : ℕ) : ℝ)
  let H (a : ℕ) := ∑ s ∈ (Ioc 0 m).filter (fun s => s.primeFactors ⊆ a.primeFactors),
    1 / (s : ℝ) ^ (3 / 4 : ℝ)
  let L := 1 + Real.log (2 * (t : ℝ))
  let A := ⌊z₂ / (2 * (t : ℝ))⌋₊ + 1
  let B := ⌊z₁⌋₊
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by positivity
  have hz₂ : 0 < z₂ := by linarith
  have hA : 1 ≤ A := by simp [A]
  have hA0 : 0 < (A : ℝ) := by exact_mod_cast hA
  have hAL : z₂ / (2 * (t : ℝ)) < (A : ℝ) := by
    simpa only [A, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (z₂ / (2 * (t : ℝ)))
  have hL : 0 ≤ L := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ 2 * t by linarith)
    dsimp [L]
    linarith
  have hH0 (a : ℕ) : 0 ≤ H a := sum_nonneg fun _ _ => by positivity
  let G := Ioc 0 (2 * t)
  let J := Icc A B
  let R (x : ℕ × ℕ) := Ioc 0 (m / (t * x.1 * x.2))
  let E (p : ℕ × ℕ) : (Σ _ : ℕ × ℕ, ℕ) :=
    ⟨(p.1.gcd p.2, p.1 / p.1.gcd p.2), p.2 / p.1.gcd p.2⟩
  have hE₁ (p : ℕ × ℕ) : (E p).1.1 * (E p).1.2 = p.1 :=
    Nat.mul_div_cancel_left' (Nat.gcd_dvd_left p.1 p.2)
  have hE₂ (p : ℕ × ℕ) : (E p).1.1 * (E p).2 = p.2 :=
    Nat.mul_div_cancel_left' (Nat.gcd_dvd_right p.1 p.2)
  have heL (p : ℕ × ℕ) : p.1.lcm p.2 = (E p).1.1 * (E p).1.2 * (E p).2 := by
    change p.1.lcm p.2 = p.1.gcd p.2 * (p.1 / p.1.gcd p.2) * (p.2 / p.1.gcd p.2)
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right p.1 p.2),
      Nat.mul_div_cancel_left' (Nat.gcd_dvd_left p.1 p.2)]
  have hcount :
      (∑ p ∈ P, H (p.1 / p.1.gcd p.2)) ≤
        ∑ x ∈ (G ×ˢ J).sigma R, H x.1.2 := by
    refine sum_le_sum_of_injOn E ?_ ?_ (fun _ _ => le_rfl) (fun x _ _ => hH0 x.1.2)
    · intro p _ q _ hpq
      apply Prod.ext
      · rw [← hE₁ p, ← hE₁ q, hpq]
      · rw [← hE₂ p, ← hE₂ q, hpq]
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨hp0, hd, hk, htX, hXt, hres⟩ := mem_filter.mp hp
      have hd0 := (mem_Ioc.mp (mem_product.mp hp0).1).1
      have hk0 := (mem_Ioc.mp (mem_product.mp hp0).2).1
      have hg0 : 0 < p.1.gcd p.2 := Nat.gcd_pos_of_pos_left _ hd0
      have ha0 : 0 < p.1 / p.1.gcd p.2 :=
        Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left _ _)) hg0
      have hb0 : 0 < p.2 / p.1.gcd p.2 :=
        Nat.div_pos (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right _ _)) hg0
      have hl0 : 0 < p.1.lcm p.2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0.ne' hk0.ne')
      have hdk : p.1 * p.2 ≤ m := by
        have hkn : 0 ≤ (p.2 : ℝ) := by positivity
        have hk' : z₂ * (p.2 : ℝ) ≤ m := by simpa only [mul_comm] using hk
        have hdk' := (mul_le_mul_of_nonneg_right (hd.trans hz₁₂) hkn).trans hk'
        exact_mod_cast hdk'
      have hgX : p.1.gcd p.2 ≤ m / p.1.lcm p.2 := by
        rw [Nat.le_div_iff_mul_le hl0, Nat.gcd_mul_lcm]
        exact hdk
      have haA : A ≤ p.1 / p.1.gcd p.2 := by
        have hX : ((m / p.1.lcm p.2 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hXt.le
        have hnn : 0 ≤ ((p.1 / p.1.gcd p.2 : ℕ) : ℝ) := by positivity
        have hcut : z₂ / (2 * (t : ℝ)) < ((p.1 / p.1.gcd p.2 : ℕ) : ℝ) :=
          (div_lt_iff₀ (by positivity)).mpr (hres.trans_le (mul_le_mul_of_nonneg_left hX hnn))
        exact (Nat.floor_lt (by positivity)).mpr hcut
      have haB : p.1 / p.1.gcd p.2 ≤ B := by
        have hnd : ((p.1 / p.1.gcd p.2 : ℕ) : ℝ) ≤ p.1 := by exact_mod_cast Nat.div_le_self _ _
        exact Nat.le_floor (hnd.trans hd)
      have htb : (E p).2 ≤ m / (t * (E p).1.1 * (E p).1.2) := by
        have hden : 0 < t * (E p).1.1 * (E p).1.2 := Nat.mul_pos (Nat.mul_pos ht hg0) ha0
        rw [Nat.le_div_iff_mul_le hden]
        have htm := (Nat.le_div_iff_mul_le hl0).mp htX
        rw [heL] at htm
        exact (show (E p).2 * (t * (E p).1.1 * (E p).1.2) =
          t * ((E p).1.1 * (E p).1.2 * (E p).2) by ac_rfl) ▸ htm
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hg0, hgX.trans hXt.le⟩,
        mem_Icc.mpr ⟨haA, haB⟩⟩, mem_Ioc.mpr ⟨hb0, htb⟩⟩
  have hratio : (B : ℝ) / A ≤ 2 * (t : ℝ) := by
    rw [div_le_iff₀ hA0]
    have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) * t)).mp hAL
    have hB : (B : ℝ) ≤ z₁ := Nat.floor_le (by linarith)
    nlinarith only [h, hB, hz₁₂]
  have hJ : (∑ a ∈ J, (1 / (a : ℝ)) * H a) ≤ K * L := by
    by_cases hAB : A ≤ B
    · have hB0 : (0 : ℝ) < B := by exact_mod_cast hA.trans hAB
      have hh := hH A B m hA hAB
      exact hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.log_le_log (div_pos hB0 hA0) hratio) _) hK.le)
    · simp only [J, Icc_eq_empty hAB, sum_empty]
      exact mul_nonneg hK.le hL
  have hG : (∑ g ∈ G, 1 / (g : ℝ)) ≤ L := by
    have hI : G = Icc 1 (2 * t) := by ext j; simp [G]; omega
    have ht2 : 1 ≤ 2 * t := by omega
    rw [hI]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one, L] using
      sum_inv_Icc_le_one_add_log_ratio_t939 (le_refl 1) ht2
  change (∑ p ∈ P, H (p.1 / p.1.gcd p.2)) ≤ K * ((m : ℝ) / t) * L ^ 2
  apply hcount.trans
  calc
    _ = ∑ g ∈ G, ∑ a ∈ J, ((m / (t * g * a) : ℕ) : ℝ) * H a := by
      rw [sum_sigma, sum_product]
      simp [R, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ ∑ g ∈ G, ∑ a ∈ J, ((m : ℝ) / t) * (1 / (g : ℝ)) * ((1 / (a : ℝ)) * H a) := by
      refine sum_le_sum fun g hg => sum_le_sum fun a ha => ?_
      have hg0 : 0 < (g : ℝ) := by exact_mod_cast (mem_Ioc.mp hg).1
      have ha0 : 0 < (a : ℝ) := by exact_mod_cast lt_of_lt_of_le hA (mem_Icc.mp ha).1
      have h := Nat.div_mul_le_self m (t * g * a)
      have h' : ((m / (t * g * a) : ℕ) : ℝ) * ((t : ℝ) * g * a) ≤ m := by exact_mod_cast h
      have h'' := (le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) * g * a)).mpr h'
      calc
        _ ≤ ((m : ℝ) / ((t : ℝ) * g * a)) * H a :=
          mul_le_mul_of_nonneg_right h'' (hH0 a)
        _ = _ := by ring
    _ = ((m : ℝ) / t) * (∑ g ∈ G, 1 / (g : ℝ)) * ∑ a ∈ J, (1 / (a : ℝ)) * H a := by
      simp_rw [← mul_sum, ← sum_mul]
      rw [← mul_sum]
    _ ≤ ((m : ℝ) / t) * L * (K * L) := by
      have hS : 0 ≤ ∑ a ∈ J, (1 / (a : ℝ)) * H a :=
        sum_nonneg fun a _ => mul_nonneg (by positivity) (hH0 a)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) hJ hS (by positivity)
    _ = _ := by ring

/-- Möbius at a product factors through a Möbius coefficient restricted to
coprime multipliers. Graham 1978, page 91. -/
theorem moebius_mul_eq_mul_coprime_t939 (a r : ℕ) :
    (ArithmeticFunction.moebius (a * r) : ℝ) =
      (ArithmeticFunction.moebius a : ℝ) *
        (if r.Coprime a then (ArithmeticFunction.moebius r : ℝ) else 0) := by
  by_cases h : r.Coprime a
  · rw [ite_eq_left h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm]
    push_cast
    rfl
  · have hs : ¬ Squarefree (a * r) := fun hs =>
      h (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs).symm)
    simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

/-- Six logarithmic powers absorb the four losses in one dyadic interval.
Graham 1978, page 91. -/
theorem graham_shell_log_weight_le_t939 (j : ℕ) :
    (1 + Real.log (2 * (2 : ℝ) ^ j)) ^ 4 / Real.log (2 * (2 : ℝ) ^ j) ^ 6 ≤
      1024 / ((j : ℝ) + 1) ^ 2 := by
  let x := (j : ℝ) + 1
  let b := Real.log (2 * (2 : ℝ) ^ j)
  have hx : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hx0 : 0 < x := by linarith
  have he : b = x * Real.log 2 := by
    dsimp [b, x]
    rw [← pow_succ', Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hb : x / 2 ≤ b := by
    rw [he]
    nlinarith only [Real.log_two_gt_d9, mul_nonneg hx0.le
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith only [Real.log_two_gt_d9])]
  have hb' : b ≤ x := by
    rw [he]
    exact mul_le_of_le_one_right hx0.le (by linarith only [Real.log_two_lt_d9])
  have hnum : (1 + b) ^ 4 ≤ (2 * x) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hden : (x / 2) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by positivity) hb _
  change (1 + b) ^ 4 / b ^ 6 ≤ 1024 / x ^ 2
  calc
    _ ≤ (2 * x) ^ 4 / b ^ 6 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * x) ^ 4 / (x / 2) ^ 6 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by field_simp; ring

/-- A finite inverse-square sum is bounded by two, by a telescoping
reciprocal majorant. It sums the dyadic estimate of Graham 1978, page 91. -/
theorem sum_range_inv_succ_sq_le_two_t939 (m : ℕ) :
    (∑ j ∈ range m, 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  let f (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have ht := sum_Ico_sub f (Nat.zero_le m)
  rw [← range_eq_Ico] at ht
  calc
    _ ≤ ∑ j ∈ range m, 2 * (f j - f (j + 1)) := by
      refine sum_le_sum fun j _ => ?_
      have hj : (0 : ℝ) ≤ j := by positivity
      dsimp [f]
      push_cast
      have heq : (2 : ℝ) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + 1)) =
          2 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) := by field_simp; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ = 2 * (f 0 - f m) := by
      rw [← mul_sum]
      apply congrArg (2 * ·)
      calc
        _ = ∑ j ∈ range m, -(f (j + 1) - f j) := sum_congr rfl fun j _ => by ring
        _ = _ := by rw [sum_neg_distrib, ht, neg_sub]
    _ ≤ _ := by
      have hfm : 0 ≤ f m := by positivity
      have hf0 : f 0 = 1 := by simp [f]
      rw [hf0]
      linarith

/-- The contribution of each pair in a dyadic interval is controlled by the
finite Euler factor times six powers of logarithmic decay and two weight
factors. Graham 1978, page 91 after display 20. -/
theorem graham_complementary_shell_term_le_t939 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m t d k : ℕ) (z₁ z₂ : ℝ) (u v : ℕ → ℝ),
      1 ≤ t → 0 < d → 0 < k → 1 ≤ z₁ → z₁ ≤ z₂ →
      (d : ℝ) ≤ z₁ → 0 ≤ u d → u d ≤ 1 + Real.log (z₁ / d) →
      (∀ j, 0 ≤ v j) → Monotone v →
      (∀ j : ℕ, z₂ < (j : ℝ) → v j ≤ 1 + Real.log ((j : ℝ) / z₂)) →
      let X := m / d.lcm k
      let a := d / d.gcd k
      t ≤ X → X < 2 * t → z₂ < (a : ℝ) * (X : ℝ) →
      |(ArithmeticFunction.moebius d : ℝ) * u d *
        (∑ r ∈ Ioc 0 X, (ArithmeticFunction.moebius (a * r) : ℝ) * v (a * r))| ≤
        C * (2 * (t : ℝ)) / Real.log (2 * (t : ℝ)) ^ 6 *
          (1 + Real.log (2 * (t : ℝ))) ^ 2 *
          (∑ s ∈ (Ioc 0 m).filter (fun s => s.primeFactors ⊆ a.primeFactors),
            1 / (s : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨C, hC, hCw⟩ := abs_coprime_moebius_monotone_weight_le_t939 6
  refine ⟨C, hC, fun m t d k z₁ z₂ u v ht hd hk hz₁ hz₁₂ hdz hu₀ hu hv₀ hvmono hv
    htX hXt hres => ?_⟩
  let X := m / d.lcm k
  let a := d / d.gcd k
  let L := 1 + Real.log (2 * (t : ℝ))
  let H := ∑ s ∈ (Ioc 0 m).filter (fun s => s.primeFactors ⊆ a.primeFactors),
    1 / (s : ℝ) ^ (3 / 4 : ℝ)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast ht.trans htX
  have hXl : (t : ℝ) ≤ X := by exact_mod_cast htX
  have hXu : (X : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hXt.le
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hz₂ : 0 < z₂ := by linarith
  have hg0 : 0 < d.gcd k := Nat.gcd_pos_of_pos_left k hd
  have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d k)) hg0
  have had : (a : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d (d.gcd k)
  have hX0 : 0 < (X : ℝ) := by positivity
  have hL : 0 ≤ L := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ 2 * t by linarith)
    dsimp [L]
    linarith
  have huL : u d ≤ L := by
    have hcut := hres.le.trans (mul_le_mul had hXu hX0.le hd0.le)
    have hrat : z₁ / (d : ℝ) ≤ 2 * (t : ℝ) := by
      apply (div_le_iff₀ hd0).mpr
      simpa only [mul_comm] using hz₁₂.trans hcut
    exact hu.trans (add_le_add_right (Real.log_le_log (div_pos (by linarith) hd0) hrat) _)
  have hvL : v (a * X) ≤ L := by
    have hcut : (a : ℝ) * (X : ℝ) ≤ z₂ * (2 * (t : ℝ)) :=
      mul_le_mul (had.trans (hdz.trans hz₁₂)) hXu hX0.le hz₂.le
    have hrat : ((a * X : ℕ) : ℝ) / z₂ ≤ 2 * (t : ℝ) := by
      rw [div_le_iff₀ hz₂, Nat.cast_mul, mul_comm (2 * (t : ℝ))]
      exact hcut
    have hu' : z₂ < ((a * X : ℕ) : ℝ) := by simpa only [Nat.cast_mul] using hres
    exact (hv _ hu').trans
      (add_le_add_right (Real.log_le_log (div_pos (hz₂.trans hu') hz₂) hrat) _)
  let w (r : ℕ) := v (a * r)
  have hw (r : ℕ) : 0 ≤ w r := hv₀ _
  have hwm (r : ℕ) (_ : 1 ≤ r) : w r ≤ w (r + 1) :=
    hvmono (Nat.mul_le_mul_left a (Nat.le_succ r))
  have hsum :
      (∑ r ∈ Ioc 0 X, (ArithmeticFunction.moebius (a * r) : ℝ) * v (a * r)) =
        (ArithmeticFunction.moebius a : ℝ) *
          ∑ r ∈ Ioc 0 X, w r * (if r.Coprime a then (ArithmeticFunction.moebius r : ℝ) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [moebius_mul_eq_mul_coprime_t939]
    dsimp [w]
    ring
  have hmabs (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hH : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hl₀ : 0 < Real.log (2 * (t : ℝ)) := Real.log_pos (by linarith)
  have hlX : 0 < Real.log (2 * (X : ℝ)) := Real.log_pos (by linarith)
  have hl : Real.log (2 * (t : ℝ)) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hC' : C * (X : ℝ) / Real.log (2 * (X : ℝ)) ^ 6 ≤
      C * (2 * (t : ℝ)) / Real.log (2 * (t : ℝ)) ^ 6 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXu hC.le) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl₀.le hl _))
  have hS :
      |∑ r ∈ Ioc 0 X, w r * (if r.Coprime a then (ArithmeticFunction.moebius r : ℝ) else 0)| ≤
        C * (X : ℝ) / Real.log (2 * (X : ℝ)) ^ 6 * H * w X :=
    hCw a X m w ha0.ne' (ht.trans htX) (Nat.div_le_self _ _) hw hwm
  change |(ArithmeticFunction.moebius d : ℝ) * u d *
      (∑ r ∈ Ioc 0 X, (ArithmeticFunction.moebius (a * r) : ℝ) * v (a * r))| ≤
    C * (2 * (t : ℝ)) / Real.log (2 * (t : ℝ)) ^ 6 * L ^ 2 * H
  rw [hsum, abs_mul, abs_mul, abs_of_nonneg hu₀, abs_mul]
  have hμd := mul_le_mul_of_nonneg_right (hmabs d) hu₀
  have hμa := mul_le_mul_of_nonneg_left hS (abs_nonneg (ArithmeticFunction.moebius a : ℝ))
  have hP0 : 0 ≤ C * (X : ℝ) / Real.log (2 * (X : ℝ)) ^ 6 * H * w X :=
    mul_nonneg (mul_nonneg (by positivity) hH) (hw X)
  calc
    _ ≤ u d * (C * (X : ℝ) / Real.log (2 * (X : ℝ)) ^ 6 * H * w X) := by
      rw [one_mul] at hμd
      refine mul_le_mul hμd (hμa.trans ?_) (by positivity) hu₀
      exact mul_le_of_le_one_left hP0 (hmabs a)
    _ ≤ L * ((C * (2 * (t : ℝ)) / Real.log (2 * (t : ℝ)) ^ 6) * H * L) := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_right hC' hH) hvL (hw X) (by positivity)
      exact mul_le_mul huL hh hP0 hL
    _ = _ := by ring

/-- A uniform bound for the bilinear complementary divisor sum. It covers
both the sharp and logarithmic weights. Graham 1978, pages 90 and 91,
displays 19 and 20 and the estimate that follows. -/
theorem graham_complementary_divisor_sum_le_t939 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z₁ z₂ : ℝ) (u v : ℕ → ℝ),
      1 ≤ z₁ → z₁ ≤ z₂ →
      (∀ d, 0 ≤ u d) → (∀ d : ℕ, z₁ < (d : ℝ) → u d = 0) →
      (∀ d : ℕ, 0 < d → (d : ℝ) ≤ z₁ → u d ≤ 1 + Real.log (z₁ / d)) →
      (∀ e, 0 ≤ v e) → Monotone v → (∀ e : ℕ, (e : ℝ) ≤ z₂ → v e = 0) →
      (∀ e : ℕ, z₂ < (e : ℝ) → v e ≤ 1 + Real.log ((e : ℝ) / z₂)) →
      |∑ n ∈ Ioc 0 m, (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * u d) *
        (∑ k ∈ n.divisors, (ArithmeticFunction.moebius (n / k) : ℝ) * v (n / k))| ≤
        C * (m : ℝ) := by
  classical
  obtain ⟨C, hC, hterm⟩ := graham_complementary_shell_term_le_t939
  obtain ⟨K, hK, hcount⟩ := graham_divisor_pair_shell_le_t939
  refine ⟨4096 * C * K, by positivity, fun m z₁ z₂ u v hz₁ hz₁₂ hu₀ hu₁ hu₂ hv₀ hvmono hv₁ hv₂ => ?_⟩
  let P := (Ioc 0 m) ×ˢ (Ioc 0 m)
  let X (p : ℕ × ℕ) := m / p.1.lcm p.2
  let a (p : ℕ × ℕ) := p.1 / p.1.gcd p.2
  let Q := P.filter fun p => (p.1 : ℝ) ≤ z₁ ∧ z₂ < (a p : ℝ) * (X p : ℝ)
  let E (p : ℕ × ℕ) : ℝ := (ArithmeticFunction.moebius p.1 : ℝ) * u p.1 *
    ∑ r ∈ Ioc 0 (X p), (ArithmeticFunction.moebius (a p * r) : ℝ) * v (a p * r)
  let J (p : ℕ × ℕ) := Nat.log 2 (X p)
  let H (q : ℕ) := ∑ s ∈ (Ioc 0 m).filter (fun s => s.primeFactors ⊆ q.primeFactors),
    1 / (s : ℝ) ^ (3 / 4 : ℝ)
  have hz₂ : 0 < z₂ := by linarith
  have hkeep : (∑ p ∈ Q, E p) = ∑ p ∈ P, E p := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    by_cases hd : (p.1 : ℝ) ≤ z₁
    · have hcut : (a p : ℝ) * (X p : ℝ) ≤ z₂ := by
        by_contra! hh
        exact hn (mem_filter.mpr ⟨hp, hd, hh⟩)
      have he : (∑ r ∈ Ioc 0 (X p), (ArithmeticFunction.moebius (a p * r) : ℝ) * v (a p * r)) = 0 := by
        refine sum_eq_zero fun r hr => ?_
        have hrX : (r : ℝ) ≤ X p := by exact_mod_cast (mem_Ioc.mp hr).2
        have h' := (mul_le_mul_of_nonneg_left hrX (by positivity : 0 ≤ (a p : ℝ))).trans hcut
        rw [hv₁ (a p * r) (by rwa [Nat.cast_mul]), mul_zero]
      dsimp [E]
      rw [he, mul_zero]
    · simp [E, hu₁ p.1 (lt_of_not_ge hd)]
  have hmaps (p : ℕ × ℕ) (_ : p ∈ Q) : J p ∈ range (m + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (Nat.div_le_self _ _)))
  have hrow (j : ℕ) :
      (∑ p ∈ Q with J p = j, |E p|) ≤ (2048 * C * K * (m : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
    let t := 2 ^ j
    let W := Real.log (2 * (t : ℝ))
    let L := 1 + W
    let S := P.filter fun p =>
      (p.1 : ℝ) ≤ z₁ ∧ (p.2 : ℝ) * z₂ ≤ (m : ℝ) ∧
        t ≤ X p ∧ X p < 2 * t ∧ z₂ < (a p : ℝ) * (X p : ℝ)
    have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht₀ : 0 < (t : ℝ) := by positivity
    have hW : 0 < W := Real.log_pos (by linarith)
    have hsub : Q.filter (fun p => J p = j) ⊆ S := by
      intro p hp
      obtain ⟨hpQ, hpJ⟩ := mem_filter.mp hp
      obtain ⟨hpP, hpd, hpres⟩ := mem_filter.mp hpQ
      have hX₀ : X p ≠ 0 := by
        intro hz
        have h := hpres
        rw [hz, Nat.cast_zero, mul_zero] at h
        exact h.not_ge hz₂.le
      have htX : t ≤ X p := by
        change Nat.log 2 (X p) = j at hpJ
        simpa only [t, hpJ] using Nat.pow_log_le_self 2 hX₀
      have hXt : X p < 2 * t := by
        change Nat.log 2 (X p) = j at hpJ
        simpa only [t, hpJ, Nat.succ_eq_add_one, pow_succ'] using
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X p)
      have hl : p.1.lcm p.2 = p.2 * a p := by
        rw [Nat.lcm_eq_mul_div, mul_comm p.1 p.2, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
      have hprod : (p.2 : ℝ) * ((a p : ℝ) * (X p : ℝ)) ≤ m := by
        have hn : p.1.lcm p.2 * X p ≤ m := Nat.mul_div_le _ _
        rw [hl, mul_assoc] at hn
        exact_mod_cast hn
      have hp₂ := (mul_le_mul_of_nonneg_left hpres.le (by positivity : 0 ≤ (p.2 : ℝ))).trans hprod
      exact mem_filter.mpr ⟨hpP, hpd, hp₂, htX, hXt, hpres⟩
    have hbound (p : ℕ × ℕ) (hp : p ∈ S) : |E p| ≤ (C * (2 * (t : ℝ)) / W ^ 6 * L ^ 2) * H (a p) := by
      obtain ⟨hpP, hd, _, htX, hXt, hpres⟩ := mem_filter.mp hp
      have hd₀ := (mem_Ioc.mp (mem_product.mp hpP).1).1
      have hk₀ := (mem_Ioc.mp (mem_product.mp hpP).2).1
      exact hterm m t p.1 p.2 z₁ z₂ u v ht hd₀ hk₀ hz₁ hz₁₂ hd (hu₀ _)
        (hu₂ _ hd₀ hd) hv₀ hvmono hv₂ htX hXt hpres
    have hHS : (∑ p ∈ S, H (a p)) ≤ K * ((m : ℝ) / t) * L ^ 2 :=
      hcount m t z₁ z₂ ht hz₁ hz₁₂
    have hlog : L ^ 4 / W ^ 6 ≤ 1024 / ((j : ℝ) + 1) ^ 2 := by
      simpa only [L, W, t, Nat.cast_pow, Nat.cast_ofNat] using graham_shell_log_weight_le_t939 j
    calc
      _ ≤ ∑ p ∈ S, |E p| := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ p ∈ S, (C * (2 * (t : ℝ)) / W ^ 6 * L ^ 2) * H (a p) :=
        sum_le_sum hbound
      _ = (C * (2 * (t : ℝ)) / W ^ 6 * L ^ 2) * ∑ p ∈ S, H (a p) := by rw [mul_sum]
      _ ≤ (C * (2 * (t : ℝ)) / W ^ 6 * L ^ 2) * (K * ((m : ℝ) / t) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hHS (by positivity)
      _ = (2 * C * K * (m : ℝ)) * (L ^ 4 / W ^ 6) := by field_simp
      _ ≤ (2 * C * K * (m : ℝ)) * (1024 / ((j : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  rw [sum_complementary_divisor_weights_eq_lcm_t939 m
    (fun d => (ArithmeticFunction.moebius d : ℝ) * u d)
    (fun e => (ArithmeticFunction.moebius e : ℝ) * v e),
    ← sum_product (Ioc 0 m) (Ioc 0 m) E]
  change |∑ p ∈ P, E p| ≤ 4096 * C * K * (m : ℝ)
  rw [← hkeep]
  calc
    _ ≤ ∑ p ∈ Q, |E p| := abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range (m + 1), ∑ p ∈ Q with J p = j, |E p| :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ range (m + 1), (2048 * C * K * (m : ℝ)) / ((j : ℝ) + 1) ^ 2 :=
      sum_le_sum fun j _ => hrow j
    _ = (2048 * C * K * (m : ℝ)) * ∑ j ∈ range (m + 1), 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ (2048 * C * K * (m : ℝ)) * 2 :=
      mul_le_mul_of_nonneg_left (sum_range_inv_succ_sq_le_two_t939 _) (by positivity)
    _ = _ := by ring

/-- A zero contribution at one permits the complementary sum to start at
index two, as in Graham 1978 page 84. -/
theorem sum_Icc_two_eq_sum_Ioc_of_one_zero_t939 (m : ℕ) (f : ℕ → ℝ) (hf : f 1 = 0) :
    (∑ n ∈ Icc 2 m, f n) = ∑ n ∈ Ioc 0 m, f n := by
  refine sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
  · exact mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide) (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
  · have hn1 : n = 1 := by
      simp only [mem_Icc, mem_Ioc] at hn hnot
      omega
    simpa only [hn1] using hf

/-- The bilinear Graham estimate with a uniform error for all orders of the
product of cutoffs and the summation limit. Graham 1978, page 84. -/
theorem graham_log_bilinear_uniform_t939 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z₁ z₂ : ℝ), 1 ≤ z₁ → z₁ ≤ z₂ → z₁ ≤ m →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (z₂ / e))) -
        (m : ℝ) * Real.log z₁| ≤ C * (m : ℝ) := by
  classical
  obtain ⟨C, hC, hmain⟩ := graham_bilinear_reduce_complement_t939
  obtain ⟨K, hK, hcomp⟩ := graham_complementary_divisor_sum_le_t939
  refine ⟨C + K, by positivity, fun m z₁ z₂ hz₁ hz₁₂ hz₁m => ?_⟩
  have hz₁' : 0 < z₁ := by linarith
  have hz₂' : 0 < z₂ := by linarith
  let u (d : ℕ) := if (d : ℝ) ≤ z₁ then Real.log (z₁ / d) else 0
  let v (e : ℕ) := if z₂ < (e : ℝ) then Real.log ((e : ℝ) / z₂) else 0
  have hu₀ (d : ℕ) : 0 ≤ u d := by
    by_cases hd₀ : d = 0
    · simp [u, hd₀]
    · have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd₀
      dsimp [u]
      split_ifs with h
      · exact Real.log_nonneg ((one_le_div hd').mpr h)
      · exact le_rfl
  have hu₁ (d : ℕ) (hd : z₁ < (d : ℝ)) : u d = 0 := by simp [u, hd.not_ge]
  have hu₂ (d : ℕ) (_ : 0 < d) (hd : (d : ℝ) ≤ z₁) : u d ≤ 1 + Real.log (z₁ / d) := by
    rw [show u d = Real.log (z₁ / d) by simp [u, hd]]
    linarith
  have hv₀ (e : ℕ) : 0 ≤ v e := by
    dsimp [v]
    split_ifs with h
    · exact Real.log_nonneg ((one_le_div hz₂').mpr h.le)
    · exact le_rfl
  have hvmono : Monotone v := by
    intro a b hab
    by_cases ha : z₂ < (a : ℝ)
    · have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hb := ha.trans_le hab'
      simp only [v, ha, hb, ↓reduceIte]
      exact Real.log_le_log (div_pos (hz₂'.trans ha) hz₂')
        (div_le_div_of_nonneg_right hab' hz₂'.le)
    · simpa only [v, ite_eq_right ha] using hv₀ b
  have hv₁ (e : ℕ) (he : (e : ℝ) ≤ z₂) : v e = 0 := by simp [v, he.not_gt]
  have hv₂ (e : ℕ) (he : z₂ < (e : ℝ)) : v e ≤ 1 + Real.log ((e : ℝ) / z₂) := by
    rw [show v e = Real.log ((e : ℝ) / z₂) by simp [v, he]]
    linarith
  let F (n : ℕ) :=
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * u d) *
      (∑ k ∈ n.divisors, (ArithmeticFunction.moebius (n / k) : ℝ) * v (n / k))
  have hF1 : F 1 = 0 := by
    have hv1 := hv₁ 1 (show ((1 : ℕ) : ℝ) ≤ z₂ by simpa only [Nat.cast_one] using hz₁.trans hz₁₂)
    simp [F, hv1]
  have hF : |∑ n ∈ Icc 2 m, F n| ≤ K * (m : ℝ) := by
    rw [sum_Icc_two_eq_sum_Ioc_of_one_zero_t939 m F hF1]
    exact hcomp m z₁ z₂ u v hz₁ hz₁₂ hu₀ hu₁ hu₂ hv₀ hvmono hv₁ hv₂
  have hEq (n : ℕ) :
      F n =
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d)) *
        (∑ k ∈ n.divisors.filter (fun k : ℕ => z₂ < ((n / k : ℕ) : ℝ)),
          (ArithmeticFunction.moebius (n / k) : ℝ) * Real.log (((n / k : ℕ) : ℝ) / z₂)) := by
    simp only [F, u, v, mul_ite, mul_zero, sum_filter]
  have hm := hmain m z₁ z₂ hz₁ hz₁m hz₂'
  simp only at hm
  rw [add_mul]
  exact hm.trans (add_le_add_right (by simpa only [hEq] using hF) _)

end LeanLab.LPZ2007.SplitDensity837
