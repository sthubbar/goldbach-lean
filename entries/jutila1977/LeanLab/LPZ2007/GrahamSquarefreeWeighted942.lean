module

public import LeanLab.LPZ2007.GrahamSquarefreeDensity942

/-!
The squarefree interval count with a reciprocal square root divisor weight.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The modulus sieve can discard all square divisors that share a prime
with the modulus before the two multiple counts are combined. This is
the grouped finite sum for display 2.1 on page 2. -/
theorem graham_squarefree_coprime_grouped_count (A B : ℕ) (hAB : A ≤ B) {c : ℕ}
    (hc : c ≠ 0) :
    (∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|) =
      ∑ e ∈ c.divisors, (μ e : ℝ) *
        ∑ d ∈ (Icc 1 (Nat.sqrt (B / e))).filter (·.Coprime c),
          (μ d : ℝ) * (((B / e / d ^ 2 : ℕ) : ℝ) - ((A / e / d ^ 2 : ℕ) : ℝ)) := by
  classical
  have hmask (n : ℕ) :
      (∑ e ∈ c.divisors, if e ∣ n then (μ e : ℝ) else 0) =
        if n.Coprime c then 1 else 0 := by
    have hg : c.divisors.filter (· ∣ n) = (n.gcd c).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1.1⟩, Nat.gcd_ne_zero_right hc⟩,
        fun h ↦ ⟨⟨h.1.2, hc⟩, h.1.1⟩⟩
    rw [← sum_filter, hg]
    have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f (n.gcd c))
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, intCoe_apply, one_apply, Nat.Coprime] at h ⊢
    exact h
  calc
    _ = ∑ n ∈ Ioc A B,
        ∑ d ∈ (Icc 1 (Nat.sqrt B)).filter (·.Coprime c),
          ∑ e ∈ c.divisors, if e * d ^ 2 ∣ n then (μ d : ℝ) * (μ e : ℝ) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have hn0 : 0 < n := (Nat.zero_le A).trans_lt (mem_Ioc.mp hn).1
      have hw (d : ℕ) (hd : d.Coprime c) (e : ℕ) (he : e ∈ c.divisors) :
          e * d ^ 2 ∣ n ↔ d ^ 2 ∣ n ∧ e ∣ n := by
        rw [mul_comm, ← ((hd.of_dvd_right (Nat.dvd_of_mem_divisors he)).pow_left 2).lcm_eq_mul,
          Nat.lcm_dvd_iff]
      calc
        _ = (∑ d ∈ (Icc 1 (Nat.sqrt B)).filter (·.Coprime c),
            if d ^ 2 ∣ n then (μ d : ℝ) else 0) * (if n.Coprime c then 1 else 0) := by
          by_cases hnc : n.Coprime c
          · simp only [ite_eq_left hnc, mul_one]
            rw [← sum_filter]
            have hs : n.divisors.filter (fun d ↦ d ^ 2 ∣ n) =
                ((Icc 1 (Nat.sqrt B)).filter (·.Coprime c)).filter (fun d ↦ d ^ 2 ∣ n) := by
              ext d
              simp only [mem_filter, mem_Icc, Nat.mem_divisors]
              constructor
              · rintro ⟨⟨hdiv, _⟩, hs⟩
                exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdiv hn0,
                  Nat.le_sqrt'.mpr ((Nat.le_of_dvd hn0 hs).trans (mem_Ioc.mp hn).2)⟩,
                  hnc.of_dvd_left hdiv⟩, hs⟩
              · rintro ⟨_, hs⟩
                exact ⟨⟨(show d ∣ d ^ 2 by simp [pow_two]).trans hs, hn0.ne'⟩, hs⟩
            have h := LeanLab.LiuWang2002.U1543.task181_squarefree_indicator n hn0
            rw [hs] at h
            exact_mod_cast h
          · simp [hnc]
        _ = _ := by
          rw [← hmask, sum_mul]
          apply sum_congr rfl
          intro d hd
          rw [mul_sum]
          apply sum_congr rfl
          intro e he
          simp only [hw d (mem_filter.mp hd).2 e he]
          by_cases hd' : d ^ 2 ∣ n <;> by_cases he' : e ∣ n <;> simp [hd', he']
    _ = ∑ e ∈ c.divisors, (μ e : ℝ) *
        ∑ d ∈ (Icc 1 (Nat.sqrt B)).filter (·.Coprime c),
          (μ d : ℝ) * (((B / e / d ^ 2 : ℕ) : ℝ) - ((A / e / d ^ 2 : ℕ) : ℝ)) := by
      rw [sum_comm]
      simp_rw [sum_comm (s := Ioc A B), sum_comm (t := c.divisors), mul_sum]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        LeanLab.LiuWang2002.U1543.task181_count_multiples A B (e * d ^ 2) hAB,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro e _
      congr 1
      symm
      apply sum_subset
      · intro d hd
        obtain ⟨hI, hC⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1,
          (mem_Icc.mp hI).2.trans (Nat.sqrt_le_sqrt (Nat.div_le_self _ _))⟩, hC⟩
      · intro d hd hd'
        have hdC := (mem_filter.mp hd).2
        have hd0 := (mem_Icc.mp (mem_filter.mp hd).1).1
        have hdN : Nat.sqrt (B / e) < d := by
          by_contra! h
          exact hd' (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, h⟩, hdC⟩)
        have hB : B / e < d ^ 2 := by
          exact lt_of_not_ge (fun h ↦ (not_le_of_gt hdN) (Nat.le_sqrt'.mpr h))
        have hA : A / e < d ^ 2 := (Nat.div_le_div_right hAB).trans_lt hB
        rw [Nat.div_eq_of_lt hB, Nat.div_eq_of_lt hA]
        simp

/-- For one divisor of the modulus, rounding and extending the square
divisor sum costs at most three square roots of the scaled interval
endpoint. The scaling supplies the divisor weight in display 2.1. -/
theorem graham_squarefree_scaled_count_error (c : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |(∑ d ∈ (Icc 1 ⌊Real.sqrt b⌋₊).filter (·.Coprime c),
        (μ d : ℝ) * ((⌊b / (d : ℝ) ^ 2⌋₊ : ℝ) - (⌊a / (d : ℝ) ^ 2⌋₊ : ℝ))) -
      (b - a) * (∑' d : ℕ, if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0)| ≤
        3 * Real.sqrt b := by
  classical
  let N := ⌊Real.sqrt b⌋₊
  let f (d : ℕ) : ℝ := if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  let P := ∑ d ∈ (Icc 1 N).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2
  let C := ∑ d ∈ (Icc 1 N).filter (·.Coprime c),
    (μ d : ℝ) * ((⌊b / (d : ℝ) ^ 2⌋₊ : ℝ) - (⌊a / (d : ℝ) ^ 2⌋₊ : ℝ))
  have hb := ha.trans hab
  have hμ (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
    exact_mod_cast (abs_moebius_le_one (n := d))
  change |C - (b - a) * (∑' d, f d)| ≤ _
  by_cases hN : N = 0
  · have hroot : Real.sqrt b < 1 := by
      have h := Nat.lt_floor_add_one (Real.sqrt b)
      change Real.sqrt b < (N : ℝ) + 1 at h
      simpa [hN] using h
    have hbst : b ≤ Real.sqrt b := by
      nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b,
        mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hroot.le)]
    have hF : |∑' d, f d| ≤ 2 := by
      have h := graham_squarefree_density_series_tail c (N := 1) Nat.one_pos
      have hs : ∑ d ∈ (Icc 1 1).filter (·.Coprime c), (μ d : ℝ) / (d : ℝ) ^ 2 = 1 := by simp [Finset.filter_singleton]
      rw [hs, Nat.cast_one, inv_one] at h
      change |(∑' d, f d) - 1| ≤ 1 at h
      rw [abs_le] at h ⊢
      constructor <;> linarith [h.1, h.2]
    have hC : C = 0 := by simp [C, hN]
    rw [hC, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
    calc
      _ ≤ (b - a) * 2 := mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr hab)
      _ ≤ _ := by linarith [Real.sqrt_nonneg b]
  have hN0 : 0 < N := Nat.pos_of_ne_zero hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hlo : (N : ℝ) ≤ Real.sqrt b := Nat.floor_le (Real.sqrt_nonneg b)
  have hhi : Real.sqrt b ≤ 2 * (N : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.sqrt b)
    change Real.sqrt b < (N : ℝ) + 1 at h
    linarith
  have hround : |C - (b - a) * P| ≤ (N : ℝ) := by
    dsimp only [C, P]
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ (Icc 1 N).filter (·.Coprime c), (1 : ℝ) := by
        apply sum_le_sum
        intro d _
        have hx (x : ℝ) (hx0 : 0 ≤ x) :
            0 ≤ x / (d : ℝ) ^ 2 - (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) ∧
            x / (d : ℝ) ^ 2 - (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) < 1 := by
          refine ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)), ?_⟩
          have h := Nat.lt_floor_add_one (x / (d : ℝ) ^ 2)
          linarith
        have hdiff :
            |(⌊b / (d : ℝ) ^ 2⌋₊ : ℝ) - (⌊a / (d : ℝ) ^ 2⌋₊ : ℝ) -
              (b - a) / (d : ℝ) ^ 2| ≤ 1 := by
          have h₁ := hx a ha
          have h₂ := hx b hb
          rw [abs_le, sub_div]
          constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
        rw [show (μ d : ℝ) * ((⌊b / (d : ℝ) ^ 2⌋₊ : ℝ) - (⌊a / (d : ℝ) ^ 2⌋₊ : ℝ)) -
            (b - a) * ((μ d : ℝ) / (d : ℝ) ^ 2) =
          (μ d : ℝ) * ((⌊b / (d : ℝ) ^ 2⌋₊ : ℝ) - (⌊a / (d : ℝ) ^ 2⌋₊ : ℝ) -
            (b - a) / (d : ℝ) ^ 2) by ring, abs_mul]
        simpa using mul_le_mul (hμ d) hdiff (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
      _ ≤ ∑ _d ∈ Icc 1 N, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ zero_le_one
      _ = _ := by simp [Nat.card_Icc]
  have htail : |(b - a) * P - (b - a) * (∑' d, f d)| ≤ 2 * Real.sqrt b := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), abs_sub_comm]
    have h := graham_squarefree_density_series_tail c hN0
    change |(∑' d, f d) - P| ≤ (N : ℝ)⁻¹ at h
    calc
      _ ≤ (b - a) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)
      _ ≤ b / N := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (sub_le_self _ ha) hNr.le
      _ ≤ _ := by
        rw [div_le_iff₀ hNr]
        nlinarith [Real.sq_sqrt hb, mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg b)]
  exact (abs_sub_le C ((b - a) * P) _).trans
    ((add_le_add (hround.trans hlo) htail).trans_eq (by ring))

/-- The squarefree coprime interval estimate has a modulus error weighted
by the reciprocal square roots of its divisors. This weight is bounded by
the product r in display 2.1 on page 2 for squarefree moduli. -/
theorem graham_squarefree_coprime_weighted_density (A B : ℕ) (hAB : A ≤ B) {c : ℕ}
    (hc : Squarefree c) :
    |(∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|) -
        ((B : ℝ) - A) * grahamSquarefreeCoprimeDensity c| ≤
      3 * Real.sqrt (B : ℝ) * ∑ e ∈ c.divisors, (Real.sqrt (e : ℝ))⁻¹ := by
  classical
  let F := ∑' d : ℕ, if d.Coprime c then (μ d : ℝ) / (d : ℝ) ^ 2 else 0
  have hφ : (∑ e ∈ c.divisors, (μ e : ℝ) / (e : ℝ)) = (c.totient : ℝ) / c := by
    simpa [Nat.coprime_one_left] using
      graham_squarefree_coprime_density_factor (d := 1) Nat.one_pos hc
  rw [graham_squarefree_coprime_grouped_count A B hAB hc.ne_zero]
  have hmain : ((B : ℝ) - A) * grahamSquarefreeCoprimeDensity c =
      ∑ e ∈ c.divisors, (μ e : ℝ) * (((B : ℝ) / e - (A : ℝ) / e) * F) := by
    change ((B : ℝ) - A) * (((c.totient : ℝ) / c) * F) = _
    rw [← hφ, sum_mul, mul_sum]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [hmain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have heN := Nat.pos_of_mem_divisors he
  have heR : (0 : ℝ) < e := by exact_mod_cast heN
  let b : ℝ := (B : ℝ) / e
  let a : ℝ := (A : ℝ) / e
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hAB) heR.le
  have hfloor : ⌊Real.sqrt b⌋₊ = Nat.sqrt (B / e) := by
    rw [Nat.floor_eq_iff (Real.sqrt_nonneg b)]
    have hB : ⌊b⌋₊ = B / e := Nat.floor_div_eq_div B e
    have hbelow : ((Nat.sqrt (B / e) : ℝ) ^ 2) ≤ b := by
      refine le_trans ?_ (hB ▸ Nat.floor_le hb)
      exact_mod_cast Nat.sqrt_le' (B / e)
    have habove : b < ((Nat.sqrt (B / e) : ℝ) + 1) ^ 2 := by
      have h := Nat.lt_floor_add_one b
      rw [hB] at h
      refine h.trans_le ?_
      exact_mod_cast (Nat.lt_succ_sqrt' (B / e))
    constructor
    · have h := Real.sqrt_le_sqrt hbelow
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h
    · have h := Real.sqrt_lt_sqrt hb habove
      rwa [Real.sqrt_sq (by positivity)] at h
  have hdiv (n d : ℕ) :
      ⌊((n : ℝ) / e) / (d : ℝ) ^ 2⌋₊ = n / e / d ^ 2 := by
    rw [div_div, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_div_eq_div, Nat.div_div_eq_div_mul]
  have h := graham_squarefree_scaled_count_error c ha hab
  change |(∑ d ∈ (Icc 1 ⌊Real.sqrt b⌋₊).filter (·.Coprime c),
        (μ d : ℝ) * ((⌊b / (d : ℝ) ^ 2⌋₊ : ℝ) - (⌊a / (d : ℝ) ^ 2⌋₊ : ℝ))) -
      (b - a) * F| ≤ _ at h
  rw [hfloor] at h
  dsimp only [a, b] at h
  simp_rw [hdiv] at h
  rw [Real.sqrt_div (Nat.cast_nonneg B)] at h
  rw [← mul_sub, abs_mul]
  have hμ : |(μ e : ℝ)| ≤ 1 := by
    exact_mod_cast (abs_moebius_le_one (n := e))
  calc
    _ ≤ 1 * (3 * (Real.sqrt (B : ℝ) / Real.sqrt (e : ℝ))) :=
      mul_le_mul hμ h (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    _ = _ := by ring

end LeanLab.LPZ2007.SplitDensity837
