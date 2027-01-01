module

public import LeanLab.LPZ2007.GrahamSqrtAverage942
public import LeanLab.LPZ2007.GrahamSquarefreeDiagonal942

/-!
The two-divisor square root error in the complementary range.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- The reciprocal square root of a squarefree modulus times its prime
weight changes by at most a factor two on passing to a multiple. This
controls the modulus in the error of display 2.8 on page 4. -/
theorem graham_sqrt_weight_div_sqrt_dvd {d h : ℕ} (hd : Squarefree d) (hh : Squarefree h)
    (hdh : d ∣ h) :
    grahamSqrtWeight h / Real.sqrt (h : ℝ) ≤
      2 * (grahamSqrtWeight d / Real.sqrt (d : ℝ)) := by
  classical
  let f (p : ℕ) : ℝ := (1 + (Real.sqrt (p : ℝ))⁻¹) / Real.sqrt (p : ℝ)
  have heq {n : ℕ} (hn : Squarefree n) :
      grahamSqrtWeight n / Real.sqrt (n : ℝ) = ∏ p ∈ n.primeFactors, f p := by
    have hn' : Real.sqrt (n : ℝ) = ∏ p ∈ n.primeFactors, Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
      exact fun p _ ↦ Nat.cast_nonneg p
    rw [grahamSqrtWeight, hn', prod_div_distrib]
  rw [heq hh, heq hd, ← prod_sdiff (f := f) (Nat.primeFactors_mono hdh hh.ne_zero)]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ ↦ by dsimp [f]; positivity)
  calc
    _ ≤ ∏ p ∈ h.primeFactors \ d.primeFactors, if p = 2 then (2 : ℝ) else 1 := by
      refine prod_le_prod₀ (fun _ _ ↦ by dsimp [f]; positivity) ?_
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hpR : (0 : ℝ) < p := by positivity
      have hs : 1 ≤ Real.sqrt (p : ℝ) := by
        simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ p by linarith)
      by_cases hpE : p = 2
      · rw [ite_eq_left hpE]
        dsimp only [f]
        apply (div_le_iff₀ (Real.sqrt_pos.mpr hpR)).mpr
        have hi := inv_le_one_of_one_le₀ hs
        linarith
      · rw [ite_eq_right hpE]
        have hp₃ : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpP.two_le; omega)
        dsimp only [f]
        apply (div_le_one (Real.sqrt_pos.mpr hpR)).mpr
        have hs₀ := (Real.sqrt_pos.mpr hpR).ne'
        have heq : 1 + (Real.sqrt (p : ℝ))⁻¹ =
            (Real.sqrt (p : ℝ) + 1) / Real.sqrt (p : ℝ) := by field_simp
        rw [heq, div_le_iff₀ (Real.sqrt_pos.mpr hpR)]
        nlinarith [Real.sq_sqrt hpR.le, sq_nonneg (Real.sqrt (p : ℝ) - 2)]
    _ ≤ _ := by
      let s := h.primeFactors \ d.primeFactors
      by_cases h₂ : 2 ∈ s
      · rw [prod_eq_mul_prod_sdiff_singleton_of_mem h₂]
        have hOne : (∏ p ∈ s \ {2}, if p = 2 then (2 : ℝ) else 1) = 1 := by
          exact prod_eq_one fun p hp ↦ ite_eq_right
            (fun he ↦ (mem_sdiff.mp hp).2 (mem_singleton.mpr he))
        simp [hOne]
      · have hOne : (∏ p ∈ s, if p = 2 then (2 : ℝ) else 1) = 1 := by
          exact prod_eq_one fun p hp ↦ ite_eq_right (fun he : p = 2 ↦ h₂ (he ▸ hp))
        rw [hOne]
        norm_num

/-- The reciprocal square root prime product grows at most as a constant
times the eighth root. This supplies a convergent common-divisor weight
in the error sum of display 2.8. -/
theorem graham_sqrt_weight_rpow {n : ℕ} (hn : n ≠ 0) :
    grahamSqrtWeight n ≤ (2 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
  classical
  let f (p : ℕ) : ℝ := if p < 16 then 2 else 1
  have hP (p : ℕ) (hp : p ∈ n.primeFactors) : (1 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hpow : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (1 / 8 : ℝ)) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.finsetProd_rpow n.primeFactors (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p),
      ← Nat.cast_prod]
    have hle : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
    exact Real.rpow_le_rpow (by positivity) hle (by norm_num)
  have hf : (∏ p ∈ n.primeFactors, f p) ≤ (2 : ℝ) ^ (16 : ℕ) := by
    rw [show (∏ p ∈ n.primeFactors, f p) = ∏ p ∈ n.primeFactors.filter (· < 16), (2 : ℝ) by
      rw [prod_filter], prod_const]
    have hsub : n.primeFactors.filter (· < 16) ⊆ range 16 :=
      fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
    exact pow_le_pow_right₀ (by norm_num) (by simpa using card_le_card hsub)
  calc
    _ ≤ ∏ p ∈ n.primeFactors, f p * (p : ℝ) ^ (1 / 8 : ℝ) := by
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
      intro p hp
      have hpR := hP p hp
      have hs : 1 ≤ Real.sqrt (p : ℝ) := by simpa using Real.sqrt_le_sqrt hpR
      by_cases hl : p < 16
      · dsimp only [f]
        rw [ite_eq_left hl]
        have h1 := inv_le_one_of_one_le₀ hs
        have h2 := Real.one_le_rpow hpR (by norm_num : 0 ≤ (1 / 8 : ℝ))
        linarith
      · dsimp only [f]
        rw [ite_eq_right hl, one_mul]
        have h16 : (16 : ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
        have h4 : 4 ≤ Real.sqrt (p : ℝ) := by
          have hh := Real.sqrt_le_sqrt h16
          norm_num at hh ⊢
          exact hh
        have hquarter : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 4 :=
          by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
        have hpow' : (5 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
          have hb : (5 / 4 : ℝ) ^ (8 : ℕ) ≤ p :=
            (by norm_num : (5 / 4 : ℝ) ^ (8 : ℕ) ≤ 16).trans h16
          have hc := Real.rpow_le_rpow (by positivity) hb (by norm_num : 0 ≤ (1 / 8 : ℝ))
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (5 / 4 : ℝ))] at hc
          norm_num at hc
          exact hc
        linarith
    _ ≤ _ := by
      rw [prod_mul_distrib]
      exact mul_le_mul hf hpow (prod_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- Averaging inverse square root weights over the least common
multiples of two divisors costs only the size of the divisor range.
This is the pair bound for display 2.8. -/
theorem graham_lcm_sqrt_weight_average :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ d ∈ Ioc 0 N, ∑ e ∈ Ioc 0 N,
        grahamSqrtWeight (d.lcm e) / Real.sqrt (d.lcm e : ℕ)) ≤ C * (N : ℝ) := by
  classical
  obtain ⟨C, hC, hmean⟩ := graham_sqrt_weight_average
  let K : ℝ := 2 ^ (16 : ℕ)
  let Z := ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hZ₀ : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  have hZ : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (5 / 4 : ℝ)))
  refine ⟨(C * K) ^ 2 * (Z + 1), by positivity, ?_⟩
  intro N
  let S := Ioc 0 N
  let w (n : ℕ) := grahamSqrtWeight n / Real.sqrt (n : ℝ)
  let F (r : ℕ) := ∑ n ∈ S.filter (r ∣ ·), w n
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w, grahamSqrtWeight]; positivity
  have hpoint (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) :
      w (d.lcm e) ≤ w d * w e * Real.sqrt (d.gcd e : ℕ) := by
    have hd₀ := (mem_Ioc.mp hd).1.ne'
    have he₀ := (mem_Ioc.mp he).1.ne'
    have hD : grahamSqrtWeight (d.lcm e) ≤ grahamSqrtWeight d * grahamSqrtWeight e := by
      rw [grahamSqrtWeight, grahamSqrtWeight, grahamSqrtWeight, graham_primeFactors_lcm hd₀ he₀,
        ← prod_union_inter]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ ↦ by positivity)
        (one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity))
    have hg : 0 < d.gcd e := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hd₀)
    have hl : 0 < d.lcm e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₀ he₀)
    have hmul : Real.sqrt (↑(d.gcd e) : ℝ) * Real.sqrt (↑(d.lcm e) : ℝ) =
        Real.sqrt (d : ℝ) * Real.sqrt (e : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg (d.gcd e)), ← Real.sqrt_mul (Nat.cast_nonneg d),
        ← Nat.cast_mul, Nat.gcd_mul_lcm, Nat.cast_mul]
    change w (d.lcm e) ≤ w d * w e * Real.sqrt (↑(d.gcd e) : ℝ)
    dsimp only [w]
    rw [div_mul_div_comm, ← hmul]
    have hgR : (0 : ℝ) < d.gcd e := by exact_mod_cast hg
    have hlR : (0 : ℝ) < d.lcm e := by exact_mod_cast hl
    have hfac : grahamSqrtWeight d * grahamSqrtWeight e /
          (Real.sqrt (↑(d.gcd e) : ℝ) * Real.sqrt (↑(d.lcm e) : ℝ)) * Real.sqrt (↑(d.gcd e) : ℝ) =
        (grahamSqrtWeight d * grahamSqrtWeight e) / Real.sqrt (↑(d.lcm e) : ℝ) := by
      field_simp [(Real.sqrt_pos.mpr hgR).ne', (Real.sqrt_pos.mpr hlR).ne']
    rw [hfac]
    exact div_le_div_of_nonneg_right hD (Real.sqrt_nonneg _)
  have hsum :
      (∑ d ∈ S, ∑ e ∈ S, w (d.lcm e)) ≤ ∑ r ∈ S, Real.sqrt (r : ℝ) * F r ^ 2 := by
    calc
      _ ≤ ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S,
          if r ∣ d ∧ r ∣ e then Real.sqrt (r : ℝ) * (w d * w e) else 0 := by
        apply sum_le_sum
        intro d hd
        apply sum_le_sum
        intro e he
        have hg : d.gcd e ∈ S := mem_Ioc.mpr
          ⟨Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (mem_Ioc.mp hd).1.ne'),
            (Nat.le_of_dvd (mem_Ioc.mp hd).1 (Nat.gcd_dvd_left d e)).trans (mem_Ioc.mp hd).2⟩
        refine (hpoint d e hd he).trans ?_
        have h := single_le_sum
          (f := fun r : ℕ ↦ if r ∣ d ∧ r ∣ e then Real.sqrt (r : ℝ) * (w d * w e) else 0)
          (fun r _ ↦ by
            split_ifs
            · exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hw d) (hw e))
            · exact le_rfl) hg
        have hde : d.gcd e ∣ d ∧ d.gcd e ∣ e := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
        simpa only [ite_eq_left hde, mul_comm (Real.sqrt (↑(d.gcd e) : ℝ))] using h
      _ = _ := by
        conv_lhs =>
          enter [2, d]
          rw [sum_comm]
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        dsimp only [F]
        rw [pow_two, sum_mul, mul_sum]
        simp_rw [mul_sum, sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases hd : r ∣ d <;> simp [hd]
  have hmultiples (r : ℕ) (hr : 0 < r) :
      F r = ∑ a ∈ Ioc 0 (N / r), w (r * a) := by
    dsimp only [F]
    symm
    refine sum_bij (fun a _ ↦ r * a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a ha
      obtain ⟨ha₀, haN⟩ := mem_Ioc.mp ha
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr ha₀,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp haN⟩, dvd_mul_right _ _⟩
    · intro a _ b _ hh
      exact Nat.eq_of_mul_eq_mul_left hr hh
    · intro n hn
      obtain ⟨hI, hd⟩ := mem_filter.mp hn
      obtain ⟨a, ha⟩ := hd
      have hap := Nat.pos_of_mul_pos_left (ha ▸ (mem_Ioc.mp hI).1)
      exact ⟨a, mem_Ioc.mpr ⟨hap, (Nat.le_div_iff_mul_le hr).mpr
        (by simpa [Nat.mul_comm, ← ha] using (mem_Ioc.mp hI).2)⟩, ha.symm⟩
  have hm (r : ℕ) (hr : 0 < r) :
      F r ≤ C * Real.sqrt (N : ℝ) * grahamSqrtWeight r / (r : ℝ) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hwR (r : ℕ) : 0 ≤ grahamSqrtWeight r := by dsimp [grahamSqrtWeight]; positivity
    rw [hmultiples r hr]
    calc
      _ ≤ ∑ a ∈ Ioc 0 (N / r), w r * w a := by
        apply sum_le_sum
        intro a ha
        dsimp only [w]
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg r), div_mul_div_comm]
        exact div_le_div_of_nonneg_right (graham_sqrt_weight_mul_le hr.ne' (mem_Ioc.mp ha).1.ne')
          (by positivity)
      _ = w r * ∑ a ∈ Ioc 0 (N / r), w a := by rw [mul_sum]
      _ ≤ w r * (C * Real.sqrt ((N : ℝ) / r)) := by
        apply mul_le_mul_of_nonneg_left _ (hw r)
        exact (hmean (N / r)).trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt Nat.cast_div_le) hC.le)
      _ = _ := by
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        dsimp only [w]
        field_simp
        rw [Real.sq_sqrt hrR.le]
        ring
  change (∑ d ∈ S, ∑ e ∈ S, w (d.lcm e)) ≤ _
  refine hsum.trans ?_
  calc
    _ ≤ ∑ r ∈ S, ((C * K) ^ 2 * (N : ℝ)) * ((r : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      apply sum_le_sum
      intro r hr
      have hr₀ := (mem_Ioc.mp hr).1
      have hrR : (0 : ℝ) < r := by exact_mod_cast hr₀
      have hF : 0 ≤ F r := sum_nonneg fun n _ ↦ hw n
      have hh : F r ≤ (C * Real.sqrt (N : ℝ)) * (K * (r : ℝ) ^ (1 / 8 : ℝ)) / (r : ℝ) := by
        refine (hm r hr₀).trans ?_
        gcongr
        exact graham_sqrt_weight_rpow hr₀.ne'
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hh 2) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
        Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hrR.le]
      have hcast : (1 / 8 * (2 : ℕ) : ℝ) = 1 / 4 := by norm_num
      rw [hcast]
      have hpow : (r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 4 : ℝ) *
          (r : ℝ) ^ (5 / 4 : ℝ) = (r : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hrR, ← Real.rpow_add hrR, ← Real.rpow_natCast]
        norm_num
      have hrpow : (r : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hrR _).ne'
      rw [show (C * K) ^ 2 * (N : ℝ) * ((r : ℝ) ^ (5 / 4 : ℝ))⁻¹ =
        ((C * K) ^ 2 * (N : ℝ)) / (r : ℝ) ^ (5 / 4 : ℝ) by ring]
      apply (eq_div_iff hrpow).mpr
      calc
        _ = ((C * K) ^ 2 * (N : ℝ)) *
            (((r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 4 : ℝ) *
              (r : ℝ) ^ (5 / 4 : ℝ)) / (r : ℝ) ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hpow, div_self (pow_ne_zero _ hrR.ne'), mul_one]
    _ = ((C * K) ^ 2 * (N : ℝ)) * ∑ r ∈ S, ((r : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [mul_sum]
    _ ≤ _ := by
      have hh : (∑ r ∈ S, ((r : ℝ) ^ (5 / 4 : ℝ))⁻¹) ≤ Z :=
        hZ.sum_le_tsum _ fun _ _ ↦ by positivity
      have := mul_le_mul_of_nonneg_left hh
        (show 0 ≤ (C * K) ^ 2 * (N : ℝ) by positivity)
      nlinarith [show 0 ≤ (C * K) ^ 2 * (N : ℝ) by positivity]

end LeanLab.LPZ2007.SplitDensity837
