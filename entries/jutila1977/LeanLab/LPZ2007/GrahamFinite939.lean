module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic

/-!
Finite divisor identities for Graham 1978, pages 85 to 91.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset

/-- Möbius cancellation underlying Graham 1978, page 90, before display 19. -/
theorem sum_moebius_divisors_eq_zero_t939 {n : ℕ} (hn : n ≠ 1) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, hn, ↓reduceIte] using h

/-- The upper cutoff is the von Mangoldt term plus the sum over complementary divisors.
Graham 1978, page 90, the identity before display 19. -/
theorem sum_log_moebius_cutoff_eq_vonMangoldt_add_complement_t939 {n : ℕ}
    (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
      ArithmeticFunction.vonMangoldt n +
        ∑ k ∈ n.divisors.filter (fun k : ℕ => z < ((n / k : ℕ) : ℝ)),
          (ArithmeticFunction.moebius (n / k) : ℝ) *
            Real.log (((n / k : ℕ) : ℝ) / z) := by
  have hfull : (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
        ArithmeticFunction.vonMangoldt n := by
    calc
      _ = ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℝ) * Real.log z -
          (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
        refine sum_congr rfl fun d hd => ?_
        have hd0 : (d : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        rw [Real.log_div hz.ne' hd0, mul_sub]
      _ = _ := by
        have hlog := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
        simp only [ArithmeticFunction.log_apply] at hlog
        rw [sum_sub_distrib, ← sum_mul, sum_moebius_divisors_eq_zero_t939 (by omega), hlog]
        ring
  have hsplit := sum_filter_add_sum_filter_not n.divisors
    (fun d : ℕ => (d : ℝ) ≤ z)
    (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)))
  rw [hfull] at hsplit
  have htail :
      (∑ d ∈ n.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ))) =
      -(∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z)) := by
    simp only [not_le, ← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne'
    rw [Real.log_div hz.ne' hd0, Real.log_div hd0 hz.ne']
    ring
  rw [htail] at hsplit
  have hswap := Nat.sum_div_divisors n
    (fun d => if z < (d : ℝ) then
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z) else 0)
  simp only [← sum_filter] at hswap
  rw [hswap]
  linarith

/-- The Möbius function times the logarithm is the negative convolution with von
Mangoldt. This is a finite identity for the prime number theorem input in Graham 1978,
page 85, display 6. -/
theorem moebius_mul_log_eq_neg_convolution_t939 (n : ℕ) :
    (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) =
      -((ArithmeticFunction.vonMangoldt * (ArithmeticFunction.moebius :
        ArithmeticFunction ℝ)) n) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ), by simp⟩
  have hf : f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      -ArithmeticFunction.vonMangoldt := by
    ext j
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.neg_apply]
    exact ArithmeticFunction.sum_moebius_mul_log_eq
  have h : f = -(ArithmeticFunction.vonMangoldt *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) := by
    calc
      f = f * 1 := by rw [mul_one]
      _ = f * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) := by
        rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
      _ = _ := by
        rw [← mul_assoc, hf]
        ext j
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
  exact congrArg (fun u : ArithmeticFunction ℝ => u n) h

/-- Sum a Dirichlet convolution by the first factor. This is the finite rearrangement
for the quantitative Möbius sum in Graham 1978, page 85, display 6. -/
theorem sum_convolution_Ioc_eq_t939 (m : ℕ) (f g : ArithmeticFunction ℝ) :
    (∑ n ∈ Ioc 0 m, (f * g) n) =
      ∑ d ∈ Ioc 0 m, f d * (∑ k ∈ Ioc 0 (m / d), g k) := by
  have hterm (n : ℕ) :
      (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
    rw [ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal fun d k => f d * g k
  simp_rw [hterm]
  rw [sum_comm' (t' := Ioc 0 m) (s' := fun d => (Ioc 0 m).filter (fun n => d ∣ n))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 := (mem_Ioc.mp hd).1
    rw [mul_sum]
    refine sum_nbij' (fun n => n / d) (fun k => d * k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      rcases mem_filter.mp hn with ⟨hn, hdn⟩
      refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hdn) hd0,
        Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
    · intro k hk
      rcases mem_Ioc.mp hk with ⟨hk0, hkm⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd0 hk0,
        mul_comm k d ▸ (Nat.le_div_iff_mul_le hd0).mp hkm⟩, dvd_mul_right d k⟩
    · intro n hn
      exact Nat.mul_div_cancel_left' (mem_filter.mp hn).2
    · intro k _
      exact Nat.mul_div_cancel_left k hd0
  · intro n d
    simp only [Nat.mem_divisors, mem_Ioc, mem_filter]
    constructor
    · rintro ⟨⟨hn0, hnm⟩, hdn, _⟩
      exact ⟨⟨⟨hn0, hnm⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn hn0,
        (Nat.le_of_dvd hn0 hdn).trans hnm⟩
    · rintro ⟨⟨⟨hn0, hnm⟩, hdn⟩, _⟩
      exact ⟨⟨hn0, hnm⟩, hdn, hn0.ne'⟩

/-- Logarithm-weighted Möbius cancellation as a sum of Chebyshev discrepancies.
The sum prepares the bound in Graham 1978, page 85, display 6. -/
theorem sum_moebius_log_eq_neg_psi_discrepancies_t939 {m : ℕ} (hm : m ≠ 0) :
    (∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ)) =
      -(∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) *
        (Chebyshev.psi ((m / d : ℕ) : ℝ) - ((m / d : ℕ) : ℝ))) - 1 := by
  have hconvolution :
      (∑ n ∈ Ioc 0 m, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ)) =
        -(∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) *
          Chebyshev.psi ((m / d : ℕ) : ℝ)) := by
    simp_rw [moebius_mul_log_eq_neg_convolution_t939,
      mul_comm ArithmeticFunction.vonMangoldt (ArithmeticFunction.moebius : ArithmeticFunction ℝ),
      sum_neg_distrib]
    rw [sum_convolution_Ioc_eq_t939]
    simp [Chebyshev.psi, ArithmeticFunction.intCoe_apply]
  rw [hconvolution]
  simp_rw [mul_sub, sum_sub_distrib]
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hunit :
      (∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) * ((m / d : ℕ) : ℝ)) = 1 := by
    calc
      _ = ∑ d ∈ Ioc 0 m, (ArithmeticFunction.moebius d : ℝ) *
          (∑ k ∈ Ioc 0 (m / d), (ArithmeticFunction.zeta k : ℝ)) := by
        refine sum_congr rfl fun d _ => congrArg ((ArithmeticFunction.moebius d : ℝ) * ·) ?_
        calc
          _ = ∑ _k ∈ Ioc 0 (m / d), (1 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero]
          _ = _ := by
            refine sum_congr rfl fun k hk => ?_
            simp [ArithmeticFunction.zeta_apply, (mem_Ioc.mp hk).1.ne']
      _ = ∑ n ∈ Ioc 0 m, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n :=
        (sum_convolution_Ioc_eq_t939 m ArithmeticFunction.moebius ArithmeticFunction.zeta).symm
      _ = _ := by
        rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply, Finset.sum_ite_eq', hmone]
  rw [hunit]
  ring

/-- Switch complementary divisors in a bilinear divisor sum. The variables are
the direct divisor, the complementary divisor and a multiple of their least
common multiple. Graham 1978, pages 90 and 91, displays 19 and 20. -/
theorem sum_complementary_divisor_weights_eq_lcm_t939 (m : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m, (∑ d ∈ n.divisors, f d) *
      (∑ k ∈ n.divisors, g (n / k))) =
      ∑ d ∈ Ioc 0 m, ∑ k ∈ Ioc 0 m,
        f d * (∑ r ∈ Ioc 0 (m / d.lcm k), g ((d / d.gcd k) * r)) := by
  classical
  let S := Ioc 0 m
  calc
    _ = ∑ n ∈ S, ∑ d ∈ S, ∑ k ∈ S,
        if d.lcm k ∣ n then f d * g (n / k) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hn' := mem_Ioc.mp hn
      have heq : n.divisors = S.filter (· ∣ n) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, S, mem_Ioc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn'.1,
          (Nat.le_of_dvd hn'.1 h.1).trans hn'.2⟩, h.1⟩, fun h => ⟨h.2, hn'.1.ne'⟩⟩
      rw [heq, sum_filter, sum_filter, sum_mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
      by_cases hdn : d ∣ n <;> by_cases hkn : k ∣ n <;>
        simp [Nat.lcm_dvd_iff, hdn, hkn]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter, mul_sum]
      have hd0 := (mem_Ioc.mp hd).1
      have hk0 := (mem_Ioc.mp hk).1
      have hl0 : 0 < d.lcm k := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0.ne' hk0.ne')
      have hl : d.lcm k = k * (d / d.gcd k) := by
        rw [Nat.lcm_eq_mul_div, mul_comm d k, Nat.mul_div_assoc k (Nat.gcd_dvd_left d k)]
      refine sum_nbij' (fun n => n / d.lcm k) (fun r => d.lcm k * r) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        rcases mem_filter.mp hn with ⟨hn, hln⟩
        exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hln) hl0,
          Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
      · intro r hr
        rcases mem_Ioc.mp hr with ⟨hr0, hrm⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hl0 hr0,
          mul_comm r (d.lcm k) ▸ (Nat.le_div_iff_mul_le hl0).mp hrm⟩, dvd_mul_right _ _⟩
      · intro n hn
        exact Nat.mul_div_cancel_left' (mem_filter.mp hn).2
      · intro r _
        exact Nat.mul_div_cancel_left r hl0
      · intro n hn
        have hn' : d.lcm k * (n / d.lcm k) = n :=
          Nat.mul_div_cancel_left' (mem_filter.mp hn).2
        have heq : k * ((d / d.gcd k) * (n / d.lcm k)) = n := by
          rw [← mul_assoc, ← hl, hn']
        exact congrArg (fun a : ℕ => f d * g a)
          (calc n / k = (k * ((d / d.gcd k) * (n / d.lcm k))) / k :=
                  congrArg (· / k) heq.symm
                _ = _ := Nat.mul_div_cancel_left _ hk0)

end LeanLab.LPZ2007.SplitDensity837
