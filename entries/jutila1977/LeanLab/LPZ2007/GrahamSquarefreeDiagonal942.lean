module

public import LeanLab.LPZ2007.GrahamPsiDensity942
public import Mathlib.RingTheory.Radical.NatInt

/-!
The positive diagonal of the squarefree cutoff main term.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

/-- The prime product omitting all primes of the modulus. This is psi
subscript m in the proof of display 2.3 on page 2. -/
noncomputable def grahamPsiAway (a n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors \ a.primeFactors, ((p : ℝ) + 1)

/-- The squarefree divisor pair main term before the absolute density
factor. This is the finite sum defining T in display 2.2 on page 2. -/
noncomputable def grahamSquarefreeKernel (a N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, ∑ e ∈ Ioc 0 N, (μ d : ℝ) * (μ e : ℝ) / grahamPsi (((radical a).lcm d).lcm e)

/-- The prime factors of the least common multiple of positive integers
are their union. This supplies the prime indexing in display 2.3. -/
theorem graham_primeFactors_lcm {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (d.lcm e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  ext p
  have hl := Nat.lcm_ne_zero hd he
  constructor
  · intro hp
    obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h := hdvd.trans (Nat.lcm_dvd_mul d e)
    exact mem_union.mpr ((hp.dvd_mul.mp h).imp
      (fun hh ↦ Nat.mem_primeFactors.mpr ⟨hp, hh, hd⟩)
      (fun hh ↦ Nat.mem_primeFactors.mpr ⟨hp, hh, he⟩))
  · intro hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.dvd_lcm_left _ _), hl⟩
    · obtain ⟨hp, hpe, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp, hpe.trans (Nat.dvd_lcm_right _ _), hl⟩

/-- The sieve density factor on a least common multiple separates into
two factors away from the modulus and the common divisor correction.
This is the factorization in display 2.3 on page 2. -/
theorem graham_psi_lcm_factor (a : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    grahamPsi (((radical a).lcm d).lcm e) * grahamPsiAway a (d.gcd e) =
      grahamPsi a * (grahamPsiAway a d * grahamPsiAway a e) := by
  classical
  rw [grahamPsi, grahamPsi, grahamPsiAway, grahamPsiAway, grahamPsiAway,
    graham_primeFactors_lcm (Nat.lcm_ne_zero radical_ne_zero hd) he,
    graham_primeFactors_lcm radical_ne_zero hd, Nat.primeFactors_radical, Nat.primeFactors_gcd hd he]
  have h₁ : (a.primeFactors ∪ d.primeFactors ∪ e.primeFactors) \ a.primeFactors =
      (d.primeFactors \ a.primeFactors) ∪ (e.primeFactors \ a.primeFactors) := by
    ext p
    simp only [mem_sdiff, mem_union]
    tauto
  have h₂ : (d.primeFactors ∩ e.primeFactors) \ a.primeFactors =
      (d.primeFactors \ a.primeFactors) ∩ (e.primeFactors \ a.primeFactors) := by
    ext p
    simp only [mem_sdiff, mem_inter]
    tauto
  have h₃ : a.primeFactors ⊆ a.primeFactors ∪ d.primeFactors ∪ e.primeFactors :=
    subset_union_left.trans subset_union_left
  let f (p : ℕ) : ℝ := (p : ℝ) + 1
  change (∏ p ∈ a.primeFactors ∪ d.primeFactors ∪ e.primeFactors, f p) *
    (∏ p ∈ (d.primeFactors ∩ e.primeFactors) \ a.primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) *
        ((∏ p ∈ d.primeFactors \ a.primeFactors, f p) *
          ∏ p ∈ e.primeFactors \ a.primeFactors, f p)
  rw [← prod_sdiff (f := f) h₃, h₁, h₂]
  rw [mul_comm (∏ p ∈ _, f p) (∏ p ∈ a.primeFactors, f p), mul_assoc, prod_union_inter]

/-- The correction for the common divisor is the sum of squarefree
divisors coprime to the modulus. This expands the first line of display
2.3 on page 2. -/
theorem graham_psi_away_sum {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) :
    grahamPsiAway a n =
      ∑ d ∈ n.divisors.filter (fun d ↦ Squarefree d ∧ d.Coprime a), (d : ℝ) := by
  classical
  let g (p : ℕ) : ℝ := if p ∈ a.primeFactors then 0 else p
  have hs : (n.divisors.filter Squarefree).filter (·.Coprime a) =
      n.divisors.filter (fun d ↦ Squarefree d ∧ d.Coprime a) := by
    rw [filter_filter]
  rw [← hs, sum_filter]
  have hh (d : ℕ) (hd : d ∈ n.divisors.filter Squarefree) :
      (if d.Coprime a then (d : ℝ) else 0) = ∏ p ∈ d.primeFactors, g p := by
    have hsf := (mem_filter.mp hd).2
    by_cases hC : d.Coprime a
    · rw [ite_eq_left hC]
      have hprod : (∏ p ∈ d.primeFactors, g p) = ∏ p ∈ d.primeFactors, (p : ℝ) :=
        prod_congr rfl fun p hp ↦ ite_eq_right (Finset.disjoint_left.mp hC.disjoint_primeFactors hp)
      rw [hprod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    · rw [ite_eq_right hC]
      have hdA : ¬ Disjoint d.primeFactors a.primeFactors := by
        rwa [Nat.disjoint_primeFactors hsf.ne_zero ha]
      obtain ⟨p, hp, hpA⟩ := Finset.not_disjoint_iff.mp hdA
      exact (prod_eq_zero (f := g) hp (ite_eq_left hpA)).symm
  rw [sum_congr rfl hh, Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
  have hp : grahamPsiAway a n = ∏ p ∈ n.primeFactors, (g p + 1) := by
    rw [grahamPsiAway, sdiff_eq_filter, prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases hp : p ∈ a.primeFactors <;> simp only [g, hp, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, zero_add]
  rw [hp, prod_add_one]
  apply sum_congr rfl
  intro s hs
  rw [s.prod_val, Function.id_def,
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)]

/-- The prime product away from a is positive and multiplicative on
coprime arguments. These identities are used to scale the squares in
display 2.3. -/
theorem graham_psi_away_pos_mul (a d e : ℕ) :
    0 < grahamPsiAway a d ∧
      (d.Coprime e → grahamPsiAway a (d * e) = grahamPsiAway a d * grahamPsiAway a e) := by
  classical
  constructor
  · exact prod_pos fun _ _ ↦ by positivity
  · intro hde
    rw [grahamPsiAway, grahamPsiAway, grahamPsiAway, hde.primeFactors_mul, union_sdiff_distrib]
    apply prod_union
    exact hde.disjoint_primeFactors.mono sdiff_subset sdiff_subset

/-- The squarefree kernel is a sum of reciprocal Möbius squares with
nonnegative weights. This is the first line of display 2.3 after
grouping the common divisors. -/
theorem graham_squarefree_kernel_totient {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    grahamPsi a * grahamSquarefreeKernel a N =
      ∑ d ∈ (Ioc 0 N).filter (fun d ↦ Squarefree d ∧ d.Coprime a),
        (d : ℝ) *
          (∑ n ∈ (Ioc 0 N).filter (d ∣ ·), (μ n : ℝ) / grahamPsiAway a n) ^ 2 := by
  classical
  let S := Ioc 0 N
  let D := S.filter (fun d ↦ Squarefree d ∧ d.Coprime a)
  let w (n : ℕ) := (μ n : ℝ) / grahamPsiAway a n
  have hψ (n : ℕ) : 0 < grahamPsi n := prod_pos fun _ _ ↦ by positivity
  have hgcd (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) :
      grahamPsiAway a (d.gcd e) = ∑ r ∈ D, if r ∣ d ∧ r ∣ e then (r : ℝ) else 0 := by
    have hd₀ := (mem_Ioc.mp hd).1
    have hg₀ : d.gcd e ≠ 0 := Nat.gcd_ne_zero_left hd₀.ne'
    rw [graham_psi_away_sum ha hg₀, ← sum_filter]
    congr 1
    ext r
    simp only [D, S, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hrd, hre⟩, _⟩, hrS, hrA⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hrd hd₀,
        (Nat.le_of_dvd hd₀ hrd).trans (mem_Ioc.mp hd).2⟩, hrS, hrA⟩, hrd, hre⟩
    · rintro ⟨⟨_, hrS, hrA⟩, hrd, hre⟩
      exact ⟨⟨⟨hrd, hre⟩, hg₀⟩, hrS, hrA⟩
  change _ = ∑ r ∈ D, (r : ℝ) * (∑ n ∈ S.filter (r ∣ ·), w n) ^ 2
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, (grahamPsi a *
        ((μ d : ℝ) * (μ e : ℝ) / grahamPsi (((radical a).lcm d).lcm e))) := by
      simp only [grahamSquarefreeKernel, S, mul_sum]
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ D,
        if r ∣ d ∧ r ∣ e then (r : ℝ) * (w d * w e) else 0 := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      have hde := graham_psi_lcm_factor a (mem_Ioc.mp hd).1.ne' (mem_Ioc.mp he).1.ne'
      have hident :
          grahamPsi a * ((μ d : ℝ) * (μ e : ℝ) / grahamPsi (((radical a).lcm d).lcm e)) =
            grahamPsiAway a (d.gcd e) * (w d * w e) := by
        dsimp only [w]
        field_simp [(hψ (((radical a).lcm d).lcm e)).ne',
          (graham_psi_away_pos_mul a d e).1.ne', (graham_psi_away_pos_mul a e d).1.ne']
        linear_combination - (μ d : ℝ) * (μ e : ℝ) * hde
      rw [hident, hgcd d e hd he, sum_mul]
      apply sum_congr rfl
      intro r _
      by_cases h : r ∣ d ∧ r ∣ e <;> simp [h]
    _ = _ := by
      simp_rw [sum_comm (s := S) (t := D)]
      apply sum_congr rfl
      intro r _
      rw [pow_two, sum_mul, mul_sum]
      simp_rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : r ∣ d <;> simp [hd]

/-- The common factor can be removed from its Möbius coefficient and
from its prime product weight. This turns the first diagonal sum into
the normalized square in the second line of display 2.3. -/
theorem graham_psi_away_multiples (a N : ℕ) {r : ℕ} (hr : 0 < r) (hra : r.Coprime a) :
    (∑ n ∈ (Ioc 0 N).filter (r ∣ ·), (μ n : ℝ) / grahamPsiAway a n) =
      ((μ r : ℝ) / grahamPsi r) *
        ∑ n ∈ (Ioc 0 (N / r)).filter (·.Coprime r), (μ n : ℝ) / grahamPsiAway a n := by
  classical
  have hψ : grahamPsiAway a r = grahamPsi r := by
    rw [grahamPsiAway, grahamPsi, sdiff_eq_left.mpr hra.disjoint_primeFactors]
  rw [mul_sum, sum_filter (s := Ioc 0 (N / r))]
  symm
  refine sum_bij (fun n _ ↦ r * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn₀, hN⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr hn₀,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp hN⟩, dvd_mul_right _ _⟩
  · intro n _ m _ h
    exact Nat.eq_of_mul_eq_mul_left hr h
  · intro n hn
    obtain ⟨hnI, hnr⟩ := mem_filter.mp hn
    obtain ⟨m, hm⟩ := hnr
    have hpos := Nat.pos_of_mul_pos_left (hm ▸ (mem_Ioc.mp hnI).1)
    exact ⟨m, mem_Ioc.mpr ⟨hpos, (Nat.le_div_iff_mul_le hr).mpr
      (by simpa [Nat.mul_comm, ← hm] using (mem_Ioc.mp hnI).2)⟩, hm.symm⟩
  · intro n _
    by_cases hc : n.Coprime r
    · rw [ite_eq_left hc, isMultiplicative_moebius.map_mul_of_coprime hc.symm,
        Int.cast_mul, (graham_psi_away_pos_mul a r n).2 hc.symm, hψ, div_mul_div_comm]
    · rw [ite_eq_right hc, moebius_eq_zero_of_not_squarefree
        (fun hs ↦ hc (Nat.coprime_of_squarefree_mul hs).symm), Int.cast_zero, zero_div]

/-- The weighted Möbius pair main term is a sum over the coprime squarefree
common divisors. This is the second line of display 2.3 with its density
factor removed. -/
theorem graham_squarefree_kernel_diagonal {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    grahamPsi a * grahamSquarefreeKernel a N =
      ∑ d ∈ (Ioc 0 N).filter (fun d ↦ Squarefree d ∧ d.Coprime a),
        ((d : ℝ) / grahamPsi d ^ 2) *
          (∑ n ∈ (Ioc 0 (N / d)).filter (·.Coprime d), (μ n : ℝ) / grahamPsiAway a n) ^ 2 := by
  rw [graham_squarefree_kernel_totient ha]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hI, hsf, hc⟩ := mem_filter.mp hd
  rw [graham_psi_away_multiples a N (mem_Ioc.mp hI).1 hc, mul_pow, div_pow]
  have hμ : (μ d : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hsf
  rw [hμ]
  ring

end LeanLab.LPZ2007.SplitDensity837
