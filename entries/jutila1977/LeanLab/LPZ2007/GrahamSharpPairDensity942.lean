module

public import LeanLab.LPZ2007.GrahamPsiDensity942
public import LeanLab.LPZ2007.GrahamSquarefreeWeighted942
public import LeanLab.LPZ2007.GrahamSharpSwitch942

/-!
The continuous main term for the squarefree multiples after divisor
switching. AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset UniqueFactorizationMonoid

/-- The prime product for a squarefree integer is at least the integer.
This compares the local density in display 2.1 with the unrestricted one. -/
theorem graham_self_le_psi {H : ℕ} (hH : Squarefree H) : (H : ℝ) ≤ grahamPsi H := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hH]
  rw [Nat.cast_prod, grahamPsi]
  exact prod_le_prod₀ (fun p _ ↦ Nat.cast_nonneg p) (fun p _ ↦ le_add_of_nonneg_right zero_le_one)

/-- The count in the complementary divisor interval has a main term
with density six over pi squared times the prime factor product of H.
Its error is bounded by four square roots of the upper endpoint divided
by H, times the sum of inverse square roots of divisors of H.
This is the estimate for the summand in displays 2.7 and 2.8 on page 4. -/
theorem graham_squarefree_multiple_density (A B : ℕ) (hAB : A ≤ B) {H : ℕ}
    (hH : Squarefree H) :
    |(((Ioc A B).filter (fun k ↦ Squarefree k ∧ H ∣ k)).card : ℝ) -
      ((B : ℝ) - A) * (6 / (Real.pi ^ 2 * grahamPsi H))| ≤
        4 * Real.sqrt ((B : ℝ) / H) * ∑ e ∈ H.divisors, (Real.sqrt (e : ℝ))⁻¹ := by
  classical
  let b : ℝ := (B : ℝ) / H
  let a : ℝ := (A : ℝ) / H
  let D := ∑ e ∈ H.divisors, (Real.sqrt (e : ℝ))⁻¹
  let ρ := grahamSquarefreeCoprimeDensity H
  let C : ℝ := ((Ioc A B).filter (fun k ↦ Squarefree k ∧ H ∣ k)).card
  have hH₀ : 0 < H := Nat.pos_of_ne_zero hH.ne_zero
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH₀
  have hψ : 0 < grahamPsi H := hHR.trans_le (graham_self_le_psi hH)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hAB) hHR.le
  have hD : 1 ≤ D := by
    have hm : 1 ∈ H.divisors := Nat.mem_divisors.mpr ⟨one_dvd H, hH.ne_zero⟩
    simpa [D] using (single_le_sum
      (f := fun e : ℕ ↦ (Real.sqrt (e : ℝ))⁻¹) (fun p _ ↦ by positivity) hm)
  have hρ₀ : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [graham_squarefree_coprime_density_eq hH]
    positivity
  have hρ₁ : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [graham_squarefree_coprime_density_eq hH, div_le_one (by positivity)]
    have hπ : (6 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    exact mul_le_mul hπ (graham_self_le_psi hH) (Nat.cast_nonneg H) (by positivity)
  have hmain : ((B : ℝ) - A) * (6 / (Real.pi ^ 2 * grahamPsi H)) = (b - a) * ρ := by
    dsimp only [a, b, ρ]
    rw [graham_squarefree_coprime_density_eq hH]
    field_simp
  rw [hmain]
  change |C - (b - a) * ρ| ≤ 4 * Real.sqrt b * D
  by_cases hb₁ : 1 ≤ b
  · have hB : (↑(B / H) : ℝ) ≤ b := Nat.cast_div_le
    have hA : (A / H : ℕ) ≤ B / H := Nat.div_le_div_right hAB
    have hC :
        |C - ((↑(B / H) : ℝ) - (↑(A / H) : ℝ)) * ρ| ≤
          3 * Real.sqrt (↑(B / H) : ℝ) * D := by
      dsimp only [C, ρ, D]
      rw [graham_squarefree_multiple_interval A B hH]
      exact graham_squarefree_coprime_weighted_density (A / H) (B / H) hA hH
    have hfloorA : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
    have hfloorB : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb
    have hAt := Nat.lt_floor_add_one a
    have hBt := Nat.lt_floor_add_one b
    have hround : |((↑(B / H) : ℝ) - (↑(A / H) : ℝ)) - (b - a)| ≤ 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ) B H, ← Nat.floor_div_eq_div (K := ℝ) A H, abs_le]
      change -1 ≤ ((⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ)) - (b - a) ∧
        ((⌊b⌋₊ : ℝ) - (⌊a⌋₊ : ℝ)) - (b - a) ≤ 1
      exact ⟨by linarith, by linarith⟩
    have hr : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb₁
    calc
      _ ≤ |C - ((↑(B / H) : ℝ) - (↑(A / H) : ℝ)) * ρ| +
          |(((↑(B / H) : ℝ) - (↑(A / H) : ℝ)) * ρ) - (b - a) * ρ| := abs_sub_le _ _ _
      _ ≤ (3 * Real.sqrt b * D) + 1 := by
        apply add_le_add
        · exact hC.trans (by gcongr)
        · rw [← sub_mul, abs_mul, abs_of_nonneg hρ₀]
          simpa using mul_le_mul hround hρ₁ hρ₀ (zero_le_one : (0 : ℝ) ≤ 1)
      _ ≤ _ := by nlinarith [mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg b)]
  · have hBH : B < H := by
      exact_mod_cast (div_lt_one hHR).mp (lt_of_not_ge hb₁)
    have hC : C = 0 := by
      have hEmpty : (Ioc A B).filter (fun k ↦ Squarefree k ∧ H ∣ k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hI, _, hd⟩ := mem_filter.mp hk
        have hk₀ := (Nat.zero_le A).trans_lt (mem_Ioc.mp hI).1
        exact (not_le_of_gt hBH) ((Nat.le_of_dvd hk₀ hd).trans (mem_Ioc.mp hI).2)
      simp [C, hEmpty]
    have hb' : b ≤ Real.sqrt b := by
      have hr : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt (le_of_not_ge hb₁)
      nlinarith [Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hr)]
    rw [hC, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) hρ₀)]
    calc
      _ ≤ b * 1 := mul_le_mul (sub_le_self _ ha) hρ₁ hρ₀ hb
      _ ≤ Real.sqrt b := by simpa using hb'
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg b)]

end LeanLab.LPZ2007.SplitDensity837
