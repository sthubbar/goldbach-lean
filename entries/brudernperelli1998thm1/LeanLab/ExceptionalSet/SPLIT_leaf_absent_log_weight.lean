module

public import LeanLab.Linnik.ExplicitFormula.Primes

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

open Finset
open LeanLab.Linnik.ExplicitFormula (abel_window_le)

/-- LEAF. Class EASY. Montgomery and Vaughan 1975 page 357, display 4.2.
Partial summation restores the logarithmic weights in the prime error.
If each unweighted prefix is bounded by `M`, the weighted sum is at most
`2 * M * log u`. AI wrote the Lean code. Goldbach is open. -/
theorem leaf_absent_log_weight (f : ℕ → ℂ) {l u : ℕ} (hlu : l ≤ u) {M : ℝ}
    (hM : ∀ v ∈ Icc l u, ‖∑ n ∈ Ioc l v, f n‖ ≤ M) :
    ‖∑ n ∈ Ioc l u, f n * (Real.log n : ℂ)‖ ≤ 2 * M * Real.log u := by
  let g : ℕ → ℝ := fun n => max 0 (Real.log u - Real.log n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u (mem_Icc.mpr ⟨hlu, le_rfl⟩))
  have hg : ∀ n m, l < n → n ≤ m → g m ≤ g n := by
    intro n m hn hnm
    apply max_le_max le_rfl
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact sub_le_sub_left (Real.log_le_log hn0 (by exact_mod_cast hnm)) _
  have hg0 : ∀ n, l < n → 0 ≤ g n := fun _ _ => le_max_left _ _
  have habel := abel_window_le f g hlu hg hg0 hM
  have hgu : g (l + 1) ≤ Real.log u := by
    exact max_le (Real.log_natCast_nonneg u) (sub_le_self _ (Real.log_natCast_nonneg _))
  have hrew : (∑ n ∈ Ioc l u, f n * (Real.log n : ℂ)) =
      (∑ n ∈ Ioc l u, f n) * (Real.log u : ℂ) - ∑ n ∈ Ioc l u, f n * (g n : ℂ) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hnl, hnu⟩ := mem_Ioc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log hn0 (by exact_mod_cast hnu : (n : ℝ) ≤ u)
    rw [show g n = Real.log u - Real.log n from max_eq_right (sub_nonneg.mpr hlog)]
    push_cast
    ring
  rw [hrew]
  calc _ ≤ ‖(∑ n ∈ Ioc l u, f n) * (Real.log u : ℂ)‖ +
      ‖∑ n ∈ Ioc l u, f n * (g n : ℂ)‖ := norm_sub_le _ _
    _ ≤ M * Real.log u + M * Real.log u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg u)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hM u (mem_Icc.mpr ⟨hlu, le_rfl⟩)) (Real.log_natCast_nonneg u))
        (habel.trans (mul_le_mul_of_nonneg_left hgu hM0))
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
