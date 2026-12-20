module

public import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

/-!
P0015 page 365 displays 6.16 tilde and 6.20. Absolute convergence of the
exceptional coefficient series follows from the proved coefficient majorant.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroConvergence728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 displays 6.16 tilde and 6.20. Class MEDIUM.
Both exceptional coefficient series are absolutely convergent at every
positive integer frequency. This does not identify their Euler products. -/
theorem exceptional_coefficients_summable728 (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hχ2 : χ ^ 2 = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) := by
  classical
  let w : ℕ → ℝ := fun q => 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient)
  obtain ⟨K, hK, htail⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  have hw : Summable w := by
    apply summable_of_sum_le (fun q => by dsimp [w]; positivity)
      (c := K / (1 / 2) * ((n : ℝ) * n.divisors.card / n.totient))
    intro s
    have he : (∑ q ∈ s, w q) = ∑ q ∈ s.filter (fun q => 0 < q), w q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      have hq0 : q = 0 := by simp only [mem_filter, hq, true_and] at hnot; omega
      simp [hq0, w]
    rw [he]
    exact LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) (1 / 2) K
      (by norm_num) htail _ (by
        intro q hq
        have hp := (mem_filter.mp hq).2
        refine ⟨hp, ?_⟩
        have : (1 : ℝ) ≤ q := by exact_mod_cast hp
        linarith)
  obtain ⟨C, hC, hweight⟩ := mv_619_weights
  have hb (q : ℕ) : ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤ C * r * w q := by
    by_cases hq : q = 0
    · subst q
      simp [excWeight_of_tau χ n (tauInd_zero χ), crossWeight_of_tau χ n (tauInd_zero χ), w]
    by_cases hrq : r ∣ q
    · have h := hweight r inferInstance χ hχ hχ2 q n (by omega) hrq hn
      simpa [w, Int.gcd_natCast_natCast, Nat.gcd_comm, mul_assoc] using h
    · rw [excWeight_of_tau χ n (tauInd_of_not_dvd χ hrq),
        crossWeight_of_tau χ n (tauInd_of_not_dvd χ hrq), norm_zero, zero_add]
      dsimp [w]
      positivity
  have hmajor := hw.mul_left (C * (r : ℝ))
  constructor
  · exact hmajor.of_nonneg_of_le (fun q => norm_nonneg _) (fun q =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hb q))
  · exact hmajor.of_nonneg_of_le (fun q => norm_nonneg _) (fun q =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hb q))

end LeanLab.ExceptionalSet.UpJ200.NearZeroConvergence728
