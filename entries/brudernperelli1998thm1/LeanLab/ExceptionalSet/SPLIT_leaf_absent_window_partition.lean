module

public import Mathlib

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

open Finset

/-- LEAF. Class EASY. Montgomery and Vaughan 1975 page 357, display 4.2.
A bound by `B * H` on every window of length at most `H` extends to a bound by
`B * (u - l + H)` on any window. AI wrote the Lean code. Goldbach is open. -/
theorem leaf_absent_window_partition (f : ℕ → ℂ) {H U : ℕ} {B : ℝ}
    (hH : 0 < H) (hB : 0 ≤ B)
    (hshort : ∀ l u : ℕ, l ≤ u → u ≤ U → u - l ≤ H → ‖∑ n ∈ Ioc l u, f n‖ ≤ B * H)
    {l u : ℕ} (hlu : l ≤ u) (hu : u ≤ U) :
    ‖∑ n ∈ Ioc l u, f n‖ ≤ B * ((u : ℝ) - l + H) := by
  suffices ∀ d : ℕ, ∀ l u : ℕ, u - l = d → l ≤ u → u ≤ U →
      ‖∑ n ∈ Ioc l u, f n‖ ≤ B * ((u : ℝ) - l + H) from
    this (u - l) l u rfl hlu hu
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro l u hd hlu hu
    by_cases h : u - l ≤ H
    · exact (hshort l u hlu hu h).trans (mul_le_mul_of_nonneg_left (by
        have : (l : ℝ) ≤ u := by exact_mod_cast hlu
        linarith) hB)
    · have hm : l + H ≤ u := by omega
      have hrest := ih (u - (l + H)) (by omega) (l + H) u rfl hm hu
      rw [← sum_Ioc_consecutive f (Nat.le_add_right l H) hm]
      refine (norm_add_le _ _).trans ((add_le_add
        (hshort l (l + H) (by omega) (hm.trans hu) (by omega)) hrest).trans ?_)
      push_cast
      ring_nf
      rfl

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
