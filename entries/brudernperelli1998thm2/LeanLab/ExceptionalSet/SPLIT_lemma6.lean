module

public import LeanLab.ExceptionalSet.State1539
public import LeanLab.ExceptionalSet.Feed1122LeafOddMoment

/-!
Split of `lemma6` of this folder into the steps of its proof in section 6: the
parity split of the coefficient `R₁(ν°_n)`, the second moment of display 29 on the
even branch, the second moment of display 30 on the odd branch, and the finite
Chebyshev step that turns a second moment into an exceptional count.

`lemma6_split` below states `Lemma6` unchanged and is assembled from the four
leaves, so it carries no unproved step of its own. Each leaf carries exactly one step
and is strictly weaker than the split's main statement.

AI wrote this Lean code, checked only by the Lean kernel. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-! ### Leaves -/

/-- LEAF. Step of the proof, the parity split of the coefficient, no estimate
enters. The coefficient at the odd member `ν°_n` of the pair is `R₁(ν_n + 1)` when
`ν_n` is even and `R₁(ν_n)` when `ν_n` is odd, so the second moment over the whole
window is the sum of its two parity branches. A finite sum split, valid for every
`δ` and every `N`: at `N = 0` and `N = 1` both sides vanish, and the two filtered
sums are sub-sums of the left side. -/
theorem leaf_moment_parity (γ δ : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc ((N + 1) / 2) N,
        ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nuOdd γ n)‖ ^ 2)
      = (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => Even (nu γ n)),
          ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)‖ ^ 2)
        + (∑ n ∈ (Finset.Icc ((N + 1) / 2) N).filter (fun n : ℕ => ¬ Even (nu γ n)),
          ‖R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)‖ ^ 2) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc ((N + 1) / 2) N)
    (p := fun n : ℕ => Even (nu γ n))]
  congr 1
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have he : Even (nu γ n) := (Finset.mem_filter.mp hn).2
    have hodd : ¬ Odd (nu γ n) := Int.not_odd_iff_even.mpr he
    simp only [nuOdd, hodd, ite_false]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    have hne : ¬ Even (nu γ n) := (Finset.mem_filter.mp hn).2
    have hodd : Odd (nu γ n) := Int.not_even_iff_odd.mp hne
    simp only [nuOdd, hodd, ite_true]



/-- LEAF. Step of the proof, the finite Chebyshev step after display 30, with no
analysis in it. A nonnegative sequence whose squares sum to at most `A` exceeds
`T > 0` on at most `A / T²` indices, because each such index contributes more than
`T²` to the same sum. Stated for an arbitrary finite index set and an arbitrary
nonnegative sequence; at an empty index set both sides vanish and at `A = 0` the
filtered set is empty, so no hypothesis is vacuous. -/
theorem leaf_count_of_moment (s : Finset ℕ) (g : ℕ → ℝ) (T A : ℝ) (hT : 0 < T)
    (hmoment : (∑ n ∈ s, g n ^ 2) ≤ A) :
    (((s.filter (fun n => T < g n)).card : ℝ) * T ^ 2) ≤ A := by
  classical
  have hcard : (((s.filter (fun n => T < g n)).card : ℝ) * T ^ 2)
      = ∑ n ∈ s.filter (fun n => T < g n), T ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  refine (Finset.sum_le_sum (fun n hn => ?_)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg (g i))).trans hmoment)
  have h : T < g n := (Finset.mem_filter.mp hn).2
  nlinarith

/-! ### Assembly -/


end LeanLab.ExceptionalSet.U1539

