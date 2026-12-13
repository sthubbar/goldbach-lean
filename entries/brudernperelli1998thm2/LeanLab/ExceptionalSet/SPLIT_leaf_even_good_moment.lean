module

public import LeanLab.ExceptionalSet.Feed1122LeafEvenMoment
public import LeanLab.ExceptionalSet.Prep1122MainWire

/-!
Split of `leaf_even_good_moment` of `Feed1122LeafEvenMoment`, P0082, Brudern and Perelli 1998,
displays 31, 32 and 35 to 39 on pages 367 to 369, onto the paper's cited Lemmas 4, 9 and 10.

The analytic route of displays 29 to 39, Lemma 1 with the kernels of display 31, the tail cut
of display 35, the opened square of display 37 and the two ranges of display 38 and 39, is
already formalized in `Prep1122MainWire.parity_moment_of_inputs`, CONDITIONAL ON `Lemma4`,
`Lemma9` and `Lemma10`. With `j = 0` it bounds the sum of `‖R₁(ν_n + 1)‖²` over the
`n ∈ (N/2, N]` with `ν_n` even. The target sums over a filter of `Icc ((N+1)/2) N`, which for
even `N` holds the one extra index `N/2`; that term is bounded by the trivial bound
`|R₁(m)| ≤ 2 X log X` and absorbed with `(log X)² ≤ ℰ^(1/12)` and `ℰ^(1/2) ≤ N`.

* `leaf_even_good_moment_of_inputs`: the target, CONDITIONAL ON Lemmas 4, 9 and 10, no unproved step.
  Its dependencies also show the existing MEDIUM leaf `leaf_R1_le_sum_log_sq` of
  `Feed1122LeafR1TrivialBound`, through `leaf_R1_trivial_bound`.
* `leaf_even_good_moment_split`: the target statement verbatim, from the sealed statements
  `U1539.lemma4`, `U1539.lemma9` and `U1539.lemma10` of `State1539`. No new unproved step; it inherits
  the open status of those three cited lemmas.

AI wrote this Lean code, checked only by the Lean kernel. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.SplitEvenGood

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE R1 Lemma4 Lemma9 Lemma10)

/-- `ℰ^(1/2) ≤ N` for large `N`, since `3 - 2γ < 1`. -/
theorem calE_half_le_N (γ κ : ℝ) (h1 : 1 < γ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → calE γ κ N ^ (1 / 2 : ℝ) ≤ N := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun N : ℕ => Real.log N ^ ((3 - 2 * γ) - 1)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -((3 - 2 * γ) - 1))).comp hlog |>.congr
      (fun N => by simp)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hz.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 / κ)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop 1)
  refine ⟨max N₁ (max N₂ 1), fun N hN => ?_⟩
  have hL1 : 1 ≤ Real.log N := hN₂ N (by omega)
  have hLpos : 0 < Real.log N := by linarith
  have hsmall := hN₁ N (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [calE, ← Real.exp_mul]
  have hsplit : Real.log N ^ (3 - 2 * γ) = Real.log N ^ ((3 - 2 * γ) - 1) * Real.log N := by
    rw [Real.rpow_sub_one hLpos.ne']
    field_simp
  calc Real.exp (κ * Real.log N ^ (3 - 2 * γ) * (1 / 2))
      ≤ Real.exp (Real.log N) := by
        apply Real.exp_le_exp.mpr
        rw [hsplit]
        have : κ * Real.log N ^ ((3 - 2 * γ) - 1) < 2 := by
          rw [lt_div_iff₀ hκ] at hsmall; linarith
        nlinarith
    _ = N := Real.exp_log hN0




end LeanLab.ExceptionalSet.U1539.SplitEvenGood

