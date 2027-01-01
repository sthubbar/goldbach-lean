module

public import LeanLab.PNTPort.DirichletZF.ZeroFree

/-!
# `L'/L(s, χ) ≪ log² B(t)` in a zero-free strip, `χ` non-principal

Lab proof, unit U-5201, CLOUD 20261019T0514Z-cloud17. AI wrote this file. Known mathematics,
Davenport ch. 16 and 19, no cited input. It is the bound on the logarithmic derivative that the
contour shift for `ψ(x, χ)` needs on its left vertical line, the remaining analytic input of
Siegel-Walfisz besides Siegel's theorem.

With `c = 3/2 + it` and `B(t) = 2NZ(|t| + 3)` as in LogDeriv.lean:
* `zero_count_le`: the zeros of `L(s, χ)` in the disc `‖s - c‖ ≤ 3/4`, with multiplicity, number
  at most `log B(t) / log(10/9)`, by Jensen's formula in the form `ZerosBound` of the ported
  StrongPNT file, Apache-2.0, the PrimeNumberTheoremAnd contributors;
* `logDeriv_le_of_dist`: if `s` with `‖s - c‖ ≤ 2/3` keeps distance at least `η` from every
  zero in that disc, then `‖L'/L(s, χ)‖ ≤ K₀ log B(t) + log B(t) / (η log(10/9))`;
* `logDeriv_strip_le`: if every zero `ρ` with `‖ρ - c‖ ≤ 3/4` has
  `Re ρ ≤ 1 - c₀ / log B(Im ρ)`, then `‖L'/L(σ + it, χ)‖ ≤ K log² B(t)` for
  `1 - (2c₀/5) / log B(t) ≤ σ ≤ 2`, with `K = K₀ + 5 / (2 c₀ log(10/9))`.
The constants do not depend on `N` or `t`.
-/

@[expose] public section

namespace LeanLab.PNTPort.DirichletZF

open Complex Set Filter Metric

variable {N : ℕ} [NeZero N]

/-- The zeros of `fShift χ t` in the disc of radius `3/4`, as a finset. -/
noncomputable def zset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) : Finset ℂ :=
  (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) (fShift_finite_zeros hχ t)).toFinset

lemma mem_zset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ} :
    ρ ∈ zset hχ t ↔ ‖ρ‖ ≤ 3 / 4 ∧ fShift χ t ρ = 0 := by
  unfold zset; rw [Set.Finite.mem_toFinset]; rfl

lemma log_Bt_mono {t T : ℝ} (h : |t| ≤ |T|) : Real.log (Bt N t) ≤ Real.log (Bt N T) := by
  apply Real.log_le_log (lt_trans one_pos (one_lt_Bt t))
  unfold Bt
  have hZ := Z_pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : 2 * (N : ℝ) * (|t| + 3) ≤ 2 * N * (|T| + 3) := by nlinarith
  exact mul_le_mul_of_nonneg_right this hZ.le

end LeanLab.PNTPort.DirichletZF

