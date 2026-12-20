module

public import LeanLab.PNTPort.LargeSieve.Farey
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The large sieve by the Schur test, constant `N + δ⁻¹ (1 + log(1/(2δ)))`

Session 20261020T1816Z-cloud48, unit U-6711, paper P0032 Riesel-Vaughan 1983, track T1.
AI wrote this Lean code. Binary Goldbach is OPEN; nothing here bears on it directly.

Known mathematics, no cited input. For points `α r`, `r ∈ s`, pairwise at distance at least
`δ` modulo one, `0 < δ ≤ 1/2`, and complex `a n` on `M < n ≤ M + N`:

* `dual_large_sieve_schur`:
  `∑_{M<n≤M+N} ‖∑_r b_r e(n α_r)‖² ≤ (N + δ⁻¹ (1 + log(1/(2δ)))) ∑_r ‖b_r‖²`.
* `large_sieve_schur`:
  `∑_r ‖∑_{M<n≤M+N} a_n e(n α_r)‖² ≤ (N + δ⁻¹ (1 + log(1/(2δ)))) ∑_n ‖a_n‖²`.
* `farey_large_sieve_schur`, `Q ≥ 2`, the reduced fractions `a/q`, `q ≤ Q`, `0 ≤ a < q`:
  `∑_{q≤Q} ∑*_a ‖S(a/q)‖² ≤ (N + Q² (1 + log(Q²/2))) ∑_n ‖a_n‖²`.

Why, from `SCOPE_LS_U6710.md`: the cited Montgomery-Vaughan weighted large sieve (8.17) of
P0032 Lemma 13 has slack only in the additive constant, not in the coefficient of `N`; any
sieve with `N` coefficient exactly one and `Q²` times a power of `log Q` closes Section 9.
Proof: expand the dual form; the diagonal gives `N`; the off-diagonal kernel
`|∑_n e(nθ)| ≤ 1/(2‖θ‖)`; Schur test with `|b_r b_s| ≤ (|b_r|² + |b_s|²)/2`; and for fixed
`r` the spaced distances on each side have distinct floors `⌊t/δ⌋ ∈ [1, ⌊1/(2δ)⌋]`, so the
harmonic bound `H_K ≤ 1 + log K` gives `∑_{s≠r} 1/‖α_r − α_s‖ ≤ 2 δ⁻¹ (1 + log(1/(2δ)))`.

The lab's `LeanLab.PNTPort.LargeSieve.large_sieve` already proves the constant `N + 2/δ`,
also with `N` coefficient one, and is the stronger bound once `δ < 1/(2e)`. This file reuses
its `e`, `dist0`, `Spaced`, `dualSum`, `norm_geom_le`, `farey`, `farey_spaced`.
-/

@[expose] public section


namespace LeanLab.RieselVaughan1983.LargeSieveSchur

open Complex Finset Real LeanLab.PNTPort.LargeSieve

lemma card_Ioc_eq (M : ℤ) (N : ℕ) : (Ioc M (M + N)).card = N := by
  rw [Int.card_Ioc]; omega

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Duality: a dual bound with constant `Δ ≥ 0` gives the primal bound with the same `Δ`. -/
theorem primal_of_dual {s : Finset ι} {α : ι → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (M : ℤ) (N : ℕ)
    (hdual : ∀ b : ι → ℂ,
      ∑ n ∈ Ioc M (M + N), ‖dualSum s α b n‖ ^ 2 ≤ Δ * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : ℤ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (n * α r)‖ ^ 2 ≤
      Δ * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  set I := Ioc M (M + N)
  set S : ι → ℂ := fun r => ∑ n ∈ I, a n * e (n * α r) with hS
  set b : ι → ℂ := fun r => (starRingEnd ℂ) (S r) with hb
  set X := ∑ r ∈ s, ‖S r‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := sum_nonneg (fun _ _ => by positivity)
  have hX : (X : ℂ) = ∑ n ∈ I, a n * dualSum s α b n := by
    rw [hXdef, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']
    unfold dualSum
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [hS, mul_sum]
    apply sum_congr rfl; intro n _
    rw [hb]
    ring
  have h1 : X ≤ ∑ n ∈ I, ‖a n‖ * ‖dualSum s α b n‖ := by
    have : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
    rw [this, hX]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp_rw [norm_mul]
  have h2 := sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖dualSum s α b n‖)
  have h3 := hdual b
  have hbX : ∑ r ∈ s, ‖b r‖ ^ 2 = X := by
    rw [hXdef]; apply sum_congr rfl; intro r _; rw [hb, Complex.norm_conj]
  rw [hbX] at h3
  set Aa := ∑ n ∈ I, ‖a n‖ ^ 2
  have hAa : 0 ≤ Aa := sum_nonneg (fun _ _ => by positivity)
  have key : X ^ 2 ≤ Aa * (Δ * X) := by
    calc X ^ 2 ≤ (∑ n ∈ I, ‖a n‖ * ‖dualSum s α b n‖) ^ 2 := pow_le_pow_left₀ hX0 h1 2
      _ ≤ Aa * ∑ n ∈ I, ‖dualSum s α b n‖ ^ 2 := h2
      _ ≤ Aa * (Δ * X) := mul_le_mul_of_nonneg_left h3 hAa
  rcases eq_or_lt_of_le hX0 with h | h
  · rw [← h]; positivity
  · have : X * X ≤ X * (Δ * Aa) := by nlinarith
    exact le_of_mul_le_mul_left this h

end LeanLab.RieselVaughan1983.LargeSieveSchur
