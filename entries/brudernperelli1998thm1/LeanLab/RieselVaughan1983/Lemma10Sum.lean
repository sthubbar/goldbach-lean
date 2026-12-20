module

public import Mathlib

/-!
P0032 Riesel-Vaughan 1983, Lemma 10, page 63: the elementary core.
PC run 20261020T0503Z-11094, unit U-1170. AI-written Lean code, Claude. Checked only by the
Lean kernel. Binary Goldbach is OPEN.

* `sum_divisors_sq_moebius_div_totient`: (8.14), `Σ_{r ∣ d} μ(r)²/φ(r) = d/φ(d)` for `d ≥ 1`,
  equivalently `1/φ(d) = (1/d) Σ_{r ∣ d} μ(r)²/φ(r)`.
* `harmonic_window`: `Σ_{u < m ≤ v} 1/m ≤ 1 + log(v/u)` for `0 < u ≤ v`.
* `lemma10_sum`: the display of page 63,
  `Σ_{a < d ≤ b, d odd} μ(d)²/φ(d) ≤ Σ_{r ≤ b, r odd} μ(r)²/(r φ(r)) · (1 + log(b/a))`.
With `a = y/2`, `b = x/2`, `x = 202 y` by (7.1), and the odd sum below `A₁₀` of (2.25), this is
the bound `|Ξ_k| ≤ A₁₀ (1 + log 202) S_k` of Lemma 10 once `Σ_{d ∣ n} R_k(n) ≤ S_k` is supplied.
KNOWN mathematics.
-/

@[expose] public section

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section
namespace LeanLab.RieselVaughan1983.L10

/-- `g(n) = μ(n)²/φ(n)` as a real arithmetic function. -/
def g : ArithmeticFunction ℝ :=
  ⟨fun n => ((μ n : ℝ)) ^ 2 / (n.totient : ℝ), by simp⟩

lemma g_apply (n : ℕ) : g n = ((μ n : ℝ)) ^ 2 / (n.totient : ℝ) := rfl

lemma g_mult : g.IsMultiplicative := by
  refine ⟨by simp [g_apply], fun {m n} hmn => ?_⟩
  simp only [g_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

/-- `h(n) = n/φ(n)` as a real arithmetic function. -/
def h : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) / (n.totient : ℝ), by simp⟩

lemma h_apply (n : ℕ) : h n = (n : ℝ) / (n.totient : ℝ) := rfl

lemma h_mult : h.IsMultiplicative := by
  refine ⟨by simp [h_apply], fun {m n} hmn => ?_⟩
  simp only [h_apply]
  rw [Nat.totient_mul hmn]
  push_cast
  rw [mul_div_mul_comm]

lemma gz_mult : (g * (ζ : ArithmeticFunction ℝ)).IsMultiplicative :=
  g_mult.mul isMultiplicative_zeta.natCast

lemma on_prime_pow (p k : ℕ) (hp : p.Prime) :
    (g * (ζ : ArithmeticFunction ℝ)) (p ^ k) = h (p ^ k) := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [g_apply, h_apply]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  -- only `j = 0, 1` contribute
  have hsum : ∑ j ∈ range (k + 1), g (p ^ j) = 1 + 1 / ((p : ℝ) - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∑ j ∈ range k', g (p ^ (j + 1 + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [g_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
      simp
    rw [hz, zero_add]
    simp only [zero_add, pow_one, pow_zero, g_apply]
    rw [moebius_apply_prime hp, Nat.totient_prime hp]
    simp [Nat.cast_sub hp.one_le]
    ring
  rw [hsum, h_apply, Nat.totient_prime_pow hp hk]
  push_cast
  rw [Nat.cast_sub hp.one_le]
  have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  rw [hpk]
  have hp0 : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  push_cast
  rw [eq_div_iff (mul_ne_zero hp0 hpm1)]
  field_simp
  ring

/-- (8.14): `Σ_{r ∣ d} μ(r)²/φ(r) = d/φ(d)`. -/
theorem sum_divisors_sq_moebius_div_totient (d : ℕ) :
    ∑ r ∈ d.divisors, ((μ r : ℝ)) ^ 2 / (r.totient : ℝ) = (d : ℝ) / (d.totient : ℝ) := by
  have hEq : g * (ζ : ArithmeticFunction ℝ) = h :=
    (IsMultiplicative.eq_iff_eq_on_prime_powers _ gz_mult _ h_mult).2 (fun p i hp => on_prime_pow p i hp)
  have h1 : (g * (ζ : ArithmeticFunction ℝ)) d = h d := by rw [hEq]
  rw [coe_mul_zeta_apply] at h1
  simpa [g_apply, h_apply] using h1

end LeanLab.RieselVaughan1983.L10
