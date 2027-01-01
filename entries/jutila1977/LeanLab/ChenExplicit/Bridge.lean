module

public import Mathlib

/-!
AI-written Lean code, Claude, 2026-10-16, run 20261016T1803Z-2621.
The combinatorial skeleton of Bordignon, Johnston, Starichkova, arXiv 2207.09452 (P0009), v6:
Lemma 37, quoted there from Nathanson, Additive Number Theory: The Classical Bases, Theorem 10.2,
  "π₂(N) > S(A, P(z)) − (1/2) Σ_{z⩽q<y, q∤N} S(A_q, P(z)) − (1/2) S(B, P(y)) − 2N^{7/8} − N^{1/3}",
with the sets of equations (104)-(109):
  (104) z = N^{1/8}, y = N^{1/3};
  (105) A := {N − p : p ⩽ N, p ∤ N}, A_p := {a ∈ A : p ∣ a};
  (108) B := {N − p₁p₂p₃ : z ⩽ p₁ < y ⩽ p₂ ⩽ p₃, p₁p₂p₃ < N, (p₁p₂p₃, N) = 1};
  (109) P(x) := ∏_{p<x, p∤N} p.
BJS do not reprove Lemma 37. Its proof, in Nathanson, is the pointwise Chen weighting:
for `n = N − p` sifted by `P(z)`, `1 − k(n)/2 − j(n)/2 ≤ [Ω n ≤ 2]` unless `n` is not squarefree,
where `k(n)` counts primes `q ∣ n` with `z ⩽ q < y` and `j(n) = 1` iff `n = p₁p₂p₃` as in (108).
Everything here is PROVED, no gap and no axiom beyond Lean's standard three. All counts are
`Finset` cardinalities; `z, y` are real.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega Classical

noncomputable section
namespace LeanLab.ChenExplicit

/-- Telescoping: `∑_{a ≤ m < a+n} 1/m² ≤ 1/(a-1) - 1/(a+n-1)`. -/
lemma sum_inv_sq_Ico_le (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    ∑ m ∈ Ico a (a + n), 1 / ((m : ℝ) * m) ≤ 1 / ((a : ℝ) - 1) - 1 / ((a : ℝ) + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have key : 1 / (((a + n : ℕ) : ℝ) * ((a + n : ℕ) : ℝ)) ≤
        1 / ((a : ℝ) + n - 1) - 1 / ((a : ℝ) + (n + 1 : ℕ) - 1) := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have h1 : (0 : ℝ) < (a : ℝ) + n - 1 := by linarith
      have h2 : (0 : ℝ) < (a : ℝ) + n := by linarith
      rw [show (a : ℝ) + (n + 1) - 1 = a + n by ring, div_sub_div _ _ h1.ne' h2.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Ico a b, 1 / ((m : ℝ) * m) ≤ 1 / ((a : ℝ) - 1) := by
  have hsub : Ico a b ⊆ Ico a (a + b) := Finset.Ico_subset_Ico_right (by omega)
  have h := sum_inv_sq_Ico_le a ha b
  have h0 : 0 ≤ 1 / ((a : ℝ) + b - 1) := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have : (0 : ℝ) ≤ b := by positivity
    apply div_nonneg zero_le_one; linarith
  calc ∑ m ∈ Ico a b, 1 / ((m : ℝ) * m) ≤ ∑ m ∈ Ico a (a + b), 1 / ((m : ℝ) * m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith

end LeanLab.ChenExplicit
