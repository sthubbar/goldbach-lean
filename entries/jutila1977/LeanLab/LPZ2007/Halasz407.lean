module

public import LeanLab.LPZ2007.Halasz373

/-!
Jutila 1977 page 53, display 3.7, and page 54.
DOI https://doi.org/10.7146/math.scand.a-11701.
The coefficients in display 3.7 are arbitrary complex numbers.
This version retains their magnitudes for the later totient normalization.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.Halasz407

open Finset Complex

/-- Jutila 1977 page 53, display 3.7, for a finite Gram kernel.
The evaluation vectors include the character dependent pseudcharacter factor.
The outer coefficients have no unit norm restriction. -/
theorem finite_arbitrary_coefficients {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (z : κ → ι → ℂ) (b : ι → ℝ) (η : κ → ℂ)
    (hb : ∀ n ∈ s, 0 ≤ b n) (hpos : ∀ n ∈ s, a n ≠ 0 → 0 < b n) :
    ‖∑ j ∈ t, η j * (∑ n ∈ s, a n * z j n)‖ ^ 2 ≤
      (∑ n ∈ s, ‖a n‖ ^ 2 / b n) *
        (∑ j ∈ t, ∑ k ∈ t, η j * star (η k) *
          (∑ n ∈ s, (b n : ℂ) * z j n * star (z k n))).re := by
  classical
  let v : ι → ℂ := fun n => ∑ j ∈ t, η j * z j n
  obtain ⟨ν, hν, h⟩ := Halasz373.finite_halasz_nonnegative s ({()} : Finset Unit)
    a (fun _ n => v n) b hb hpos
  have hn := hν ()
  simp only [sum_singleton, norm_mul, hn, one_mul] at h
  have he : (∑ j ∈ t, η j * (∑ n ∈ s, a n * z j n)) = ∑ n ∈ s, a n * v n := by
    simp only [v, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro j hj
    ring
  rw [he]
  exact h.trans_eq (congrArg (fun x : ℝ => (∑ n ∈ s, ‖a n‖ ^ 2 / b n) * x)
    (Halasz373.gram_energy s t z b η))

end LeanLab.LPZ2007.Halasz407

