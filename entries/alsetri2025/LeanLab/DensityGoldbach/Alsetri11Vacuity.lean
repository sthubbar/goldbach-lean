module

public import LeanLab.DensityGoldbach.Alsetri2025
public import LeanLab.DensityGoldbach.U1506Vacuity

/-!
The hypotheses of `Alsetri11`, Alsetri arXiv 2505.09648v3 Theorem 1.1, can be met: the set of all
primes `≡ 1 mod 3` has relative lower density `1 > 1/2` in that class, by Dirichlet's theorem in
Mathlib. A derived check of this entry, not a result of the paper.
AI-written Lean code, Claude, 2026-12-27. Checked by the Lean kernel. Binary Goldbach is open.
-/

@[expose] public section

open Finset Filter
open scoped Classical

noncomputable section
namespace LeanLab.DensityGoldbach.Alsetri11Vacuity

/-- The set of all primes `≡ 1 mod 3` has relative lower density `1` in the class `1 mod 3`. -/
theorem lowerDensityRes_class_one :
    lowerDensityRes {p | p.Prime ∧ p % 3 = 1} 1 3 = 1 := by
  rw [← U1506.lowerDensityRes_P 3 1 (by norm_num) (by norm_num)]
  unfold lowerDensityRes
  congr 1
  funext N
  congr 3
  ext n
  simp only [mem_filter, P, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, h2, h2, h3⟩
  · rintro ⟨h, h1, h2, h3⟩
    exact ⟨h, ⟨h2, by simpa using h3⟩, h2, h3⟩

/-- Derived result of this entry, not a result of the paper: the hypotheses of `Alsetri11` hold
for the set of all primes `≡ 1 mod 3`. -/
theorem hyp_satisfiable :
    ({p | p.Prime ∧ p % 3 = 1} : Set ℕ) ⊆ P ∧
      (∀ a ∈ ({p | p.Prime ∧ p % 3 = 1} : Set ℕ), a % 3 = 1) ∧
      1 / 2 < lowerDensityRes {p | p.Prime ∧ p % 3 = 1} 1 3 :=
  ⟨fun _ h => h.1, fun _ h => h.2, by rw [lowerDensityRes_class_one]; norm_num⟩

end LeanLab.DensityGoldbach.Alsetri11Vacuity
