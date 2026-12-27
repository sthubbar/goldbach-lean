module

public import Mathlib

/-!
# A density version of the Vinogradov three primes theorem

X. Shao, *A density version of the Vinogradov three primes theorem*, arXiv 1206.6139v2,
Duke Math. J. 163, no. 3, 2014, pages 489 to 512. For a set `A` of primes the relative lower
density of `A` in the primes is

`δ(A) = liminf_{N → ∞} |A ∩ [1, N]| / |P ∩ [1, N]|`,

here `lowerDensity A`. It is relative to the primes, not to the integers. In a reduced class
`b mod W` the counts are taken over the `n` in `[1, N]` with `n ≡ b mod W`, here
`lowerDensityRes A b W`.

The results:
* `LeanLab.DensityGoldbach.Decomp408c.shao_1_1_decomposed`: Shao's Theorem 1.1. If `A ⊆ P` and
  `δ(A) > 5/8`, every sufficiently large odd integer is a sum of three elements of `A`.
* `LeanLab.DensityGoldbach.Decomp408e.liPan_decomposed`: Theorem 1.1 of H. Li and H. Pan,
  *A density version of Vinogradov's three primes theorem*, arXiv math/0701240v3, Forum Math. 22,
  2010, quoted by Shao as Theorem 1.2. If `A₁, A₂, A₃ ⊆ P` and `δ(A₁) + δ(A₂) + δ(A₃) > 2`, every
  sufficiently large odd integer is `a₁ + a₂ + a₃` with `aᵢ ∈ Aᵢ`.
* `LeanLab.DensityGoldbach.Decomp408b.shao_1_3_decomposed`: Shao's Theorem 1.3, the local form.
  For every `δ > 0` there is a modulus `W`, chosen from `δ` alone, such that every `A ⊆ P` whose
  densities in the classes `1` and `2 mod 3` meet the two displayed inequalities, and whose
  density in every reduced class mod `W` is at least `δ`, has every sufficiently large odd integer
  as a sum of three of its elements.
* `LeanLab.DensityGoldbach.shao_sharp`: the constant `5/8` in Theorem 1.1 cannot be improved, the
  remark after Theorem 1.1. Some `A ⊆ P` has `δ(A) = 5/8`, while infinitely many odd integers are
  not a sum of three elements of `A`.

Derived result of this entry, not a result of the papers; it checks that the hypotheses can be met:
* `LeanLab.DensityGoldbach.U1506.lowerDensityRes_P`: the set `P` of all primes has relative lower
  density `1` in every reduced class. The class `1 mod 1` is the whole of `P`, so `δ(P) = 1`.

"Sufficiently large" means from some `N₀` on that may depend on the sets, as in the papers. The
three summands may be equal. Binary Goldbach is open; nothing here claims it. AI agents wrote the
Lean code. Lean names keep the namespaces of the lab where the proofs were written.
-/

@[expose] public section

open Finset Filter
open scoped Classical

noncomputable section
namespace LeanLab.DensityGoldbach

/-- The primes as a set. -/
def P : Set ℕ := {p | p.Prime}

/-- `#(A ∩ P ∩ [1, N]) / #(P ∩ [1, N])`. For `N < 2` the denominator is `0` and the value is `0`. -/
def relRatio (A : Set ℕ) (N : ℕ) : ℝ :=
  (#{n ∈ Icc 1 N | n ∈ A ∧ n.Prime} : ℝ) / #{n ∈ Icc 1 N | n.Prime}

/-- Lower density of `A` relative to the primes, `liminf_N #(A ∩ [1,N]) / #(P ∩ [1,N])`. -/
def lowerDensity (A : Set ℕ) : ℝ := liminf (relRatio A) atTop

/-- Relative lower density of `A` in the reduced residue class `b mod W`. -/
def lowerDensityRes (A : Set ℕ) (b W : ℕ) : ℝ :=
  liminf (fun N : ℕ =>
    (#{n ∈ Icc 1 N | n ∈ A ∧ n.Prime ∧ n % W = b % W} : ℝ) /
      #{n ∈ Icc 1 N | n.Prime ∧ n % W = b % W}) atTop

/-- `n` is a sum of one element from each of `A₁, A₂, A₃`. -/
def IsSum3 (A₁ A₂ A₃ : Set ℕ) (n : ℕ) : Prop := ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ c ∈ A₃, a + b + c = n

/-- Every sufficiently large odd integer is in `A₁ + A₂ + A₃`. -/
def LargeOddIn (A₁ A₂ A₃ : Set ℕ) : Prop := ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Odd n → IsSum3 A₁ A₂ A₃ n

/-- Shao, Theorem 1.1: `δ(A) > 5/8` gives every large odd `N` as a sum of three
elements of `A`. -/
def Shao11 : Prop := ∀ A : Set ℕ, A ⊆ P → 5 / 8 < lowerDensity A → LargeOddIn A A A

/-- Li and Pan, Theorem 1.1, quoted as Shao's Theorem 1.2: three sets with
`δ(A₁) + δ(A₂) + δ(A₃) > 2`. -/
def LiPan : Prop := ∀ A₁ A₂ A₃ : Set ℕ, A₁ ⊆ P → A₂ ⊆ P → A₃ ⊆ P →
  2 < lowerDensity A₁ + lowerDensity A₂ + lowerDensity A₃ → LargeOddIn A₁ A₂ A₃

/-- Shao, Theorem 1.3, local version: for every `δ > 0` there is `W = W(δ)` such that the
mod 3 density conditions (1) and the mod `W` local condition (2) give large odd `N`. -/
def Shao13 : Prop := ∀ δ : ℝ, 0 < δ → ∃ W : ℕ, 0 < W ∧ ∀ A : Set ℕ, A ⊆ P →
  3 / 2 + δ ≤ 2 * lowerDensityRes A 1 3 + lowerDensityRes A 2 3 →
  3 / 2 + δ ≤ 2 * lowerDensityRes A 2 3 + lowerDensityRes A 1 3 →
  (∀ b, b < W → Nat.Coprime b W → δ ≤ lowerDensityRes A b W) → LargeOddIn A A A

/-- **The constant 5/8 is sharp**, Shao, the remark after Theorem 1.1: a set of primes with
relative lower density exactly `5/8` for which it is false that every sufficiently large odd
integer is a sum of three of its elements. -/
theorem shao_sharp : ∃ A : Set ℕ, A ⊆ P ∧ lowerDensity A = 5 / 8 ∧ ¬ LargeOddIn A A A := by
  sorry

end LeanLab.DensityGoldbach

namespace LeanLab.DensityGoldbach.Decomp408c

/-- **Shao, Theorem 1.1**, with no hypothesis beyond the theorem's own: a set of primes with
relative lower density above `5/8` represents every sufficiently large odd integer as a sum of
three of its elements. -/
theorem shao_1_1_decomposed : Shao11 := by
  sorry

end LeanLab.DensityGoldbach.Decomp408c

namespace LeanLab.DensityGoldbach.Decomp408e

/-- **Li and Pan, Theorem 1.1**, quoted as Theorem 1.2 by Shao, with no hypothesis beyond the
theorem's own: three sets of primes with relative lower densities summing to more than `2`
represent every sufficiently large odd integer. -/
theorem liPan_decomposed : LiPan := by
  sorry

end LeanLab.DensityGoldbach.Decomp408e

namespace LeanLab.DensityGoldbach.Decomp408b

/-- **Shao, Theorem 1.3**, with no hypothesis beyond the theorem's own: the local form, with
conditions on the densities in the classes mod `3` and mod `W`, where `W` depends on `δ` only. -/
theorem shao_1_3_decomposed : Shao13 := by
  sorry

end LeanLab.DensityGoldbach.Decomp408b

namespace LeanLab.DensityGoldbach.U1506

/-- Derived result of this entry, not a result of the papers: the set of all primes has relative
lower density `1` in every reduced residue class. So `A = P` meets the hypotheses of Theorems 1.1
and 1.2, by the class `1 mod 1`, and those of Theorem 1.3 for every `δ ≤ 1`. -/
theorem lowerDensityRes_P (W b : ℕ) (hW : 0 < W) (hb : Nat.Coprime b W) :
    lowerDensityRes P b W = 1 := by
  sorry

end LeanLab.DensityGoldbach.U1506
