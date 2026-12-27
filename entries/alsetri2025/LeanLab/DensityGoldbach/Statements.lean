module

public import Mathlib

/-!
Definitions for density versions of the Goldbach problems, used by the Alsetri 2025 entry.
Sources: X. Shao 2012, arXiv 1206.6139, A density version of the Vinogradov three primes theorem,
Theorem 1.3, Proposition 1.4 and Corollary 1.5; A. Alsetri and X. Shao 2024, arXiv 2405.18576,
Theorem 1.2.
AI-written Lean code, Claude, 2026-10-16, run 20261016T2303Z-22954, unit U-0081.
Checked by the Lean kernel. Binary Goldbach is open.

This copy keeps the definitions the entry uses. The lab file also states several theorems without
proof; those statements and the definitions only they use were removed, see PORTING.md.
-/

@[expose] public section

open Finset Filter
open scoped Classical

noncomputable section
namespace LeanLab.DensityGoldbach

/-- The primes as a set. -/
def P : Set ℕ := {p | p.Prime}

/-- Relative lower density of `A` in the reduced residue class `b mod W`. -/
def lowerDensityRes (A : Set ℕ) (b W : ℕ) : ℝ :=
  liminf (fun N : ℕ =>
    (#{n ∈ Icc 1 N | n ∈ A ∧ n.Prime ∧ n % W = b % W} : ℝ) /
      #{n ∈ Icc 1 N | n.Prime ∧ n % W = b % W}) atTop

/-- `n` is a sum of one element from each of `A₁, A₂, A₃`. -/
def IsSum3 (A₁ A₂ A₃ : Set ℕ) (n : ℕ) : Prop := ∃ a ∈ A₁, ∃ b ∈ A₂, ∃ c ∈ A₃, a + b + c = n

/-- Every sufficiently large odd integer is in `A₁ + A₂ + A₃`. -/
def LargeOddIn (A₁ A₂ A₃ : Set ℕ) : Prop := ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Odd n → IsSum3 A₁ A₂ A₃ n

/-- Shao 2012, Theorem 1.3, local version: for every `δ > 0` there is `W = W(δ)` such that the
mod 3 density conditions (1) and the mod `W` local condition (2) give large odd `N`. -/
def Shao13 : Prop := ∀ δ : ℝ, 0 < δ → ∃ W : ℕ, 0 < W ∧ ∀ A : Set ℕ, A ⊆ P →
  3 / 2 + δ ≤ 2 * lowerDensityRes A 1 3 + lowerDensityRes A 2 3 →
  3 / 2 + δ ≤ 2 * lowerDensityRes A 2 3 + lowerDensityRes A 1 3 →
  (∀ b, b < W → Nat.Coprime b W → δ ≤ lowerDensityRes A b W) → LargeOddIn A A A

/-- The reduced residues mod `m`. -/
def unitsMod (m : ℕ) [NeZero m] : Finset (ZMod m) := univ.filter IsUnit

/-- Shao 2012, Proposition 1.4: `m` odd squarefree, `f` from the reduced residues to `[0,1]` with
average above `5/8`; every `x` is `a₁ + a₂ + a₃` with reduced `aᵢ`, `f a₁ f a₂ f a₃ > 0` and
`f a₁ + f a₂ + f a₃ > 3/2`. -/
def Prop14 (m : ℕ) [NeZero m] : Prop := ∀ f : ZMod m → ℝ,
  (∀ a, 0 ≤ f a ∧ f a ≤ 1) → 5 / 8 * (m.totient : ℝ) < ∑ a ∈ unitsMod m, f a →
  ∀ x : ZMod m, ∃ a₁ ∈ unitsMod m, ∃ a₂ ∈ unitsMod m, ∃ a₃ ∈ unitsMod m,
    x = a₁ + a₂ + a₃ ∧ 0 < f a₁ * f a₂ * f a₃ ∧ 3 / 2 < f a₁ + f a₂ + f a₃

/-- Shao 2012, Corollary 1.5: `A ⊆ Z_m^*` with `|A| > 5/8 φ(m)` has `A + A + A = Z_m`. -/
def Cor15 (m : ℕ) [NeZero m] : Prop := ∀ A : Finset (ZMod m), A ⊆ unitsMod m →
  5 / 8 * (m.totient : ℝ) < #A → ∀ x : ZMod m, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = x

/-- Alsetri-Shao 2024, Theorem 1.2: if every reduced residue class density is at least some
`η > 1/2`, almost all even `N` are `p₁ + p₂` with `p₁, p₂ ∈ A`: the exceptional even
`n ≤ X` are `o(X)`. -/
def AlsetriShao12 : Prop := ∀ A : Set ℕ, A ⊆ P → ∀ η : ℝ, 1 / 2 < η →
  (∀ W b : ℕ, 0 < W → Nat.Coprime b W → η ≤ lowerDensityRes A b W) →
  Tendsto (fun X : ℕ =>
    (#{n ∈ Icc 1 X | Even n ∧ ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n} : ℝ) / X) atTop (nhds 0)

end LeanLab.DensityGoldbach
