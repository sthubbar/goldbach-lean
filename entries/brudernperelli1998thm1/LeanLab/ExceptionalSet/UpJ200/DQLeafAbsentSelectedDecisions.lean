module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-!
Cited wall decision for `Decomp559b.leaf_absent_selected`, run CLOUD-cited-leaf_absent_selected.
Source P0082: J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998) 353-378, doi 10.5802/aif.1621, copy `papers/P0082.pdf`.
Read from the page images: page 358 displays 9, 11 and Lemma 2, page 362 Lemma 7 case i.

VERDICT: NAMED HYPOTHESIS. The leaf is case i of the proof of Lemma 7, page 362: when the
exceptional character does not exist, Lemma 2 page 358 gives
`R₁(m) = m 𝔖(m) + O(m φ(m)⁻¹ X exp(-c₁ log X / log P))` for `m ≤ X`, and `𝔖(m) ≫ m/φ(m)` for
even `m`, so `R₁(ν̃_n) ≫ X`. Lemma 2 is cited by the paper itself as "Combine (6.17) and (7.1)
of Montgomery and Vaughan", P0015, Acta Arith. 27 (1975). It is accepted here as the named
hypothesis `Lemma2NoExcBP`. The elementary lower bound for the singular series, stated without
proof on page 362, is the second named hypothesis `SingularSeriesEvenLowerBP`.

`leaf_absent_selected_of_lemma2` proves the exact statement of the leaf from the two named
hypotheses, fully proved. CONDITIONAL ON `Lemma2NoExcBP` and `SingularSeriesEvenLowerBP`.

Choices that make the hypotheses weaker than the paper, so they stay true if the paper is:
* the threshold `X₀` may depend on the zero free constant `a` and on `δ`; the paper's O is
  absolute. The constants `c₁` and `K` depend on `a` only, as the paper needs.
* "the exceptional character does not exist" is read for an arbitrary zero free constant
  `a > 0` and only real zeros `σ < 1` of primitive characters of modulus at most `P`, exactly
  as `SelectedRealZero a P 1` encodes it. Complex zeros are excluded by the classical region,
  Davenport chapter 14, so this is the paper's condition (9) with constant `min a c`.
* `P = X^{6δ}` with `0 < δ < 1/100`, the paper's range on page 357.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- The singular series of P0082 page 358 display 11,
`𝔖(m) = ∏_{p ∤ m} (1 - (p-1)⁻²) ∏_{p ∣ m} (1 + (p-1)⁻¹)`, as one product over all primes.
For odd `m` the factor at `p = 2` is zero. -/
noncomputable def singularSeries (m : ℕ) : ℝ :=
  ∏' p : Nat.Primes,
    (if (p : ℕ) ∣ m then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- P0082 page 358 display 9 in the absent case: no primitive character of modulus at most
`P` has a real zero `σ` with `1 - a / log P ≤ σ < 1`. This is the first alternative of
`Decomp559b.SelectedRealZero` with its conductor `r = 1` dropped. -/
def NoExceptionalReal (a P : ℝ) : Prop :=
  ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
    1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
      ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0

end LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected
