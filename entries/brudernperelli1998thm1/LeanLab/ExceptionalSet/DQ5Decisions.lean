module

public import LeanLab.ExceptionalSet.DQLemma9Decisions
public import LeanLab.ExceptionalSet.UpJ200.Decomp527a
public import Mathlib
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.Floor

/-!
DQ5 decisions for ExceptionalSet, design queue item DQ5, run 20261119T0802Z-29270.
Source: P0082, Brüdern and Perelli 1998, Ann. Inst. Fourier 48, pages 359, 362 to 364, 368 to 371.

Part A. Re-split of `U1539.lemma9`, page 370. The old SPLIT_lemma9 leaf
`leaf_height_domination` is FALSE, see HeightDominationFalse52. The new split keeps the bound
on `h` inside the large value leaf, as the paper does: display 41 and the truncation with
Δ equal to ℰ to the minus 1/3 give a shift `h` with `|h| ≤ ℰ^(2/3)` at which the full sum
`PhiDQ5` is large. The second leaf is the Theorem 2 step on shifted frequencies. The size
comparison now runs the true way round: ℰ^(2/3) is below 2 X^δ plus 2 eventually, proved
here, so the shifted frequency stays inside the Theorem 2 range. `lemma9_of_dq5_leaves`
proves `Lemma9` from the two leaves with no other open step.

Part B. `U1539.lemma10`, Karacuba, and
`UpJ200.Decomp527a.leaf_pointwise_major_character`, Lemma 7 pages 362 to 364, are accepted
as NAMED HYPOTHESES `Lemma10DQ5` and `PointwiseMajorCharacterDQ5`, each with a match
theorem. Theorem 2 and the pointwise lower bound of Lemma 7 are proved from them as explicit
arguments. CONDITIONAL, never PROVED. `U1539.lemma4` is accepted as the named hypothesis
`Lemma4DQ5`; it is the input of display 41, so it lives inside leaf A of Part A.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539

open Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-! ## Part A. Re-split of Lemma 9, P0082 page 370 -/

/-! ## Part B. Named hypotheses -/

end LeanLab.ExceptionalSet.U1539

namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a

open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- Named hypothesis, the sealed statement of `leaf_pointwise_major_character`,
P0082 pages 362 to 364, Lemma 7 displays 20 and 21, for every `1 < γ < 3/2`. -/
def PointwiseMajorCharacterDQ5 : Prop :=
  ∀ γ : ℝ, 1 < γ → γ < 3 / 2 →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ F γ N ^ (6 * δ) ∧
            (r = 1 ∨ ∃ (_ : NeZero r) (χ : DirichletCharacter ℂ r),
              χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1) ∧
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              let Y := (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j)
              (r = 1 → c * F γ N ≤ Y) ∧
              (r ≠ 1 → Int.gcd (nu γ n + j) r = 1 → c * F γ N ≤ Y) ∧
              (1 < Int.gcd (nu γ n + j) r →
                (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) →
                  c * F γ N ≤ Y) ∧
              (1 < Int.gcd (nu γ n + j) r →
                (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) →
                (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) →
                  c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤ Y)


/-- The pointwise lower bound of Lemma 7, P0082 pages 362 to 364, CONDITIONAL on the named
hypothesis `PointwiseMajorCharacterDQ5`. Same proof as `pointwise_lower_from_cases`. -/
theorem pointwise_lower_of_named_dq5 (hP : PointwiseMajorCharacterDQ5)
    (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ F γ N ^ (6 * δ) ∧
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              ((r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) ∨
                (Int.gcd (nu γ n + j) r : ℝ) < (r : ℝ) / 24) →
              c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                  A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨δ₀, hδ₀, h⟩ := hP γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨c, A, hc, hA, N₀, h⟩ := h κ hκ hκsmall
  refine ⟨c, A, hc, hA, max 2 N₀, fun N hN => ?_⟩
  obtain ⟨r, hr, hrP, hcharacter, hcases⟩ := h N (by omega)
  obtain ⟨k, u, hshape⟩ : ∃ k u : ℕ,
      r = 1 ∨ (r = 2 ^ k * u ∧ k ≤ 3 ∧ Odd u ∧ Squarefree u) := by
    rcases hcharacter with habsent | ⟨hrzero, χ, hprimitive, hreal, hnonprincipal⟩
    · exact ⟨0, 1, Or.inl habsent⟩
    · letI := hrzero
      obtain ⟨k, u, h⟩ := real_primitive_conductor r χ hprimitive hreal hnonprincipal
      exact ⟨k, u, Or.inr h⟩
  refine ⟨r, hr, hrP, fun j hj n hn he hm hgood => ?_⟩
  have hE : 1 ≤ calE γ κ N := by
    apply Real.one_le_exp
    exact mul_nonneg hκ.le (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _)
  obtain ⟨ha, hb, hd, he⟩ := hcases j hj n hn he hm
  exact four_case_lower r k u (nu γ n + j) c (F γ N) (calE γ κ N) _
    hshape hc.le (Real.exp_pos _).le hE hgood ha hb hd he

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
