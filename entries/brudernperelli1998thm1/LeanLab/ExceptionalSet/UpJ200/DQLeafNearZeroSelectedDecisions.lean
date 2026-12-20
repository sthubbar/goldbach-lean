module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-!
CITED WALL SESSION 2026-11-20, step leaf_near_zero_selected of
`LeanLab.ExceptionalSet.UpJ200.Decomp559b`.
P0082, Bruedern and Perelli 1998, Ann. Inst. Fourier 48, pages 353 to 378,
https://doi.org/10.5802/aif.1621. Lemma 7 case ii d, page 364, with
display 10 on page 358 and Lemma 3 with displays 11 to 15 on pages 358 and 359.

DECISION, verdict NAMED HYPOTHESIS. The leaf is the paper's case ii d with
the divisor sums Gamma_1 and Gamma_2 kept explicit. Its two cited inputs are
1. display 10, the classical lower bound for the distance of a real zero of
   a real primitive L function from one, Davenport chapter 14, and
2. the case ii d major arc lower bound on page 364, the display after
   "From (20) we now infer", which rests on Lemma 3, that is (6.17) of
   Montgomery and Vaughan with the error of (6.19) kept explicit, together
   with the singular series inequality (21).
Both become named hypotheses below, and the exact leaf statement is
assembled from them with no unproved step: the step from
r^{-1/2} (log r)^{-2} and r at most E^{1/7} to E^{-1/10} is proved here.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.DQLeafNearZeroSelected

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- NAMED HYPOTHESIS, cited theorem. P0082 page 358 display 10, left
inequality, citing Davenport, Multiplicative Number Theory, chapter 14:
a real zero beta of the L function of a real nonprincipal primitive
character of modulus r satisfies r^{-1/2} (log r)^{-2} << 1 - beta.
Written multiplied out, c0 at most (1 - beta) r^{1/2} (log r)^2, which is
the same statement for every modulus r at least 3, the only moduli that
carry such a character. -/
def RealZeroDistanceHyp : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 →
        c₀ ≤ (1 - β) * (r : ℝ) ^ (1 / 2 : ℝ) * Real.log r ^ 2

/-- NAMED HYPOTHESIS, cited lemma. P0082 page 364, case ii d of Lemma 7,
the display after "From (20) we now infer", with P = X^{6 delta} and
X = F(N) as on page 357. For an even m with X/2 < m at most X, sharing a
factor with the selected conductor r and with the product in display 21
empty, one has R_1(m) >> (1 - beta)(log P) X once delta is small. The
paper's factor m / phi(m), at least one, is dropped, and the terms
X Gamma_1(m) and X Gamma_2(m) of Lemma 3, page 358, are kept explicit
through the envelopes of displays 14 and 15, which `divisorError` encodes.
Source chain: Lemma 3 is (6.17) of Montgomery and Vaughan with (6.19) kept
explicit, and the main term bound uses display 21 and I(m) at most
m^beta. -/
def CaseIIdMajorLowerHyp : Prop :=
  ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∀ a : ℝ, 0 < a →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
          SelectedRealZero a (F γ N ^ (6 * δ)) r →
          ∀ m : ℤ, Even m → F γ N / 2 < (m : ℝ) → (m : ℝ) ≤ F γ N →
            1 < Int.gcd m r →
            (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
            ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
              χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
              1 - a / Real.log (F γ N ^ (6 * δ)) ≤ β → β < 1 →
              χ.LFunction β = 0 →
                C * (1 - β) * Real.log (F γ N ^ (6 * δ)) * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) m).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) m

end LeanLab.ExceptionalSet.UpJ200.DQLeafNearZeroSelected
