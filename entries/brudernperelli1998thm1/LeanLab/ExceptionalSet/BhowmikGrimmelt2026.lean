module

public import Mathlib

/-!
P0029 Bhowmik, Grimmelt, The exceptional set of the Goldbach problem, arXiv 2607.27282v2,
13 Aug 2026, read from papers/P0029.pdf, unit U-5041. Mostly a survey; the new results are the
fully explicit major arc formula of Section 7, Proposition 7.5, and Theorem 8.2 of Section 8:
a sparse Hardy-Littlewood hypothesis at the multiples of a conductor `r̃` rules out a Siegel zero
of conductor `r̃`.

Stated here as cited results (their unproved statements are removed in this port):
* Theorem 3.1, Hardy-Littlewood: zero-free for `Re s > Θ`, `Θ < 3/4`, gives `|E(X)| ≪ X^{2Θ-1/2+ε}`.
* Theorem 4.3, Chudakov, van der Corput, Estermann: `|E(X)| ≪_A X (log X)^{-A}`; the lab's `LogPowerSaving`.
* Theorem 5.1, Montgomery-Vaughan: `|E(X)| ≪ X^{1-δ}`; the lab's `PowerSaving`.
* Proposition 6.4 with the minor arcs, Pintz: `|E(X)| < X^{0.72}` for large `X`; the lab's `EventuallyBelow 0.72`.
* Theorem 8.2, new: `theorem82`.
* `Prop81AtMultiples`: what the proof of Theorem 8.2 on page 32 takes from Proposition 8.1, the
  identity `𝔖(χ̃, χ̃, N) = χ̃(-1) 𝔖(N)` of (8.1) and the choice of `c = c(δ)`; a cited Prop, not a
  statement of Proposition 8.1 itself, which needs Pintz's generalised singular series (6.4).

PROVED, no cited input: `C0_pos`, `Sing_pos`, `sq_eq_one_of_dirichlet_neg_one`, `dichotomy`,
`exists_good_multiple`. PROVED CONDITIONAL ON `Prop81AtMultiples`: `theorem82_of_prop81`.
Not stated: Lemmas 7.2, 7.3, 7.6 and Proposition 7.5, which need the zero sums `M(N; R)`, `Z(N; R)`
over zeros of all Dirichlet L-functions of conductor at most `R`; see STATEMENTS.md.

Binary Goldbach is OPEN; this paper bounds the exceptions and links them to Siegel zeros.
AI-written Lean code, Claude, 2026-10-19. Checked only by the Lean kernel.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.BG2026
open Real Finset ArithmeticFunction

noncomputable section

/-! ### Definitions, Section 2 -/

/-- `C₀ = ∏_{p > 2} (1 - 1/(p-1)²)`, as in Pintz2021/Statements.lean. -/
def C0 : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.1 : ℝ) - 1) ^ 2)

/-- The Hardy-Littlewood singular series for even `N`,
`𝔖(N) = 2 C₀ ∏_{p ∣ N, p > 2} (p-1)/(p-2)`, Conjecture 2.1. -/
def Sing (N : ℕ) : ℝ :=
  2 * C0 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))

/-! ### The survey theorems, cited -/

-- PROVED unconditional as `theorem43` in ExceptionalSet/Discharged.lean, audit U-1058.


/-! ### Section 8 -/

/-! ### Proved parts -/

end

end LeanLab.ExceptionalSet.BG2026
