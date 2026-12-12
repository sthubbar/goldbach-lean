module

public import LeanLab.Vendor.GoldbachRH.Assembly

/-!
# Goldbach numbers in intervals shorter than `log² x`: shared definitions

The vendored development `LeanLab.Vendor.GoldbachRH` (A. Vynohradov, with the `𝒯` row of
Proposition 13 by A. Bhojanapalli and the first moment cover by He Li) proves the interval
`(x, x + log² x]` by fixing `δ = log² x / x`. Here the same quantities are written for a general
relative length `δ`, with `L = log x` and `V = 3 √L` kept.

* `RTg δ L`, `Tbg δ L`, `Ebg δ L`, `Bbg δ L`: the rows of Table 1 with `δ` free. At
  `δ = dl L` they are the vendored `RT L`, `Tb L`, `Eb L`, `Bb L`.
* `TRowG`: the `𝒯` row for every `δ` with `2 / x ≤ δ ≤ log² x / x`.
-/

@[expose] public section


open Real MeasureTheory Set
open scoped ENNReal

namespace LeanLab.Routes.GoldbachSub

open GoldbachRH

/-- The remainder row `R_T` with `δ` free. -/
noncomputable def RTg (δ L : ℝ) : ℝ :=
  δ * (L ^ 2 + 3 * L) + (δ * (8 / 3 * L ^ 3 + 33 * L ^ 2 + 136 * L + 250) + 0.1 * δ)
    + 0.06 * δ * (1 + δ) * (1 / 4 + sg L ^ 2)
    + 2.02 * δ * (exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
        + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2)
    + 0.5 * δ * (1 + δ) * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2)

/-- The `𝒯` row with `δ` free: `(log (1/δ) - log π + a₁)² + (1 + π²/12) + T_pr + R_T`. -/
noncomputable def Tbg (δ L : ℝ) : ℝ :=
  (-log δ - log π + a1) ^ 2 + (1 + π ^ 2 / 12) + Tpr L + RTg δ L

/-- The prime power row `ℰ` with `δ` free. -/
noncomputable def Ebg (δ L : ℝ) : ℝ :=
  (L + Vp L + 1) / log 2 * (1 + δ) * log 4 * ((uL L + 2) * exp (-uL L / 2)
    + uL L / log 2 * (uL L / 2 + 0.75) * exp (-(2 * uL L) / 3) + 3 * exp (-uL L))

/-- The trivial zero row with `δ` free. -/
noncomputable def Bbg (δ L : ℝ) : ℝ := 0.8 * δ * exp (-5 * uL L)

/-- The `𝒯` row for a general relative length `δ` between `2 / x` and `log² x / x`. -/
def TRowG : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 3.9e18 ≤ x → ∀ δ : ℝ, 2 / x ≤ δ → δ ≤ dl (log x) →
    Tsum δ (Vp (log x)) ≤ ENNReal.ofReal (δ * Tbg δ (log x))

end LeanLab.Routes.GoldbachSub
