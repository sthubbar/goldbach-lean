module

public import Mathlib

/-!
The ThetaWindow bridge applied to one published θ bound. P. Dusart, Estimates of some functions
over primes without R.H., arXiv 1002.0442v1, Theorem 5.2, page 4, table entry k = 2,
η₂ = 0.01, x₂ = 7713133853: |θ(x) - x| < 0.01 x / ln² x for x ≥ 7713133853. Read in Claude in
Chrome by run 20261018T2303Z-8776, from the PDF's content streams and then on the rendered page 4
in Chrome's PDF viewer: MATCH. The paper's bound is strict; the Prop uses ≤, which is weaker.
Cited as a Prop.
AI-written Lean code, Claude. Checked only by the Lean kernel.
-/

@[expose] public section


open Real

namespace LeanLab.Common.ThetaWindow

/-- Dusart 2010, Theorem 5.2, k = 2, η = 0.01, x ≥ 7713133853. Cited. -/
def DusartThm52k2 : Prop :=
  ∀ t : ℝ, 7713133853 ≤ t → |Chebyshev.theta t - t| ≤ 0.01 * t / Real.log t ^ 2

end LeanLab.Common.ThetaWindow
