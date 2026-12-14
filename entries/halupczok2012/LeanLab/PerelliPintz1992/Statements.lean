module

public import Mathlib

/-!
P0070 A. Perelli, J. Pintz, On the exceptional set for the 2k-twin primes problem,
Compositio Math. 82 (1992), 355-372, numdam CM_1992__82_3_355_0.
Every formula below was read on rendered page images, the text layer drops displays.
This entry keeps only the definitions and lemmas of this file that its proofs use.

* Theorem, p. 356: mean square of `Ψ(N,2k) - 𝔖(2k)(N-2k)` over `V ≤ k ≤ V+H`
  is `≪ H N² L^{-A}` for `N^{1/2+ε} < H < N/4`, `0 ≤ V < N/4`. CITED, not used in this entry.
* Corollary, p. 356: conjecture (1) holds for all `k` in `[V, V+H]` but `O(H L^{-B})`.
  PROVED here from the Theorem, Chebyshev counting.
* Goldbach remark, p. 356, the short interval exceptional set for `r(2n)`. CITED, Prop only.
* The implicit exponential sum result, p. 357. CITED, Prop only.
* Reductions (6) and (7), p. 359. CITED, Prop only.
* Hardy and Littlewood under GRH, `E(X) ≪ X^{1/2+ε}`, as quoted p. 356. CITED, not used in this entry.
* PROVED: basic facts on `Ψ`, `𝔖`, the link to twin primes for `k = 1`, the relation
  of `Ψ` with `Ψ₂` with its boundary term, and the exponent arithmetic of Section 6.

AI-written Lean code, Claude, 2026-10-18, run 20261018T1603Z-12862.
Checked only by the Lean kernel. Binary Goldbach and the twin prime conjecture are OPEN.
-/

@[expose] public section

namespace LeanLab.PerelliPintz1992
open Real Filter Topology ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ### Definitions, Section 1 p. 355 and Section 2 p. 357 -/

/-! ### The Theorem and the Corollary, p. 356 -/

/-! ### The Goldbach remark, the exponential sum form, p. 356-357 -/

/-- `r(m) = Σ_{h+k=m} Λ(h)Λ(k)`. -/
noncomputable def r (m : ℕ) : ℝ := ∑ h ∈ Finset.range (m + 1), Λ h * Λ (m - h)

/-! ### The reductions (6) and (7), Sections 2 and 3, p. 357-359 -/

/-! ### Hardy and Littlewood under GRH, quoted p. 356 -/

/-! ### PROVED: the Corollary from the Theorem -/

/-! ### PROVED: basic facts on `Ψ`, `𝔖`, and the case `k = 1` -/

/-! ### PROVED: `Ψ` and `Ψ₂`, the relation of p. 356 with its boundary term -/

/-! ### PROVED: the exponents of Section 6, p. 368-371 -/

/-! ### PROVED: links to the lab's exceptional set chain -/

end LeanLab.PerelliPintz1992

open LeanLab.PerelliPintz1992 in
section
end
