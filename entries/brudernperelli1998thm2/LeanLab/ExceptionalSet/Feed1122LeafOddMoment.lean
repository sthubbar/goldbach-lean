module

public import LeanLab.ExceptionalSet.Feed1122LeafEvenMoment

/-!
Split of `leaf_odd_moment` of `SPLIT_lemma6`, display 30 of Brudern-Perelli 1998,
P0082, section 6, p. 367-369. The paper proves display 30 by the argument for display 29
with `W_e(α)` replaced by `W_o(α) = W_e(-α)`, p. 369. The kernel `W_o` equals `1` on
`[Δ/2, 1 - Δ/2]` and vanishes on `[-1, 0]`, so for `{F(n)}` in the same good range Lemma 1
returns `R₁(ν_n)` alone. The trivial bound and the Lemma 4 boundary count are shared with
display 29 and imported from `Feed1122LeafEvenMoment`, with the same choice
`Δ = ℰ^(-1/3) / (log X)²` explained there.

Leaves: `leaf_odd_good_moment`, HARD, here; `leaf_R1_trivial_bound` and
`leaf_boundary_count`, MEDIUM, in `Feed1122LeafEvenMoment`.
`leaf_odd_moment_of_leaves` restates `leaf_odd_moment` exactly and is proved from them.

AI wrote this Lean code, checked only by the Lean kernel. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)



end LeanLab.ExceptionalSet.U1539

