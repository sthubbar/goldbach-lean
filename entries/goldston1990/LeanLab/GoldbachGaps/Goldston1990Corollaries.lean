module

public import LeanLab.GoldbachGaps.DecompJ610

/-!
# Corollaries 1 and 2 of Goldston 1990

Both are proved for K at most N over log cubed N. The paper says on page 292 that this limit can
be dropped, and that is not done here. No K that satisfies the condition on J is exhibited in Lean.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990


/-- Corollary 1, display 7, for K at most N over log cubed N, a limit that page 292 of the paper
says can be dropped. No K that satisfies the condition on J is exhibited. -/
theorem corollary1_proved : Corollary1 :=
  LeanLab.GoldbachGaps.Feed1122Cor1.leaf_corollary1_of_leaves

/-- Corollary 2, display 8, for K at most N over log cubed N, a limit that page 292 of the paper
says can be dropped. No K that satisfies the condition on J is exhibited. -/
theorem corollary2_proved : Corollary2 :=
  LeanLab.GoldbachGaps.DecompJ610.leaf_assembly_corollary2

end LeanLab.GoldbachGaps.Goldston1990
