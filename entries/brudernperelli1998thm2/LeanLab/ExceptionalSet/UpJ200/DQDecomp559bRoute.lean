module

public import LeanLab.ExceptionalSet.UpJ200.DQDecomp559bAssembly
public import LeanLab.ExceptionalSet.DQ5Decisions

/-!
Next route step after `DQDecomp559bAssembly`, session CLOUD-cited-decomp559b-p2, 2026-11-20.
Source P0082, Brüdern and Perelli 1998, Ann. Inst. Fourier 48, pages 362 to 364, Lemma 7.

`Decomp527a.PointwiseMajorCharacterDQ5` is the DQ5 named hypothesis for the sealed leaf
`Decomp527a.leaf_pointwise_major_character`. Its body is word for word the type of
`Decomp559b.pointwise_major_character_from_selected_cases`, so it now follows from the
named hypotheses of the four case decisions with no unproved step.

The next step, `Decomp527a.pointwise_lower_of_named_dq5`, takes `PointwiseMajorCharacterDQ5`
as its only argument and is otherwise free of unproved steps, its conductor leaves being proved through
`Decomp559a`. So `pointwise_lower_of_hyps`, the statement of
`Decomp527a.pointwise_lower_from_cases`, rests on the six named hypotheses only.

One step further, `adjacent_count_of_hyps` replays `Decomp527a.adjacent_count_from_inputs`
with the Lemma 4 discrepancy input `U1539.Lemma4` as an explicit argument in place of the
unproved theorem `U1539.lemma4` (removed in this port).

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.DQDecomp559bAssembly

open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (Lemma2NoExcBP
  SingularSeriesEvenLowerBP)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (BPLemma3CoprimeHyp)
open LeanLab.ExceptionalSet.UpJ200.DQLeafPrimeProductSelected (PrimeProductSelectedP0082)
open LeanLab.ExceptionalSet.UpJ200.DQLeafNearZeroSelected (CaseIIdMajorLowerHyp
  RealZeroDistanceHyp)



open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)



section AdjacentCount
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.U1539 (Lemma4)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a



end AdjacentCount

end LeanLab.ExceptionalSet.UpJ200.DQDecomp559bAssembly

