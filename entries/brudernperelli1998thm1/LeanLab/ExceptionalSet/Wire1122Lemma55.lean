module

public import LeanLab.ExceptionalSet.Integrate1122
public import LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma2MVWalls
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55KSum
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Pi12

/-!
# Wiring: P0015 Lemma 5.5 proved, P0082 Theorem 1 on four named inputs

Burst burst-20261122, Claude cloud session S74, branch claude/ExceptionalSet-wire_lemma55,
stacked on claude/ExceptionalSet-lem55_termwise, -lem55_ksum and -lem55_pi12.

P0015, Montgomery and Vaughan 1975, Lemma 5.5, display 5.4 page 360, the leaf `rem66_lemma55`,
is now PROVED from the four steps of its proof on pages 360 and 361, each proved:
`lem55_termwise_split`, `Lemma2MVKSum.lem55_ksum_proved`, `lem55_pi12_proof` and
`lem55_prod_combine`, through the existing assembly `lemma55_of_leaves`.

Hence `Integrate1122WallsMV.theorem1_of_mv_walls` loses its input `rem66_lemma55`: P0082
Theorem 1 page 354 is PROVED CONDITIONAL ON four printed results, `KarLemma1`, `KarLemma2`,
P0015 Lemma 4.3 `mv_gallagher_lemma43` and P0082 Lemma 3 `BPLemma3Hyp`. Compared with
`Integrate1122Walls4.theorem1_of_four_walls`, P0082 Lemma 2 is replaced by the single
Gallagher input of Montgomery and Vaughan.

No new definition, no statement changed. AI wrote the Lean code. Binary Goldbach is
open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Wire1122Lemma55

open LeanLab.ExceptionalSet.BrudernPerelli1998 (Theorem1)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (rem66_lemma55_statement lemma55_of_leaves lem55_termwise_split lem55_pi12_proof lem55_prod_combine)

/-- P0015 Lemma 5.5, display 5.4 page 360, the exact type of the leaf `rem66_lemma55`, PROVED
from the four proved steps of its proof on pages 360 and 361. -/
theorem rem66_lemma55_proved : rem66_lemma55_statement :=
  lemma55_of_leaves lem55_termwise_split
    LeanLab.ExceptionalSet.UpJ200.Lemma2MVKSum.lem55_ksum_proved
    lem55_pi12_proof lem55_prod_combine

end LeanLab.ExceptionalSet.Wire1122Lemma55
