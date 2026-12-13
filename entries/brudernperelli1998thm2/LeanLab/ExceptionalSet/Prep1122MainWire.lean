module

public import LeanLab.ExceptionalSet.Prep1121Lemma9Wire
public import LeanLab.ExceptionalSet.DecompJ200
public import LeanLab.ExceptionalSet.UpJ200.DQDecomp559bRoute
public import LeanLab.ExceptionalSet.Prep1121SingSeries
public import LeanLab.ExceptionalSet.RealZeroLower672

/-!
P0082, Brudern and Perelli 1998, pages 354 and 362 to 370.
Main result wiring with the named citation walls as explicit hypotheses.
The sealed declarations are unchanged. The moment proofs below replay the
existing proofs with their unproved inputs replaced by explicit arguments.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Prep1122MainWire

open Real Finset Filter MeasureTheory
open scoped Topology
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F Solvable Theorem1)
open LeanLab.ExceptionalSet.U1539 (nu nuOdd calE R1 majorArcs Lemma4 Lemma9 Lemma10)

section Boundary
open LeanLab.ExceptionalSet.UpJ200.Decomp509a


end Boundary

section ShiftedMoment
open LeanLab.ExceptionalSet.UpJ200.Decomp539a


end ShiftedMoment

section OddMoment
open LeanLab.ExceptionalSet.UpJ200.Decomp509a
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)



end OddMoment

section Coefficient
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp505a



end Coefficient

section Arcs
open LeanLab.ExceptionalSet.DecompJ200




end Arcs



end LeanLab.ExceptionalSet.Prep1122MainWire
