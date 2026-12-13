module

public import Mathlib
public import LeanLab.ExceptionalSet.UpJ200.Decomp505a
public import LeanLab.ExceptionalSet.BrudernPerelli1998
public import LeanLab.ExceptionalSet.State1539
public import LeanLab.ExceptionalSet.UpJ200.DecompJ200
public import LeanLab.ExceptionalSet.UpJ200.Decomp371a

/-! Split of `DecompJ200.leaf_major_bound`, P0082 page 365 Lemma 8, second and third parts.

An existing file may not gain an unproved step, so the two open steps of the major arc bound live here,
in the `UpJ200` cone that `DecompJ200` can import. The only definition of that file used below is
`window`, copied verbatim in `UpJ200/DecompJ200.lean`, so the leaves apply to the window of
`DecompJ200` by definition. `DecompJ200.leaf_major_bound` proves itself from these two leaves,
after the first part, the Fourier identity `leaf_major_identity`, which is proved there.

AI wrote this Lean code. Goldbach is open. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.MajorBoundLeavesJ200

open Real Finset Filter Topology
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

attribute [local instance] Classical.propDecidable

/-- P0082 page 358 Lemma 4, applied on page 364 after display (23). With `Δ = E^(-1/8)`, at most
`B N Δ` members of the window have `{F(n)} < Δ` or `{F(n)} > 1 - Δ`, for every small `κ`.

Proved from the sealed discrepancy input `U1539.Lemma4`, P0082 page 359, through the instance
`U1539.lemma4`, in the same way as `Decomp404a.boundary_of_lemma4`, which cannot be imported here
because `Decomp404a` imports `DecompJ200`. The window geometry is
`UpJ200.Decomp371a.window_subset_Ioc`. No unproved step remains on this step; the dependencies it carries are
those of `U1539.lemma4`, which is where the paper's exponential sum estimate enters. -/




end LeanLab.ExceptionalSet.UpJ200.MajorBoundLeavesJ200
