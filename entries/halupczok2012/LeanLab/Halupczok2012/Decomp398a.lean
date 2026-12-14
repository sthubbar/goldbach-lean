module

public import LeanLab.Halupczok2012.Fourier398

/-!
Supply decomposition for the maximum supplement of Halupczok Theorem 7.
Source: Halupczok journal page 343, display 4.1 and its last paragraph.
The analytic input is reduced through U1496PP to Perelli Pintz 1993.
The latter proof is on pages 43 to 46, displays 1, 4 and 5.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Decomp398a

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF. Perelli Pintz pages 43 to 44, display 1, Fourier extraction before squaring.
The two integrals use complementary measurable arc sets in a unit interval.
This finite identity contains no prime distribution estimate. -/
theorem fourier_partition (ε A N Y : ℝ) (hN : 1 ≤ N) (hY : 0 ≤ Y) (hYN : Y ≤ N) (m : ℕ) :
    (ppR m N Y : ℂ) = arcCoeff N Y m (majorArcs N Y ε A) +
      arcCoeff N Y m (arcBase Y ε \ majorArcs N Y ε A) :=
  Fourier398.partition ε A N Y hYN m

end LeanLab.Halupczok2012.Decomp398a
