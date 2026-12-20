module

public import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129

/-!
The Deuring Heilbronn wall of Gallagher 1970, page 336 displays 26 and 27, split
along the steps the source actually prints.
Source: Gallagher, A large sieve density estimate near σ = 1,
Invent. Math. 11 (1970) 329 to 339, pages 336 and 337, as quoted by
Montgomery and Vaughan 1975, P0015, page 357.

What the source prints, read on the page images of pages 336 and 337.
* Display 26 and its simplicity clause are cited to Davenport,
  Multiplicative number theory, sections 13 and 14. No proof is printed.
* Display 27 is cited to reference 9, Knapowski, On Linnik's theorem concerning
  exceptional L-zeros, Publ. Math. Debrecen 9 (1962) 168 to 178. No proof is
  printed. So this unit is CITED-LEFT for the analytic core.
* One step IS printed, page 337 lines 1 to 5: "The proof of (27) in [9] applies
  only to all L-functions to a given modulus. However, if χ₁ and χ₂ are
  different primitive characters to moduli q₁ and q₂, then we may apply the
  result of [9] to L(s, χ₀ χ₁) and L(s, χ₀ χ₂), where χ₀ is the principal
  character to modulus q₁ q₂, and get (27) with c₁ and c₂ halved."

Contents.
* `simple_exceptional_zero1129`, PROVED: the simplicity clause of display 26,
  from the lab's Page theorem `page_one_zero_nonprincipal`.
* `leaf_knapowski_single_modulus1129`, LEAF HARD: display 27 for all characters
  to one given modulus, the result of reference 9 as Gallagher uses it.
* `deuring_heilbronn_of_knapowski1129`, PROVED, CONDITIONAL ON the single
  modulus statement: Gallagher's printed reduction, page 337 lines 1 to 5,
  with the constants halved, together with the simplicity clause. Its conclusion
  is `type_of%` of the parent LEAF, so the pieces are shown sufficient.
* `deuring_heilbronn_gallagher27_1129`: the parent statement from the one LEAF.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
end LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.Task672
open Real
end LeanLab.ExceptionalSet.Task672

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129
open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129
open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129
open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129
open Real DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129
open Real DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
open Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
end LeanLab.Linnik1951.Task519

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
open Complex
open Real MeasureTheory FourierTransform LeanLab.ExceptionalSet.TriangleKernel264
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
open Complex
open Real MeasureTheory FourierTransform LeanLab.ExceptionalSet.TriangleKernel264
open Real MeasureTheory Set LeanLab.ExceptionalSet.TriangleKernel264
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.Ricci1937
open Real Finset
end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
end LeanLab.Ricci1937

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
variable {q : ℕ} [NeZero q]
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951
end LeanLab.Linnik1951

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open scoped ComplexOrder
open scoped Classical
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951
open MeasureTheory Set Complex
end LeanLab.Linnik1951

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped Classical
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped Classical
end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129

open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129 (leaf_deuring_heilbronn_gallagher27_1129_statement)

/-- Gallagher 1970 page 336, the sentence after display 26: "the exceptional zero
is real, simple and unique", cited there to Davenport sections 13 and 14.
This is the simplicity clause: a real zero `β` of a nonprincipal `L` function of
modulus at most `T` in the region `σ > 1 - b / log T` has multiplicity one.
PROVED from the lab's Page theorem `page_one_zero_nonprincipal`, which bounds the
number of zeros in that box, counted with multiplicity, by one.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem simple_exceptional_zero1129 : ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ ≠ 1 → 1 - b / Real.log T ≤ β → β < 1 →
      χ.LFunction (β : ℂ) = 0 → mult χ (β : ℂ) = 1 := by
  obtain ⟨b, hb, hpage⟩ := page_one_zero_nonprincipal
  refine ⟨b, hb, ?_⟩
  intro T hT r hr0 χ β hr hχ hβ hβ1 hzero
  have := hr0
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have h1 := hpage T hT r χ hχ hr {(β : ℂ)} (by
    intro ρ hρ
    rw [mem_singleton] at hρ
    subst hρ
    refine ⟨hzero, ?_, ?_⟩
    · simpa using hβ
    · simp only [Complex.ofReal_im, abs_zero]
      linarith)
  rw [sum_singleton] at h1
  have hne : (β : ℂ) ≠ 1 := by
    intro h
    have : β = 1 := by exact_mod_cast h
    linarith
  exact le_antisymm h1 (asm_one_le_mult χ hzero hne)

/-!
Notes on the LEAF below. All characters, primitive or not, belong to one modulus
`m ≤ T`; `χ` is nonprincipal with the real zero `β = 1 - δ > 1 - c₁ / log T`, and
`ρ ≠ 1` is any zero of any `L(s, ψ)`, `ψ` to the same modulus, other than the zero
`β` of `L(s, χ)` itself. Imprimitive characters are needed because Gallagher
applies the result to `L(s, χ₀ χ₁)` with `χ₀` principal. The point `ρ = 1` is
excluded because the principal `L` function has a pole there and Mathlib assigns
it a junk value. No copy of reference 9 is in `papers/`; the display is recorded
from the page image of Gallagher page 336.
-/

/-- The statement of the lab lemma `leaf_knapowski_single_modulus1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Gallagher 1970 page 336 display 27 for a single modulus, which is the
result of reference 9, Knapowski, Publ. Math. Debrecen 9 (1962) 168 to 178, in
the form Gallagher uses on page 337 lines 1 to 2: "The proof of (27) in [9]
applies only to all L-functions to a given modulus". Class HARD.
Display 27: if `1 - δ` is a real zero of an `L` function with `δ log T` small,
then the region `σ > 1 - (c₂ / log T) log (e c₁ / (δ log T))`, `|t| ≤ T`,
contains no other zero of any `L` function to the same modulus `m ≤ T`.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_single_modulus1129_statement : Prop :=
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      (m : ℝ) ≤ T → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        ∀ ρ : ℂ, ρ ≠ 1 → ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
          ¬ (ψ = χ ∧ ρ = (β : ℂ)) →
          ρ.re ≤ 1 - c₂ / Real.log T *
            Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T))

/-- Gallagher 1970 page 337 lines 1 to 5, the printed reduction of display 27
from several moduli to one: "if χ₁ and χ₂ are different primitive characters to
moduli q₁ and q₂, then we may apply the result of [9] to L(s, χ₀ χ₁) and
L(s, χ₀ χ₂), where χ₀ is the principal character to modulus q₁ q₂, and get (27)
with c₁ and c₂ halved", together with the simplicity clause of display 26.
The modulus `r q` is at most `T ^ 2` and `log (T ^ 2) = 2 log T`, which is the
halving. The induced `L` function is the primitive one times a finite Euler
product, Mathlib's `LFunction_changeLevel`, so it keeps the zeros; two primitive
characters inducing the same character have the same conductor,
Mathlib's `conductor_changeLevel`, so the excluded pair is the same.
CONDITIONAL ON `hK`, the single modulus statement of reference 9.
The conclusion is the parent LEAF `leaf_deuring_heilbronn_gallagher27_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem deuring_heilbronn_of_knapowski1129
    (hK : leaf_knapowski_single_modulus1129_statement) :
    leaf_deuring_heilbronn_gallagher27_1129_statement := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hK⟩ := hK
  obtain ⟨b, hb, hsimple⟩ := simple_exceptional_zero1129
  have hc₁ : 0 < min (k₁ / 2) b := lt_min (by positivity) hb
  refine ⟨min (k₁ / 2) b, k₂ / 2, hc₁, by positivity, ?_⟩
  intro T hT r hr0 χ β hr hprim hχ hβ hβ1 hzero
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hβb : 1 - b / Real.log T ≤ β := by
    have : min (k₁ / 2) b / Real.log T ≤ b / Real.log T :=
      div_le_div_of_nonneg_right (min_le_right _ _) hlT.le
    linarith
  refine ⟨hsimple T hT r hr0 χ β hr hχ hβb hβ1 hzero, ?_⟩
  intro q hq0 ψ hq hψprim ρ hρ0 hρT hexc
  have := hr0
  have := hq0
  have : NeZero (r * q) := ⟨mul_ne_zero (NeZero.ne r) (NeZero.ne q)⟩
  -- the excluded pair is the same after inducing to modulus `r q`
  have hexc' : ¬ (changeLevel (dvd_mul_left q r) ψ = changeLevel (dvd_mul_right r q) χ ∧
      ρ = (β : ℂ)) := by
    rintro ⟨h, hρβ⟩
    have hc : q = r := by
      have h2 := congrArg conductor h
      rw [conductor_changeLevel, conductor_changeLevel] at h2
      have h3 : conductor ψ = q := hψprim
      have h4 : conductor χ = r := hprim
      omega
    subst hc
    exact hexc ⟨rfl, heq_of_eq (changeLevel_injective _ h), hρβ⟩
  -- `ρ = 1` is not a zero
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    by_cases hψ : ψ = 1
    · subst hψ
      have hq1 : q = 1 := by
        have h := hψprim
        rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h
        exact h.symm
      subst hq1
      rw [DirichletCharacter.LFunction_modOne_eq] at hρ0
      exact riemannZeta_one_ne_zero hρ0
    · exact ψ.LFunction_ne_zero_of_one_le_re (Or.inl hψ) (by simp) hρ0
  have hχ' : changeLevel (dvd_mul_right r q) χ ≠ 1 :=
    fun h => hχ ((changeLevel_eq_one_iff _).mp h)
  have hz1 : (changeLevel (dvd_mul_right r q) χ).LFunction (β : ℂ) = 0 := by
    rw [LFunction_changeLevel _ χ (Or.inl hχ), hzero, zero_mul]
  have hz2 : (changeLevel (dvd_mul_left q r) ψ).LFunction ρ = 0 := by
    rw [LFunction_changeLevel _ ψ (Or.inr hρ1), hρ0, zero_mul]
  have hT2 : (2 : ℝ) ≤ T ^ 2 := by nlinarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hr0' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq0' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm : ((r * q : ℕ) : ℝ) ≤ T ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hr hq hq0' (by linarith : (0 : ℝ) ≤ T)]
  have hlog2 : Real.log (T ^ 2) = 2 * Real.log T := by
    rw [Real.log_pow]
    norm_num
  have hδ : 0 < 1 - β := by linarith
  have hβk : 1 - k₁ / Real.log (T ^ 2) < β := by
    rw [hlog2]
    have h1 : min (k₁ / 2) b / Real.log T ≤ (k₁ / 2) / Real.log T :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlT.le
    have h2 : k₁ / (2 * Real.log T) = (k₁ / 2) / Real.log T := by
      field_simp
    rw [h2]
    linarith
  have key := hK (T ^ 2) hT2 (r * q) inferInstance (changeLevel (dvd_mul_right r q) χ)
    (changeLevel (dvd_mul_left q r) ψ) β hm hχ' hβk hβ1 hz1 ρ hρ1 hz2 (hρT.trans hTT) hexc'
  rw [hlog2] at key
  have harg : Real.exp 1 * k₁ / ((1 - β) * (2 * Real.log T)) =
      Real.exp 1 * (k₁ / 2) / ((1 - β) * Real.log T) := by
    field_simp
  have hk2 : k₂ / (2 * Real.log T) = k₂ / 2 / Real.log T := by
    field_simp
  rw [harg, hk2] at key
  have hden : 0 < (1 - β) * Real.log T := mul_pos hδ hlT
  have hmono : Real.log (Real.exp 1 * min (k₁ / 2) b / ((1 - β) * Real.log T)) ≤
      Real.log (Real.exp 1 * (k₁ / 2) / ((1 - β) * Real.log T)) := by
    apply Real.log_le_log
    · have := Real.exp_pos 1
      positivity
    · apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos 1).le
  have hcoef : 0 ≤ k₂ / 2 / Real.log T := by positivity
  have := mul_le_mul_of_nonneg_left hmono hcoef
  linarith

end LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
