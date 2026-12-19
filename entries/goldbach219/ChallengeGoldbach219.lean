module

public import Mathlib

/-!
# CONDITIONAL: Goldbach numbers in intervals of length 2.19 log² x under RH

The target theorem, `LeanLab.Routes.U1556B.goldbach_219_all`: for every real `x ≥ 4` there is a
Goldbach number, a sum of two odd primes, in `(x, x + 2.19 (log x)²]`, given three named
hypotheses, all taken as arguments, never as axioms:

* `ZetaZeroFamily γ Z`. This is where RH enters. It states Mathlib's `RiemannHypothesis`; that
  `γ` lists the ordinates of the nontrivial zeros of ζ with multiplicity, both signs, the number
  of indices with `γ i = t` being the analytic order of ζ at `1/2 + it`; that `Z n` is the
  symmetric truncation `|γ| ≤ T n` with `T n → ∞`; and four cited consequences for this family:
  the truncated explicit formula `ExplicitA` of Montgomery and Vaughan, *Multiplicative Number
  Theory I*, (12.1); the Hadamard product bound `HadamardKa (3/2)`; the zero count `BPTN` of
  Brent, Platt and Trudgian, J. Number Theory 238 (2022), Lemma 1; and `Ordinates14`, every
  ordinate at least 14 in absolute value.
* `hT`: `|θ(u) - u| ≤ u/10⁶` for `u ≥ 10¹⁶`, from Schoenfeld, Math. Comp. 30 (1976), Theorem 10.
* `hEv`: every even `n` with `4 ≤ n ≤ 4·10¹⁸` is a sum of two primes, the computation of
  Oliveira e Silva, Herzog and Pardi, Math. Comp. 83 (2014).

The constant improves 123 of A. Chirre and M. V. Hagen, arXiv 2512.23534, and 4.45 of the Lean
Lab's earlier entry, by the weight `exp(-(3/2)|v|)` in place of `exp(-2|v|)`. Binary Goldbach is
open; nothing here claims it. AI wrote the Lean code, Claude, Anthropic. Lean names keep the
namespaces of the lab where the proofs were written; every definition below is restated under
its exact name and in the same `open` context as in the solution files.
-/

@[expose] public section

/-! ### Goldbach sums, `LeanLab/Common/Goldbach.lean` -/

namespace LeanLab

/-- `n` is a sum of two primes. -/
def IsGoldbachSum (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Binary Goldbach holds for every even `n` with `4 ≤ n ≤ N`. -/
def EvenGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Even n → 4 ≤ n → n ≤ N → IsGoldbachSum n

end LeanLab

/-! ### The kernel and the zero polynomial, `LeanLab/ChirreHagen2025/SmoothKernel.lean` and
`SmoothY.lean` -/

namespace LeanLab.ChirreHagen2025.SmoothKernel
open Complex MeasureTheory Set

/-- `P(y) = Σ_i c_i y^{1/2 + iγ_i}`, a finite sum over `s`. -/
noncomputable def P {ι : Type*} (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (y : ℝ) : ℂ :=
  ∑ i ∈ s, c i * (y : ℂ) ^ ((1 / 2 : ℂ) + (γ i : ℂ) * I)

end LeanLab.ChirreHagen2025.SmoothKernel

/-! ### `𝒱(δ, y)`, `LeanLab/ChirreHagen2025/Local36.lean` -/

namespace LeanLab.ChirreHagen2025.Local36
open Real Chebyshev

/-- `𝒱(δ, y) = ψ((1+δ)y) - ψ(y) - δ y`, with `ψ` Mathlib's Chebyshev function. -/
noncomputable def V (δ y : ℝ) : ℝ := ψ ((1 + δ) * y) - ψ y - δ * y

end LeanLab.ChirreHagen2025.Local36

/-! ### The explicit formula and the Hadamard input, `LeanLab/ChirreHagen2025/SmoothTheorem2.lean` -/

namespace LeanLab.ChirreHagen2025.SmoothT2
open Complex MeasureTheory Set Filter Topology
open LeanLab.ChirreHagen2025.SmoothKernel
open LeanLab.ChirreHagen2025.Local36 (V)

/-- `B_δ(y) = -(1/2)(log(1 - ((1+δ)y)^-2) - log(1 - y^-2))`, the contribution of the trivial
zeros and of `log(1 - y⁻²)` to `ψ((1+δ)y) - ψ(y) - δy`. -/
noncomputable def Bf (δ y : ℝ) : ℝ :=
  -(1 / 2) * (Real.log (1 - (((1 + δ) * y) ^ 2)⁻¹) - Real.log (1 - (y ^ 2)⁻¹))

variable {ι : Type*}

/-- `ρ = 1/2 + iγ`. -/
noncomputable def rho (γ : ι → ℝ) (i : ι) : ℂ := 1 / 2 + (γ i : ℂ) * I

/-- `c_ρ = ((1+δ)^ρ - 1)/ρ`. -/
noncomputable def cδ (γ : ι → ℝ) (δ : ℝ) (i : ι) : ℂ :=
  (((1 + δ : ℝ) : ℂ) ^ rho γ i - 1) / rho γ i

/-- Cited, the explicit formula: Montgomery-Vaughan (12.1) at `y` and `(1+δ)y`, as the paper's
display for `A_δ`. For almost every `y ≥ 2`, the finite sums `Σ_{ρ ∈ Z n} c_ρ y^ρ`, with every
`ρ = 1/2 + iγ`, tend to `-(𝒱(δ, y) - B_δ(y))` as `n → ∞`. -/
def ExplicitA (γ : ι → ℝ) (Z : ℕ → Finset ι) (δ : ℝ) : Prop :=
  ∀ᵐ y ∂volume, 2 ≤ y →
    Tendsto (fun n => P (Z n) (cδ γ δ) γ y) atTop (𝓝 (-((V δ y - Bf δ y : ℝ) : ℂ)))

/-- Every ordinate has `|γ| ≥ 14`. Cited input, assumed through `ZetaZeroFamily` and not proved
here: no nontrivial zero of ζ has ordinate of absolute value below 14, the first being about
14.1347. Source: J.-P. Gram, Note sur les zéros de la fonction ζ(s) de Riemann, Acta Math. 27,
1903, pages 289-304, doi 10.1007/BF02421310. -/
def Ordinates14 (γ : ι → ℝ) : Prop := ∀ i, 14 ≤ |γ i|

end LeanLab.ChirreHagen2025.SmoothT2

/-! ### The Brent-Platt-Trudgian count, `LeanLab/ChirreHagen2025/Lemma26BPT.lean` -/

namespace LeanLab.ChirreHagen2025.Lemma26B
open MeasureTheory Set Filter Topology Real

variable {ι : Type*}

/-- The main term `M(T) = (T/2π) log(T/(2πe)) + 7/8`. -/
noncomputable def Mt (T : ℝ) : ℝ := T / (2 * π) * log (T / (2 * π * exp 1)) + 7 / 8

/-- Brent-Platt-Trudgian Lemma 1, `|Q(T)| ≤ 0.137 log T + 0.443 log log T + 1.588 + 0.2/T`. -/
noncomputable def Rt (T : ℝ) : ℝ := 0.137 * log T + 0.443 * log (log T) + 1.588 + 0.2 / T

/-- Cited, Brent-Platt-Trudgian JNT 238 (2022) Lemma 1, `N(T) = M(T) + Q(T)`, as counts over any
finite set of the ordinates, both signs: at most `2(M(T) + R(T))` with `|γ| ≤ T`, and at most
`2((M(t) + R(t)) - (M(T) - R(T)))` with `T < |γ| ≤ t`, for `10^13 ≤ T ≤ t`. -/
def BPTN (γ : ι → ℝ) : Prop :=
  (∀ T : ℝ, 10 ^ 13 ≤ T → ∀ s : Finset ι,
    ((s.filter (fun i => |γ i| ≤ T)).card : ℝ) ≤ 2 * (Mt T + Rt T)) ∧
  (∀ T t : ℝ, 10 ^ 13 ≤ T → T ≤ t → ∀ s : Finset ι,
    ((s.filter (fun i => T < |γ i| ∧ |γ i| ≤ t)).card : ℝ) ≤ 2 * ((Mt t + Rt t) - (Mt T - Rt T)))

end LeanLab.ChirreHagen2025.Lemma26B

/-! ### The kernel `K_a` and the Hadamard input, `LeanLab/Routes/U1556SweepB.lean` -/

namespace LeanLab.Routes.U1556B

open Real MeasureTheory Set Filter Topology Chebyshev
open LeanLab.ChirreHagen2025 LeanLab.ChirreHagen2025.SmoothKernel LeanLab.ChirreHagen2025.SmoothT2
open LeanLab.ChirreHagen2025.Local36 (V)

variable {ι : Type*}

/-- `K_a(t) = 2a/(a² + t²)`, the Fourier transform of `exp(-a|v|)`. -/
noncomputable def Ka (a t : ℝ) : ℝ := 2 * a / (a ^ 2 + t ^ 2)

/-- Cited: over every finite set of ordinates, `Σ_j K_a(γ_i - γ_j) ≤ log |γ_i|`. The selected
theorem assumes this only at `a = 3/2`, inside `ZetaZeroFamily`: for the zeros of ζ under RH with
`|γ| ≥ 14` it is the bound from the Hadamard product at that value. No other value of `a` is used
or claimed; for `a` large compared with `|γ_i|` the bound fails, by the zero count. -/
def HadamardKa (a : ℝ) (γ : ι → ℝ) : Prop :=
  ∀ (s : Finset ι) (i : ι), ∑ j ∈ s, Ka a (γ i - γ j) ≤ Real.log |γ i|

/-- The zero family under RH: RH holds; `γ` lists the ordinates of the nontrivial zeros of ζ with
multiplicity, both signs, the fibre over `t` having exactly the analytic order of ζ at `1/2 + it`
many indices; `Z n` is the symmetric truncation `|γ| ≤ T n` with `T n → ∞`; and the cited
consequences `ExplicitA`, `HadamardKa (3/2)`, `BPTN` and `Ordinates14` for this family. -/
def ZetaZeroFamily (γ : ι → ℝ) (Z : ℕ → Finset ι) : Prop :=
  RiemannHypothesis ∧
  (∀ t : ℝ, {i : ι | γ i = t}.encard =
    analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) ∧
  (∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ n i, i ∈ Z n ↔ |γ i| ≤ T n) ∧
  (∀ δ, 0 < δ → δ ≤ 1 / 10 ^ 13 → ExplicitA γ Z δ) ∧
  HadamardKa (3 / 2) γ ∧
  LeanLab.ChirreHagen2025.Lemma26B.BPTN γ ∧
  Ordinates14 γ

end LeanLab.Routes.U1556B

/-! ### Goldbach numbers in an interval, `LeanLab/Routes/U1522Frontier.lean` -/

namespace LeanLab.Routes.U1522

open Real MeasureTheory Set Chebyshev

/-- A Goldbach number, a sum of two odd primes, in `(a, b]`. -/
def GoldbachIn (a b : ℝ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ a < ((p + q : ℕ) : ℝ) ∧ ((p + q : ℕ) : ℝ) ≤ b

end LeanLab.Routes.U1522

/-! ### The theorem, `LeanLab/Routes/U1556SweepB.lean` -/

namespace LeanLab.Routes.U1556B

open Real MeasureTheory Set Filter Topology Chebyshev
open LeanLab.ChirreHagen2025 LeanLab.ChirreHagen2025.SmoothKernel LeanLab.ChirreHagen2025.SmoothT2
open LeanLab.ChirreHagen2025.Local36 (V)

variable {ι : Type*}

/-- CONDITIONAL, under RH through `ZetaZeroFamily`, and on `hT`, Schoenfeld 1976 Theorem 10 in
the form `|θ u - u| ≤ u/10⁶` for `u ≥ 10¹⁶`, and `hEv`, the even Goldbach check to `4·10¹⁸`: for
every `x ≥ 4` a sum of two odd primes lies in `(x, x + 2.19 log² x]`. -/
theorem goldbach_219_all {γ : ι → ℝ} {Z : ℕ → Finset ι} (hZ : ZetaZeroFamily γ Z)
    (hT : ∀ u : ℝ, 10 ^ 16 ≤ u → |θ u - u| ≤ u / 10 ^ 6)
    (hEv : LeanLab.EvenGoldbachUpTo (4 * 10 ^ 18)) {x : ℝ} (hx : 4 ≤ x) :
    U1522.GoldbachIn x (x + 2.19 * Real.log x ^ 2) := by
  sorry

end LeanLab.Routes.U1556B
