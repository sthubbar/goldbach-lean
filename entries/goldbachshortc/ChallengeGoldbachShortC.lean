module

public import Mathlib

/-!
# CONDITIONAL: Goldbach numbers in intervals shorter than log² x under RH

The target theorem, `LeanLab.Routes.GoldbachShortC.goldbach_c_all`: for every real `x ≥ 4` and
every `K` with `9/4 ≤ K ≤ 5/2` there is a Goldbach number, an even sum of two primes, in
`(x, x + (log x - 2 log log x)² + K log x]`. The second theorem, `goldbach_c_nine_quarters`, is
the case `K = 9/4`. The length is below `log² x` for `x ≥ 3.9·10¹⁸`; it is `log² x (1 + o(1))`,
and no fixed constant below 1 in front of `log² x` is claimed.

The result is CONDITIONAL. All of the following are arguments of the theorems, never axioms:

* `RiemannHypothesis`, Mathlib's statement.
* `RiemannHypothesis → SchoenfeldTheta` and `SchoenfeldPsi`: Schoenfeld, Math. Comp. 30 (1976),
  Theorem 10, (6.3) and (6.2).
* `RHZeros`, a five-way conjunction about the zeros of ζ: `ExplicitFormulaPsi`, the explicit
  formula of von Mangoldt for ψ; `WeilR` and `WeilEn`, two instances of the Weil explicit formula;
  `ZeroCount`, an explicit bound for `N(T)`; `NoLowZeros`, no nontrivial zero of height at most 14.
* `GoldbachVerifiedUpTo (4 * 10 ^ 18)`: the computation of Oliveira e Silva, Herzog and Pardi,
  Math. Comp. 83 (2014).
* `Chandee`: V. Chandee's inequality `Re ψ(z) ≤ log |z|` for the digamma function, `Re z ≥ 1/4`.
* `SincLogMoments`, `L4`, `L2`: the Mellin moments of `(sin s / s)²`, the sum `Σ_γ γ⁻² ≤ 0.12`,
  and `Σ_{n ≤ t} Λ(n)²/n ≤ ½ log² t + 0.04` under RH.

The method and most of the Lean code are A. Vynohradov's, *Goldbach numbers in short intervals
under the Riemann Hypothesis*, github.com/anser-software/goldbach-numbers-in-short-intervals,
doi:10.5281/zenodo.24441477, MIT licence, which proves the length `log² x`; the script T row of
its Proposition 13 is by A. Bhojanapalli and its first moment cover refinement is due to He Li.
What is new here is that the interval length is left free in the argument and chosen as
`H = (log x - 2 log log x)² + K log x`. Binary Goldbach is open; nothing here claims it. AI wrote
the new Lean code, Claude, Anthropic. Every definition below is restated under its exact name and
in the same `open` context as in the solution files.
-/

@[expose] public section

/-! ### Goldbach numbers, the kernel and Schoenfeld's θ bound,
`LeanLab/Vendor/GoldbachRH/Defs.lean` -/

namespace GoldbachRH
open Real

/-- An even natural number that is the sum of two primes. -/
def IsGoldbachNumber (n : ℕ) : Prop :=
  Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Every even `n` with `4 < n ≤ N` is a Goldbach number. -/
def GoldbachVerifiedUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Even n → 4 < n → n ≤ N → IsGoldbachNumber n

/-- **Schoenfeld's bound for `θ` under RH** (Schoenfeld 1976, Thm. 10, (6.3)):
`|θ(t) - t| < √t log² t / (8π)` for `t ≥ 599`. A cited result, taken as a hypothesis; the main
theorem assumes `RiemannHypothesis → SchoenfeldTheta`. Used only in the cover (Lemma 6). -/
def SchoenfeldTheta : Prop :=
  ∀ t : ℝ, 599 ≤ t → |Chebyshev.theta t - t| ≤ √t * log t ^ 2 / (8 * π)

/-- The kernel profile `φ(t) = (1 - t) cos(π t) + sin(π t)/π` (equation (1) of the paper). -/
noncomputable def kerProfile (t : ℝ) : ℝ := (1 - t) * cos (π * t) + sin (π * t) / π

/-- The kernel `W_V`: `W_V(v) = φ(|v|/V)` for `|v| ≤ V`, and `0` otherwise. -/
noncomputable def W (V v : ℝ) : ℝ := if |v| ≤ V then kerProfile (|v| / V) else 0

/-- `a₁ = 1 - γ - log 2`. -/
noncomputable def a1 : ℝ := 1 - eulerMascheroniConstant - log 2

end GoldbachRH

/-! ### Zeros of ζ and the explicit formula for ψ, `LeanLab/Vendor/GoldbachRH/Zeros.lean` -/

namespace GoldbachRH
open Real Filter Topology
open scoped ENNReal

/-- `ρ` is a nontrivial zero of ζ: a zero in the critical strip `0 < Re ρ < 1`. -/
def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- The multiplicity of `ρ` as a zero of ζ. -/
noncomputable def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

/-- The nontrivial zeros with `|Im ρ| ≤ T` form a finite set. This lemma is proved here, not
left as `sorry`, because the definition `zerosUpTo` below is built from it; the proof is the one
in the solution file. -/
lemma finite_zerosUpTo (T : ℝ) : {ρ : ℂ | IsNontrivialZero ρ ∧ |ρ.im| ≤ T}.Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + T)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨⟨h0, h1, h2⟩, hT⟩
  refine ⟨?_, mem_riemannZetaZeros.2 h0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + T := by rw [abs_of_pos h1]; linarith

/-- The nontrivial zeros with `|Im ρ| ≤ T` (a finite set). -/
noncomputable def zerosUpTo (T : ℝ) : Finset ℂ := (finite_zerosUpTo T).toFinset

/-- The sum of `f ρ` over the nontrivial zeros, counted with multiplicity. -/
noncomputable def zsum (f : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' ρ : {ρ : ℂ // IsNontrivialZero ρ}, (zeroMult ρ : ℝ≥0∞) * f ρ

/-- The Fourier transform `Ŵ(ξ) = ∫ W(v) e^{-ivξ} dv = ∫ W(v) cos(ξ v) dv` (`W` is even). -/
noncomputable def What (V ξ : ℝ) : ℝ := ∫ v, W V v * cos (ξ * v)

/-- `c(r) = ((1+δ)^{1/2+ir} - 1)/(1/2+ir)`. -/
noncomputable def cco (δ r : ℝ) : ℂ :=
  (((1 + δ : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + r * Complex.I) - 1) / ((1 / 2 : ℂ) + r * Complex.I)

/-- `R(γ) = Σ_{γ'} Ŵ(γ - γ')`, with multiplicity. -/
noncomputable def Rsum (V γ : ℝ) : ℝ≥0∞ :=
  zsum fun ρ' => ENNReal.ofReal (What V (γ - ρ'.im))

/-- **The explicit formula for ψ** (von Mangoldt; in the paper, [CH, eq. (3.2)]).
For non-integer `y > 1`,
`ψ(y) = y - lim_{T→∞} Σ_{|γ| ≤ T} y^ρ/ρ - log 2π - ½ log(1 - y⁻²)`,
the sum being over nontrivial zeros with multiplicity. This holds unconditionally. -/
def ExplicitFormulaPsi : Prop :=
  ∀ y : ℝ, 1 < y → (∀ n : ℕ, y ≠ n) →
    Tendsto (fun T : ℝ => ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)) atTop
      (𝓝 (((y - Chebyshev.psi y - log (2 * π) - log (1 - 1 / y ^ 2) / 2 : ℝ)) : ℂ))

end GoldbachRH

/-! ### Real sums over the zeros and (L4), `LeanLab/Vendor/GoldbachRH/Prop13ZeroSums.lean` -/

namespace GoldbachRH.Prop13
open Real
open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- The nontrivial zeros of ζ. -/
abbrev Zero := {ρ : ℂ // IsNontrivialZero ρ}

/-- `|c(γ)|²` at the ordinate of `ρ`. -/
noncomputable def c2 (δ : ℝ) (ρ : ℂ) : ℝ := Complex.normSq (cco δ ρ.im)

/-- Absolute summability over the zeros, with multiplicity. -/
def ZSummable (f : ℂ → ℝ) : Prop := Summable fun ρ : Zero => (zeroMult (ρ : ℂ) : ℝ) * f ρ

/-- A real sum over the zeros, with multiplicity. -/
noncomputable def rsum (f : ℂ → ℝ) : ℝ := ∑' ρ : Zero, (zeroMult (ρ : ℂ) : ℝ) * f ρ

/-- The prime coefficient `Λ(n) W(log n) / √n` of Lemma 9. -/
noncomputable def pc (V : ℝ) (n : ℕ) : ℝ := Λ n / √(n : ℝ) * W V (log n)

/-- **(L4)**: `Σ_γ γ⁻² ≤ 0.12`. -/
def L4 : Prop :=
  ZSummable (fun ρ => 1 / ρ.im ^ 2) ∧ rsum (fun ρ => 1 / ρ.im ^ 2) ≤ 0.12

section
open MeasureTheory Set

/-- `ℓ = log(1+δ)`. -/
noncomputable def ell (δ : ℝ) : ℝ := log (1 + δ)

end

end GoldbachRH.Prop13

/-! ### (L2) and Schoenfeld's ψ bound, `LeanLab/Vendor/GoldbachRH/Prop13Arith.lean` -/

namespace GoldbachRH.Prop13
open Real
open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **(L2)**: under RH, `Σ_{n ≤ t} Λ(n)²/n ≤ ½ log² t + 0.04` for `t ≥ 1`. -/
def L2 : Prop :=
  RiemannHypothesis → ∀ t : ℝ, 1 ≤ t →
    ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, Λ n ^ 2 / (n : ℝ) ≤ log t ^ 2 / 2 + 0.04

/-- **Schoenfeld's bound for `ψ` under RH** (Schoenfeld 1976, Thm. 10, (6.2)). -/
def SchoenfeldPsi : Prop :=
  RiemannHypothesis → ∀ u : ℝ, 73.2 ≤ u → |Chebyshev.psi u - u| ≤ √u * log u ^ 2 / (8 * π)

end GoldbachRH.Prop13

/-! ### The sinc moments, the zero count and the first zero,
`LeanLab/Vendor/GoldbachRH/Prop13LemmaMain.lean` -/

namespace GoldbachRH.Prop13
open Real
open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

section
open MeasureTheory Set

/-- **Cited constants** (the Mellin moments of `(sin s / s)²`):
`(2/π) ∫₀^∞ (sin s/s)² (c + log s)² ds = c² + 2a₁c + a₂` for every real `c`, with
`a₁ = 1 - γ - log 2` and `a₂ = a₁² + 1 + π²/12`. Equivalently the three integrals of
`(sin s/s)² logᵏ s`, `k = 0, 1, 2`, are `π/2`, `(π/2)a₁`, `(π/2)a₂`. -/
def SincLogMoments : Prop :=
  ∀ c : ℝ, IntegrableOn (fun s : ℝ => (sin s / s) ^ 2 * (c + log s) ^ 2) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (sin s / s) ^ 2 * (c + log s) ^ 2
      = π / 2 * (c ^ 2 + 2 * a1 * c + (a1 ^ 2 + 1 + π ^ 2 / 12))

/-- The number of nontrivial zeros with `|Im ρ| ≤ T`, with multiplicity. -/
noncomputable def N2 (T : ℝ) : ℝ := ∑ ρ ∈ zerosUpTo T, (zeroMult ρ : ℝ)

/-- **Explicit zero count.** `|#{ρ : |Im ρ| ≤ T} - 2 N₀(T)| ≤ 2(log T + 4)` for `T ≥ 14`, where
`N₀(T) = (T/2π) log(T/2πe) + 7/8`. This is much weaker than the published explicit bounds for
`N(T)` (see `zeroCount_of_explicit`); the passage from the one-sided `N(T)` to the two-sided
count uses the symmetry `ρ ↦ ρ̄` of the zeros and the absence of real zeros in the strip. -/
def ZeroCount : Prop :=
  ∀ T : ℝ, 14 ≤ T →
    |N2 T - 2 * (T / (2 * π) * log (T / (2 * π * exp 1)) + 7 / 8)| ≤ 2 * (log T + 4)

/-- No nontrivial zero has `|Im ρ| ≤ 14` (the first zero is at height `14.13…`). -/
def NoLowZeros : Prop := ∀ ρ : ℂ, IsNontrivialZero ρ → 14 < |ρ.im|

end

end GoldbachRH.Prop13

/-! ### The Weil explicit formula for Lemma 10, `LeanLab/Vendor/GoldbachRH/Prop13LemmaEn.lean` -/

namespace GoldbachRH.Prop13
open Real
open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

section
open MeasureTheory Set

/-- `κ(u) = e^{ℓ - |u|/2} - e^{|u|/2}` on `[-ℓ, ℓ]`, zero outside: the autocorrelation of
`e^{t/2} 1_{[0,ℓ]}`, whose Fourier transform `∫ κ(u) e^{iru} du` is `|c(r)|²`. -/
noncomputable def kappa (δ u : ℝ) : ℝ :=
  if |u| ≤ ell δ then exp (ell δ - |u| / 2) - exp (|u| / 2) else 0

/-- The archimedean weight `q(ξ) = e^{-|ξ|/2} / (1 - e^{-2|ξ|})`. -/
noncomputable def qArch (x : ℝ) : ℝ := exp (-|x| / 2) / (1 - exp (-2 * |x|))

/-- **The Weil explicit formula for the test function of Lemma 10**, i.e. for
`h(r) = |c(r)|² cos(r log n)`, `g(u) = ½(κ(u - log n) + κ(u + log n))`, under RH:
`Σ_γ h(γ) = h(i/2) + h(-i/2) - ∫ κ(u) q(log n + u) du - Σ_m Λ(m) m^{-1/2} κ(log(m/n))`.
The two pole values are `h(±i/2) = ½ ℓ δ (√n + 1/√n)`. The archimedean term is in its
real-variable form, which is valid because `g` vanishes near `0`. The sum over `m` is finite
because `κ(log(m/n)) = 0` unless `n/2 < m < 2n`. -/
def WeilEn : Prop :=
  RiemannHypothesis → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 100 → ∀ n : ℕ, 2 ≤ n →
    rsum (fun ρ => c2 δ ρ * cos (ρ.im * log n))
      = ell δ * δ * (√(n : ℝ) + 1 / √(n : ℝ))
        - (∫ u in (-ell δ)..(ell δ),
            (exp (ell δ - |u| / 2) - exp (|u| / 2)) * qArch (log n + u))
        - ∑ m ∈ Finset.Icc 1 (2 * n), Λ m / √(m : ℝ) * kappa δ (log ((m : ℝ) / n))

end

end GoldbachRH.Prop13

/-! ### The Weil explicit formula for Lemma 9 and Chandee's inequality,
`LeanLab/Vendor/GoldbachRH/Prop13LemmaR.lean` -/

namespace GoldbachRH.Prop13
open Real
open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

section
open MeasureTheory Set

/-- `Ω(r) = Re ψ(1/4 + ir/2) - log π`, with `ψ = Γ'/Γ` the digamma function. -/
noncomputable def Omega (r : ℝ) : ℝ :=
  (Complex.digamma ((1 / 4 : ℂ) + (r / 2 : ℝ) * Complex.I)).re - log π

/-- The archimedean term `G(γ) = (2π)⁻¹ ∫ Ŵ(γ - r) Ω(r) dr` of Lemma 9. -/
noncomputable def Garch (V γ : ℝ) : ℝ := (2 * π)⁻¹ * ∫ r, What V (γ - r) * Omega r

/-- The two pole terms `Ŵ(γ - i/2) + Ŵ(γ + i/2) = 2 ∫ W(v) cosh(v/2) cos(γ v) dv`. -/
noncomputable def Ppole (V γ : ℝ) : ℝ := 2 * ∫ v, W V v * cosh (v / 2) * cos (γ * v)

/-- **The Weil explicit formula for the test function of Lemma 9**, i.e. for
`h(r) = Ŵ(γ - r)`, `g(u) = e^{-iγu} W(u)`, under RH:
`R(γ) = G(γ) + Ŵ(γ - i/2) + Ŵ(γ + i/2) - 2 Σ_n Λ(n) n^{-1/2} W(log n) cos(γ log n)`.
The right-hand side is nonnegative because `R(γ)` is a sum of values of `Ŵ ≥ 0`. -/
def WeilR : Prop :=
  RiemannHypothesis → ∀ V : ℝ, 0 < V → ∀ ρ : ℂ, IsNontrivialZero ρ →
    0 ≤ Garch V ρ.im + Ppole V ρ.im
        - 2 * ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, pc V n * cos (ρ.im * log n) ∧
    Rsum V ρ.im = ENNReal.ofReal (Garch V ρ.im + Ppole V ρ.im
        - 2 * ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, pc V n * cos (ρ.im * log n))

/-- **Chandee's inequality** (V. Chandee, *Explicit upper bounds for L-functions on the
critical line*, Lemma 2.3): `Re ψ(z) ≤ log |z|` for `Re z ≥ 1/4`, `ψ = Γ'/Γ`. -/
def Chandee : Prop :=
  ∀ z : ℂ, 1 / 4 ≤ z.re → (Complex.digamma z).re ≤ Real.log ‖z‖

end

end GoldbachRH.Prop13

/-! ### The theorems, `LeanLab/Routes/GoldbachShortC.lean` -/

open Real

namespace LeanLab.Routes.GoldbachShortC

open GoldbachRH GoldbachRH.Prop13

/-- The inputs about the zeros of `ζ`, a five-way conjunction: the explicit formula for `ψ`
(symmetric truncation, with multiplicity), the two instances of the Weil explicit formula, the
zero counting bound, and the absence of zeros of height at most 14. -/
def RHZeros : Prop :=
  ExplicitFormulaPsi ∧ WeilR ∧ WeilEn ∧ ZeroCount ∧ NoLowZeros

/-- **Goldbach numbers in intervals shorter than `log² x`.** Assume RH, the bundled zero inputs,
Schoenfeld's bounds, Chandee's digamma bound, the three numerical inputs of the vendored paper and
the Goldbach verification to `4·10¹⁸`. For every real `x ≥ 4` and `9/4 ≤ K ≤ 5/2` there is a
Goldbach number in `(x, x + (log x - 2 log log x)² + K log x]`. -/
theorem goldbach_c_all (hRH : RiemannHypothesis)
    (hSchθ : RiemannHypothesis → SchoenfeldTheta) (hZeros : RHZeros)
    (hOHP : GoldbachVerifiedUpTo (4 * 10 ^ 18))
    (hCh : Chandee) (hMom : SincLogMoments) (h4 : L4) (h2 : L2) (hSch : SchoenfeldPsi)
    {K : ℝ} (hK1 : 9 / 4 ≤ K) (hK2 : K ≤ 5 / 2) :
    ∀ x : ℝ, 4 ≤ x →
      ∃ n : ℕ, IsGoldbachNumber n ∧ x < n ∧
        (n : ℝ) ≤ x + ((log x - 2 * log (log x)) ^ 2 + K * log x) := by
  sorry

/-- The case `K = 9/4`: a Goldbach number in `(x, x + (log x - 2 log log x)² + (9/4) log x]`. -/
theorem goldbach_c_nine_quarters (hRH : RiemannHypothesis)
    (hSchθ : RiemannHypothesis → SchoenfeldTheta) (hZeros : RHZeros)
    (hOHP : GoldbachVerifiedUpTo (4 * 10 ^ 18))
    (hCh : Chandee) (hMom : SincLogMoments) (h4 : L4) (h2 : L2) (hSch : SchoenfeldPsi) :
    ∀ x : ℝ, 4 ≤ x →
      ∃ n : ℕ, IsGoldbachNumber n ∧ x < n ∧
        (n : ℝ) ≤ x + ((log x - 2 * log (log x)) ^ 2 + 9 / 4 * log x) := by
  sorry

end LeanLab.Routes.GoldbachShortC
