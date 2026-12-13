module

public import Mathlib

/-!
# Helfgott's major arcs theorem for the Gaussian weight

H. A. Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Theorem 1.1 on page 3.
Let `x ≥ 10^8`, let `χ` be a primitive character mod `q` with `1 ≤ q ≤ r = 300000`, and let
`|δ| ≤ 4r/q`. Then
`Σ_n Λ(n) χ(n) e(δn/x) η_♥(n/x) = I_{q=1} · η̂_♥(-δ) · x + E · x`
with `|E| ≤ 5.281 · 10^(-22) + x^(-1/2) (650400/√q + 112)`, where `η_♥(t) = e^(-t²/2)` and
`f̂(t) = ∫ e(-xt) f(x) dx`.

The compared theorem proves this statement from two published inputs, which stay hypotheses
and are never assumed as axioms:

* `HelfgottInput`, the finite verification of the generalized Riemann hypothesis by Platt, as
  Helfgott states it in Section 1.2 of the paper: for odd `q ≤ 3 · 10^5` up to height
  `10^8/q`, and for even `q ≤ 4 · 10^5` up to height `max(10^8/q, 200 + 7.5 · 10^7/q)`.
  It is a hypothesis inside `Theorem11`.
* `BookZeroCount`, the explicit count of zeros of a primitive Dirichlet L-function,
  `N(T, χ) = (T/2π) log(qT/2πe) + O*(0.15 log qT + 3.389)` for `T ≥ 1`, display 3.95 on
  page 86 of Helfgott's book, The ternary Goldbach problem, Part I, which cites Trudgian,
  improving McCurley. It is the hypothesis `hB` of the compared theorem.

The weight `η_♥` lives on `(0, ∞)`, as the paper's weights `η : ℝ⁺ → ℂ` do; it is extended
by `0` to `t ≤ 0`, so `η̂_♥` is the transform of the one sided weight. The remark printed after
Theorem 1.1, that `η̂_♥(-δ)` equals `√(2π) e^(-2π²δ²)`, is the transform of the two sided
Gaussian and does not hold for the one sided weight; the theorem is right with the one sided
transform, which is the one stated here.

Every definition below repeats the definition of the same name in the solution, with the same
namespaces, `open` lines and variables. Two `open` lines of the solution are left out because
their namespaces exist only there: `open LeanLab.GRHComputations` before the notation of
`LeanLab.HelfgottArcs` and `open S11TailSplit` before the compared theorem; no statement below
uses a name from either. The theorem `stripZeros_finite` is repeated with its proof because
the definition `bookCount` sums over the finite set it provides. Binary Goldbach is open and is
not claimed here.
-/

@[expose] public section

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- The nontrivial zeros of `L(s, χ)` with `|Im ρ| ≤ T`: zeros `ρ` with `0 < Re ρ < 1` and
`|Im ρ| ≤ T`. Book, Part I, Section 3.7.3.3, Helfgott-book-PartI.txt lines 3473 to 3476; the
book's `N(T, χ)` counts the part of this set with `Im ρ ≥ 0`. -/
def stripZeros (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- The multiplicity of a zero `ρ` of `L(s, χ)`, its order of vanishing; the book counts zeros
with multiplicity, Helfgott-book-PartI.txt line 3476. -/
noncomputable abbrev mult (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

/-- For every `T` the set `stripZeros χ T` is finite: it lies in a disc, and the zeros of an
entire function that is not identically zero have no accumulation point. Repeated with the
solution's proof, since `bookCount` sums over this finite set. -/
theorem stripZeros_finite (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (stripZeros χ T).Finite := by
  have hb : ∀ z ∈ stripZeros χ T, ‖z‖ ≤ |T| + 2 := by
    intro z hz
    have ht : |z.im| ≤ |T| := hz.2.2.2.trans (le_abs_self T)
    have hr : |z.re| ≤ 1 := by rw [abs_of_pos hz.2.1]; exact hz.2.2.1.le
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have finite_zeros : ∀ (f : ℂ → ℂ), Differentiable ℂ f →
      (∃ z, f z ≠ 0) → {z : ℂ | ‖z‖ ≤ |T| + 2 ∧ f z = 0}.Finite := by
    intro f hf ⟨w, hw⟩
    have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
    have hd : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := by
      simpa [Filter.codiscrete] using ha.preimage_zero_mem_codiscreteWithin hw (Set.mem_univ w)
        isConnected_univ
    have hclosed : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage hf.continuous
    have hdiscrete : IsDiscrete (f ⁻¹' {0}) := by
      simpa using (mem_codiscrete'.mp hd).2
    have hcompact := (isCompact_closedBall (0 : ℂ) (|T| + 2)).inter_right hclosed
    have hfinite := hcompact.finite (hdiscrete.mono Set.inter_subset_right)
    convert hfinite using 1
    ext z
    simp [Metric.mem_closedBall, dist_zero_right]
  by_cases hχ : χ = 1
  · subst χ
    have hf := finite_zeros (DirichletCharacter.LFunctionTrivChar₁ q)
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q)
      ⟨1, DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q⟩
    apply hf.subset
    intro z hz
    refine ⟨hb z hz, ?_⟩
    have hz1 : z ≠ 1 := by intro h; simpa [h] using hz.2.2.1
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
    exact mul_eq_zero_of_right _ hz.1
  · have hf := finite_zeros (DirichletCharacter.LFunction χ)
      (DirichletCharacter.differentiable_LFunction hχ)
      ⟨2, DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num)⟩
    apply hf.subset
    intro z hz
    exact ⟨hb z hz, hz.1⟩

/-- The weight of a zero at height `γ` in the book's count: `1/2` if `γ = 0` or `γ = T`, and
`1` otherwise. Helfgott-book-PartI.txt lines 3474 to 3475: only half of a zero with
`Im s = 0` or `Im s = T` is counted. -/
noncomputable def halfWeight (T γ : ℝ) : ℝ := if γ = 0 ∨ γ = T then 1 / 2 else 1

/-- `N(T, χ)`, the number of zeros `ρ` of `L(s, χ)` with `0 < Re ρ < 1` and `0 ≤ Im ρ ≤ T`,
counted with multiplicity and with half weight at `Im ρ = 0` and `Im ρ = T`. Book, Part I,
Section 3.7.3.3, Helfgott-book-PartI.txt lines 3473 to 3476. -/
noncomputable def bookCount (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
    halfWeight T ρ.im * (mult χ ρ : ℝ)

/-- The main term `(T/2π) log(qT/2πe)` of display 3.95, book page 86,
Helfgott-book-PartI.txt line 3513. -/
noncomputable def bookMain (q : ℕ) (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))

/-- The error term `0.15 log(qT) + 3.389` of display 3.95, book page 86,
Helfgott-book-PartI.txt line 3513. -/
noncomputable def bookError (q : ℕ) (T : ℝ) : ℝ := 0.15 * Real.log ((q : ℝ) * T) + 3.389

end LeanLab.HelfgottMajor.ZeroCount1623

namespace LeanLab.HelfgottArcs
open scoped ArithmeticFunction

/-- `e(t) = e^(2πit)`, arXiv 1305.2897v4 page 2, P0014.txt line 91. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The Fourier transform normalized as in the paper, `f̂(t) = ∫_{-∞}^{∞} e(-xt) f(x) dx`,
arXiv 1305.2897v4 page 3, P0014.txt line 145. A real weight is read as a complex function. -/
noncomputable def fhat (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ y : ℝ, e (-(y * t)) * (f y : ℂ)

/-- The sum `Σ_n Λ(n) χ(n) e(δn/x) η(n/x)` on the left of Theorem 1.1, arXiv 1305.2897v4
page 3, P0014.txt lines 134 to 137. The sum runs over `n ≥ 0`; the term `n = 0` vanishes since
`Λ(0) = 0`. For the weight `etaHeart` the series converges absolutely. -/
noncomputable def Schi {q : ℕ} (η : ℝ → ℝ) (χ : DirichletCharacter ℂ q) (δ x : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q) * e (δ * n / x) * (η (n / x) : ℂ)

/-- The Gaussian weight `η_♥(t) = e^(-t²/2)` for `t > 0`, arXiv 1305.2897v4 page 3, P0014.txt
line 128. The paper's weights are functions on `ℝ⁺`, P0014.txt line 99; the weight is `0` for
`t ≤ 0`. -/
noncomputable def etaHeart (t : ℝ) : ℝ := if 0 < t then Real.exp (-(t ^ 2) / 2) else 0

/-- Platt's verification of the generalized Riemann hypothesis up to bounded height, as Helfgott
states it in Section 1.2 of arXiv 1305.2897v4, P0014.txt lines 313 to 317: for every primitive
character `χ` mod `q`, every zero `s` of `L(s, χ)` with `0 < Re s < 1` has `Re s = 1/2`
whenever `q` is odd, `q ≤ 3 · 10^5` and `|Im s| ≤ 10^8/q`, or `q` is even, `q ≤ 4 · 10^5` and
`|Im s| ≤ max(10^8/q, 200 + 7.5 · 10^7/q)`. A primitive character mod `q` has conductor
`q`. This is a hypothesis of `Theorem11`, never an axiom. -/
def HelfgottInput : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      ((¬ Even q ∧ q ≤ 300000 ∧ |s.im| ≤ 10 ^ 8 / (q : ℝ)) ∨
        (Even q ∧ q ≤ 400000 ∧ |s.im| ≤ max (10 ^ 8 / (q : ℝ)) (200 + 7.5e7 / (q : ℝ)))) → s.re = 1 / 2

/-- The conclusion of Theorem 1.1, arXiv 1305.2897v4 page 3, P0014.txt lines 133 to 141:
`Σ_n Λ(n) χ(n) e(δn/x) η(n/x) = I_{q=1} · η̂(-δ) · x + E · x` with `|E| ≤ B`, written as
`|Σ_n Λ(n) χ(n) e(δn/x) η(n/x) - I_{q=1} η̂(-δ) x| ≤ B x`. -/
def MajorShape {q : ℕ} (η : ℝ → ℝ) (χ : DirichletCharacter ℂ q) (δ x B : ℝ) : Prop :=
  ‖Schi η χ δ x - (if q = 1 then fhat η (-δ) * x else 0)‖ ≤ B * x

end LeanLab.HelfgottArcs

namespace LeanLab.HelfgottMajor.MainHyps123
open Real

/-- Display 3.95 of Helfgott, The ternary Goldbach problem, Part I, page 86,
Helfgott-book-PartI.txt lines 3512 to 3518, citing Trudgian, Theorem 1, which improves
McCurley, Theorem 2.1: for every primitive character `χ` mod `q` and every `T ≥ 1`,
`|N(T, χ) - (T/2π) log(qT/2πe)| ≤ 0.15 log(qT) + 3.389`. The book states it for `χ`
primitive and nontrivial and extends it to the trivial character. This is the hypothesis `hB`
of the compared theorem, never an axiom. -/
def BookZeroCount : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ {T : ℝ}, 1 ≤ T →
    |ZeroCount1623.bookCount χ T - ZeroCount1623.bookMain q T| ≤ ZeroCount1623.bookError q T

end LeanLab.HelfgottMajor.MainHyps123

namespace LeanLab.HelfgottMajor.Decomp123
open Real
open LeanLab.HelfgottArcs

/-- Theorem 1.1 of arXiv 1305.2897v4, page 3, P0014.txt lines 130 to 141, with Platt's
verification `HelfgottInput` as a hypothesis: for every real `x ≥ 10^8`, every `q` with
`1 ≤ q ≤ 300000`, every primitive character `χ` mod `q` and every real `δ` with
`|δ| ≤ 4 · 300000/q`,
`Σ_n Λ(n) χ(n) e(δn/x) η_♥(n/x) = I_{q=1} · η̂_♥(-δ) · x + E · x` with
`|E| ≤ 5.281 · 10^(-22) + x^(-1/2) (650400/√q + 112)`. -/
def Theorem11 : Prop :=
  ∀ (hG : HelfgottInput) (x : ℝ), 10 ^ 8 ≤ x → ∀ (q : ℕ) [NeZero q],
    q ≤ 300000 → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (δ : ℝ),
      |δ| ≤ 4 * 300000 / q →
      MajorShape etaHeart χ δ x (5.281e-22 + 1 / sqrt x * (650400 / sqrt q + 112))

end LeanLab.HelfgottMajor.Decomp123

namespace LeanLab.HelfgottMajor.SplitGaussian123

open Real

/-- Theorem 1.1 of Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 3,
proved from the explicit zero count of display 3.95 of the book, `hB`, with Platt's
verification `HelfgottInput` as the hypothesis inside `Decomp123.Theorem11`. -/
theorem major_arcs_of_book_zero_count (hB : MainHyps123.BookZeroCount) : Decomp123.Theorem11 := by
  sorry

end LeanLab.HelfgottMajor.SplitGaussian123
