module

public import LeanLab.BhowmikGrimmelt2026.RouteReflect508
public import LeanLab.Halupczok2012.Split398aMajor
public import LeanLab.HelfgottMajor.ZeroCount1623
public import LeanLab.Languasco2004.Decomp531a
public import LeanLab.Languasco2004.FiniteParseval489
public import LeanLab.Perelli1996.WindowZeroS142
public import LeanLab.PerelliPintz1992.Decomp97a
public import Mathlib.Analysis.Analytic.Order

/-!
# Split of `Decomp398a.minor_energy` into paper leaves

Source: A. Perelli and J. Pintz, On the exceptional set for Goldbach's problem in short
intervals, J. London Math. Soc. 47, 1993, pages 41 to 49, here PP1993.
The minor arc half is PP1993 p. 44 displays 3 and 5, with the proof of display 5 in
section 5 on pages 46 to 48.

Plan: the reread note of 2026-11-22, Part 2, leaves B1 to B14, which was checked against the
page images of PP1993. No copy of PP1993 is in `papers/`; that note is the source authority.

Route, in the notation of PP1993 p. 43, with `L = log N`, `H = Y^(1/3+ε)`, `Q = sqrt H / 2`
and `B = 3/ε (2A + 25)`.
* B1 is display 3, B2 the window cover after display 3. Together they reduce the minor arc
  energy to display 5, the local bound `∫ |S2|^2 ≤ Y L^(-2A-3)` on windows of length `2/H`.
* B3 is display 14, the Farey cover; B4 is display 15, the principal part `μ/φ T2`.
* B5 to B8 are displays 16 to 20, good and bad characters; B9 to B13 are displays 21 to 25,
  Gallagher, the explicit formula, Saffari and Vaughan and the zero sum; B14 is display 26.
* B1 needs a Brun Titchmarsh type short interval bound, isolated as the extra leaf B1bt.

Deviations from the note, each also stated at its leaf:
* B1: the note suggests replacing Brun Titchmarsh by `Λ ≤ log` and absorbing the loss by a
  larger A. That does not wire: the minor arcs depend on A and shrink as A grows. So B1 takes
  the short interval bound as a hypothesis and B1bt is a separate cited leaf.
* B11 and B14 carry `ε < 1/3`: the bound `q^2 Q ≤ Y L^(-2A-3)` of display 23 holds only then.
  Hence the exact wiring `minor_energy_of_leaves` is ABSENT; the file proves
  `minor_energy_small_of_leaves`, the same statement restricted to `ε < 1/3`.
* The rectangle of display 16 and the ranges in displays 24 and 25 are not transcribed in the
  note. They are reconstructed here, following P0083 display 18, which copies PP1993, and are
  marked QUESTION in the leaf docs.

AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Decomp398a

noncomputable section

/-! ## Notation of PP1993 p. 43 -/

/-- PP1993 p. 43, the window length `H = Y^(1/3+ε)`. -/
def Hs (Y ε : ℝ) : ℝ := Y ^ (1 / 3 + ε)

/-- PP1993 p. 43, the Farey order `Q = sqrt H / 2`, as in `arcBase`. -/
def Qs (Y ε : ℝ) : ℝ := Real.sqrt (Hs Y ε) / 2

/-- PP1993 p. 43, the major arc exponent `B = 3/ε (2A + 25)`, as in `majorArcs`. -/
def Bs (ε A : ℝ) : ℝ := 3 / ε * (2 * A + 25)

/-- PP1993 p. 43, the minor arcs `m`, the base interval minus the major arcs `M`. -/
def minorArcs (N Y ε A : ℝ) : Set ℝ := arcBase Y ε \ majorArcs N Y ε A

/-- PP1993 p. 44 display 3, the distance `‖x‖` to the nearest integer. -/
def nnd (x : ℝ) : ℝ := |x - round x|

/-- PP1993 p. 44 display 3, the kernel `min(H, 1/‖2θ‖)` of the sum over `n` of `e(2nθ)`.
At the null set where `‖2θ‖ = 0` Lean reads `1/0` as `0`; integrals are unaffected. -/
def kern (H θ : ℝ) : ℝ := min H (1 / nnd (2 * θ))

/-- PP1993 p. 44 display 3, the weighted minor arc integral of `|S2|^2` centred at `ξ`. -/
def weightedS2 (N Y ε A ξ : ℝ) : ℝ :=
  ∫ α in minorArcs N Y ε A, ‖secondPoly Y α‖ ^ 2 * kern (Hs Y ε) (α - ξ) ^ 2

/-- PP1993 p. 44 display 5, the integral of `|S2|^2` over `m` and the window `|α - ξ| ≤ 1/H`. -/
def localS2 (N Y ε A ξ : ℝ) : ℝ :=
  ∫ α in minorArcs N Y ε A ∩ Set.Icc (ξ - 1 / Hs Y ε) (ξ + 1 / Hs Y ε), ‖secondPoly Y α‖ ^ 2

/-- PP1993 p. 44 display 5 for one pair `ε, A`, uniformly in `ξ`. -/
def Display5 (ε A : ℝ) : Prop :=
  ∃ C N0 : ℝ, ∀ N Y : ℝ, N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    ∀ ξ : ℝ, localS2 N Y ε A ξ ≤ C * Y * Real.log N ^ (-(2 * A + 3))

/-- PP1993 p. 43, the Dirichlet arc `I_{q,a}`, centre `a/q` and half width `1/(qQ)`. -/
def fareyArc (Y ε : ℝ) (q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / q - 1 / ((q : ℝ) * Qs Y ε)) ((a : ℝ) / q + 1 / ((q : ℝ) * Qs Y ε))

/-- PP1993 p. 46 display 14, the integral of `|S2|^2` over the punctured arc `I''_{q,a}`,
read as the arc `I_{q,a}` intersected with the minor arcs. -/
def arcS2 (N Y ε A : ℝ) (q a : ℕ) : ℝ :=
  ∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A, ‖secondPoly Y α‖ ^ 2

/-- PP1993 p. 43, `T2(η) = ∑_{j ≤ Y} e(jη)`. -/
def T2 (Y η : ℝ) : ℂ := ∑ j ∈ kRange 0 Y, phase ((j : ℝ) * η)

/-- PP1993 p. 43 and p. 47 display 15, `R2(η, q, a) = S2(a/q + η) - μ(q)/φ(q) T2(η)`. -/
def R2 (Y : ℝ) (q a : ℕ) (η : ℝ) : ℂ :=
  secondPoly Y ((a : ℝ) / q + η) -
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * T2 Y η

/-- PP1993 p. 43, `δ_χ`, equal to 1 for the principal character and 0 otherwise. -/
def deltaChi {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

/-- PP1993 p. 43, `W2(η, χ) = ∑_{j ≤ Y} (Λ(j) χ(j) - δ_χ) e(jη)`. -/
def W2 (Y : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℝ) : ℂ :=
  ∑ j ∈ kRange 0 Y, ((Λ j : ℂ) * χ j - deltaChi χ) * phase ((j : ℝ) * η)

/-- PP1993 p. 47 display 21, the window sum `∑_{x < n ≤ x + h, n ≤ Y} (Λ(n) χ(n) - δ_χ)`. -/
def winSum (Y : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (x h : ℝ) : ℂ :=
  ∑ n ∈ Finset.filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ x + h) (kRange 0 Y),
    ((Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ)

/-- PP1993 p. 48 display 24, the untruncated sum `∑_{x < n ≤ x + Θx} (Λ(n) χ(n) - δ_χ)`. -/
def shortDelta {q : ℕ} (χ : DirichletCharacter ℂ q) (x Θ : ℝ) : ℂ :=
  ∑ n ∈ kRange x (Θ * x), ((Λ n : ℂ) * χ n - deltaChi χ)

/-- PP1993 p. 43, the nontrivial zeros `ρ` of `L(s, χ)` with `σ ≤ Re ρ` and `|Im ρ| ≤ T`. -/
def zeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ T : ℝ) : Set ℂ :=
  {ρ | χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- PP1993 p. 47 display 16, the width of the rectangle of bad zeros.
QUESTION: the note does not transcribe display 16. The width `B log L / L` is reconstructed
from P0083 display 18, which uses `10 B/ε log L / L` in the same argument. -/
def rectWidth (ε A N : ℝ) : ℝ := Bs ε A * Real.log (Real.log N) / Real.log N

/-- PP1993 p. 47 display 16, a bad character: `L(s, χ)` has a zero in the rectangle
`σ ≥ 1 - rectWidth`, `|t| ≤ Y`. -/
def badChar (N Y ε A : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ ρ : ℂ, χ.LFunction ρ = 0 ∧ 1 - rectWidth ε A N ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y

private lemma nnd2_nonneg (θ : ℝ) : 0 ≤ nnd (2 * θ) := abs_nonneg _

private lemma nnd2_le_half (θ : ℝ) : nnd (2 * θ) ≤ 1 / 2 := by
  unfold nnd
  exact abs_sub_round (2 * θ)

/-- `{x | nnd (2 * x) ≤ r}` is the union of the intervals of radius `r/2` around the half-integers. -/
private lemma nnd2_level_eq (r : ℝ) :
    {x : ℝ | nnd (2 * x) ≤ r} = ⋃ m : ℤ, Set.Icc ((m:ℝ)/2 - r/2) ((m:ℝ)/2 + r/2) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc]
  constructor
  · intro hx
    refine ⟨round (2*x), ?_, ?_⟩
    · have h1 : (0:ℝ) ≤ r := le_trans (nnd2_nonneg x) hx
      have h2 : |2*x - (round (2*x):ℝ)| ≤ r := hx
      have := (abs_le.mp h2).1
      linarith
    · have h2 : |2*x - (round (2*x):ℝ)| ≤ r := hx
      have := (abs_le.mp h2).2
      linarith
  · rintro ⟨m, h1, h2⟩
    have h3 : |2*x - (m:ℝ)| ≤ r := by
      rw [abs_le]; constructor <;> linarith
    calc nnd (2 * x) = |2*x - (round (2*x):ℝ)| := rfl
      _ ≤ |2*x - (m:ℝ)| := round_le (2*x) m
      _ ≤ r := h3

private lemma measurableSet_nnd2_le (r : ℝ) : MeasurableSet {x : ℝ | nnd (2 * x) ≤ r} := by
  rw [nnd2_level_eq]
  exact MeasurableSet.iUnion fun m => isClosed_Icc.measurableSet

private lemma measurableSet_nnd_le (r : ℝ) : MeasurableSet {y : ℝ | nnd y ≤ r} := by
  rcases lt_or_ge r 0 with hr | hr
  · have h0 : {y : ℝ | nnd y ≤ r} = (∅ : Set ℝ) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      intro hy
      have h1 : (0:ℝ) ≤ nnd y := abs_nonneg _
      linarith
    rw [h0]; exact MeasurableSet.empty
  · have h : {y : ℝ | nnd y ≤ r} = ⋃ m : ℤ, Set.Icc ((m:ℝ) - r) ((m:ℝ) + r) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · intro hy
        have hy' : |y - (round y : ℝ)| ≤ r := hy
        exact ⟨round y, by linarith [(abs_le.mp hy').1], by linarith [(abs_le.mp hy').2]⟩
      · rintro ⟨m, h1, h2⟩
        have h3 : |y - (m:ℝ)| ≤ r := by rw [abs_le]; constructor <;> linarith
        exact le_trans (round_le y m) h3
    rw [h]
    exact MeasurableSet.iUnion fun m => isClosed_Icc.measurableSet

private lemma measurable_nnd2 : Measurable nnd := measurable_of_Iic measurableSet_nnd_le

private lemma int_Ioc_two_mul (c : ℝ) (hc : 0 ≤ c) :
    ∫ u in Set.Ioc (0:ℝ) c, (2 * u : ℝ) = c ^ 2 := by
  rw [← intervalIntegral.integral_of_le hc]
  rw [intervalIntegral.integral_const_mul]
  have h : ∫ u in (0:ℝ)..c, u = (c ^ 2 - 0 ^ 2) / 2 := by
    simpa using intervalIntegral.integral_pow (a := (0:ℝ)) (b := c) (n := 1)
  rw [h]; ring

private lemma setIcc_eq_interval {f : ℝ → ℝ} {p q : ℝ} (h : p ≤ q) :
    ∫ x in Set.Icc p q, f x = ∫ x in p..q, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]

/-! ### 1. The layer-cake identity for the kernel -/

private lemma layercake_pos {H s : ℝ} (hH : 0 < H) (hs : 0 < s) :
    min H (1 / s) ^ 2
      = ∫ u in Set.Ioc (0:ℝ) H, 2 * u * (if s ≤ 1 / u then (1:ℝ) else 0) := by
  have hc0 : 0 ≤ min H (1 / s) := le_min hH.le (by positivity)
  have hiff : ∀ u : ℝ, 0 < u → (s ≤ 1 / u ↔ u ≤ 1 / s) := by
    intro u hu
    rw [le_div_iff₀ hu, le_div_iff₀ hs]
    constructor <;> intro h <;> linarith [mul_comm s u]
  have hstep1 : ∫ u in Set.Ioc (0:ℝ) H, 2 * u * (if s ≤ 1 / u then (1:ℝ) else 0)
      = ∫ u in Set.Ioc (0:ℝ) H, (Set.Ioc (0:ℝ) (1/s)).indicator (fun u => (2*u:ℝ)) u := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hu0 : 0 < u := hu.1
    have hiff' : s ≤ 1 / u ↔ u ≤ 1 / s := hiff u hu0
    simp only [Set.indicator, Set.mem_Ioc]
    by_cases h : s ≤ 1 / u
    · rw [if_pos h, if_pos ⟨hu0, hiff'.1 h⟩]; ring
    · rw [if_neg h, if_neg (fun hh => h (hiff'.2 hh.2))]; ring
  rw [hstep1, setIntegral_indicator measurableSet_Ioc]
  have hset : Set.Ioc (0:ℝ) H ∩ Set.Ioc (0:ℝ) (1/s) = Set.Ioc (0:ℝ) (min H (1/s)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩; exact ⟨h1, le_min h2 h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (min_le_left _ _)⟩, ⟨h1, le_trans h2 (min_le_right _ _)⟩⟩
  rw [hset, int_Ioc_two_mul _ hc0]

private theorem kern_sq_le_layercake {H θ : ℝ} (hH : 0 < H) :
    min H (1 / nnd (2 * θ)) ^ 2
      ≤ ∫ u in Set.Ioc (0:ℝ) H, 2 * u * (if nnd (2 * θ) ≤ 1 / u then (1:ℝ) else 0) := by
  rcases eq_or_lt_of_le (nnd2_nonneg θ) with h | h
  · rw [← h]
    have hmin : min H (1 / (0:ℝ)) = 0 := by
      rw [show (1:ℝ)/0 = 0 by simp]
      exact min_eq_right (by linarith : (0:ℝ) ≤ H)
    rw [hmin]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine setIntegral_nonneg measurableSet_Ioc (fun u hu => ?_)
    have hu0 : 0 < u := hu.1
    have h1 : (0:ℝ) ≤ 1 / u := by positivity
    simp only [h1, if_true]
    nlinarith [hu0]
  · exact le_of_eq (layercake_pos hH h)

/-! ### 2. Union bound for set integrals -/

private theorem setInt_union_le_aux_p {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (s t : Set ℝ) (hIfs : IntegrableOn f s) (hIft : IntegrableOn f t)
    {U : Set ℝ} (hU : U ⊆ s ∪ t) :
    ∫ x in U, f x ≤ (∫ x in s, f x) + ∫ x in t, f x := by
  have h1 : ∫ x in U, f x ≤ ∫ x in s ∪ t, f x :=
    setIntegral_mono_set (hIfs.union hIft) (Filter.Eventually.of_forall hf0)
      (Filter.Eventually.of_forall hU)
  refine h1.trans ?_
  rw [← integral_add_measure hIfs hIft]
  exact integral_mono_measure (Measure.restrict_union_le s t)
    (Filter.Eventually.of_forall hf0) (hIfs.integrable.add_measure hIft)

private theorem setInt_biUnion_le {ι : Type*} {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hIfin : ∀ a b : ℝ, IntegrableOn f (Set.Icc a b))
    {lo hi : ℝ} (J : ι → Set ℝ) :
    ∀ (s : Finset ι), (∀ i ∈ s, J i ⊆ Set.Icc lo hi) →
      ∀ (U : Set ℝ), U ⊆ ⋃ i ∈ s, J i →
        ∫ x in U, f x ≤ ∑ i ∈ s, ∫ x in J i, f x := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro hJb U hcov
      have hUe' : U ⊆ (∅ : Set ℝ) := by
        intro x hx
        have h := hcov hx
        rw [Set.mem_iUnion] at h
        obtain ⟨i, hi⟩ := h
        rw [Set.mem_iUnion] at hi
        obtain ⟨hit, -⟩ := hi
        exact absurd hit (by simp)
      rw [show U = (∅ : Set ℝ) from Set.Subset.antisymm hUe' (Set.empty_subset _)]
      simp
  | insert i t hit ih =>
      intro hJb U hcov
      have hJib : J i ⊆ Set.Icc lo hi := hJb i (by rw [Finset.mem_insert]; exact Or.inl rfl)
      have hJtb : ∀ j ∈ t, J j ⊆ Set.Icc lo hi :=
        fun j hj => hJb j (by rw [Finset.mem_insert]; exact Or.inr hj)
      have hUtb : (⋃ j ∈ t, J j) ⊆ Set.Icc lo hi := by
        intro x hx
        rw [Set.mem_iUnion] at hx
        obtain ⟨j, hxj⟩ := hx
        rw [Set.mem_iUnion] at hxj
        obtain ⟨hj, hxj⟩ := hxj
        exact hJtb j hj hxj
      have hcov' : U ⊆ J i ∪ ⋃ j ∈ t, J j := by
        intro x hx
        have h := hcov hx
        rw [Set.mem_iUnion] at h
        obtain ⟨j, hj⟩ := h
        rw [Set.mem_iUnion] at hj
        obtain ⟨hj, hxj⟩ := hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact Set.mem_union_left _ hxj
        · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hxj⟩⟩)
      have hJint : IntegrableOn f (J i) := (hIfin lo hi).mono_set hJib
      have hUtint : IntegrableOn f (⋃ j ∈ t, J j) := (hIfin lo hi).mono_set hUtb
      have step := setInt_union_le_aux_p hf0 (J i) (⋃ j ∈ t, J j) hJint hUtint hcov'
      have ih' := ih hJtb (⋃ j ∈ t, J j) (fun x hx => hx)
      rw [Finset.sum_insert hit]
      linarith

/-! ### 3. Chaining windows -/

private theorem window_chain {f : ℝ → ℝ} {H V : ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hIfin : ∀ a b : ℝ, IntegrableOn f (Set.Icc a b))
    (hH : 0 < H) (hV : 0 ≤ V)
    (hwin : ∀ c : ℝ, ∫ x in Set.Icc (c - 1/H) (c + 1/H), f x ≤ V) :
    ∀ (n : ℕ) (p q : ℝ), 1 ≤ n → p ≤ q → q - p ≤ n * (2/H) →
      ∫ x in Set.Icc p q, f x ≤ n * V := by
  intro n
  induction n with
  | zero => intro p q hn; exact absurd hn (by norm_num)
  | succ k ih =>
      intro p q hn hpq hlen
      rw [setIcc_eq_interval hpq]
      have hpp : p ≤ p + 2/H := by
        have h0 : (0:ℝ) < 2/H := by positivity
        linarith
      have hw1 : ∫ x in p..(p + 2/H), f x ≤ V := by
        have hw := hwin (p + 1/H)
        have he : p + 1/H - 1/H = p := by ring
        have he2 : p + 1/H + 1/H = p + 2/H := by ring
        rw [he, he2, setIcc_eq_interval hpp] at hw
        exact hw
      have hmono : ∀ u v : ℝ, p ≤ u → u ≤ v → v ≤ p + 2/H →
          ∫ x in u..v, f x ≤ ∫ x in p..(p + 2/H), f x := by
        intro u v hpu huv hvd
        rw [← setIcc_eq_interval huv, ← setIcc_eq_interval hpp]
        refine setIntegral_mono_set (hIfin p (p + 2/H)) (Filter.Eventually.of_forall hf0) ?_
        filter_upwards with x hx using ⟨le_trans hpu hx.1, le_trans hx.2 hvd⟩
      rcases le_or_gt q (p + 2/H) with hq | hq
      · have h1 : ∫ x in p..q, f x ≤ ∫ x in p..(p + 2/H), f x := hmono p q le_rfl hpq hq
        have hk1 : (1:ℝ) ≤ ((k:ℝ) + 1) := by
          have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
          linarith
        have hcast : ((k + 1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
        rw [hcast]
        calc ∫ x in p..q, f x ≤ V := le_trans h1 hw1
          _ ≤ ((k:ℝ) + 1) * V := le_mul_of_one_le_left hV hk1
      · have hI1 : IntervalIntegrable f volume p (p + 2/H) :=
          ⟨(hIfin p (p + 2/H)).mono_set (by intro x hx; exact ⟨le_of_lt hx.1, hx.2⟩),
           (hIfin (p + 2/H) p).mono_set (by intro x hx; exact ⟨le_of_lt hx.1, hx.2⟩)⟩
        have hI2 : IntervalIntegrable f volume (p + 2/H) q :=
          ⟨(hIfin (p + 2/H) q).mono_set (by intro x hx; exact ⟨le_of_lt hx.1, hx.2⟩),
           (hIfin q (p + 2/H)).mono_set (by intro x hx; exact ⟨le_of_lt hx.1, hx.2⟩)⟩
        have hsplit : ∫ x in p..q, f x = (∫ x in p..(p + 2/H), f x) + ∫ x in (p+2/H)..q, f x :=
          (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
        rw [hsplit]
        have hlen' : q - (p + 2/H) ≤ (k:ℝ) * (2/H) := by
          have hk : ((k:ℝ)+1) * (2/H) = (k:ℝ) * (2/H) + 2/H := by ring
          have hcast0 : ((k+1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
          rw [hcast0, hk] at hlen
          linarith
        have hcast : ((k + 1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          have hempty : Set.Icc (p + 2/H) q = ∅ := by
            rw [Set.Icc_eq_empty]; linarith
          have hzero : ∫ x in (p + 2/H)..q, f x = 0 := by
            rw [← setIcc_eq_interval (le_of_lt hq), hempty]; simp
          rw [hzero, add_zero]
          have hone : (((0 + 1 : ℕ)) : ℝ) * V = V := by norm_num
          rw [hone]
          exact hw1
        · have h3 := ih (p + 2/H) q hkpos (le_of_lt hq) hlen'
          rw [setIcc_eq_interval (le_of_lt hq)] at h3
          rw [hcast]
          calc (∫ x in p..(p + 2/H), f x) + ∫ x in (p+2/H)..q, f x
              ≤ V + (k:ℝ) * V := by linarith
            _ = ((k:ℝ) + 1) * V := by ring

/-! ### 3b. The level set of the kernel -/

private theorem level_set_bound {g : ℝ → ℝ} {H V a b r : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hIfin : ∀ u v : ℝ, IntegrableOn g (Set.Icc u v))
    (hH : 0 < H) (hV : 0 ≤ V) (hr : r ≤ 2) (hr0 : 0 < r)
    (hab : a ≤ b) (hba : b - a ≤ 3)
    (hgsupp : ∀ x, (x < a ∨ b < x) → g x = 0)
    (hwin : ∀ c : ℝ, ∫ x in Set.Icc (c - 1/H) (c + 1/H), g x ≤ V) :
    ∫ x in {x : ℝ | nnd (2 * x) ≤ r} ∩ Set.Icc a b, g x
      ≤ (17 : ℝ) * ((⌈r * H / 2⌉₊ : ℝ) * V) := by
  set n : ℕ := ⌈r * H / 2⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.ceil_pos.mpr (by positivity)
  have hrn : r ≤ (n:ℝ) * (2/H) := by
    have h1 : r * H / 2 ≤ (n:ℝ) := Nat.le_ceil _
    have h3 : r * H ≤ (n:ℝ) * 2 := by linarith
    have h4 : r ≤ ((n:ℝ) * 2) / H := (le_div_iff₀ hH).mpr h3
    calc r ≤ ((n:ℝ) * 2) / H := h4
      _ = (n:ℝ) * (2/H) := by ring
  set M : ℤ := ⌊2 * a⌋ - 4 with hM
  have hcov : ({x : ℝ | nnd (2 * x) ≤ r} ∩ Set.Icc a b)
      ⊆ ⋃ m ∈ Finset.Icc M (M + 16),
          Set.Icc ((m:ℝ)/2 - r/2) ((m:ℝ)/2 + r/2) := by
    intro x hx
    obtain ⟨hnd, hxab⟩ := hx
    set m : ℤ := round (2*x) with hm
    have hm1 : |2*x - (m:ℝ)| ≤ r := hnd
    have hmb : m ∈ Finset.Icc M (M + 16) := by
      rw [Finset.mem_Icc]
      have hlow : (M:ℝ) ≤ (m:ℝ) := by
        have h1 := (abs_le.mp hm1).2
        have h2 : a ≤ x := hxab.1
        have h3 : (⌊2*a⌋ : ℝ) ≤ 2*a := Int.floor_le (2*a)
        simp only [hM]; push_cast; linarith
      have hup : (m:ℝ) ≤ ((M + 16 : ℤ) : ℝ) := by
        have h1 := (abs_le.mp hm1).1
        have h2 : x ≤ b := hxab.2
        have h3 : 2*a < (⌊2*a⌋ : ℝ) + 1 := Int.lt_floor_add_one (2*a)
        simp only [hM]; push_cast; linarith
      constructor
      · exact_mod_cast hlow
      · exact_mod_cast hup
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmb, ?_⟩⟩
    rw [Set.mem_Icc]
    have := (abs_le.mp hm1)
    constructor <;> linarith
  set L : ℝ := |a| + |b| + 100 with hL
  have hJb : ∀ m ∈ Finset.Icc M (M + 16),
      Set.Icc ((m:ℝ)/2 - r/2) ((m:ℝ)/2 + r/2) ⊆ Set.Icc (-L) L := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hm1 : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
    have hm2 : (m:ℝ) ≤ ((M + 16 : ℤ) : ℝ) := by exact_mod_cast hm.2
    have hMv : (M:ℝ) = (⌊2*a⌋ : ℝ) - 4 := by simp only [hM]; push_cast; ring
    have hm1' : (⌊2*a⌋ : ℝ) - 4 ≤ (m:ℝ) := by rw [← hMv]; exact hm1
    have hm2' : (m:ℝ) ≤ (⌊2*a⌋ : ℝ) + 12 := by
      have h3 : ((M + 16 : ℤ) : ℝ) = (M:ℝ) + 16 := by push_cast; ring
      rw [h3] at hm2
      rw [hMv] at hm2
      linarith
    have hfl : (⌊2*a⌋ : ℝ) ≤ 2*a := Int.floor_le (2*a)
    have hfl2 : 2*a < (⌊2*a⌋ : ℝ) + 1 := Int.lt_floor_add_one (2*a)
    have hr2 : r/2 ≤ 1 := by linarith
    simp only [hL]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b, hm1', hr2, hfl2]
    · linarith [le_abs_self a, abs_nonneg b, hm2', hfl, hr2]
  have hstep := setInt_biUnion_le hg0 hIfin
    (lo := -L) (hi := L)
    (J := fun m : ℤ => Set.Icc ((m:ℝ)/2 - r/2) ((m:ℝ)/2 + r/2))
    (s := Finset.Icc M (M + 16)) (U := {x : ℝ | nnd (2 * x) ≤ r} ∩ Set.Icc a b) hJb hcov
  have hterm : ∀ m ∈ Finset.Icc M (M + 16),
      ∫ x in Set.Icc ((m:ℝ)/2 - r/2) ((m:ℝ)/2 + r/2), g x ≤ (n:ℝ) * V := by
    intro m hm
    refine window_chain hg0 hIfin hH hV hwin n
      ((m:ℝ)/2 - r/2) ((m:ℝ)/2 + r/2) hn1 (by linarith) ?_
    linarith
  refine hstep.trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Int.card_Icc]
  have hcard : (M + 16 + 1 - M).toNat = 17 := by
    have h : (M + 16 + 1 - M : ℤ) = 17 := by ring
    rw [h]; norm_num
  rw [hcard]
  norm_num

/-! ### 4. Bounded measurable functions are integrable on intervals -/

private lemma integrableOn_Icc_of_bounded {f : ℝ → ℝ} {B : ℝ} (hgm : Measurable f)
    (hgb : ∀ x, ‖f x‖ ≤ B) (a b : ℝ) : IntegrableOn f (Set.Icc a b) := by
  refine IntegrableOn.of_bound ?_ hgm.aestronglyMeasurable B (Filter.Eventually.of_forall hgb)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private lemma integrable_of_bounded_support {f : ℝ → ℝ} {a b B : ℝ} (hgm : Measurable f)
    (hgb : ∀ x, ‖f x‖ ≤ B) (hgsupp : ∀ x, (x < a ∨ b < x) → f x = 0) (hab : a ≤ b) :
    Integrable f := by
  have hEq : f = (Set.Icc a b).indicator f := by
    funext x
    by_cases h : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      rcases le_or_gt x a with hxa | hxa
      · rcases lt_or_eq_of_le hxa with hlt | heq
        · exact hgsupp x (Or.inl hlt)
        · subst heq; exact absurd ⟨le_rfl, hab⟩ h
      · have hxb : b < x := lt_of_not_ge fun hxb' => h ⟨le_of_lt hxa, hxb'⟩
        exact hgsupp x (Or.inr hxb)
  rw [hEq]
  exact (integrableOn_Icc_of_bounded hgm hgb a b).integrable_indicator measurableSet_Icc

/-! ### 5. Support bookkeeping -/

private lemma eq_indicator_of_support {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgsupp : ∀ x, (x < a ∨ b < x) → g x = 0) (x : ℝ) :
    g x = (Set.Icc a b).indicator g x := by
  by_cases h : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    rcases le_or_gt x a with hxa | hxa
    · rcases lt_or_eq_of_le hxa with hlt | heq
      · exact hgsupp x (Or.inl hlt)
      · subst heq; exact absurd ⟨le_rfl, hab⟩ h
    · exact hgsupp x (Or.inr (lt_of_not_ge fun hb => h ⟨le_of_lt hxa, hb⟩))

private lemma setIntegral_eq_inter_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgsupp : ∀ x, (x < a ∨ b < x) → g x = 0) (r : ℝ) :
    ∫ x in {x : ℝ | nnd (2 * x) ≤ r}, g x
      = ∫ x in {x : ℝ | nnd (2 * x) ≤ r} ∩ Set.Icc a b, g x := by
  rw [← setIntegral_indicator measurableSet_Icc]
  exact setIntegral_congr_fun (measurableSet_nnd2_le r)
    (fun x _ => eq_indicator_of_support hab hgsupp x)

/-! ### 6. Fubini -/

private lemma measurableSet_nnd2_le_inv : MeasurableSet {p : ℝ × ℝ | nnd (2 * p.1) ≤ 1 / p.2} := by
  have hset : ∀ p : ℝ × ℝ, (nnd (2 * p.1) ≤ 1 / p.2) ↔
      ∃ m : ℤ, (m:ℝ)/2 - (1/p.2)/2 ≤ p.1 ∧ p.1 ≤ (m:ℝ)/2 + (1/p.2)/2 := by
    intro p
    have hiff := Set.ext_iff.mp (nnd2_level_eq (1/p.2)) p.1
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc] at hiff
    constructor
    · intro h1
      obtain ⟨m, h2, h3⟩ := hiff.mp h1
      exact ⟨m, by linarith, by linarith⟩
    · rintro ⟨m, h2, h3⟩
      exact hiff.mpr ⟨m, by linarith, by linarith⟩
  have h : {p : ℝ × ℝ | nnd (2 * p.1) ≤ 1 / p.2}
      = ⋃ m : ℤ, {p : ℝ × ℝ | (m:ℝ)/2 - (1/p.2)/2 ≤ p.1 ∧ p.1 ≤ (m:ℝ)/2 + (1/p.2)/2} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact hset p
  rw [h]
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.inter
  · exact measurableSet_le (f := fun p : ℝ × ℝ => (m:ℝ)/2 - (1/p.2)/2)
      (g := fun p : ℝ × ℝ => p.1) (by fun_prop) measurable_fst
  · exact measurableSet_le (f := fun p : ℝ × ℝ => p.1)
      (g := fun p : ℝ × ℝ => (m:ℝ)/2 + (1/p.2)/2) measurable_fst (by fun_prop)

private theorem fubini_step {g : ℝ → ℝ} {H : ℝ} (hH : 0 < H) (hg0 : ∀ x, 0 ≤ g x)
    (hgm : Measurable g) (hgi : Integrable g) :
    (∫ x, g x * (∫ u in Set.Ioc (0:ℝ) H, 2 * u * (if nnd (2 * x) ≤ 1 / u then (1:ℝ) else 0))
      = ∫ u in Set.Ioc (0:ℝ) H, 2 * u * (∫ x in {x : ℝ | nnd (2 * x) ≤ 1 / u}, g x))
    ∧ IntegrableOn (fun u => 2 * u * (∫ x in {x : ℝ | nnd (2 * x) ≤ 1 / u}, g x)) (Set.Ioc (0:ℝ) H)
    ∧ Integrable (fun x => g x * (∫ u in Set.Ioc (0:ℝ) H, 2 * u * (if nnd (2 * x) ≤ 1 / u then (1:ℝ) else 0))) := by
  set φ : ℝ → ℝ → ℝ := fun x u => 2 * u * (if nnd (2 * x) ≤ 1 / u then (1:ℝ) else 0) with hφ
  have hpt : ∀ (u x : ℝ), g x * φ x u = (2*u) * (({y : ℝ | nnd (2 * y) ≤ 1/u}).indicator g) x := by
    intro u x
    simp only [hφ, Set.indicator, Set.mem_setOf_eq]
    by_cases h : nnd (2 * x) ≤ 1/u
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  have hInt : Integrable (Function.uncurry (fun x u => g x * φ x u))
      (volume.prod (volume.restrict (Set.Ioc (0:ℝ) H))) := by
    have h2 : IntegrableOn (fun u : ℝ => 2 * |u|) (Set.Ioc (0:ℝ) H) := by
      refine IntegrableOn.of_bound ?_ ?_ (2*H) ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      · exact (continuous_const.mul continuous_abs).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, show |(2:ℝ)| = 2 from by norm_num,
          abs_of_nonneg (abs_nonneg u)]
        have h1 : |u| ≤ H := by rw [abs_of_nonneg (le_of_lt hu.1)]; exact hu.2
        nlinarith
    have hbase : Integrable (Function.uncurry (fun x u => ‖g x‖ * (2 * |u|)))
        (volume.prod (volume.restrict (Set.Ioc (0:ℝ) H))) :=
      hgi.norm.mul_prod h2
    refine hbase.mono' ?_ ?_
    · have hm1 : Measurable (fun p : ℝ × ℝ => g p.1) := hgm.comp measurable_fst
      have hm2 : Measurable (fun p : ℝ × ℝ => (2:ℝ) * p.2 * (if nnd (2 * p.1) ≤ 1/p.2 then (1:ℝ) else 0)) := by
        have hbase2 : Measurable (fun p : ℝ × ℝ => (2:ℝ) * p.2) := by fun_prop
        have hind : Measurable (Set.indicator {p : ℝ × ℝ | nnd (2 * p.1) ≤ 1 / p.2} (fun _ : ℝ × ℝ => (1:ℝ))) :=
          measurable_const.indicator measurableSet_nnd2_le_inv
        have heq : (fun p : ℝ × ℝ => (2:ℝ) * p.2 * (if nnd (2 * p.1) ≤ 1/p.2 then (1:ℝ) else 0))
            = fun p : ℝ × ℝ => (2 * p.2) * (Set.indicator {p : ℝ × ℝ | nnd (2 * p.1) ≤ 1 / p.2} (fun _ : ℝ × ℝ => (1:ℝ))) p := by
          funext p
          simp only [Set.indicator, Set.mem_setOf_eq]
        rw [heq]
        exact hbase2.mul hind
      have hfun : Function.uncurry (fun x u => g x * φ x u)
          = fun p : ℝ × ℝ => g p.1 * ((2) * p.2 * (if nnd (2 * p.1) ≤ 1/p.2 then (1:ℝ) else 0)) := rfl
      rw [hfun]
      exact (hm1.mul hm2).aestronglyMeasurable
    · filter_upwards with p
      obtain ⟨x, u⟩ := p
      simp only [Function.uncurry, hφ]
      have hif : |(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have h2u : |(2:ℝ) * u| = 2 * |u| := by
        rw [abs_mul, show |(2:ℝ)| = 2 from by norm_num]
      have h1 : |g x * (2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0))|
          = |g x| * |2*u| * |(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0)| := by
        simp only [abs_mul]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2u]
      calc |g x| * (2*|u|) * |(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0)|
          ≤ |g x| * (2*|u|) * 1 := by
            apply mul_le_mul_of_nonneg_left hif; positivity
        _ = |g x| * (2*|u|) := by ring
  have hL : ∫ x, g x * (∫ u in Set.Ioc (0:ℝ) H, φ x u)
      = ∫ x, ∫ u, g x * φ x u ∂(volume.restrict (Set.Ioc (0:ℝ) H)) := by
    congr 1
    funext x
    rw [integral_const_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, MeasureTheory.integral_integral_swap hInt]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    have h1 : ∫ x, g x * φ x u = ∫ x, (2*u) * (({y : ℝ | nnd (2 * y) ≤ 1/u}).indicator g) x := by
      congr 1
      funext x
      exact hpt u x
    rw [h1, integral_const_mul, integral_indicator (measurableSet_nnd2_le (1/u))]
  · have hleft : Integrable (fun u => ∫ x, g x * φ x u) (volume.restrict (Set.Ioc (0:ℝ) H)) :=
      hInt.integral_prod_right
    refine hleft.congr ?_
    filter_upwards with u
    have h1 : ∫ x, g x * φ x u = ∫ x, (2*u) * (({y : ℝ | nnd (2 * y) ≤ 1/u}).indicator g) x := by
      congr 1
      funext x
      exact hpt u x
    rw [h1, integral_const_mul, integral_indicator (measurableSet_nnd2_le (1/u))]
  · have hleft : Integrable (fun x => ∫ u, g x * φ x u ∂(volume.restrict (Set.Ioc (0:ℝ) H))) volume :=
      hInt.integral_prod_left
    refine hleft.congr ?_
    filter_upwards with x
    rw [integral_const_mul]

/-! ### 7. Assembly -/

private theorem kern_bound {g : ℝ → ℝ} {H V a b B : ℝ}
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgb : ∀ x, ‖g x‖ ≤ B)
    (hgsupp : ∀ x, (x < a ∨ b < x) → g x = 0)
    (hab : a ≤ b) (hba : b - a ≤ 3)
    (hH : 1 ≤ H) (hV : 0 ≤ V)
    (hwin : ∀ c : ℝ, ∫ x in Set.Icc (c - 1/H) (c + 1/H), g x ≤ V) :
    ∫ x, g x * (min H (1 / nnd (2 * x))) ^ 2 ≤ 64 * H ^ 2 * V := by
  have hH0 : 0 < H := by linarith
  have hIfin : ∀ u v : ℝ, IntegrableOn g (Set.Icc u v) := fun u v => integrableOn_Icc_of_bounded hgm hgb u v
  have hgi : Integrable g := integrable_of_bounded_support hgm hgb hgsupp hab
  have hKnn : ∀ x, 0 ≤ min H (1 / nnd (2 * x)) := fun x => le_min hH0.le (div_nonneg (by norm_num) (nnd2_nonneg x))
  have hKL : ∀ x, min H (1 / nnd (2 * x)) ≤ H := fun x => min_le_left _ _
  -- inner integral is at most `H ^ 2`
  have hinner : ∀ x, ∫ u in Set.Ioc (0:ℝ) H, 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) ≤ H^2 := by
    intro x
    have hm : Measurable (fun u : ℝ => 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0)) := by
      have hset : MeasurableSet {u : ℝ | nnd (2 * x) ≤ 1 / u} := measurableSet_le measurable_const (by measurability)
      have hind : Measurable (Set.indicator {u : ℝ | nnd (2 * x) ≤ 1 / u} (fun _ : ℝ => (1:ℝ))) :=
        measurable_const.indicator hset
      have heq : (fun u : ℝ => 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0))
          = fun u : ℝ => (2*u) * (Set.indicator {u : ℝ | nnd (2 * x) ≤ 1 / u} (fun _ : ℝ => (1:ℝ))) u := by
        funext u; simp only [Set.indicator, Set.mem_setOf_eq]
      rw [heq]
      exact (measurable_const.mul measurable_id).mul hind
    have hb1 : IntegrableOn (fun u : ℝ => 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0)) (Set.Ioc (0:ℝ) H) := by
      refine IntegrableOn.of_bound ?_ hm.aestronglyMeasurable (2*H) ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        have hu0 : (0:ℝ) ≤ u := le_of_lt hu.1
        have hif : (if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have hif0 : (0:ℝ) ≤ (if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) := by split_ifs <;> norm_num
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hif0)]
        nlinarith [hu.2]
    have hb2 : IntegrableOn (fun u : ℝ => (2*u:ℝ)) (Set.Ioc (0:ℝ) H) := by
      refine IntegrableOn.of_bound ?_ (by fun_prop : Measurable fun u : ℝ => 2*u).aestronglyMeasurable (2*H) ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        have hu0 : (0:ℝ) < u := hu.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*u)]
        linarith [hu.2]
    have hm2 := setIntegral_mono_on (f := fun u : ℝ => 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0))
      (g := fun u : ℝ => (2*u:ℝ)) (hf := hb1) (hg := hb2) measurableSet_Ioc
      (fun u hu => by
        have hu0 : (0:ℝ) < u := hu.1
        have hif : (if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        calc 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) ≤ 2*u*1 :=
              mul_le_mul_of_nonneg_left hif (by linarith)
          _ = 2*u := by ring)
    rw [int_Ioc_two_mul H hH0.le] at hm2
    exact hm2
  obtain ⟨hfub, hPsiInt, hRInt⟩ := fubini_step hH0 hg0 hgm hgi
  -- step 1: the pointwise kernel bound, integrated
  have step1 : ∫ x, g x * (min H (1 / nnd (2 * x))) ^ 2
      ≤ ∫ x, g x * (∫ u in Set.Ioc (0:ℝ) H, 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0)) := by
    refine integral_mono ?_ ?_ ?_
    · refine (hgi.norm.mul_const (H^2)).mono' ?_ ?_
      · exact (hgm.mul ((measurable_const.min (measurable_const.div (measurable_nnd2.comp (by fun_prop : Measurable fun x : ℝ => 2 * x)))).pow_const 2)).aestronglyMeasurable
      · filter_upwards with x
        have h1 : (min H (1/nnd (2 * x)))^2 ≤ H^2 := by
          have h2 := hKnn x; have h3 := hKL x; nlinarith
        have h4 : (0:ℝ) ≤ (min H (1/nnd (2 * x)))^2 := sq_nonneg _
        simp only [Real.norm_eq_abs, abs_of_nonneg (hg0 x), abs_of_nonneg (mul_nonneg (hg0 x) h4)]
        exact mul_le_mul_of_nonneg_left h1 (hg0 x)
    · refine (hgi.norm.mul_const (H^2)).mono' ?_ ?_
      · exact hRInt.aestronglyMeasurable
      · filter_upwards with x
        have h1 := hinner x
        have h2 : (0:ℝ) ≤ ∫ u in Set.Ioc (0:ℝ) H, 2*u*(if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) := by
          refine setIntegral_nonneg measurableSet_Ioc (fun u hu => ?_)
          have hu0 : (0:ℝ) < u := hu.1
          have hif0 : (0:ℝ) ≤ (if nnd (2 * x) ≤ 1/u then (1:ℝ) else 0) := by split_ifs <;> norm_num
          exact mul_nonneg (by linarith) hif0
        simp only [Real.norm_eq_abs, abs_of_nonneg (hg0 x), abs_of_nonneg (mul_nonneg (hg0 x) h2)]
        exact mul_le_mul_of_nonneg_left h1 (hg0 x)
    · intro x
      exact mul_le_mul_of_nonneg_left (kern_sq_le_layercake hH0) (hg0 x)
  rw [hfub] at step1
  -- split the `u` integral
  set Psi : ℝ → ℝ := fun u => 2 * u * (∫ x in {x : ℝ | nnd (2 * x) ≤ 1 / u}, g x) with hPsi
  have hGL : ∀ s : Set ℝ, ∫ x in s, g x ≤ ∫ x, g x := by
    intro s
    have h := setIntegral_mono_set (μ := volume) (f := g) (s := s) (t := Set.univ)
      (by simpa using hgi)
      (Filter.Eventually.of_forall hg0) (Filter.Eventually.of_forall (fun x _ => Set.mem_univ x))
    simpa using h
  have hdisj : Disjoint (Set.Ioc (0:ℝ) (1/2)) (Set.Ioc (1/2) H) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.1]
  have hun : Set.Ioc (0:ℝ) (1/2) ∪ Set.Ioc (1/2) H = Set.Ioc (0:ℝ) H := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro (⟨a1, b1⟩ | ⟨a1, b1⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · intro ⟨a1, b1⟩
      rcases le_or_gt x (1/2) with h | h
      · exact Or.inl ⟨a1, h⟩
      · exact Or.inr ⟨by linarith, b1⟩
  have hsplit : ∫ u in Set.Ioc (0:ℝ) H, Psi u
      = (∫ u in Set.Ioc (0:ℝ) (1/2), Psi u) + ∫ u in Set.Ioc (1/2) H, Psi u := by
    have h1 : IntegrableOn Psi (Set.Ioc (0:ℝ) (1/2)) :=
      hPsiInt.mono_set (fun x hx => ⟨hx.1, le_trans hx.2 (by linarith : (1:ℝ)/2 ≤ H)⟩)
    have h2 : IntegrableOn Psi (Set.Ioc (1/2) H) :=
      hPsiInt.mono_set (fun x hx => ⟨lt_trans (by norm_num : (0:ℝ) < 1/2) hx.1, hx.2⟩)
    have h := setIntegral_union (f := Psi) hdisj measurableSet_Ioc h1 h2
    rw [hun] at h
    exact h
  -- part A
  have hA : ∫ u in Set.Ioc (0:ℝ) (1/2), Psi u ≤ (1/4) * (((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * V) := by
    have hPsieq : ∀ u ∈ Set.Ioc (0:ℝ) (1/2), Psi u = 2*u*(∫ x, g x) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have hge : (1:ℝ)/2 ≤ 1/u := by
        rw [le_div_iff₀ hu0]; nlinarith [hu.1, hu.2]
      have huniv : {x : ℝ | nnd (2 * x) ≤ 1/u} = Set.univ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact le_trans (nnd2_le_half x) hge
      simp only [hPsi, huniv, setIntegral_univ]
    rw [setIntegral_congr_fun measurableSet_Ioc hPsieq]
    have hval : ∫ u in Set.Ioc (0:ℝ) (1/2), 2*u*(∫ x, g x) = (1/4) * (∫ x, g x) := by
      rw [show (fun u : ℝ => 2*u*(∫ x, g x)) = fun u => (∫ x, g x) * (2*u) from by funext u; ring]
      rw [integral_const_mul, int_Ioc_two_mul (1/2) (by norm_num)]
      ring
    rw [hval]
    have hGn : ∫ x, g x ≤ ((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * V := by
      have h1 : ∫ x, g x = ∫ x in Set.Icc a b, g x := by
        rw [show (∫ x, g x) = ∫ x, (Set.Icc a b).indicator g x from by
          congr 1
          funext x
          exact eq_indicator_of_support hab hgsupp x]
        rw [integral_indicator measurableSet_Icc]
      rw [h1]
      have hn1 : 1 ≤ ⌈(b-a)*H/2⌉₊ + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hlen : b - a ≤ ((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * (2/H) := by
        have h2 : (b-a)*H/2 ≤ (⌈(b-a)*H/2⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (0:ℝ) < 2/H := by positivity
        have h4 : b - a = ((b-a)*H/2) * (2/H) := by field_simp
        calc b - a = ((b-a)*H/2) * (2/H) := h4
          _ ≤ (⌈(b-a)*H/2⌉₊ : ℝ) * (2/H) := mul_le_mul_of_nonneg_right h2 h3.le
          _ ≤ ((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * (2/H) := by
              have h5 : (⌈(b-a)*H/2⌉₊ : ℝ) ≤ ((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact mul_le_mul_of_nonneg_right h5 h3.le
      exact window_chain hg0 hIfin hH0 hV hwin (⌈(b-a)*H/2⌉₊ + 1) a b hn1 hab hlen
    have hG0 : (0:ℝ) ≤ ∫ x, g x := by
      rw [← setIntegral_univ]
      exact setIntegral_nonneg MeasurableSet.univ (fun x _ => hg0 x)
    nlinarith [hGn, hG0, hV]
  -- part B
  have hB : ∫ u in Set.Ioc (1/2) H, Psi u ≤ 51 * H^2 * V := by
    have hpt : ∀ u ∈ Set.Ioc (1/2:ℝ) H, Psi u ≤ (51*H)*V := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hr2 : 1/u ≤ 2 := by rw [div_le_iff₀ hu0]; nlinarith [hu.1]
      have hr0 : 0 < 1/u := by positivity
      have hle' : ∫ x in {x : ℝ | nnd (2 * x) ≤ 1/u}, g x
          ≤ (17:ℝ) * ((⌈(1/u)*H/2⌉₊ : ℝ) * V) := by
        rw [setIntegral_eq_inter_Icc hab hgsupp (1/u)]
        exact level_set_bound hg0 hIfin hH0 hV hr2 hr0 hab hba hgsupp hwin
      have hceil : (⌈(1/u)*H/2⌉₊ : ℝ) ≤ (1/u)*H/2 + 1 := by
        have hpos : (0:ℝ) ≤ (1/u)*H/2 := by positivity
        have := Nat.ceil_lt_add_one hpos
        linarith
      have hInt0 : (0:ℝ) ≤ ∫ x in {x : ℝ | nnd (2 * x) ≤ 1/u}, g x :=
        setIntegral_nonneg (measurableSet_nnd2_le _) (fun x _ => hg0 x)
      have hb : (0:ℝ) ≤ (⌈(1/u)*H/2⌉₊ : ℝ) * V := by positivity
      have hmain : ∫ x in {x : ℝ | nnd (2 * x) ≤ 1/u}, g x ≤ 17 * ((1/u)*H/2 + 1) * V := by
        nlinarith [hle', hceil, hV]
      have hexp : 2*u*(17 * ((1/u)*H/2 + 1) * V) = (17*(H + 2*u))*V := by
        field_simp
      simp only [hPsi]
      calc 2*u*(∫ x in {x : ℝ | nnd (2 * x) ≤ 1/u}, g x) ≤ 2*u*(17 * ((1/u)*H/2 + 1) * V) :=
            mul_le_mul_of_nonneg_left hmain (by linarith)
        _ = (17*(H + 2*u))*V := hexp
        _ ≤ (51*H)*V := by
            have huH : u ≤ H := hu.2
            nlinarith [hV, huH, hH0]
    refine (setIntegral_mono_on (f := Psi) (g := fun _ => (51*H)*V)
      (hf := ?_) (hg := ?_) measurableSet_Ioc hpt).trans ?_
    · exact hPsiInt.mono_set (fun x hx => ⟨lt_trans (by norm_num : (0:ℝ) < 1/2) hx.1, hx.2⟩)
    · refine IntegrableOn.of_bound ?_ measurable_const.aestronglyMeasurable (51*H*V) ?_
      · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hconst : ∫ u in Set.Ioc (1/2:ℝ) H, (51*H)*V = (H - 1/2) * ((51*H)*V) := by
      rw [← intervalIntegral.integral_of_le (by linarith : (1:ℝ)/2 ≤ H)]
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
    rw [hconst]
    have hhv : (0:ℝ) ≤ H - 1/2 := by linarith
    nlinarith [hV, hH0]
  -- finish
  have hAb : (1/4) * (((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * V) ≤ H^2 * V := by
    have h0 : (0:ℝ) ≤ (b-a)*H/2 := by
      have hba : (0:ℝ) ≤ b - a := by linarith
      positivity
    have h2 : (⌈(b-a)*H/2⌉₊ : ℝ) ≤ (b-a)*H/2 + 1 := le_of_lt (Nat.ceil_lt_add_one h0)
    have h3 : (b-a)*H/2 ≤ 3*H/2 := by nlinarith
    have h4 : (1/4) * (((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ)) ≤ H^2 := by
      have hc : ((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) = (⌈(b-a)*H/2⌉₊ : ℝ) + 1 := by push_cast; ring
      rw [hc]; nlinarith
    nlinarith [h4, hV]
  have hfin : ∫ x, g x * (min H (1 / nnd (2 * x))) ^ 2 ≤ 64 * H ^ 2 * V := by
    have hs := step1
    rw [hsplit] at hs
    have h1 : (∫ u in Set.Ioc (0:ℝ) (1/2), Psi u) + ∫ u in Set.Ioc (1/2) H, Psi u
        ≤ (1/4) * (((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * V) + 51 * H ^ 2 * V := add_le_add hA hB
    have h2 : (1/4) * (((⌈(b-a)*H/2⌉₊ + 1 : ℕ) : ℝ) * V) + 51 * H ^ 2 * V ≤ 64 * H ^ 2 * V := by
      nlinarith [hAb, hV, hH0]
    linarith [hs, h1, h2]
  exact hfin


private lemma setIntegral_shift (F : ℝ → ℝ) (u v ξ : ℝ) :
    ∫ y in Set.Icc u v, F (y + ξ) = ∫ α in Set.Icc (u + ξ) (v + ξ), F α := by
  have h1 : ∀ y : ℝ, (Set.Icc u v).indicator (fun y => F (y + ξ)) y
      = (fun α => (Set.Icc (u + ξ) (v + ξ)).indicator F α) (y + ξ) := by
    intro y
    by_cases h : y ∈ Set.Icc u v
    · have h2 : y + ξ ∈ Set.Icc (u + ξ) (v + ξ) := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_mem h]
      simp only []
      rw [Set.indicator_of_mem h2]
    · have h2 : y + ξ ∉ Set.Icc (u + ξ) (v + ξ) := by
        simp only [Set.mem_Icc, not_and_or] at h ⊢
        rcases h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rw [Set.indicator_of_notMem h]
      simp only []
      rw [Set.indicator_of_notMem h2]
  calc ∫ y in Set.Icc u v, F (y + ξ)
      = ∫ y, (Set.Icc u v).indicator (fun y => F (y + ξ)) y := by
          rw [integral_indicator measurableSet_Icc]
    _ = ∫ y, (fun α => (Set.Icc (u + ξ) (v + ξ)).indicator F α) (y + ξ) := by
          congr 1
          funext y
          exact h1 y
    _ = ∫ α, (Set.Icc (u + ξ) (v + ξ)).indicator F α :=
          MeasureTheory.integral_add_right_eq_self (fun α => (Set.Icc (u + ξ) (v + ξ)).indicator F α) ξ
    _ = ∫ α in Set.Icc (u + ξ) (v + ξ), F α := by
          rw [integral_indicator measurableSet_Icc]

/-! ## Display 3 and the window cover -/

/-- LEAF: PP1993 p. 44 display 3, Brun Titchmarsh input of the Cauchy Schwarz step.
Short interval upper bound `∑_{N-Y<h≤N} Λ(h) ≪ Y` for `Y ≥ N^(7/12+ε)`, and Chebyshev for S2.
Class HARD. Citation wall: Brun Titchmarsh, Montgomery and Vaughan, Mathematika 20, 1973;
no copy in papers/, INTAKE needed. Not in the note's list; split off from B1, see B1. -/
theorem leaf_B1_bt : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    (∑ h ∈ kRange (N - Y) Y, Λ h) ≤ c * Y ∧ (∑ j ∈ kRange 0 Y, Λ j) ≤ c * Y := by
  have short_window_prime_count : ∃ Y0 : ℝ, ∀ X Y : ℝ, 0 < X → Y0 ≤ Y →
      (LeanLab.PNTSieve.BrunTitchmarsh.primesBetween X (X + Y) : ℝ) ≤ 52 * Y / Real.log Y := by
    obtain ⟨Y0, hY0⟩ := Filter.eventually_atTop.mp
      (Split398aMajor.log_rpow_le_eventually 4 (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one)
    refine ⟨max Y0 (Real.exp 1), ?_⟩
    intro X Y hX hY
    have hYe : Real.exp 1 ≤ Y := (le_max_right _ _).trans hY
    have hY1 : 1 < Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hYp : 0 < Y := by linarith
    have hL : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hYp).mpr hYe
    have hLp : 0 < Real.log Y := by linarith
    have hz : 1 < Real.sqrt Y := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hY1)
    have hs : Real.log Y ^ 4 ≤ Real.sqrt Y := by
      have hh := hY0 Y ((le_max_left _ _).trans hY)
      simpa [Real.rpow_ofNat, Real.sqrt_eq_rpow] using hh
    have hlog : Real.log (Real.sqrt Y) = Real.log Y / 2 := Real.log_sqrt hYp.le
    have hE0 : 0 ≤ 1 + Real.log Y / 2 := by positivity
    have hE1 : (1 + Real.log Y / 2) ^ 3 ≤ (2 * Real.log Y) ^ 3 := by
      exact pow_le_pow_left₀ hE0 (by linarith) _
    have hE2 : Real.sqrt Y * Real.log Y ^ 3 ≤ Y / Real.log Y := by
      rw [le_div_iff₀ hLp]
      calc
        _ = Real.sqrt Y * Real.log Y ^ 4 := by ring
        _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt hYp.le
    have h := LeanLab.PNTSieve.BrunTitchmarsh.primesBetween_le X Y (Real.sqrt Y) hX hYp hz
    rw [hlog] at h
    refine h.trans ?_
    have hbound := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 6 * Real.sqrt Y by positivity)
    calc
      _ ≤ 2 * Y / (Real.log Y / 2) + 6 * Real.sqrt Y * (2 * Real.log Y) ^ 3 :=
        add_le_add (le_refl _) hbound
      _ = 4 * Y / Real.log Y + 48 * (Real.sqrt Y * Real.log Y ^ 3) := by ring
      _ ≤ 4 * Y / Real.log Y + 48 * (Y / Real.log Y) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hE2 (by norm_num))
      _ = _ := by ring
  obtain ⟨Y0, hBT⟩ := short_window_prime_count
  obtain ⟨Cp, hCp⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 7 / 12 by norm_num)).eventually_ge_atTop (max Y0 3))
  let c := 104 + |Cp| + (Real.log 4 + 4)
  refine ⟨c, by dsimp [c]; positivity, fun ε hε => ⟨max N0 3, ?_⟩⟩
  intro N Y hN hY hYN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hNp : 0 < N := by linarith
  have hNY : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hY
  have hsmall := (hN0 N ((le_max_left _ _).trans hN)).trans hNY
  have hY3 : 3 ≤ Y := (le_max_right _ _).trans hsmall
  have hYp : 0 < Y := by linarith
  have hc : Real.log 4 + 4 ≤ c := by dsimp [c]; linarith [abs_nonneg Cp]
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hcY : (Real.log 4 + 4) * Y ≤ c * Y := mul_le_mul_of_nonneg_right hc hYp.le
  have hwhole : (∑ j ∈ kRange 0 Y, Λ j) ≤ c * Y := by
    rw [Split398aMajorLeaves.kRange_eq_floor_Ioc (by norm_num) hYp.le, Nat.floor_zero, zero_add, ← Chebyshev.psi]
    exact (Chebyshev.psi_le_const_mul_self hYp.le).trans hcY
  refine ⟨?_, hwhole⟩
  rcases eq_or_lt_of_le hYN with rfl | hYlt
  · rwa [sub_self]
  let W := kRange (N - Y) Y
  have hW : W = Ioc ⌊N - Y⌋₊ ⌊N⌋₊ := by
    dsimp [W]
    rw [Split398aMajorLeaves.kRange_eq_floor_Ioc (sub_nonneg.mpr hYN) hYp.le, sub_add_cancel]
  have hsub : W ⊆ Ioc 0 ⌊N⌋₊ := by
    rw [hW]
    exact Ioc_subset_Ioc_left (Nat.zero_le _)
  have hcount : ((W.filter Nat.Prime).card : ℝ) ≤ 52 * Y / Real.log Y := by
    have hcard : (W.filter Nat.Prime).card ≤ LeanLab.PNTSieve.BrunTitchmarsh.primesBetween (N - Y) N := by
      unfold LeanLab.PNTSieve.BrunTitchmarsh.primesBetween
      apply card_le_card
      intro n hn
      obtain ⟨hwn, hp⟩ := mem_filter.mp hn
      have hleft := (mem_filter.mp (show n ∈ kRange (N - Y) Y from hwn)).2.1
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.ceil_le.mpr hleft.le, (mem_Ioc.mp (hW ▸ hwn)).2⟩, hp⟩
    have hh := hBT (N - Y) Y (by linarith) ((le_max_left _ _).trans hsmall)
    rw [sub_add_cancel] at hh
    exact (Nat.cast_le.mpr hcard).trans hh
  have hlog : Real.log N ≤ 2 * Real.log Y := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNp (7 / 12 : ℝ)) hNY
    rw [Real.log_rpow hNp] at hh
    linarith [Real.log_nonneg (show 1 ≤ N by linarith)]
  have hprime : ∑ n ∈ W.filter Nat.Prime, Λ n ≤ 104 * Y := by
    calc
      _ ≤ ∑ _n ∈ W.filter Nat.Prime, Real.log N := by
        apply sum_le_sum
        intro n hn
        have hp := (mem_filter.mp hn).2
        have hnN : (n : ℝ) ≤ N :=
          Nat.floor_le hNp.le |>.trans' (Nat.cast_le.mpr (mem_Ioc.mp (hW ▸ (mem_filter.mp hn).1)).2)
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        exact Real.log_le_log (by exact_mod_cast hp.pos) hnN
      _ = ((W.filter Nat.Prime).card : ℝ) * Real.log N := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (52 * Y / Real.log Y) * (2 * Real.log Y) :=
        mul_le_mul hcount hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by field_simp; norm_num
  have hnonprime : ∑ n ∈ W.filter (fun n => ¬ n.Prime), Λ n ≤ |Cp| * Y := by
    have ht : Real.sqrt N ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ N by linarith) (by norm_num)).trans hNY
    calc
      _ ≤ ∑ n ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), Λ n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Chebyshev.psi N - Chebyshev.theta N :=
        (Chebyshev.psi_sub_theta_eq_sum_not_prime N).symm
      _ ≤ Cp * Real.sqrt N := hCp N
      _ ≤ |Cp| * Y := mul_le_mul (le_abs_self Cp) ht (Real.sqrt_nonneg _) (abs_nonneg _)
  change ∑ n ∈ W, Λ n ≤ c * Y
  rw [← sum_filter_add_sum_filter_not W Nat.Prime]
  exact (add_le_add hprime hnonprime).trans (by
    dsimp [c]
    nlinarith [mul_nonneg (show 0 ≤ Real.log 4 + 4 by positivity) hYp.le])

/-- LEAF: PP1993 p. 44 display 3, Sigma_m is at most `(YL)^(3/2)` times the root of the
supremum over ξ of the weighted integral of `|S2|^2`. Class MEDIUM.
Cauchy Schwarz twice and Parseval for S1 and S2. The supremum is passed as a bound `M^2`.
The note proposes `Λ ≤ log` instead of Brun Titchmarsh; that loses `L^(3/2)` which cannot be
absorbed since the minor arcs depend on A, so the short interval bound with constant `c`
is a hypothesis here, supplied by `leaf_B1_bt`. -/
theorem leaf_B1 : ∃ C : ℝ, 0 < C ∧ ∀ ε A N Y c M : ℝ, 0 < ε → 0 < A → 3 ≤ N → 1 ≤ Y →
    Y ≤ N → 0 ≤ c → 0 ≤ M →
    (∑ h ∈ kRange (N - Y) Y, Λ h) ≤ c * Y → (∑ j ∈ kRange 0 Y, Λ j) ≤ c * Y →
    (∀ ξ : ℝ, weightedS2 N Y ε A ξ ≤ M ^ 2) →
    ∑ k ∈ kRange (N / 2) (Hs Y ε / 2), ‖arcCoeff N Y (2 * k) (minorArcs N Y ε A)‖ ^ 2 ≤
      C * (c * Y * Real.log N) ^ (3 / 2 : ℝ) * M := by
  have kernel_pole_ae (x : ℝ) :
      ∀ᵐ y : ℝ, 2 * (y - x) ≠ (round (2 * (y - x)) : ℤ) := by
    apply ae_iff.mpr
    refine measure_mono_null (t := Set.range (fun m : ℤ => x + (m : ℝ) / 2)) ?_
      ((Set.countable_range _).measure_zero volume)
    intro y hy
    push_neg at hy
    change 2 * (y - x) = (round (2 * (y - x)) : ℤ) at hy
    exact ⟨round (2 * (y - x)), by linarith⟩

  have phase_compat (v : ℝ) :
      phase v = LeanLab.Languasco2004.Decomp279b.phase v := by
    unfold phase LeanLab.PNTPort.LargeSieve.e LeanLab.Languasco2004.Decomp279b.phase
    congr 1
    push_cast
    ring

  have even_window_cap {N H : ℝ} (hN : 0 ≤ N) (hH : 1 ≤ H) (t : ℝ) :
      ‖∑ k ∈ kRange (N / 2) (H / 2), phase ((2 * k : ℕ) * t)‖ ≤ LeanLab.Languasco2004.Decomp413a.kernel (2 * H) (2 * t) := by
    have hc : ‖∑ k ∈ kRange (N / 2) (H / 2), phase ((2 * k : ℕ) * t)‖ ≤ 2 * H := by
      refine (norm_sum_le _ _).trans ?_
      have hcard := card_kRange_le (X := N / 2) (R := H / 2) (by linarith)
      simp only [show ∀ a : ℝ, ‖phase a‖ = 1 by intro a; exact LeanLab.PNTPort.LargeSieve.norm_e a,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    unfold LeanLab.Languasco2004.Decomp413a.kernel
    split_ifs with ht
    · exact hc
    refine le_min hc ?_
    have hform : ∀ k : ℕ, phase ((2 * k : ℕ) * t) =
        LeanLab.Languasco2004.Decomp279b.phase ((k : ℝ) * (2 * t)) := by
      intro k
      rw [phase_compat]
      congr 1
      push_cast
      ring
    rw [LeanLab.Halupczok2012.Split398aMajorLeaves.kRange_eq_floor_Ioc (by linarith) (by linarith), ← Ico_add_one_add_one_eq_Ioc]
    simp_rw [hform]
    rw [LeanLab.Languasco2004.Decomp531a.phase_interval_geometric, norm_mul, LeanLab.Languasco2004.Decomp489g.phase_norm, one_mul]
    exact LeanLab.Languasco2004.Decomp531a.geometric_nearest_inverse ht _
  refine ⟨2, by norm_num, ?_⟩
  intro ε A N Y c M hε _ hN hY hYN hc hM hfirst hsecond hweighted
  let H := Split398aMinor.Hs Y ε
  let s := kRange (N / 2) (H / 2)
  let F := firstPoly N Y
  let G := secondPoly Y
  let μ := volume.restrict (minorArcs N Y ε A)
  let p : ℕ → ℝ → ℂ := fun k x => phase (-((2 * k : ℕ) : ℝ) * x)
  let K : ℝ → ℝ → ℝ := fun x y => LeanLab.Languasco2004.Decomp413a.kernel (2 * H) (2 * (y - x))
  let T := c * Y * Real.log N
  have hH : 1 ≤ H := by
    dsimp [H, Split398aMinor.Hs]
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 + ε) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hY (by linarith)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg (by linarith))
  have hsub : minorArcs N Y ε A ⊆ arcBase Y ε := Set.diff_subset
  have hF : Continuous F := by
    unfold F firstPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hG : Continuous G := by
    unfold G secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hLp {f : ℝ → ℂ} (hf : Continuous f) : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((hf.norm.pow 2).integrableOn_Icc.mono_set hsub)
  have hphase (k : ℕ) : Continuous (p k) := by
    dsimp [p, phase, LeanLab.PNTPort.LargeSieve.e]
    fun_prop
  have hk0 (x y : ℝ) : 0 ≤ K x y := by
    dsimp [K, LeanLab.Languasco2004.Decomp413a.kernel]
    split_ifs <;> positivity
  have hkcap (x y : ℝ) : K x y ≤ 2 * H := by
    dsimp [K, LeanLab.Languasco2004.Decomp413a.kernel]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hkAE (x : ℝ) : ∀ᵐ y ∂μ, K x y ≤ 2 * kern H (y - x) := by
    filter_upwards [ae_restrict_of_ae (kernel_pole_ae x)] with y hy
    dsimp [K, LeanLab.Languasco2004.Decomp413a.kernel]
    rw [if_neg hy]
    unfold kern nnd
    rw [one_div, mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ))]
    exact min_le_min le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hmass (x : ℝ) : ∫ y, ‖G y‖ ^ 2 * K x y ^ 2 ∂μ ≤ (2 * M) ^ 2 := by
    have hgi : Integrable (fun y => ‖G y‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp (hLp hG)
    have hkm (x : ℝ) : Measurable (K x) :=
      (LeanLab.Languasco2004.Decomp531a.capped_kernel_measurable _).comp (by fun_prop)
    have hwi : Integrable (fun y => ‖G y‖ ^ 2 * K x y ^ 2) μ := by
      refine Integrable.mono' (hgi.mul_const ((2 * H) ^ 2))
        ((hG.norm.measurable.pow_const _).mul ((hkm x).pow_const _)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hk0 x y) (hkcap x y) 2) (sq_nonneg _)
    have hkm' : Measurable (fun y => kern H (y - x)) := by
      unfold kern nnd
      simp_rw [abs_sub_round_eq_min]
      fun_prop
    have hwi' : Integrable (fun y => ‖G y‖ ^ 2 * kern H (y - x) ^ 2) μ := by
      refine Integrable.mono' (hgi.mul_const (H ^ 2))
        ((hG.norm.measurable.pow_const _).mul (hkm'.pow_const _)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold nnd; positivity) (min_le_left _ _) 2) (sq_nonneg _)
    calc
      _ ≤ ∫ y, 4 * (‖G y‖ ^ 2 * kern H (y - x) ^ 2) ∂μ := by
        apply integral_mono_ae hwi (hwi'.const_mul _)
        filter_upwards [hkAE x] with y hy
        have hp := pow_le_pow_left₀ (hk0 x y) hy 2
        calc _ ≤ ‖G y‖ ^ 2 * (2 * kern H (y - x)) ^ 2 :=
          mul_le_mul_of_nonneg_left hp (sq_nonneg _)
          _ = _ := by ring
      _ = 4 * weightedS2 N Y ε A x := by rw [integral_const_mul]; rfl
      _ ≤ _ := by nlinarith [hweighted x]
  have hw (x : ℝ) : MemLp (fun y => ‖G y‖ * K x y) 2 μ := by
    refine ((hLp hG).norm.const_mul (2 * H)).mono' ?_ ?_
    · exact (hG.norm.measurable.mul ((LeanLab.Languasco2004.Decomp531a.capped_kernel_measurable _).comp (by fun_prop))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hk0 x y))]
        simpa only [mul_comm (2 * H)] using mul_le_mul_of_nonneg_left (hkcap x y) (norm_nonneg (G y))
  have hbound := LeanLab.Languasco2004.Decomp531a.finite_energy_of_kernel μ s F G p K (sq_nonneg (2 * M))
    (hLp hF) (hLp hG)
    (fun k _ => ((hF.mul hG).mul (hphase k)).integrableOn_Icc.mono_set hsub)
    (fun x y => by
      simp_rw [p, phase_compat,
        LeanLab.Languasco2004.Decomp531a.phase_mul_conj,
        show ∀ k : ℕ, -((2 * k : ℕ) : ℝ) * x - -((2 * k : ℕ) : ℝ) * y =
          ((2 * k : ℕ) : ℝ) * (y - x) by intro k; ring]
      simpa only [phase_compat] using even_window_cap (N := N) (by linarith) hH (y - x))
    hw hmass
  have hwgt (s : Finset ℕ) (hs : ∀ n ∈ s, (n : ℝ) ≤ N) (hS : (∑ n ∈ s, Λ n) ≤ c * Y) :
      (∫ x in minorArcs N Y ε A, ‖∑ n ∈ s, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2) ≤ T := by
    have hi : IntegrableOn (fun x : ℝ => ‖∑ n ∈ s, (Λ n : ℂ) * phase ((n : ℝ) * x)‖ ^ 2)
        (arcBase Y ε) := by
      apply Continuous.integrableOn_Icc
      unfold phase LeanLab.PNTPort.LargeSieve.e
      fun_prop
    refine (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans ?_
    have hpars := LeanLab.Languasco2004.FiniteParseval489.finite_parseval s (fun n => (Λ n : ℂ))
      (1 / (Real.sqrt (Y ^ (1 / 3 + ε)) / 2))
    rw [show arcBase Y ε = Set.Icc (1 / (Real.sqrt (Y ^ (1 / 3 + ε)) / 2))
      (1 / (Real.sqrt (Y ^ (1 / 3 + ε)) / 2) + 1) by unfold arcBase; congr 1; ring]
    simp_rw [phase_compat]
    rw [hpars]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ ∑ n ∈ s, (Λ n) * Real.log N := by
        refine sum_le_sum fun n hn => ?_
        have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        by_cases hn0 : n = 0
        · simp [hn0]
        have hnN := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (hs n hn)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans hnN) hnn
      _ = (∑ n ∈ s, Λ n) * Real.log N := (Finset.sum_mul _ _ _).symm
      _ ≤ T := mul_le_mul_of_nonneg_right hS (Real.log_nonneg (by linarith))
  have hFmass : (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ T :=
    hwgt _ (fun n hn => by
      have h := (Fourier398.window_mem _ _ _).mp hn
      linarith [h.2]) hfirst
  have hGmass : (∫ x, ‖G x‖ ^ 2 ∂μ) ≤ T :=
    hwgt _ (fun n hn => by
      have h := (Fourier398.window_mem _ _ _).mp hn
      linarith [h.2]) hsecond
  have hfinal : (∑ k ∈ s, ‖arcCoeff N Y (2 * k) (minorArcs N Y ε A)‖ ^ 2) ^ 2 ≤
      (2 * T ^ (3 / 2 : ℝ) * M) ^ 2 := by
    refine hbound.trans ?_
    have hP : (T ^ (3 / 2 : ℝ)) ^ 2 = T ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
      norm_num [Real.rpow_natCast]
    calc
      _ ≤ T ^ 2 * T * (2 * M) ^ 2 := by gcongr
      _ = _ := by
        rw [show (2 * T ^ (3 / 2 : ℝ) * M) ^ 2 = (T ^ (3 / 2 : ℝ)) ^ 2 * (2 * M) ^ 2 by ring, hP]
        ring
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) hfinal

/-- LEAF: PP1993 p. 44 sentence after display 3, display 5 for all ξ bounds the weighted
integral: cover by windows of length `2/H` around `ξ + j/H` and `ξ + 1/2 + j/H`, each with
weight at most `H^2 / (1 + |j|)^2`. Class MEDIUM. -/
theorem leaf_B2 : ∃ C : ℝ, 0 < C ∧ ∀ ε A N Y V : ℝ, 0 < ε → 0 < A → 3 ≤ N → 1 ≤ Y →
    Y ≤ N → 0 ≤ V → (∀ ξ : ℝ, localS2 N Y ε A ξ ≤ V) →
    ∀ ξ : ℝ, weightedS2 N Y ε A ξ ≤ C * Hs Y ε ^ 2 * V := by
  refine ⟨64, by norm_num, ?_⟩
  intro ε A N Y V hε hA hN hY hYN hV0 hloc ξ
  have hH1 : (1:ℝ) ≤ Hs Y ε := by
    have h0 : (0:ℝ) ≤ 1/3 + ε := by linarith
    calc (1:ℝ) = (1:ℝ) ^ (1/3 + ε) := (Real.one_rpow _).symm
      _ ≤ Y ^ (1/3 + ε) := Real.rpow_le_rpow (by norm_num) hY h0
  have hH0 : (0:ℝ) < Hs Y ε := lt_of_lt_of_le one_pos hH1
  set H := Hs Y ε with hHdef
  set ψ : ℝ → ℝ := (minorArcs N Y ε A).indicator (fun α => ‖secondPoly Y α‖ ^ 2) with hψ
  set g : ℝ → ℝ := fun y => ψ (y + ξ) with hg
  have hQspos : (0:ℝ) < Qs Y ε := by
    have h1 : (0:ℝ) < Real.sqrt (Hs Y ε) := Real.sqrt_pos.mpr hH0
    unfold Qs; linarith
  have harc : minorArcs N Y ε A ⊆ Set.Icc (0:ℝ) 3 := by
    intro α hα
    rw [minorArcs, Set.mem_diff] at hα
    have hα' : α ∈ arcBase Y ε := hα.1
    have harcb : arcBase Y ε = Set.Icc (1 / Qs Y ε) (1 + 1 / Qs Y ε) := rfl
    rw [harcb] at hα'
    have hQ2 : (1:ℝ) ≤ 2 * Qs Y ε := by
      have h1 : Real.sqrt (1:ℝ) ≤ Real.sqrt (Hs Y ε) := Real.sqrt_le_sqrt hH1
      rw [Real.sqrt_one] at h1
      unfold Qs; linarith
    have hinv2 : (1:ℝ) / Qs Y ε ≤ 2 := by
      rw [div_le_iff₀ hQspos]; linarith
    have hpos : (0:ℝ) ≤ 1 / Qs Y ε := by positivity
    exact ⟨le_trans hpos hα'.1, le_trans hα'.2 (by linarith)⟩
  have hcont : Continuous (fun y : ℝ => ‖secondPoly Y (y + ξ)‖ ^ 2) := by
    have h1 : Continuous (fun α : ℝ => ‖secondPoly Y α‖ ^ 2) := by
      unfold secondPoly phase LeanLab.PNTPort.LargeSieve.e
      fun_prop
    exact h1.comp (by fun_prop)
  have hmeasMinor : MeasurableSet (minorArcs N Y ε A) := by
    rw [minorArcs]
    refine MeasurableSet.diff measurableSet_Icc ?_
    rw [majorArcs]
    refine MeasurableSet.inter measurableSet_Icc ?_
    have hset : {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
        1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
        |α - (a:ℝ)/q| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q:ℝ) * Y)}
        = ⋃ q : ℕ, ⋃ a : ℕ, {α : ℝ | 1 ≤ q ∧ (q:ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
            1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
            |α - (a:ℝ)/q| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q:ℝ) * Y)} := by
      ext α
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rw [hset]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    by_cases hP : 1 ≤ q ∧ (q:ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
        1 ≤ a ∧ a ≤ q ∧ a.Coprime q
    · have heq : {α : ℝ | 1 ≤ q ∧ (q:ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
          1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
          |α - (a:ℝ)/q| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q:ℝ) * Y)}
          = {α : ℝ | |α - (a:ℝ)/q| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q:ℝ) * Y)} := by
        ext α
        simp only [Set.mem_setOf_eq]
        exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2, h⟩⟩
      rw [heq]
      exact measurableSet_lt (by fun_prop) measurable_const
    · have heq : {α : ℝ | 1 ≤ q ∧ (q:ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
          1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
          |α - (a:ℝ)/q| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q:ℝ) * Y)}
          = (∅ : Set ℝ) := by
        ext α
        simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
        exact fun h => hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      rw [heq]
      exact MeasurableSet.empty
  have hmeasSet : MeasurableSet {y : ℝ | y + ξ ∈ minorArcs N Y ε A} :=
    hmeasMinor.preimage (by fun_prop)
  have hgm : Measurable g := by
    rw [hg, hψ]
    exact hcont.measurable.indicator hmeasSet
  have hg0 : ∀ y, 0 ≤ g y := by
    intro y
    simp only [hg, hψ]
    by_cases h : y + ξ ∈ minorArcs N Y ε A
    · simp only [Set.indicator_of_mem h]; positivity
    · simp only [Set.indicator_of_notMem h]; positivity
  have hgb : ∀ y, ‖g y‖ ≤ (∑ j ∈ kRange 0 Y, Λ j) ^ 2 := by
    intro y
    simp only [hg, hψ]
    by_cases h : y + ξ ∈ minorArcs N Y ε A
    · rw [Set.indicator_of_mem h]
      have hS : (0:ℝ) ≤ ∑ j ∈ kRange 0 Y, Λ j :=
        Finset.sum_nonneg (fun j _ => ArithmeticFunction.vonMangoldt_nonneg)
      have h1 : ‖secondPoly Y (y + ξ)‖ ≤ ∑ j ∈ kRange 0 Y, Λ j := by
        unfold secondPoly
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hph : ‖phase ((j:ℝ) * (y + ξ))‖ = 1 := by
          simp only [phase]
          exact LeanLab.PNTPort.LargeSieve.norm_e _
        rw [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc ‖‖secondPoly Y (y + ξ)‖ ^ 2‖ = ‖secondPoly Y (y + ξ)‖ ^ 2 := by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        _ ≤ (∑ j ∈ kRange 0 Y, Λ j) ^ 2 := by nlinarith [h1, norm_nonneg (secondPoly Y (y + ξ))]
    · rw [Set.indicator_of_notMem h]
      simp only [norm_zero]
      positivity
  have hgsupp : ∀ y, (y < -ξ ∨ (3 - ξ) < y) → g y = 0 := by
    intro y hy
    simp only [hg, hψ]
    have hnot : ¬ (y + ξ ∈ minorArcs N Y ε A) := by
      intro hc
      have hc' := harc hc
      rcases hy with hy | hy
      · linarith [hc'.1]
      · linarith [hc'.2]
    simp only [Set.indicator_of_notMem hnot]
  have hwin : ∀ c : ℝ, ∫ y in Set.Icc (c - 1/H) (c + 1/H), g y ≤ V := by
    intro c
    have h1 : ∫ y in Set.Icc (c - 1/H) (c + 1/H), g y
        = ∫ y in Set.Icc (c - 1/H) (c + 1/H), ψ (y + ξ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y _
      simp only [hg]
    rw [h1, setIntegral_shift ψ (c - 1/H) (c + 1/H) ξ]
    have h2 : ∫ α in Set.Icc (c - 1/H + ξ) (c + 1/H + ξ), ψ α
        = ∫ α in (minorArcs N Y ε A) ∩ Set.Icc (c + ξ - 1/H) (c + ξ + 1/H),
            ‖secondPoly Y α‖ ^ 2 := by
      rw [hψ, setIntegral_indicator hmeasMinor]
      have hset : Set.Icc (c - 1/H + ξ) (c + 1/H + ξ)
          = Set.Icc (c + ξ - 1/H) (c + ξ + 1/H) := by
        rw [show c - 1/H + ξ = c + ξ - 1/H by ring,
            show c + 1/H + ξ = c + ξ + 1/H by ring]
      rw [hset, Set.inter_comm]
    rw [h2]
    have hal := hloc (c + ξ)
    unfold localS2 at hal
    exact hal
  have hmain := kern_bound (g := g) (H := H) (V := V) (a := -ξ) (b := 3 - ξ)
    (B := (∑ j ∈ kRange 0 Y, Λ j) ^ 2) hgm hg0 hgb hgsupp (by linarith) (by ring_nf; norm_num)
    hH1 hV0 hwin
  have heq : weightedS2 N Y ε A ξ = ∫ y, g y * (min H (1 / nnd (2 * y))) ^ 2 := by
    unfold weightedS2
    have step1 : ∫ α in minorArcs N Y ε A,
          ‖secondPoly Y α‖ ^ 2 * kern (Hs Y ε) (α - ξ) ^ 2
        = ∫ α, (minorArcs N Y ε A).indicator
            (fun α => ‖secondPoly Y α‖ ^ 2 * kern (Hs Y ε) (α - ξ) ^ 2) α := by
      rw [integral_indicator hmeasMinor]
    rw [step1]
    have step2 : ∀ α : ℝ, (minorArcs N Y ε A).indicator
          (fun α => ‖secondPoly Y α‖ ^ 2 * kern (Hs Y ε) (α - ξ) ^ 2) α
        = g (α - ξ) * (min H (1 / nnd (2 * (α - ξ)))) ^ 2 := by
      intro α
      by_cases h : α ∈ minorArcs N Y ε A
      · have h2 : α - ξ + ξ ∈ minorArcs N Y ε A := by rw [sub_add_cancel]; exact h
        have hgv : g (α - ξ) = ‖secondPoly Y α‖ ^ 2 := by
          simp only [hg, hψ, Set.indicator_of_mem h2, sub_add_cancel]
        rw [Set.indicator_of_mem h, hgv, kern, ← hHdef]
      · have h2 : ¬ (α - ξ + ξ ∈ minorArcs N Y ε A) := by rw [sub_add_cancel]; exact h
        have hgv : g (α - ξ) = 0 := by
          simp only [hg, hψ, Set.indicator_of_notMem h2]
        rw [Set.indicator_of_notMem h, hgv, zero_mul]
    rw [show (∫ α, (minorArcs N Y ε A).indicator
            (fun α => ‖secondPoly Y α‖ ^ 2 * kern (Hs Y ε) (α - ξ) ^ 2) α)
        = ∫ α, g (α - ξ) * (min H (1 / nnd (2 * (α - ξ)))) ^ 2 from by
          congr 1
          funext α
          exact step2 α]
    exact MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => g t * (min H (1 / nnd (2 * t))) ^ 2) ξ
  rw [heq]
  exact hmain

/-! ## Section 5, displays 14 to 20 -/
theorem secondPoly_continuous (Y : ℝ) : Continuous (fun α => ‖secondPoly Y α‖ ^ 2) := by
  unfold secondPoly phase LeanLab.PNTPort.LargeSieve.e
  fun_prop

/-- A set integral of a nonnegative continuous function over a set covered by two bounded sets
is at most the sum of the two integrals. PROVED. -/
theorem setInt_union_le_aux {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {U s t : Set ℝ} {lo hi : ℝ} (hs : s ⊆ Set.Icc lo hi) (ht : t ⊆ Set.Icc lo hi)
    (hU : U ⊆ s ∪ t) :
    ∫ x in U, f x ≤ (∫ x in s, f x) + ∫ x in t, f x := by
  have hI : IntegrableOn f (Set.Icc lo hi) := hf.integrableOn_Icc
  have hIs : IntegrableOn f s := hI.mono_set hs
  have hIt : IntegrableOn f t := hI.mono_set ht
  have h1 : ∫ x in U, f x ≤ ∫ x in s ∪ t, f x :=
    setIntegral_mono_set (hIs.union hIt) (Filter.Eventually.of_forall hf0)
      (Filter.Eventually.of_forall hU)
  refine h1.trans ?_
  rw [← integral_add_measure hIs hIt]
  exact integral_mono_measure (Measure.restrict_union_le s t)
    (Filter.Eventually.of_forall hf0) (hIs.integrable.add_measure hIt)
/-- Dirichlet approximation on the base interval: `α` lies in an arc `I_{q,a}` with
`1 ≤ q ≤ Q`, a reduced and `a ≤ 2q`. PROVED. -/
theorem dirichlet_cover {Q α : ℝ} (hQ : 2 ≤ Q) (hα1 : 1 / Q ≤ α) (hα2 : α ≤ 1 + 1 / Q) :
    ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ a.Coprime q ∧ a ≤ 2 * q ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  have hQ0 : 0 < Q := by linarith
  have hc : Q ≤ (⌈Q⌉₊ : ℝ) := Nat.le_ceil Q
  have hc2 : (⌈Q⌉₊ : ℝ) < Q + 1 := Nat.ceil_lt_add_one hQ0.le
  have hc1 : 2 ≤ ⌈Q⌉₊ := by
    have : (2 : ℝ) ≤ ⌈Q⌉₊ := hQ.trans hc
    exact_mod_cast this
  set n := ⌈Q⌉₊ - 1 with hn
  have hnpos : 0 < n := by omega
  have hn1 : ((n : ℝ) + 1) = ⌈Q⌉₊ := by
    rw [hn]; push_cast [show 1 ≤ ⌈Q⌉₊ by omega]; ring
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le α hnpos
  have hq1 : 1 ≤ r.den := r.den_pos
  have hqpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hqQ : (r.den : ℝ) ≤ Q := by
    have : (r.den : ℝ) ≤ n := by exact_mod_cast hr2
    linarith
  have hb : 1 / (((n : ℝ) + 1) * r.den) ≤ 1 / ((r.den : ℝ) * Q) := by
    rw [hn1]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hr : |α - r| ≤ 1 / ((r.den : ℝ) * Q) := hr1.trans hb
  have hw : 1 / ((r.den : ℝ) * Q) ≤ 1 / Q := by
    apply one_div_le_one_div_of_le hQ0
    have : (1 : ℝ) ≤ r.den := by exact_mod_cast hq1
    nlinarith
  have hr0 : (0 : ℝ) ≤ r := by
    have := (abs_le.mp hr).2; linarith
  have hr0' : 0 ≤ r := by exact_mod_cast hr0
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr0'
  have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = (r : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast this
  refine ⟨r.den, r.num.toNat, hq1, hqQ, ?_, ?_, ?_⟩
  · have h := r.reduced
    have : r.num.natAbs = r.num.toNat := by omega
    rwa [this] at h
  · have hr2' : (r : ℝ) ≤ 2 := by
      have := (abs_le.mp hr).1
      have : 1 / Q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ
      linarith
    rw [← hcast, div_le_iff₀ hqpos] at hr2'
    exact_mod_cast hr2'
  · rw [hcast]; exact hr

/-- For `N ≥ 2^24` and `Y ≥ N^(7/12+ε)` the Farey order is at least 2. PROVED. -/
theorem Qs_ge_two {N Y ε : ℝ} (hε : 0 < ε) (hN : 2 ^ 24 ≤ N) (hY : N ^ (7 / 12 + ε) ≤ Y) :
    2 ≤ Qs Y ε := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have h1 : N ^ ((1 : ℝ) / 2) ≤ N ^ (7 / 12 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2 : (4096 : ℝ) ≤ N ^ ((1 : ℝ) / 2) := by
    have e : (4096 : ℝ) = (((4096 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℕ) : ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    rw [e, show ((1 : ℝ) / 2) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) (by norm_num at hN ⊢; linarith) (by norm_num)
  have hY4 : (4096 : ℝ) ≤ Y := h2.trans (h1.trans hY)
  have hY1 : 1 ≤ Y := le_trans (by norm_num) hY4
  have h3 : Y ^ ((1 : ℝ) / 3) ≤ Y ^ (1 / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have h4 : (16 : ℝ) ≤ Y ^ ((1 : ℝ) / 3) := by
    have e : (16 : ℝ) = (((16 : ℝ) ^ (3 : ℕ)) ^ ((3 : ℕ) : ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    rw [e, show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have h5 : (16 : ℝ) ≤ Hs Y ε := h4.trans h3
  unfold Qs
  have : (4 : ℝ) ≤ Real.sqrt (Hs Y ε) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h5
  linarith

/-- `H = 4 Q^2`. PROVED. -/
theorem Hs_eq {Y : ℝ} (ε : ℝ) (hY : 0 ≤ Y) : Hs Y ε = 4 * Qs Y ε ^ 2 := by
  unfold Qs
  have h0 : 0 ≤ Hs Y ε := Real.rpow_nonneg hY _
  rw [div_pow, Real.sq_sqrt h0]; ring


/-- Statement of the next LEAF, PP1993 p. 46 display 14 and the lines above it, the Farey cover. Distinct centres
with `q ≤ Q` are at least `4/H` apart, so a window of length `2/H` meets at most two Farey
arcs, each inside some `I_{q,a}`. Class MEDIUM. -/
def StmtB3 : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ V : ℝ,
    (∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Qs Y ε → a.Coprime q → arcS2 N Y ε A q a ≤ V) →
    ∀ ξ : ℝ, localS2 N Y ε A ξ ≤ 2 * V

/-- LEAF: PP1993 p. 46 display 14, the Farey cover `StmtB3`. Class MEDIUM. PROVED. -/
theorem leaf_B3 : StmtB3 := by
  intro ε A hε hA
  refine ⟨2 ^ 24, ?_⟩
  intro N Y hN hY hYN V hV ξ
  have hQ2 : 2 ≤ Qs Y ε := Qs_ge_two hε hN hY
  have hY0 : 0 ≤ Y := le_trans (Real.rpow_nonneg (by linarith) _) hY
  set Q := Qs Y ε with hQdef
  have hH : Hs Y ε = 4 * Q ^ 2 := Hs_eq ε hY0
  have hQ0 : 0 < Q := by linarith
  set lo := ξ - 1 / Hs Y ε
  set hi := ξ + 1 / Hs Y ε
  let c : ℕ × ℕ → ℝ := fun p => (p.2 : ℝ) / p.1
  let w : ℕ × ℕ → ℝ := fun p => 1 / ((p.1 : ℝ) * Q)
  let valid : ℕ × ℕ → Prop := fun p => 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ Q ∧ p.2.Coprime p.1 ∧ p.2 ≤ 2 * p.1
  let F : Finset (ℕ × ℕ) :=
    ((Finset.range (⌊Q⌋₊ + 1)) ×ˢ (Finset.range (2 * ⌊Q⌋₊ + 1))).filter valid
  have hF : ∀ p, valid p ↔ p ∈ F := by
    intro p
    constructor
    · intro hp
      have h1 : p.1 ≤ ⌊Q⌋₊ := Nat.le_floor hp.2.1
      simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by have := hp.2.2.2; omega⟩, hp⟩
    · intro hp
      exact (Finset.mem_filter.mp hp).2
  have harc : ∀ p : ℕ × ℕ, fareyArc Y ε p.1 p.2 = Set.Icc (c p - w p) (c p + w p) := by
    intro p; rfl
  have hwle : ∀ p, valid p → w p ≤ 1 / 2 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
    show 1 / ((p.1 : ℝ) * Q) ≤ 1 / 2
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hwge : ∀ p, valid p → 2 / Hs Y ε ≤ w p := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
    have h2 : (p.1 : ℝ) ≤ Q := hp.2.1
    show 2 / Hs Y ε ≤ 1 / ((p.1 : ℝ) * Q)
    rw [hH, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcle : ∀ p, valid p → 0 ≤ c p ∧ c p ≤ 2 := by
    intro p hp
    have h1 : (0 : ℝ) < p.1 := by have : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
                                  linarith
    refine ⟨by positivity, ?_⟩
    show (p.2 : ℝ) / p.1 ≤ 2
    rw [div_le_iff₀ h1]
    exact_mod_cast hp.2.2.2
  have harcsub : ∀ p, valid p →
      fareyArc Y ε p.1 p.2 ∩ minorArcs N Y ε A ⊆ Set.Icc (-1) 3 := by
    intro p hp x hx
    have hx' := hx.1
    rw [harc] at hx'
    have := hwle p hp
    have := hcle p hp
    have hw0 : 0 ≤ w p := by
      show 0 ≤ 1 / ((p.1 : ℝ) * Q)
      have : (0 : ℝ) ≤ p.1 := by positivity
      positivity
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  -- the cover
  have hcover : ∃ p1 p2, valid p1 ∧ valid p2 ∧
      minorArcs N Y ε A ∩ Set.Icc lo hi ⊆
        (fareyArc Y ε p1.1 p1.2 ∩ minorArcs N Y ε A) ∪
          (fareyArc Y ε p2.1 p2.2 ∩ minorArcs N Y ε A) := by
    have hdir : ∀ α ∈ minorArcs N Y ε A, ∃ p ∈ F, |α - c p| ≤ w p := by
      intro α hα
      have hb := hα.1
      simp only [arcBase, Set.mem_Icc] at hb
      have hb1 : 1 / Q ≤ α := hb.1
      have hb2 : α ≤ 1 + 1 / Q := hb.2
      obtain ⟨q, a, h1, h2, h3, h4, h5⟩ := dirichlet_cover hQ2 hb1 hb2
      exact ⟨(q, a), (hF (q, a)).mp ⟨h1, h2, h3, h4⟩, h5⟩
    by_cases hmid : ∃ p ∈ F, lo ≤ c p ∧ c p ≤ hi
    · obtain ⟨p, hpF, hp1, hp2⟩ := hmid
      have hp := (hF p).mpr hpF
      refine ⟨p, p, hp, hp, ?_⟩
      intro α hα
      left
      refine ⟨?_, hα.1⟩
      rw [harc]
      have hw := hwge p hp
      have h1 := hα.2.1
      have h2 := hα.2.2
      have : hi - lo = 2 / Hs Y ε := by simp only [hi, lo]; ring
      constructor <;> linarith
    · push Not at hmid
      have hL : ∃ pL, valid pL ∧ ∀ p ∈ F, c p < lo → (c pL < lo ∧ c p + w p ≤ c pL + w pL) := by
        by_cases hne : (F.filter (fun p => c p < lo)).Nonempty
        · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun p => c p + w p) hne
          have hm' := Finset.mem_filter.mp hm
          refine ⟨m, (hF m).mpr hm'.1, fun p hp hcp => ⟨hm'.2, hmax p ?_⟩⟩
          exact Finset.mem_filter.mpr ⟨hp, hcp⟩
        · refine ⟨(1, 0), ⟨le_refl _, by push_cast; linarith, by norm_num, by norm_num⟩,
            fun p hp hcp => ?_⟩
          exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩ hne
      have hR : ∃ pR, valid pR ∧ ∀ p ∈ F, hi < c p → (hi < c pR ∧ c pR - w pR ≤ c p - w p) := by
        by_cases hne : (F.filter (fun p => hi < c p)).Nonempty
        · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun p => c p - w p) hne
          have hm' := Finset.mem_filter.mp hm
          refine ⟨m, (hF m).mpr hm'.1, fun p hp hcp => ⟨hm'.2, hmin p ?_⟩⟩
          exact Finset.mem_filter.mpr ⟨hp, hcp⟩
        · refine ⟨(1, 0), ⟨le_refl _, by push_cast; linarith, by norm_num, by norm_num⟩,
            fun p hp hcp => ?_⟩
          exact absurd ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩ hne
      obtain ⟨pL, hpL, hLmax⟩ := hL
      obtain ⟨pR, hpR, hRmin⟩ := hR
      refine ⟨pL, pR, hpL, hpR, ?_⟩
      intro α hα
      obtain ⟨p, hpF, hpα⟩ := hdir α hα.1
      have hab := abs_le.mp hpα
      have h1 := hα.2.1
      have h2 := hα.2.2
      by_cases hcl : c p < lo
      · obtain ⟨hcL, hle⟩ := hLmax p hpF hcl
        have hw0 : 0 ≤ w pL := by
          show 0 ≤ 1 / ((pL.1 : ℝ) * Q)
          have : (0 : ℝ) ≤ pL.1 := by positivity
          positivity
        left
        refine ⟨?_, hα.1⟩
        rw [harc]
        constructor <;> linarith
      · have hch : hi < c p := by
          by_contra hcon
          push Not at hcon hcl
          exact absurd (hmid p hpF hcl) (not_lt.mpr hcon)
        obtain ⟨hcR, hle⟩ := hRmin p hpF hch
        have hw0 : 0 ≤ w pR := by
          show 0 ≤ 1 / ((pR.1 : ℝ) * Q)
          have : (0 : ℝ) ≤ pR.1 := by positivity
          positivity
        right
        refine ⟨?_, hα.1⟩
        rw [harc]
        constructor <;> linarith
  obtain ⟨p1, p2, hp1, hp2, hsub⟩ := hcover
  have hV1 := hV p1.1 p1.2 hp1.1 hp1.2.1 hp1.2.2.1
  have hV2 := hV p2.1 p2.2 hp2.1 hp2.2.1 hp2.2.2.1
  unfold arcS2 at hV1 hV2
  unfold localS2
  have := setInt_union_le_aux (secondPoly_continuous Y) (fun x => by positivity)
    (harcsub p1 hp1) (harcsub p2 hp2) hsub
  linarith

/-- Statement of the next LEAF, PP1993 p. 47 display 15, the term `μ(q)/φ(q) T2` of `S2 = μ/φ T2 + R2` contributes
`O(Y L^(-2A-3))` on `I''_{q,a}`: `|T2(η)| ≤ 1/(2‖η‖)` with `|η| ≥ L^(2B)/(qY)` for
`q ≤ L^B`, Parseval and `φ(q) ≥ L^B / log L` for larger q. Class MEDIUM. -/
def StmtB4 : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Qs Y ε →
    a.Coprime q →
    ∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A,
      ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * T2 Y (α - (a : ℝ) / q)‖ ^ 2 ≤
      C * Y * Real.log N ^ (-(2 * A + 3))

lemma totient_sq_ge_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | hpos
  · simp [h]
  have hn : n ≠ 0 := hpos.ne'
  have hP : ∏ p ∈ n.primeFactors, p = n := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    obtain ⟨hpp, hdiv, -⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hsq hpp hdiv, pow_one]
  have hφ : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h := Nat.totient_eq_div_primeFactors_mul n
    rw [hP, Nat.div_self hpos, one_mul] at h
    rw [h, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have h2 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_lt.le
    push_cast [Nat.cast_sub h2]
    rfl
  have hstep : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ (if p = 2 then 2 else 1) * ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    by_cases h2 : p = 2
    · subst h2; norm_num
    · have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      simp only [if_neg h2, one_mul]
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
  have hc : ∏ p ∈ n.primeFactors, (if p = 2 then (2 : ℝ) else 1) ≤ 2 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.insert_erase h2,
        Finset.prod_insert (Finset.notMem_erase 2 n.primeFactors), if_pos rfl]
      have hone : ∏ x ∈ n.primeFactors.erase 2, (if x = 2 then (2 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one (fun x hx => ?_)
        have hx2 : x ≠ 2 := by
          intro hh; exact Finset.notMem_erase 2 n.primeFactors (hh ▸ hx)
        rw [if_neg hx2]
      rw [hone, mul_one]
    · have hone : ∏ x ∈ n.primeFactors, (if x = 2 then (2 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one (fun x hx => ?_)
        have hx2 : x ≠ 2 := by
          intro hh; exact h2 (hh ▸ hx)
        rw [if_neg hx2]
      rw [hone]; norm_num
  have hmain : (n : ℝ) ≤ (∏ p ∈ n.primeFactors, (if p = 2 then 2 else 1)) *
      (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ^ 2 := by
    conv_lhs => rw [← hP]
    push_cast
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    gcongr with p hp
    exact hstep p hp
  rw [hφ]
  calc (n : ℝ) ≤ (∏ p ∈ n.primeFactors, (if p = 2 then 2 else 1)) *
        (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ^ 2 := hmain
    _ ≤ 2 * (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (by positivity)

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp only [phase]; exact LeanLab.PNTPort.LargeSieve.norm_e x

lemma norm_phase_sub_one (θ : ℝ) : ‖phase θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  simp only [phase]; exact LeanLab.PNTPort.Gallagher.norm_e_sub_one θ

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase]; exact LeanLab.PNTPort.LargeSieve.e_add x y

lemma phase_nat_mul (k : ℕ) (x : ℝ) : phase ((k : ℝ) * x) = phase x ^ k := by
  simp only [phase]; exact LeanLab.PNTPort.LargeSieve.e_nat_mul k x

lemma kRange_zero (Y : ℝ) (hY : 0 ≤ Y) : kRange 0 Y = Finset.Icc 1 ⌊Y⌋₊ := by
  ext j
  simp only [kRange, Finset.mem_filter, Finset.mem_Icc, zero_add]
  constructor
  · rintro ⟨⟨-, -⟩, hj1, hjY⟩
    exact ⟨by exact_mod_cast hj1, Nat.le_floor hjY⟩
  · rintro ⟨h1, h2⟩
    have hjY : (j : ℝ) ≤ Y := le_trans (by exact_mod_cast h2) (Nat.floor_le hY)
    have hc : (j : ℝ) ≤ (⌈Y⌉₊ : ℝ) := le_trans hjY (Nat.le_ceil Y)
    exact ⟨⟨by positivity, by exact_mod_cast hc⟩, by exact_mod_cast h1, by exact_mod_cast hjY⟩

lemma k2_le_one {q : ℕ} (hq : 1 ≤ q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 ≤ 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    have : 0 < q.totient := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hnum : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    have h2 := ArithmeticFunction.abs_moebius_le_one (n := q)
    exact_mod_cast h2
  have h1 : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hφ0]
    exact hnum.trans hφ1
  calc ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 1 := by norm_num

lemma T2_norm_le {Y η : ℝ} (hY : 0 ≤ Y) (hη0 : η ≠ 0) (hη1 : |η| ≤ 1 / 2) :
    ‖T2 Y η‖ ≤ 1 / (2 * |η|) := by
  set n := ⌊Y⌋₊ with hn
  have hsin : 0 < |Real.sin (Real.pi * η)| := by
    have h1 := LeanLab.PNTPort.LargeSieve.two_abs_le_abs_sin hη1
    have h2 : 0 < |η| := abs_pos.mpr hη0
    linarith
  have hne : phase η ≠ 1 := by
    intro h1
    have h2 := norm_phase_sub_one η
    rw [h1, sub_self, norm_zero] at h2
    linarith [abs_nonneg (Real.sin (Real.pi * η)), h2, hsin]
  have hsplit : T2 Y η = phase η * ∑ k ∈ Finset.range n, phase η ^ k := by
    unfold T2
    rw [kRange_zero Y hY, ← hn]
    have hI : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have e : ((1 + k : ℕ) : ℝ) * η = η + (k : ℝ) * η := by push_cast; ring
    rw [e, phase_add, phase_nat_mul]
  rw [hsplit, norm_mul, norm_phase, one_mul, geom_sum_eq hne, norm_div, norm_phase_sub_one]
  have hnum : ‖phase η ^ n - 1‖ ≤ 2 := by
    calc ‖phase η ^ n - 1‖ ≤ ‖phase η ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_phase, one_pow, norm_one]; norm_num
  have hden : 0 < 2 * |Real.sin (Real.pi * η)| := by linarith
  rw [div_le_iff₀ hden]
  have h2 := LeanLab.PNTPort.LargeSieve.two_abs_le_abs_sin hη1
  have h3 : 0 < |η| := abs_pos.mpr hη0
  have hkey : 1 / (2 * |η|) * (2 * |Real.sin (Real.pi * η)|)
      = |Real.sin (Real.pi * η)| / |η| := by
    field_simp
  rw [hkey, le_div_iff₀ h3]
  nlinarith

lemma T2_sq_bound {Y t : ℝ} (hY : 0 ≤ Y) (ht0 : t ≠ 0) (ht1 : |t| ≤ 1 / 2) :
    ‖T2 Y t‖ ^ 2 ≤ 1 / (4 * t ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (T2_norm_le hY ht0 ht1) 2).trans (le_of_eq ?_)
  rw [div_pow, mul_pow, sq_abs]
  norm_num

lemma T2_parseval (Y : ℝ) (hY : 0 ≤ Y) :
    ∫ η in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖T2 Y η‖ ^ 2 ≤ Y := by
  set n := ⌊Y⌋₊ with hn
  set b : ℕ → ℂ := fun m => if 1 ≤ m then 1 else 0 with hb
  have hpt : ∀ β : ℝ,
      ∑ m ∈ Finset.range (n + 1), b m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * β) = T2 Y β := by
    intro β
    rw [T2, kRange_zero Y hY, ← hn]
    have h1 : ∀ m ∈ Finset.range (n + 1),
        b m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * β)
          = if 1 ≤ m then LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * β) else 0 := by
      intro m hm
      simp only [hb]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have hstep : ∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖T2 Y β‖ ^ 2 = (n : ℝ) := by
    have h1 : ∀ β : ℝ,
        ‖T2 Y β‖ ^ 2 = ‖∑ m ∈ Finset.range (n + 1),
          b m * LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * β)‖ ^ 2 := by
      intro β; rw [hpt β]
    simp only [h1]
    rw [LeanLab.PNTPort.Gallagher.parseval]
    have h2 : ∀ m : ℕ, ‖b m‖ ^ 2 = if 1 ≤ m then (1 : ℝ) else 0 := by
      intro m; simp only [hb]; split_ifs <;> norm_num
    simp only [h2]
    rw [← Finset.sum_filter]
    have hcard : (Finset.range (n + 1)).filter (fun m => 1 ≤ m) = Finset.Icc 1 n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hcard, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)]
  rw [hstep]
  exact le_trans (by exact_mod_cast Nat.floor_le hY) (le_refl Y)


lemma integral_inv_sq_left (c a b : ℝ) (ha : 0 < a) :
    ∫ x in Set.Icc (c - b) (c - a), 1 / (x - c) ^ 2 ≤ 1 / a := by
  rcases le_or_gt a b with hab | hb
  swap
  · have hempty : Set.Icc (c - b) (c - a) = ∅ := by
      rw [Set.Icc_eq_empty_iff]; linarith
    rw [hempty, MeasureTheory.setIntegral_empty]
    positivity
  have hb1 : 0 < b := lt_of_lt_of_le ha hab
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c - b ≤ c - a)]
  rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => 1 / t ^ 2) c]
  have e1 : c - b - c = -b := by ring
  have e2 : c - a - c = -a := by ring
  rw [e1, e2]
  have hmem : ∀ x ∈ Set.uIcc (-b) (-a), x < 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    linarith [hx.2]
  have hderiv : ∀ x ∈ Set.uIcc (-b) (-a), HasDerivAt (fun t : ℝ => -(t⁻¹)) (1 / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_lt (hmem x hx)
    have hd : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have hd2 : HasDerivAt (fun t : ℝ => -(t⁻¹)) (-(-(x ^ 2)⁻¹)) x := hd.neg
    convert hd2 using 1
    rw [one_div]; ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume (-b) (-a) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 : x ≠ 0 := ne_of_lt (hmem x hx)
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 hx0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hval : -(-a)⁻¹ - -(-b)⁻¹ = 1 / a - 1 / b := by
    rw [one_div, one_div, inv_neg, inv_neg]
    ring
  rw [hval]
  have h3 : 0 ≤ 1 / b := by positivity
  linarith

lemma integral_inv_sq_right (c a b : ℝ) (ha : 0 < a) :
    ∫ x in Set.Icc (c + a) (c + b), 1 / (x - c) ^ 2 ≤ 1 / a := by
  rcases le_or_gt a b with hab | hb
  swap
  · have hempty : Set.Icc (c + a) (c + b) = ∅ := by
      rw [Set.Icc_eq_empty_iff]; linarith
    rw [hempty, MeasureTheory.setIntegral_empty]
    positivity
  have hb1 : 0 < b := lt_of_lt_of_le ha hab
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c + a ≤ c + b)]
  rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => 1 / t ^ 2) c]
  have e1 : c + a - c = a := by ring
  have e2 : c + b - c = b := by ring
  rw [e1, e2]
  have hmem : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -(t⁻¹)) (1 / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hmem x hx)
    have hd : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have hd2 : HasDerivAt (fun t : ℝ => -(t⁻¹)) (-(-(x ^ 2)⁻¹)) x := hd.neg
    convert hd2 using 1
    rw [one_div]; ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hmem x hx)
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 hx0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hval : -(b)⁻¹ - -(a)⁻¹ = 1 / a - 1 / b := by
    rw [one_div, one_div]
    ring
  rw [hval]
  have h3 : 0 ≤ 1 / b := by positivity
  linarith


lemma totient_ge_inv {q : ℕ} (hq : 1 ≤ q) (hsq : Squarefree q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 ≤ 2 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by
    have : 0 < q.totient := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hnum : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    have h2 := ArithmeticFunction.abs_moebius_le_one (n := q)
    exact_mod_cast h2
  have hden : ‖((q.totient : ℕ) : ℂ)‖ = (q.totient : ℝ) := Complex.norm_natCast _
  have h1 : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
    rw [norm_div, hden, div_le_div_iff_of_pos_right hφ0]
    simpa using hnum
  have hsq : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := totient_sq_ge_of_squarefree hsq
  calc ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2
      ≤ (1 / (q.totient : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 / (q : ℝ) := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hq0, one_mul]
        nlinarith



lemma measurableSet_fareyArc (Y ε : ℝ) (q a : ℕ) : MeasurableSet (fareyArc Y ε q a) := by
  unfold fareyArc; exact measurableSet_Icc

lemma measurableSet_arcBase (Y ε : ℝ) : MeasurableSet (arcBase Y ε) := by
  unfold arcBase; exact measurableSet_Icc

lemma measurableSet_majorArcs (N Y ε A : ℝ) : MeasurableSet (majorArcs N Y ε A) := by
  unfold majorArcs
  refine MeasurableSet.inter measurableSet_Icc ?_
  have hset : {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
      1 ≤ a ∧ a ≤ q ∧ a.Coprime q ∧
      |α - (a : ℝ) / q| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q : ℝ) * Y)}
      = ⋃ p : ℕ × ℕ, {α : ℝ | 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
        1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 ∧
        |α - (p.2 : ℝ) / p.1| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((p.1 : ℝ) * Y)} := by
    ext α
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, h⟩
      exact ⟨(q, a), h⟩
    · rintro ⟨⟨q, a⟩, h⟩
      exact ⟨q, a, h⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp : 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
      1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1
  · have : {α : ℝ | 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
        1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 ∧
        |α - (p.2 : ℝ) / p.1| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((p.1 : ℝ) * Y)}
        = Set.Ioo ((p.2 : ℝ) / p.1 - Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((p.1 : ℝ) * Y))
            ((p.2 : ℝ) / p.1 + Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((p.1 : ℝ) * Y)) := by
      ext α
      simp only [Set.mem_setOf_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨-, -, -, -, -, h6⟩
        rw [abs_lt] at h6
        exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, by
          rw [abs_lt]; exact ⟨by linarith, by linarith⟩⟩
    rw [this]
    exact measurableSet_Ioo
  · have : {α : ℝ | 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ Real.log N ^ (3 / ε * (2 * A + 25)) ∧
        1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1 ∧
        |α - (p.2 : ℝ) / p.1| < Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((p.1 : ℝ) * Y)} = ∅ := by
      ext α
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 h3 h4 h5 _ => hp ⟨h1, h2, h3, h4, h5⟩
    rw [this]
    exact MeasurableSet.empty

lemma measurableSet_minorArcs (N Y ε A : ℝ) : MeasurableSet (minorArcs N Y ε A) := by
  unfold minorArcs
  exact (measurableSet_arcBase Y ε).diff (measurableSet_majorArcs N Y ε A)


set_option maxHeartbeats 1200000

/-- LEAF: PP1993 p. 47 display 15, `StmtB4`. Class MEDIUM. -/
theorem leaf_B4 : StmtB4 := by
  intro ε A hε hA
  have hgrowth : ∃ N1 : ℝ, ∀ N : ℝ, N1 ≤ N →
      Real.log N ^ (2 * A + 3) ≤ N ^ ((7 : ℝ) / 72) / 2 := by
    have h72 : (0 : ℝ) < 7 / 72 := by norm_num
    have ho := (isLittleO_log_rpow_rpow_atTop (2 * A + 3) h72).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp ho
    refine ⟨max N1 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hN)
    have h := hN1 N ((le_max_left _ _).trans hN)
    have hNge1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
    have hLnn : (0 : ℝ) ≤ Real.log N ^ (2 * A + 3) :=
      Real.rpow_nonneg (Real.log_nonneg hNge1) _
    have hNnn : (0 : ℝ) ≤ N ^ ((7 : ℝ) / 72) := Real.rpow_nonneg hNpos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLnn, abs_of_nonneg hNnn] at h
    linarith
  obtain ⟨N1, hN1⟩ := hgrowth
  refine ⟨16, max (2 ^ 24 : ℝ) (max (Real.exp 2) N1), ?_⟩
  intro N Y hN hlow hYN q a hq1 hqQ ha
  have hN24 : (2 : ℝ) ^ 24 ≤ N := (le_max_left _ _).trans hN
  have hexp2 : Real.exp 2 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1' : N1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN24
  have hN1r : (1 : ℝ) ≤ N := by linarith
  set L := Real.log N with hL
  have hL2 : 2 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hN0]; exact hexp2
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hY1 : 1 ≤ Y := by
    have h : (1 : ℝ) ≤ N ^ (7 / 12 + ε) := by
      rw [← Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hε512 : ε ≤ 5 / 12 := by
    have h1 : N ^ (7 / 12 + ε) ≤ N ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact hlow.trans hYN
    have := (Real.rpow_le_rpow_left_iff (by linarith : (1 : ℝ) < N)).mp h1
    linarith
  have hB : 2 * A + 3 ≤ Bs ε A := by
    unfold Bs
    have h1 : (36 : ℝ) / 5 ≤ 3 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have h2 : (0 : ℝ) < 2 * A + 25 := by linarith
    have h3 : (36 : ℝ) / 5 * (2 * A + 25) ≤ 3 / ε * (2 * A + 25) :=
      mul_le_mul_of_nonneg_right h1 h2.le
    have h4 : 2 * A + 3 ≤ (36 : ℝ) / 5 * (2 * A + 25) := by nlinarith
    linarith [h3, h4]
  have hQ2 : 2 ≤ Qs Y ε := Qs_ge_two hε hN24 hlow
  have hQbig : L ^ (2 * A + 3) ≤ Qs Y ε := by
    have hN72 : N ^ ((7 : ℝ) / 72) ≤ 2 * Qs Y ε := by
      have hexp : (7 : ℝ) / 36 ≤ (7 / 12 + ε) * (1 / 3 + ε) := by nlinarith
      have hstep1 : N ^ ((7 : ℝ) / 36) ≤ Hs Y ε := by
        unfold Hs
        calc N ^ ((7 : ℝ) / 36) ≤ N ^ ((7 / 12 + ε) * (1 / 3 + ε)) :=
              Real.rpow_le_rpow_of_exponent_le hN1r hexp
          _ = (N ^ (7 / 12 + ε)) ^ (1 / 3 + ε) := by rw [Real.rpow_mul hN0.le]
          _ ≤ Y ^ (1 / 3 + ε) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hlow (by linarith)
      calc N ^ ((7 : ℝ) / 72) = Real.sqrt (N ^ ((7 : ℝ) / 36)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; norm_num
        _ ≤ Real.sqrt (Hs Y ε) := Real.sqrt_le_sqrt hstep1
        _ = 2 * Qs Y ε := by unfold Qs; ring
    have hg : L ^ (2 * A + 3) ≤ N ^ ((7 : ℝ) / 72) / 2 := by
      rw [hL]; exact hN1 N hN1'
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by
    have : 0 < q.totient := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  set c : ℝ := (a : ℝ) / q with hc
  set S : Set ℝ := fareyArc Y ε q a ∩ minorArcs N Y ε A with hS
  have hSmeas : MeasurableSet S :=
    hS ▸ (measurableSet_fareyArc Y ε q a).inter (measurableSet_minorArcs N Y ε A)
  -- uniformity facts
  have hδhalf : 1 / ((q : ℝ) * Qs Y ε) ≤ 1 / 2 := by
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hq1R hQ2 (by norm_num) hqpos.le]
  have hfarey : ∀ α ∈ S, c - 1 / ((q : ℝ) * Qs Y ε) ≤ α ∧ α ≤ c + 1 / ((q : ℝ) * Qs Y ε) := by
    intro α hα
    rw [hS, Set.mem_inter_iff] at hα
    obtain ⟨hf, -⟩ := hα
    rw [fareyArc, Set.mem_Icc] at hf
    exact ⟨by simpa [hc] using hf.1, by simpa [hc] using hf.2⟩
  have hparseval : ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 ≤ Y := by
    have hsubI : S ⊆ Set.Icc (c - 1 / 2) (c + 1 / 2) := by
      intro α hα
      obtain ⟨h1, h2⟩ := hfarey α hα
      exact ⟨by linarith, by linarith⟩
    have hcont : Continuous fun α : ℝ => ‖T2 Y (α - c)‖ ^ 2 := by
      unfold T2 phase LeanLab.PNTPort.LargeSieve.e
      fun_prop
    calc ∫ α in S, ‖T2 Y (α - c)‖ ^ 2
        ≤ ∫ α in Set.Icc (c - 1 / 2) (c + 1 / 2), ‖T2 Y (α - c)‖ ^ 2 :=
          setIntegral_mono_set hcont.integrableOn_Icc
            (Filter.Eventually.of_forall (fun _ => by positivity))
            (Filter.Eventually.of_forall hsubI)
      _ = ∫ η in (-(1 / 2) : ℝ)..(1 / 2), ‖T2 Y η‖ ^ 2 := by
          rw [integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by linarith : c - 1 / 2 ≤ c + 1 / 2),
            intervalIntegral.integral_comp_sub_right (f := fun η : ℝ => ‖T2 Y η‖ ^ 2) c]
          norm_num
      _ ≤ Y := by
          rw [intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2),
            ← integral_Icc_eq_integral_Ioc]
          exact T2_parseval Y hY0.le
  -- the case analysis
  have hmain : ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 *
      ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 ≤ 16 * Y * L ^ (-(2 * A + 3)) := by
    have hk2nn : (0 : ℝ) ≤ ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 := by
      positivity
    have hk2le1 : ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 ≤ 1 :=
      k2_le_one hq1
    have hRHS : (0 : ℝ) ≤ 16 * Y * L ^ (-(2 * A + 3)) := by positivity
    by_cases ha0 : a = 0
    · -- Case 1: a = 0
      have hq1' : q = 1 := by
        have h := ha
        rw [ha0] at h
        have hg : Nat.gcd 0 q = 1 := h
        rwa [Nat.gcd_zero_left] at hg
      have hSsub : S ⊆ ({1 / Qs Y ε} : Set ℝ) := by
        intro α hα
        rw [Set.mem_singleton_iff]
        have hα' := hα
        rw [hS, Set.mem_inter_iff] at hα'
        obtain ⟨hf0, hm0⟩ := hα'
        rw [hq1'] at hf0
        rw [minorArcs, Set.mem_sdiff] at hm0
        obtain ⟨hb0, -⟩ := hm0
        rw [fareyArc, Set.mem_Icc] at hf0
        rw [arcBase, Set.mem_Icc] at hb0
        have e1 : α ≤ 1 / Qs Y ε := by
          have h := hf0.2
          rw [ha0] at h
          simp only [Nat.cast_one, Nat.cast_zero, zero_div, zero_add, one_mul] at h
          exact h
        have e2 : 1 / Qs Y ε ≤ α := hb0.1
        exact le_antisymm e1 e2
      have hnull : volume S = 0 := measure_mono_null hSsub (by simp)
      have hzero : ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 = 0 := by
        rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
      rw [hzero, mul_zero]
      exact hRHS
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0
      by_cases haq : a ≤ q
      · by_cases hqB : (q : ℝ) ≤ L ^ Bs ε A
        · -- Case 2
          have haq' : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast haq
          have hη0pos : (0 : ℝ) < L ^ (2 * Bs ε A) / ((q : ℝ) * Y) := by positivity
          have hexcl : ∀ α ∈ S, L ^ (2 * Bs ε A) / ((q : ℝ) * Y) ≤ |α - c| := by
            intro α hα
            rw [hS, Set.mem_inter_iff] at hα
            obtain ⟨hf, hm⟩ := hα
            rw [minorArcs, Set.mem_sdiff] at hm
            obtain ⟨hb, hnm⟩ := hm
            rw [fareyArc, Set.mem_Icc] at hf
            have hnot : ¬ (|α - (a : ℝ) / q| <
                Real.log N ^ (2 * (3 / ε * (2 * A + 25))) / ((q : ℝ) * Y)) := by
              intro hlt
              exact hnm ⟨hb, q, a, hq1, by rw [← hL]; exact hqB,
                by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ha0), haq, ha,
                by rw [← hL]; exact hlt⟩
            rw [hc]
            have hw : Real.log N ^ (2 * (3 / ε * (2 * A + 25))) = L ^ (2 * Bs ε A) := by
              rw [hL]; unfold Bs; ring_nf
            rw [hw] at hnot
            exact not_lt.mp hnot
          have hpt : ∀ α ∈ S, ‖T2 Y (α - c)‖ ^ 2 ≤ 1 / (4 * (α - c) ^ 2) := by
            intro α hα
            obtain ⟨h1, h2⟩ := hfarey α hα
            have hex := hexcl α hα
            have hmem : |α - c| ≤ 1 / ((q : ℝ) * Qs Y ε) := by
              rw [abs_le]
              constructor <;> linarith
            have hhalf : |α - c| ≤ 1 / 2 := le_trans hmem hδhalf
            have hne : α - c ≠ 0 := by
              intro h
              rw [h] at hex
              rw [abs_zero] at hex
              linarith
            have hb := T2_norm_le hY0.le hne hhalf
            refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (le_of_eq ?_)
            rw [div_pow, mul_pow, sq_abs]
            norm_num
          -- the two halves
          set η0 := L ^ (2 * Bs ε A) / ((q : ℝ) * Y) with hη0def
          have hA : Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0) ⊆ Set.Icc (c - 1 / 2) (c + 1 / 2) := by
            intro x hx
            rw [Set.mem_Icc] at hx ⊢
            constructor <;> linarith [hδhalf, hη0pos]
          have hB2 : Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)) ⊆ Set.Icc (c - 1 / 2) (c + 1 / 2) := by
            intro x hx
            rw [Set.mem_Icc] at hx ⊢
            constructor <;> linarith [hδhalf, hη0pos]
          have hsubAB : S ⊆ Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0) ∪
              Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)) := by
            intro α hα
            obtain ⟨h1, h2⟩ := hfarey α hα
            have hex := hexcl α hα
            rw [Set.mem_union, Set.mem_Icc, Set.mem_Icc]
            rcases le_or_gt α c with hle | hlt
            · left
              constructor
              · exact h1
              · rw [abs_of_nonpos (by linarith)] at hex; linarith
            · right
              constructor
              · rw [abs_of_pos (by linarith)] at hex; linarith
              · exact h2
          have hcont : Continuous fun α : ℝ => ‖T2 Y (α - c)‖ ^ 2 := by
            unfold T2 phase LeanLab.PNTPort.LargeSieve.e
            fun_prop
          have hIntAB : IntegrableOn (fun α : ℝ => ‖T2 Y (α - c)‖ ^ 2)
              (Set.Icc (c - 1 / 2) (c + 1 / 2)) := hcont.integrableOn_Icc
          have hIntA : IntegrableOn (fun α : ℝ => ‖T2 Y (α - c)‖ ^ 2)
              (Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0)) := hIntAB.mono_set hA
          have hIntB : IntegrableOn (fun α : ℝ => ‖T2 Y (α - c)‖ ^ 2)
              (Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε))) := hIntAB.mono_set hB2
          have hstep1 : ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 ≤
              ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0) ∪
                Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2 :=
            setIntegral_mono_set (hIntA.union hIntB)
              (Filter.Eventually.of_forall (fun _ => by positivity))
              (Filter.Eventually.of_forall hsubAB)
          have hAun : ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0) ∪
                Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2
              = (∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0), ‖T2 Y (α - c)‖ ^ 2) +
                ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2 := by
            have hdisj : Disjoint (Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0))
                (Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε))) := by
              refine Set.disjoint_left.mpr (fun x hx1 hx2 => ?_)
              rw [Set.mem_Icc] at hx1 hx2
              linarith [hx1.2, hx2.1, hη0pos]
            rw [Measure.restrict_union hdisj measurableSet_Icc,
              integral_add_measure hIntA hIntB]
          have hptL : ∀ α ∈ Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0),
              ‖T2 Y (α - c)‖ ^ 2 ≤ 1 / (4 * (α - c) ^ 2) := by
            intro α hx
            rw [Set.mem_Icc] at hx
            refine T2_sq_bound hY0.le ?_ ?_
            · intro h
              linarith [hx.2, hη0pos]
            · rw [abs_le]
              constructor <;> linarith [hx.1, hx.2, hδhalf, hη0pos]
          have hptR : ∀ α ∈ Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)),
              ‖T2 Y (α - c)‖ ^ 2 ≤ 1 / (4 * (α - c) ^ 2) := by
            intro α hx
            rw [Set.mem_Icc] at hx
            refine T2_sq_bound hY0.le ?_ ?_
            · intro h
              linarith [hx.1, hη0pos]
            · rw [abs_le]
              constructor <;> linarith [hx.1, hx.2, hδhalf, hη0pos]
          have hgcontL : ContinuousOn (fun α : ℝ => 1 / (4 * (α - c) ^ 2))
              (Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0)) := by
            apply ContinuousOn.div continuousOn_const (by fun_prop)
            intro x hx
            rw [Set.mem_Icc] at hx
            have hx0 : x - c ≠ 0 := by intro h; linarith [hx.2, hη0pos, h]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
          have hgcontR : ContinuousOn (fun α : ℝ => 1 / (4 * (α - c) ^ 2))
              (Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε))) := by
            apply ContinuousOn.div continuousOn_const (by fun_prop)
            intro x hx
            rw [Set.mem_Icc] at hx
            have hx0 : x - c ≠ 0 := by intro h; linarith [hx.1, hη0pos, h]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
          have hIl : ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0), ‖T2 Y (α - c)‖ ^ 2
              ≤ 1 / (4 * η0) := by
            have h1 : ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0), ‖T2 Y (α - c)‖ ^ 2
                ≤ ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0),
                    1 / (4 * (α - c) ^ 2) :=
              setIntegral_mono_on (hIntAB.mono_set hA) hgcontL.integrableOn_Icc
                measurableSet_Icc hptL
            have h2 : ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0),
                1 / (4 * (α - c) ^ 2)
                = (1 / 4) * ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0),
                    1 / (α - c) ^ 2 := by
              rw [← MeasureTheory.integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
              field_simp
            have h3 : ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0),
                1 / (α - c) ^ 2 ≤ 1 / η0 :=
              integral_inv_sq_left c η0 (1 / ((q : ℝ) * Qs Y ε)) hη0pos
            have h4 : (1 / 4) * (1 / η0) = 1 / (4 * η0) := by
              field_simp
            linarith [h1, h2, h3, h4]
          have hIr : ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2
              ≤ 1 / (4 * η0) := by
            have h1 : ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2
                ≤ ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)),
                    1 / (4 * (α - c) ^ 2) :=
              setIntegral_mono_on (hIntAB.mono_set hB2) hgcontR.integrableOn_Icc
                measurableSet_Icc hptR
            have h2 : ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)),
                1 / (4 * (α - c) ^ 2)
                = (1 / 4) * ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)),
                    1 / (α - c) ^ 2 := by
              rw [← MeasureTheory.integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Icc (fun x _ => ?_)
              field_simp
            have h3 : ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)),
                1 / (α - c) ^ 2 ≤ 1 / η0 :=
              integral_inv_sq_right c η0 (1 / ((q : ℝ) * Qs Y ε)) hη0pos
            have h4 : (1 / 4) * (1 / η0) = 1 / (4 * η0) := by
              field_simp
            linarith [h1, h2, h3, h4]
          have hI : ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 ≤ 1 / (2 * η0) := by
            have h2 : 1 / (4 * η0) + 1 / (4 * η0) = 1 / (2 * η0) := by
              field_simp
              ring
            calc ∫ α in S, ‖T2 Y (α - c)‖ ^ 2
                ≤ ∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0) ∪
                    Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2 := hstep1
              _ = (∫ α in Set.Icc (c - 1 / ((q : ℝ) * Qs Y ε)) (c - η0), ‖T2 Y (α - c)‖ ^ 2) +
                    ∫ α in Set.Icc (c + η0) (c + 1 / ((q : ℝ) * Qs Y ε)), ‖T2 Y (α - c)‖ ^ 2 := hAun
              _ ≤ 1 / (4 * η0) + 1 / (4 * η0) := by linarith [hIl, hIr]
              _ = 1 / (2 * η0) := h2
          have hfin : 1 / (2 * η0) ≤ 16 * Y * L ^ (-(2 * A + 3)) := by
            rw [hη0def]
            have hLB : (0 : ℝ) < L ^ Bs ε A := Real.rpow_pos_of_pos hLpos _
            have hL2B : (0 : ℝ) < L ^ (2 * Bs ε A) := Real.rpow_pos_of_pos hLpos _
            have hL2A : (0 : ℝ) < L ^ (2 * A + 3) := Real.rpow_pos_of_pos hLpos _
            have hkey1 : L ^ (2 * Bs ε A) = L ^ Bs ε A * L ^ Bs ε A := by
              rw [← Real.rpow_add hLpos]
              congr 1
              ring
            have hkey2 : L ^ (2 * A + 3) ≤ L ^ Bs ε A :=
              Real.rpow_le_rpow_of_exponent_le hL1 hB
            have hs1 : (q : ℝ) / L ^ (2 * Bs ε A) ≤ 1 / L ^ (Bs ε A) := by
              rw [div_le_div_iff₀ hL2B hLB, hkey1, one_mul]
              nlinarith [hqB, hLB]
            have hs2 : 1 / L ^ (Bs ε A) ≤ 1 / L ^ (2 * A + 3) :=
              one_div_le_one_div_of_le hL2A hkey2
            have hs3 : (q : ℝ) / L ^ (2 * Bs ε A) ≤ 1 / L ^ (2 * A + 3) := le_trans hs1 hs2
            have hone : Y / 2 * ((q : ℝ) / L ^ (2 * Bs ε A)) ≤ Y / 2 * (1 / L ^ (2 * A + 3)) :=
              mul_le_mul_of_nonneg_left hs3 (by linarith [hY0.le])
            have hstep : Y / 2 * (1 / L ^ (2 * A + 3)) ≤ 16 * Y * (1 / L ^ (2 * A + 3)) := by
              have h2 : Y / 2 ≤ 16 * Y := by linarith [hY0.le]
              calc Y / 2 * (1 / L ^ (2 * A + 3)) ≤ (16 * Y) * (1 / L ^ (2 * A + 3)) :=
                    mul_le_mul_of_nonneg_right h2 (by positivity)
                _ = 16 * Y * (1 / L ^ (2 * A + 3)) := by ring
            rw [show 1 / (2 * (L ^ (2 * Bs ε A) / ((q : ℝ) * Y)))
                = Y / 2 * ((q : ℝ) / L ^ (2 * Bs ε A)) by field_simp]
            have hneg : L ^ (-(2 * A + 3)) = (L ^ (2 * A + 3))⁻¹ := Real.rpow_neg hLpos.le _
            rw [hneg, ← one_div]
            linarith [hone, hstep]
          calc ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 *
                ∫ α in S, ‖T2 Y (α - c)‖ ^ 2
              ≤ 1 * (1 / (2 * η0)) := by
                apply mul_le_mul hk2le1 hI (integral_nonneg (fun _ => by positivity))
                  (by norm_num)
            _ ≤ 16 * Y * L ^ (-(2 * A + 3)) := by rw [one_mul]; exact hfin
        · -- Case 3: q > L^B, a ≤ q
          have hk2 : ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 ≤ 2 / (q : ℝ) := by
            by_cases hsq : Squarefree q
            · exact totient_ge_inv hq1 hsq
            · have hμ0 : ArithmeticFunction.moebius q = 0 := by
                by_contra h
                exact hsq ((ArithmeticFunction.moebius_ne_zero_iff_squarefree).mp h)
              rw [hμ0]
              simp only [Int.cast_zero, zero_div, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity
          calc ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 *
                ∫ α in S, ‖T2 Y (α - c)‖ ^ 2
              ≤ (2 / (q : ℝ)) * Y := by
                apply mul_le_mul hk2 hparseval (integral_nonneg (fun _ => by positivity))
                  (by positivity)
            _ ≤ 16 * Y * L ^ (-(2 * A + 3)) := by
                have hLB : L ^ Bs ε A < (q : ℝ) := lt_of_not_ge hqB
                have hLBp : (0 : ℝ) < L ^ Bs ε A := Real.rpow_pos_of_pos hLpos _
                have hL2Ap : (0 : ℝ) < L ^ (2 * A + 3) := Real.rpow_pos_of_pos hLpos _
                have h1 : 2 / (q : ℝ) ≤ 2 / L ^ (Bs ε A) := by
                  rw [div_le_div_iff₀ hqpos hLBp]
                  nlinarith [hLB, hqpos]
                have hkey : L ^ (2 * A + 3) ≤ L ^ (Bs ε A) :=
                  Real.rpow_le_rpow_of_exponent_le hL1 hB
                have h2 : 2 / L ^ (Bs ε A) ≤ 2 / L ^ (2 * A + 3) := by
                  rw [div_le_div_iff₀ hLBp hL2Ap]
                  nlinarith [hkey]
                have h3 : 2 / L ^ (2 * A + 3) = 2 * L ^ (-(2 * A + 3)) := by
                  rw [Real.rpow_neg hLpos.le]; ring
                have h4 : 2 / (q : ℝ) ≤ 2 * L ^ (-(2 * A + 3)) := by linarith [h1, h2, h3]
                calc (2 / (q : ℝ)) * Y ≤ (2 * L ^ (-(2 * A + 3))) * Y :=
                      mul_le_mul_of_nonneg_right h4 hY0.le
                  _ ≤ 16 * Y * L ^ (-(2 * A + 3)) := by
                      nlinarith [hY0.le, Real.rpow_pos_of_pos hLpos (-(2 * A + 3))]
      · -- Case 4: a > q
        have hlt : q < a := Nat.lt_of_not_le haq
        have han : (q : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hlt
        by_cases hbig : Qs Y ε - 1 ≤ (q : ℝ)
        · have hk2 : ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 ≤ 2 / (q : ℝ) := by
            by_cases hsq : Squarefree q
            · exact totient_ge_inv hq1 hsq
            · have hμ0 : ArithmeticFunction.moebius q = 0 := by
                by_contra h
                exact hsq ((ArithmeticFunction.moebius_ne_zero_iff_squarefree).mp h)
              rw [hμ0]
              simp only [Int.cast_zero, zero_div, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity
          calc ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 *
                ∫ α in S, ‖T2 Y (α - c)‖ ^ 2
              ≤ (2 / (q : ℝ)) * Y := by
                apply mul_le_mul hk2 hparseval (integral_nonneg (fun _ => by positivity))
                  (by positivity)
            _ ≤ 16 * Y * L ^ (-(2 * A + 3)) := by
                have hQp : (0 : ℝ) < Qs Y ε := by linarith
                have hqQ' : Qs Y ε / 2 ≤ (q : ℝ) := by linarith
                have h1 : 2 / (q : ℝ) ≤ 4 / Qs Y ε := by
                  rw [div_le_div_iff₀ hqpos hQp]
                  nlinarith [hqQ']
                have h4 : (0 : ℝ) < L ^ (2 * A + 3) := Real.rpow_pos_of_pos hLpos _
                have h2 : 4 / Qs Y ε ≤ 16 * L ^ (-(2 * A + 3)) := by
                  rw [Real.rpow_neg hLpos.le,
                    show 16 * (L ^ (2 * A + 3))⁻¹ = 16 / L ^ (2 * A + 3) by ring,
                    div_le_div_iff₀ hQp h4]
                  nlinarith [hQbig, h4]
                have h5 : 2 / (q : ℝ) ≤ 16 * L ^ (-(2 * A + 3)) := le_trans h1 h2
                calc (2 / (q : ℝ)) * Y ≤ (16 * L ^ (-(2 * A + 3))) * Y :=
                      mul_le_mul_of_nonneg_right h5 hY0.le
                  _ = 16 * Y * L ^ (-(2 * A + 3)) := by ring
        · -- S is empty
          have hempty : S = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro α hα
            obtain ⟨h1, h2⟩ := hfarey α hα
            rw [hS, Set.mem_inter_iff, minorArcs, Set.mem_sdiff, arcBase, Set.mem_Icc] at hα
            have h2' : α ≤ 1 + 1 / Qs Y ε := hα.2.1.2
            have hc1 : c - 1 / ((q : ℝ) * Qs Y ε) ≤ α := h1
            have hcq : c = (a : ℝ) / q := hc
            have hge : 1 + 1 / (q : ℝ) - 1 / ((q : ℝ) * Qs Y ε) ≤ 1 + 1 / Qs Y ε := by
              have h1' : (a : ℝ) / q ≥ 1 + 1 / (q : ℝ) := by
                rw [ge_iff_le, le_div_iff₀ hqpos]
                have e : (1 + 1 / (q : ℝ)) * q = (q : ℝ) + 1 := by
                  field_simp
                rw [e]
                exact han
              linarith
            have hcon : Qs Y ε - 1 ≤ (q : ℝ) := by
              have hmul : (1 / (q : ℝ) - 1 / ((q : ℝ) * Qs Y ε)) * ((q : ℝ) * Qs Y ε)
                  ≤ (1 / Qs Y ε) * ((q : ℝ) * Qs Y ε) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                linarith
              have e1 : (1 / (q : ℝ) - 1 / ((q : ℝ) * Qs Y ε)) * ((q : ℝ) * Qs Y ε)
                  = Qs Y ε - 1 := by
                field_simp
              have e2 : (1 / Qs Y ε) * ((q : ℝ) * Qs Y ε) = (q : ℝ) := by
                field_simp
              rw [e1, e2] at hmul
              exact hmul
            linarith [hcon, hbig]
          have hzero : ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 = 0 := by
            rw [hempty, MeasureTheory.setIntegral_empty]
          rw [hzero, mul_zero]
          exact hRHS
  -- assemble
  have hfac : ∫ α in S, ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * T2 Y (α - c)‖ ^ 2
      = ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 *
        ∫ α in S, ‖T2 Y (α - c)‖ ^ 2 := by
    have h1 : ∀ α : ℝ, ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * T2 Y (α - c)‖ ^ 2
        = ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))‖ ^ 2 * ‖T2 Y (α - c)‖ ^ 2 := by
      intro α
      rw [norm_mul]; ring
    simp only [h1]
    rw [MeasureTheory.integral_const_mul]
  rw [hfac]
  exact hmain


/-- PP1993 p. 47 display 15, the splitting `S2(a/q + η) = μ(q)/φ(q) T2(η) + R2(η, q, a)`.
PROVED, by the definition of R2. -/
theorem display15_split (Y : ℝ) (q a : ℕ) (η : ℝ) :
    secondPoly Y ((a : ℝ) / q + η) =
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * T2 Y η + R2 Y q a η := by
  unfold R2; ring

/-- PP1993 p. 47 displays 16 and 17, the hypothesis form of `leaf_B5`. -/
def ZeroFreeHyp : Prop :=
  ∀ ε' c0 : ℝ, 0 < ε' → 0 < c0 → ∃ c N0 : ℝ, 0 < c ∧ ∀ N : ℝ, N0 ≤ N →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      χ.LFunction ρ = 0 → 1 - c0 * Real.log (Real.log N) / Real.log N ≤ ρ.re → ρ.re < 1 →
      |ρ.im| ≤ N → c * Real.log N ^ (1 / (2 * ε')) ≤ q

/-- PP1993 p. 47 display 18, the density estimate in hypothesis form. -/
def DensityHyp : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    σ ≤ 1 → ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        C * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14

/-- Statement of the next LEAF, PP1993 p. 47 display 19, the conclusion: at most `L^(6B)` bad characters mod q
for every `q ≤ Q`. Class MEDIUM. -/
def StmtB7 : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
    ((univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)).card : ℝ) ≤
      Real.log N ^ (6 * Bs ε A)

/-- PP1993 p. 47 display 19, a zero of `L(s, χ)` other than `s = 1` has multiplicity at
least 1. Same proof as `Perelli1996.Decomp582a.lfunction_zero_order_pos`. -/
theorem zero_order_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hz : χ.LFunction ρ = 0) (hρ : ρ ≠ 1) :
    1 ≤ analyticOrderNatAt χ.LFunction ρ := by
  have ha : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (χ.differentiableAt_LFunction z (Or.inl hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have ht : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected hconn
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) hρ
    simp [(ha 2 (by norm_num)).analyticOrderAt_eq_zero.mpr
      (χ.LFunction_ne_zero_of_one_le_re (Or.inr (by norm_num)) (by norm_num))]
  have hn : analyticOrderAt χ.LFunction ρ ≠ 0 :=
    (ha ρ hρ).analyticOrderAt_ne_zero.mpr hz
  simp only [Nat.one_le_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
  exact ⟨hn, ht⟩

/-- PP1993 p. 47 display 19, the bad characters mod q are counted by a finite zero family. -/
theorem bad_card_le_family {q : ℕ} [NeZero q] (N Y ε A : ℝ) :
    ∃ Z : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ 1 - rectWidth ε A N ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ Y) ∧
      ((univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)).card : ℝ) ≤
        ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
  set S := univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)
  have hex : ∀ χ : DirichletCharacter ℂ q, ∃ ρ : ℂ, χ ∈ S → χ.LFunction ρ = 0 ∧
      1 - rectWidth ε A N ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Y := by
    intro χ
    by_cases hχ : χ ∈ S
    · obtain ⟨ρ, hρ⟩ := (mem_filter.mp hχ).2
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨0, fun h => (hχ h).elim⟩
  choose r hr using hex
  let Z : DirichletCharacter ℂ q → Finset ℂ := fun χ => if χ ∈ S then {r χ} else ∅
  refine ⟨Z, ?_, ?_⟩
  · intro χ ρ hρ
    by_cases hχ : χ ∈ S
    · have he : ρ = r χ := by simpa [Z, hχ] using hρ
      subst ρ
      exact hr χ hχ
    · simp [Z, hχ] at hρ
  · have heq : (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) =
        ∑ χ ∈ S, (analyticOrderNatAt χ.LFunction (r χ) : ℝ) := by
      have hi (χ : DirichletCharacter ℂ q) :
          (∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) =
            if χ ∈ S then (analyticOrderNatAt χ.LFunction (r χ) : ℝ) else 0 := by
        by_cases hχ : χ ∈ S <;> simp [Z, hχ]
      simp_rw [hi]
      exact Finset.sum_ite_mem_eq S _
    rw [heq]
    calc (S.card : ℝ) = ∑ χ ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ χ ∈ S, (analyticOrderNatAt χ.LFunction (r χ) : ℝ) := by
        apply Finset.sum_le_sum
        intro χ hχ
        have hh := hr χ hχ
        have hne : r χ ≠ 1 := by
          intro he
          have := hh.2.2.1
          simp [he] at this
        exact_mod_cast zero_order_pos χ hh.1 hne

/-- LEAF: PP1993 p. 47 display 19, the number of bad characters, from display 18 at
`σ = 1 - rectWidth`, `T = Y`. Class MEDIUM, given B6. PROVED, CONDITIONAL ON B6. -/
theorem leaf_B7 (hD : DensityHyp) : StmtB7 := by
  intro ε A hε hA
  obtain ⟨C, hC, hdens⟩ := hD (1 / 10) (by norm_num)
  set B := Bs ε A with hBdef
  refine ⟨max (Real.exp (C * 2 ^ 14 + 16 * B ^ 2 + 1)) 3, ?_⟩
  intro N Y hN hlow hYN q _ hqQ
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hNe : Real.exp (C * 2 ^ 14 + 16 * B ^ 2 + 1) ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hL
  have hLbig : C * 2 ^ 14 + 16 * B ^ 2 + 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hN0]; exact hNe
  have hB0 : 0 < B := by rw [hBdef, Bs]; positivity
  have hL1 : 1 ≤ L := by nlinarith [sq_nonneg B]
  have hL0 : 0 < L := by linarith
  -- ε ≤ 5/12
  have hexp : 7 / 12 + ε ≤ 1 := by
    have h1 : N ^ (7 / 12 + ε) ≤ N ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hlow.trans hYN
    exact (Real.rpow_le_rpow_left_iff (by linarith)).mp h1
  have hB15 : 15 ≤ B := by
    rw [hBdef, Bs, div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith
  -- Y bounds
  have hY1 : 1 ≤ Y := (Real.one_le_rpow (by linarith) (by linarith)).trans hlow
  have hY2 : 2 ≤ Y := by
    have hN16 : 16 ≤ N := by
      have := Real.add_one_le_exp (C * 2 ^ 14 + 16 * B ^ 2 + 1)
      nlinarith [sq_nonneg B]
    have h1 : N ^ (7 / 12 : ℝ) ≤ N ^ (7 / 12 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (16 : ℝ) ^ (7 / 12 : ℝ) ≤ N ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hN16 (by norm_num)
    have h3 : (2 : ℝ) ≤ 16 ^ (7 / 12 : ℝ) := by
      have e : (16 : ℝ) ^ (7 / 12 : ℝ) = 2 ^ (7 / 3 : ℝ) := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [e]
      have h4 : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (7 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h4
    linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  -- q ≤ N
  have hqN : (q : ℝ) ≤ N := by
    have hH1 : 1 ≤ Hs Y ε := Real.one_le_rpow hY1 (by linarith)
    have hHY : Hs Y ε ≤ Y := by
      unfold Hs
      calc Y ^ (1 / 3 + ε) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
        _ = Y := Real.rpow_one Y
    have hs : Real.sqrt (Hs Y ε) ≤ Hs Y ε := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have : Qs Y ε ≤ Hs Y ε := by
      unfold Qs; linarith [Real.sqrt_nonneg (Hs Y ε)]
    linarith
  -- the width
  set w := rectWidth ε A N with hw
  have hll : Real.log L ≤ 2 * Real.sqrt L := by
    have := Real.log_le_rpow_div (x := L) hL0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hll0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hw0 : 0 ≤ w := by rw [hw, rectWidth]; positivity
  have hsqL : 4 * B ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by positivity) hL0.le]; nlinarith
  have hw12 : w ≤ 1 / 2 := by
    rw [hw, rectWidth, div_le_iff₀ hL0]
    have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have : B * Real.log L ≤ B * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hll hB0.le
    nlinarith [Real.sqrt_nonneg L]
  obtain ⟨Z, hZ, hcard⟩ := bad_card_le_family (q := q) N Y ε A
  have hb := hdens q Y (1 - w) hY2 (by linarith) (by linarith) Z hZ
  have hqY1 : 1 ≤ (q : ℝ) * Y := by nlinarith
  have hqYN : (q : ℝ) * Y ≤ N * N := mul_le_mul hqN hYN (by linarith) hN0.le
  -- the power factor
  have hpow : ((q : ℝ) * Y) ^ ((12 / 5 + 1 / 10) * (1 - (1 - w))) ≤ L ^ (5 * B) := by
    have e1 : ((q : ℝ) * Y) ^ ((12 / 5 + 1 / 10) * (1 - (1 - w))) ≤
        (N * N) ^ ((12 / 5 + 1 / 10) * (1 - (1 - w))) :=
      Real.rpow_le_rpow (by linarith) hqYN (by nlinarith)
    have e2 : (N * N) ^ ((12 / 5 + 1 / 10) * (1 - (1 - w))) = L ^ (5 * B) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hL0,
        Real.log_mul hN0.ne' hN0.ne', hw, rectWidth, ← hL, ← hBdef]
      congr 1
      field_simp
      ring
    linarith
  have hlog : Real.log ((q : ℝ) * Y) ^ 14 ≤ 2 ^ 14 * L ^ 14 := by
    have h0 : 0 ≤ Real.log ((q : ℝ) * Y) := Real.log_nonneg hqY1
    have h1 : Real.log ((q : ℝ) * Y) ≤ 2 * L := by
      have := Real.log_le_log (by linarith) hqYN
      rw [Real.log_mul hN0.ne' hN0.ne'] at this; linarith
    calc Real.log ((q : ℝ) * Y) ^ 14 ≤ (2 * L) ^ 14 := pow_le_pow_left₀ h0 h1 14
      _ = 2 ^ 14 * L ^ 14 := by ring
  have hfin : C * L ^ (5 * B) * (2 ^ 14 * L ^ 14) ≤ L ^ (6 * B) := by
    have s1 : L ^ (6 * B) = L ^ (5 * B) * L ^ B := by
      rw [← Real.rpow_add hL0]; ring_nf
    have s2 : L ^ (15 : ℝ) ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 hB15
    have s3 : L ^ (15 : ℝ) = L * L ^ 14 := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have s4 : C * 2 ^ 14 ≤ L := by nlinarith [sq_nonneg B]
    have s5 : 0 ≤ L ^ (5 * B) := Real.rpow_nonneg hL0.le _
    have s6 : 0 ≤ L ^ 14 := by positivity
    rw [s1]
    have : C * 2 ^ 14 * L ^ 14 ≤ L ^ B := by
      calc C * 2 ^ 14 * L ^ 14 ≤ L * L ^ 14 := mul_le_mul_of_nonneg_right s4 s6
        _ = L ^ (15 : ℝ) := s3.symm
        _ ≤ L ^ B := s2
    calc C * L ^ (5 * B) * (2 ^ 14 * L ^ 14) = L ^ (5 * B) * (C * 2 ^ 14 * L ^ 14) := by ring
      _ ≤ L ^ (5 * B) * L ^ B := mul_le_mul_of_nonneg_left this s5
  calc ((univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)).card : ℝ)
      ≤ _ := hcard
    _ ≤ _ := hb
    _ ≤ C * L ^ (5 * B) * (2 ^ 14 * L ^ 14) := by
        gcongr
    _ ≤ _ := hfin

/-! ## Section 5, displays 21 to 26 -/

/-- Statement of the next LEAF, PP1993 p. 47 display 21, Gallagher's lemma: the integral of `|W2|^2` over
`|η| ≤ 1/h` is `≪ h^(-2)` times the integral over x of the square of the window sum of
length `h/2`, split at `100h`; on the page `h = qQ`. Class HARD. Citation wall:
Gallagher 1970 Lemma 1, ref 1, papers/Gallagher1970.pdf. A discrete form is proved in
`LeanLab.PNTPort.Gallagher.gallagher`. -/
def StmtB9 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Y h : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    1 ≤ Y → 2 ≤ h →
    ∫ η in Set.Icc (-(1 / h)) (1 / h), ‖W2 Y χ η‖ ^ 2 ≤
      C / h ^ 2 * ((∫ x in Set.Icc (100 * h) Y, ‖winSum Y χ x (h / 2)‖ ^ 2) +
        ∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2)

/-- PP1993 p. 48 display 22, the truncated explicit formula in hypothesis form. -/
def ExplicitFormulaHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ),
    2 ≤ Y → (q : ℝ) ≤ Y → 4 ≤ x → x ≤ 2 * Y →
    (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
    ‖(∑ n ∈ kRange 0 x, (Λ n : ℂ) * χ n) - deltaChi χ * x +
      ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      C * Real.log Y ^ 2

/-- Statement of the next LEAF, PP1993 p. 48 display 23, the second term of display 21 summed over χ mod q with
weight `q/φ(q)` is `O(q^2 Q L^2)`, which is at most `Y L^(-2A-3)`. Class MEDIUM.
The last step needs `ε < 1/3`, since `q^2 Q ≤ Q^3 = Y^((1+3ε)/2)/8`. -/
def StmtB11 : Prop :=
  ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
    (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
      1 / ((q : ℝ) * Qs Y ε) ^ 2 *
        ∫ x in Set.Icc (-((q : ℝ) * Qs Y ε / 2)) (100 * ((q : ℝ) * Qs Y ε)),
          ‖winSum Y χ x ((q : ℝ) * Qs Y ε / 2)‖ ^ 2 ≤
      C * Y * Real.log N ^ (-(2 * A + 3))

/-- PP1993 p. 48 display 23, the window `x < n ≤ x + h` holds at most `h + 1` integers. -/
theorem win_card (Y x h : ℝ) (hh : 0 ≤ h) :
    ((Finset.filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ x + h) (kRange 0 Y)).card : ℝ)
      ≤ h + 1 := by
  set s := Finset.filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ x + h) (kRange 0 Y)
  have hsub : s ⊆ Finset.Icc ⌈x⌉₊ (⌈x⌉₊ + ⌊h⌋₊) := by
    intro n hn
    have hn' := (Finset.mem_filter.mp hn).2
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.ceil_le.mpr hn'.1.le
    · have h1 : (n : ℝ) - ⌈x⌉₊ ≤ h := by
        rcases le_or_gt 0 x with hx | hx
        · have := Nat.le_ceil x; linarith [hn'.2]
        · have : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.mpr hx.le
          rw [this]; push_cast; linarith [hn'.2]
      have h2 : n - ⌈x⌉₊ ≤ ⌊h⌋₊ := by
        apply Nat.le_floor
        rcases le_or_gt ⌈x⌉₊ n with hc | hc
        · rw [Nat.cast_sub hc]; exact h1
        · rw [Nat.sub_eq_zero_of_le hc.le]; simpa using hh
      omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have : ((⌈x⌉₊ + ⌊h⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) = ⌊h⌋₊ + 1 := by
    rw [show ⌈x⌉₊ + ⌊h⌋₊ + 1 - ⌈x⌉₊ = ⌊h⌋₊ + 1 by omega]; push_cast; ring
  calc (s.card : ℝ) ≤ ((⌈x⌉₊ + ⌊h⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ⌊h⌋₊ + 1 := this
    _ ≤ h + 1 := by linarith [Nat.floor_le hh]

/-- PP1993 p. 48 display 23, the trivial bound `|winSum| ≤ (h + 1)(log Y + 1)`. -/
theorem win_norm_le (Y : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x h : ℝ)
    (hY : 1 ≤ Y) (hh : 0 ≤ h) :
    ‖winSum Y χ x h‖ ≤ (h + 1) * (Real.log Y + 1) := by
  unfold winSum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ x + h) (kRange 0 Y),
      ‖(Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ‖ ≤ Real.log Y + 1 := by
    intro n hn
    have hk := (Finset.mem_filter.mp hn).1
    have hk' := (Fourier398.window_mem 0 Y n).mp hk
    have hn0 : (0 : ℝ) < n := by simpa using hk'.1
    have hnY : (n : ℝ) ≤ Y := by simpa using hk'.2
    have hΛ : Λ n ≤ Real.log Y :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn0 hnY)
    have hδ : ‖deltaChi χ‖ ≤ 1 := by unfold deltaChi; split_ifs <;> simp
    calc ‖(Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ‖
        ≤ ‖(Λ n : ℂ) * χ (n : ZMod q)‖ + ‖deltaChi χ‖ := norm_sub_le _ _
      _ ≤ Λ n * 1 + 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          gcongr
          exact DirichletCharacter.norm_le_one χ _
      _ ≤ Real.log Y + 1 := by linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hl : 0 ≤ Real.log Y + 1 := by linarith [Real.log_nonneg hY]
  exact mul_le_mul_of_nonneg_right (win_card Y x h hh) hl

/-- PP1993 p. 48 display 23, the trivial bound on the integral of `|winSum|^2`. -/
theorem win_int_le (Y : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b h : ℝ)
    (hY : 1 ≤ Y) (hh : 0 ≤ h) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, ‖winSum Y χ x h‖ ^ 2 ≤ ((h + 1) * (Real.log Y + 1)) ^ 2 * (b - a) := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc a b)
    (f := fun x => ‖winSum Y χ x h‖ ^ 2) (C := ((h + 1) * (Real.log Y + 1)) ^ 2)
    measure_Icc_lt_top (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (win_norm_le Y χ x h hY hh) 2)
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hb
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hb)

/-- PP1993 p. 48 display 23, a fixed power of `log N` is below any power of `N`. -/
theorem log_pow_le_rpow (D δ : ℝ) (hδ : 0 < δ) : ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
    (Real.log N + 1) ^ 2 * Real.log N ^ D ≤ N ^ δ := by
  have ho := (isLittleO_log_rpow_rpow_atTop (D + 2) hδ).bound (show (0:ℝ) < 1 / 4 by norm_num)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp ho
  refine ⟨max N1 (Real.exp 1), fun N hN => ?_⟩
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hNe
  have hL1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hNe
  have h := hN1 N ((le_max_left _ _).trans hN)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at h
  have hsplit : Real.log N ^ (D + 2) = Real.log N ^ D * Real.log N ^ 2 := by
    rw [Real.rpow_add (by linarith), Real.rpow_two]
  have h4 : (Real.log N + 1) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
  have hD0 : 0 ≤ Real.log N ^ D := Real.rpow_nonneg (by linarith) _
  calc (Real.log N + 1) ^ 2 * Real.log N ^ D ≤ 4 * Real.log N ^ 2 * Real.log N ^ D :=
        mul_le_mul_of_nonneg_right h4 hD0
    _ = 4 * Real.log N ^ (D + 2) := by rw [hsplit]; ring
    _ ≤ N ^ δ := by linarith

/-- LEAF: PP1993 p. 48 display 23, `StmtB11`, by the trivial bound on window sums.
Class MEDIUM. PROVED. -/
theorem leaf_B11 : StmtB11 := by
  intro ε A hε hε3 hA
  set δ := (1 - 3 * ε) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨N1, hN1⟩ := log_pow_le_rpow (2 * A + 3) (7 / 12 * δ) (by positivity)
  refine ⟨227 / 8, max N1 ((2 : ℝ) ^ (24 : ℝ)), ?_⟩
  intro N Y hN hlow hYN q _ hqQ
  have hNbig : (2 : ℝ) ^ (24 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hN1' : 1 ≤ N := le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) hNbig
  have hN0 : 0 < N := by linarith
  have hN712 : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)).trans hlow
  have hY14 : (2 : ℝ) ^ (14 : ℝ) ≤ Y := by
    have h1 : ((2 : ℝ) ^ (24 : ℝ)) ^ (7 / 12 : ℝ) ≤ N ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hNbig (by norm_num)
    have h3 : ((2 : ℝ) ^ (24 : ℝ)) ^ (7 / 12 : ℝ) = 2 ^ (14 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) hY14
  have hY0 : 0 < Y := by linarith
  have hH4 : 4 ≤ Hs Y ε := by
    unfold Hs
    have a1 : Y ^ (1 / 3 : ℝ) ≤ Y ^ (1 / 3 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have a2 : ((2 : ℝ) ^ (14 : ℝ)) ^ (1 / 3 : ℝ) ≤ Y ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hY14 (by norm_num)
    have a3 : ((2 : ℝ) ^ (14 : ℝ)) ^ (1 / 3 : ℝ) = 2 ^ (14 / 3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have a4 : (2 : ℝ) ^ (2 : ℝ) ≤ 2 ^ (14 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have a5 : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
    linarith
  have hH0 : 0 ≤ Hs Y ε := by linarith
  have hsq2 : 2 ≤ Real.sqrt (Hs Y ε) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hH4
  have hQ1 : 1 ≤ Qs Y ε := by unfold Qs; linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  set Q := Qs Y ε with hQ
  set h := (q : ℝ) * Q with hh
  have hh1 : 1 ≤ h := by rw [hh]; nlinarith
  have hpos : 0 < h := by linarith
  have hlg : 0 ≤ Real.log Y + 1 := by linarith [Real.log_nonneg hY1]
  have hchar : ∀ χ : DirichletCharacter ℂ q,
      1 / h ^ 2 * ∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2 ≤
        227 * h * (Real.log Y + 1) ^ 2 := by
    intro χ
    have hi := win_int_le Y χ (-(h / 2)) (100 * h) (h / 2) hY1 (by linarith) (by linarith)
    have hb1 : (h / 2 + 1) ^ 2 ≤ (3 / 2 * h) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hb2 : ((h / 2 + 1) * (Real.log Y + 1)) ^ 2 * (100 * h - -(h / 2)) ≤
        (3 / 2 * h) ^ 2 * (Real.log Y + 1) ^ 2 * (100 * h + h / 2) := by
      rw [mul_pow, sub_neg_eq_add]
      gcongr
    have hb3 : (3 / 2 * h) ^ 2 * (Real.log Y + 1) ^ 2 * (100 * h + h / 2) ≤
        227 * h * (Real.log Y + 1) ^ 2 * h ^ 2 := by
      have : 0 ≤ h ^ 3 * (Real.log Y + 1) ^ 2 := by positivity
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have htot : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsum : ∑ χ : DirichletCharacter ℂ q,
      1 / h ^ 2 * ∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2 ≤
        (q.totient : ℝ) * (227 * h * (Real.log Y + 1) ^ 2) := by
    refine (Finset.sum_le_sum fun χ _ => hchar χ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [hc]
  -- Q^3 in terms of Y
  have hQ3 : Q ^ 3 = Y / Y ^ δ / 8 := by
    rw [hQ, Qs, div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hH0,
      Hs, ← Real.rpow_mul hY0.le]
    rw [show (1 / 3 + ε) * ((1 / 2 : ℝ) * ((3 : ℕ) : ℝ)) = 1 - δ by rw [hδ]; push_cast; ring,
      Real.rpow_sub hY0, Real.rpow_one]
    norm_num
  set P := Real.log N ^ (2 * A + 3) with hP
  have hLpos : 0 < Real.log N := Real.log_pos (by
    have : (1 : ℝ) < 2 ^ (24 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hYd : 0 < Y ^ δ := Real.rpow_pos_of_pos hY0 _
  have hkey : (Real.log Y + 1) ^ 2 * P ≤ Y ^ δ := by
    have e1 := hN1 N ((le_max_left _ _).trans hN)
    have e2 : N ^ (7 / 12 * δ) ≤ Y ^ δ := by
      rw [Real.rpow_mul hN0.le]
      exact Real.rpow_le_rpow (by positivity) hN712 hδ0.le
    have e3 : (Real.log Y + 1) ^ 2 ≤ (Real.log N + 1) ^ 2 :=
      pow_le_pow_left₀ hlg (by linarith [Real.log_le_log hY0 hYN]) 2
    calc (Real.log Y + 1) ^ 2 * P ≤ (Real.log N + 1) ^ 2 * P :=
          mul_le_mul_of_nonneg_right e3 hP0.le
      _ ≤ _ := e1.trans e2
  have hqQ' : (q : ℝ) * h ≤ Q ^ 3 := by
    rw [hh]
    have : (q : ℝ) * q ≤ Q * Q := mul_le_mul hqQ hqQ (by linarith) (by linarith)
    nlinarith
  rw [Real.rpow_neg hLpos.le, ← hP]
  calc (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
        1 / h ^ 2 * ∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2
      ≤ (q : ℝ) / q.totient * ((q.totient : ℝ) * (227 * h * (Real.log Y + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 227 * ((q : ℝ) * h) * (Real.log Y + 1) ^ 2 := by field_simp
    _ ≤ 227 * Q ^ 3 * (Real.log Y + 1) ^ 2 := by gcongr
    _ = 227 / 8 * (Y * ((Real.log Y + 1) ^ 2 / Y ^ δ)) := by rw [hQ3]; ring
    _ ≤ 227 / 8 * (Y * P⁻¹) := by
        gcongr
        rw [div_le_iff₀ hYd, inv_mul_eq_div, le_div_iff₀ hP0]
        linarith
    _ = 227 / 8 * Y * P⁻¹ := by ring

/-- Statement of the next LEAF, PP1993 p. 48 display 24, Saffari Vaughan: the first term of display 21 is
`≪ L` times the supremum over `M` and `Θ` of `∫_M^(3M) |∑_{x<n≤x+Θx}|^2`, plus the
truncation error `h^3 L^2` for windows crossing `Y`. QUESTION: the ranges
`50h ≤ M ≤ Y/2`, `h/(64M) ≤ Θ ≤ 4h/M` are reconstructed, taken generous so the leaf is
weaker; the note does not transcribe them.
Class HARD. Citation wall: Saffari and Vaughan 1977 Lemmas 5 and 6, ref 10, NO COPY,
INTAKE needed; and Perelli Pintz 1992 section 5, ref 5, papers/P0070.txt. -/
def StmtB12 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Y h V : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    2 ≤ h → 100 * h ≤ Y → 0 ≤ V →
    (∀ M Θ : ℝ, 50 * h ≤ M → M ≤ Y / 2 → h / (64 * M) ≤ Θ → Θ ≤ 4 * h / M →
      ∫ x in Set.Icc M (3 * M), ‖shortDelta χ x Θ‖ ^ 2 ≤ V) →
    ∫ x in Set.Icc (100 * h) Y, ‖winSum Y χ x (h / 2)‖ ^ 2 ≤
      C * Real.log Y * V + C * h ^ 3 * Real.log Y ^ 2

/-- PP1993 page 48 display 24. A bounded measurable real function
is integrable on every compact interval. -/
private theorem integrableOn_Icc_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntegrableOn f (Set.Icc a b) :=
  IntegrableOn.of_bound measure_Icc_lt_top hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

set_option maxHeartbeats 800000 in
/-- PP1993 page 48 display 24. On one dyadic interval the square integral
of the fixed increment is controlled by the relative increment energies
on the enlarged interval. -/
private theorem relative_block_transfer {M h K V : ℝ} (hh : 0 < h) (hM : 50 * h ≤ M)
    (hV : 0 ≤ V) (F : ℝ → ℂ) (hF : Measurable F) (hK : ∀ x, ‖F x‖ ≤ K)
    (hRel : ∀ θ ∈ Set.Icc (h / (64 * M)) (4 * h / M),
      (∫ x in Set.Icc M (3 * M), ‖F (x + θ * x) - F x‖ ^ 2) ≤ V) :
    (∫ x in Set.Icc M (2 * M), ‖F (x + h / 2) - F x‖ ^ 2) ≤ 96 * V := by
  let l := h / 2
  let lo := h / (64 * M)
  let hi := 4 * h / M
  let E : ℝ → ℝ → ℝ := fun x u => ‖F (x + u) - F x‖ ^ 2
  let J : ℝ → ℝ := fun x => ∫ θ in Set.Icc lo hi, E x (θ * x)
  have hMp : 0 < M := by linarith
  have hl : 0 < l := by positivity
  have hlo : 0 ≤ lo := by positivity
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    calc
      h / (64 * M) ≤ h / M := div_le_div_of_nonneg_left hh.le hMp (by linarith)
      _ ≤ 4 * h / M := div_le_div_of_nonneg_right (by linarith) hMp.le
  have hE0 (x u : ℝ) : 0 ≤ E x u := sq_nonneg _
  have hEbound (x u : ℝ) : ‖E x u‖ ≤ (2 * K) ^ 2 := by
    rw [Real.norm_of_nonneg (hE0 x u)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hK (x + u), hK x])
  have hEm : Measurable (Function.uncurry E) := by dsimp [Function.uncurry, E]; fun_prop
  have hEic {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (a b : ℝ) :
      IntegrableOn (fun x => E (u x) (v x)) (Set.Icc a b) :=
    integrableOn_Icc_of_bound (hEm.comp (hu.prodMk hv)) (fun _ => hEbound _ _) a b
  have hEii {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) (a b : ℝ) :
      IntervalIntegrable (fun x => E (u x) (v x)) volume a b := by
    apply intervalIntegrable_iff.mpr
    exact (hEic hu hv (min a b) (max a b)).mono_set Set.Ioc_subset_Icc_self
  have hJm₂ : Measurable (fun p : ℝ × ℝ => E p.1 (p.2 * p.1)) :=
    hEm.comp (measurable_fst.prodMk (measurable_snd.mul measurable_fst))
  have hJm : Measurable J := hJm₂.stronglyMeasurable.integral_prod_right'.measurable
  have hJ0 (x : ℝ) : 0 ≤ J x := integral_nonneg (fun _ => hE0 _ _)
  have hJint {u : ℝ → ℝ} (hu : Measurable u) (a b : ℝ) :
      IntegrableOn (fun x => J (u x)) (Set.Icc a b) := by
    refine integrableOn_Icc_of_bound (hJm.comp hu) (C := (hi - lo) * (2 * K) ^ 2) ?_ a b
    intro x
    change ‖J (u x)‖ ≤ _
    rw [Real.norm_of_nonneg (hJ0 _)]
    calc
      _ ≤ ∫ _θ in Set.Icc lo hi, (2 * K) ^ 2 :=
        setIntegral_mono_on (hEic measurable_const (measurable_id.mul_const _) lo hi)
          (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
          (fun θ _ => (Real.le_norm_self _).trans (hEbound (u x) (θ * u x)))
      _ = _ := by rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi),
        smul_eq_mul]
  have hlocal {x u v : ℝ} (hx : x ∈ Set.Icc M (3 * M)) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ 3 * l) :
      (∫ w in u..v, E x w) ≤ (3 * M) * J x := by
    have hxp : 0 < x := hMp.trans_le hx.1
    have hlo' : lo ≤ u / x := by
      dsimp [lo, l] at *
      rw [div_le_div_iff₀ (by positivity) hxp]
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 hh.le,
        mul_le_mul_of_nonneg_right hu (show 0 ≤ 64 * M by positivity),
        mul_nonneg hh.le hMp.le]
    have hhi' : v / x ≤ hi := by
      dsimp [hi, l] at *
      rw [div_le_div_iff₀ hxp hMp]
      nlinarith only [mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 4 * h by positivity),
        mul_le_mul_of_nonneg_right hv hMp.le, mul_nonneg hh.le hMp.le]
    have hchange : (∫ w in u..v, E x w) = x * (∫ θ in (u / x)..(v / x), E x (θ * x)) := by
      have he (w : ℝ) : E x (w * x⁻¹ * x) = E x w := by
        rw [mul_assoc, inv_mul_cancel₀ hxp.ne', mul_one]
      have hc := intervalIntegral.integral_comp_mul_right
        (fun θ => E x (θ * x)) (a := u) (b := v) (inv_ne_zero hxp.ne')
      simpa only [he, inv_inv, div_eq_mul_inv, smul_eq_mul] using hc
    rw [hchange]
    have hs := intervalIntegral.integral_mono_interval (f := fun θ => E x (θ * x))
      hlo' (div_le_div_of_nonneg_right huv hxp.le) hhi'
      (Filter.Eventually.of_forall (fun θ => hE0 x (θ * x)))
      (hEii (measurable_const (a := x)) (measurable_id.mul_const x) lo hi)
    have hJ' : (∫ θ in lo..hi, E x (θ * x)) = J x := by
      rw [intervalIntegral.integral_of_le hlohi, ← integral_Icc_eq_integral_Ioc]
    exact (mul_le_mul_of_nonneg_left (hs.trans_eq hJ') hxp.le).trans
      (mul_le_mul_of_nonneg_right hx.2 (hJ0 x))
  have hp (x : ℝ) (hx : x ∈ Set.Icc M (2 * M)) :
      l * E x l ≤ 6 * M * (J x + J (x + l)) := by
    have hdiff (u : ℝ) : E x l ≤ 2 * (E x u + E (x + l) (u - l)) := by
      have he : F (x + u) - F x - (F (x + l + (u - l)) - F (x + l)) =
          F (x + l) - F x := by
        rw [show x + l + (u - l) = x + u by ring]
        abel
      have hn := norm_sub_le (F (x + u) - F x) (F (x + l + (u - l)) - F (x + l))
      rw [he] at hn
      have hb := pow_le_pow_left₀ (norm_nonneg _) hn 2
      dsimp [E]
      nlinarith [sq_nonneg (‖F (x + u) - F x‖ - ‖F (x + l + (u - l)) - F (x + l)‖)]
    have hu1 := hEii (measurable_const (a := x)) measurable_id (2 * l) (3 * l)
    have hu2 := hEii (measurable_const (a := x + l)) (measurable_id.sub (measurable_const (a := l))) (2 * l) (3 * l)
    have hc := intervalIntegral.integral_mono_on (by linarith : 2 * l ≤ 3 * l)
      (intervalIntegrable_const (c := E x l)) ((hu1.add hu2).const_mul 2) (fun u _ => hdiff u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hu1 hu2] at hc
    have h1 := hlocal (x := x) ⟨hx.1, by linarith [hx.2]⟩
      (show l ≤ 2 * l by linarith) (by linarith) le_rfl
    have h2 : (∫ u in 2 * l..3 * l, E (x + l) (u - l)) ≤ 3 * M * J (x + l) := by
      rw [intervalIntegral.integral_comp_sub_right, show 2 * l - l = l by ring,
        show 3 * l - l = 2 * l by ring]
      exact hlocal ⟨by linarith [hx.1], by dsimp [l]; linarith [hx.2]⟩ le_rfl
        (by linarith) (by linarith)
    simp only [Pi.sub_apply, id_eq] at hc
    nlinarith only [hc, h1, h2]
  have hshift : (∫ x in Set.Icc M (2 * M), J (x + l)) ≤ ∫ x in Set.Icc M (3 * M), J x := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : M ≤ 2 * M),
      intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (by linarith : M + l ≤ 2 * M + l),
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (hJint measurable_id M (3 * M))
      (Filter.Eventually.of_forall hJ0) (Filter.Eventually.of_forall
        (Set.Icc_subset_Icc (by linarith) (by dsimp [l]; linarith)))
  have hbase : (∫ x in Set.Icc M (2 * M), J x) ≤ ∫ x in Set.Icc M (3 * M), J x :=
    setIntegral_mono_set (hJint measurable_id _ _) (Filter.Eventually.of_forall hJ0)
      (Filter.Eventually.of_forall (Set.Icc_subset_Icc le_rfl (by linarith)))
  have hint := setIntegral_mono_on (μ := volume)
    ((hEic measurable_id (measurable_const (a := l)) M (2 * M)).const_mul l)
    (((hJint measurable_id M (2 * M)).add
      (hJint (measurable_id.add_const l) M (2 * M))).const_mul (6 * M))
    measurableSet_Icc hp
  change (∫ x in Set.Icc M (2 * M), l * E x l) ≤ ∫ x in Set.Icc M (2 * M), 6 * M * (J x + J (x + l)) at hint
  have hJi : IntegrableOn J (Set.Icc M (2 * M)) := hJint measurable_id _ _
  have hJsi : IntegrableOn (fun x => J (x + l)) (Set.Icc M (2 * M)) :=
    hJint (measurable_id.add_const l) _ _
  rw [integral_const_mul, integral_const_mul, integral_add hJi hJsi] at hint
  have hJswap : (∫ x in Set.Icc M (3 * M), J x) =
      ∫ θ in Set.Icc lo hi, ∫ x in Set.Icc M (3 * M), E x (θ * x) := by
    exact integral_integral_swap (Integrable.of_bound hJm₂.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p => hEbound p.1 (p.2 * p.1)))
  have hJV : (∫ x in Set.Icc M (3 * M), J x) ≤ (4 * h / M) * V := by
    rw [hJswap]
    apply le_trans (b := ∫ _θ in Set.Icc lo hi, V)
    · have hRi : IntegrableOn (fun θ => ∫ x in Set.Icc M (3 * M), E x (θ * x)) (Set.Icc lo hi) :=
        (Integrable.of_bound (μ := (volume.restrict (Set.Icc M (3 * M))).prod (volume.restrict (Set.Icc lo hi)))
          hJm₂.aestronglyMeasurable _
          (Filter.Eventually.of_forall fun p => hEbound p.1 (p.2 * p.1))).integral_prod_right
      exact setIntegral_mono_on hRi (integrableOn_const (by simp [Real.volume_Icc]))
        measurableSet_Icc hRel
    · rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlohi), smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ hlo) hV
  have hsmall := hint.trans (mul_le_mul_of_nonneg_left (add_le_add (hbase.trans hJV) (hshift.trans hJV))
    (by positivity : 0 ≤ 6 * M))
  apply (mul_le_mul_iff_right₀ hl).mp
  convert hsmall using 1
  dsimp [l]
  field_simp
  ring

/-- PP1993 page 48 display 24. An interval of additive windows is covered
by at most log Y over log two eligible dyadic pieces. -/
private theorem dyadic_window_integral {Y h V : ℝ} (hh : 2 ≤ h) (hY : 100 * h ≤ Y)
    (hV : 0 ≤ V) (f : ℝ → ℝ) (hfn : ∀ x, 0 ≤ f x)
    (hfI : ∀ a b : ℝ, IntegrableOn f (Set.Icc a b))
    (hblock : ∀ M : ℝ, 50 * h ≤ M → M ≤ Y / 2 → (∫ x in Set.Icc M (2 * M), f x) ≤ V) :
    (∫ x in Set.Icc (100 * h) Y, f x) ≤ (Real.log Y / Real.log 2) * V := by
  let S := 100 * h
  let K := ⌈Real.log (Y / S) / Real.log 2⌉₊
  let M (j : ℕ) := Y / (2 : ℝ) ^ (j + 1)
  let W (j : ℕ) := Set.Icc (M j) (2 * M j)
  have hS : 0 < S := by dsimp [S]; positivity
  have hYp : 0 < Y := hS.trans_le hY
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount : (K : ℝ) ≤ Real.log Y / Real.log 2 := by
    have hlogS : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) (by dsimp [S]; linarith)
    have h := Nat.ceil_lt_add_one (a := Real.log (Y / S) / Real.log 2)
      (div_nonneg (Real.log_nonneg ((le_div_iff₀ hS).mpr (by simpa using hY))) hlog2.le)
    rw [Real.log_div hYp.ne' hS.ne'] at h
    have h1 : (Real.log Y - Real.log S) / Real.log 2 + 1 ≤ Real.log Y / Real.log 2 := by
      apply (le_div_iff₀ hlog2).mpr
      calc
        _ = Real.log Y - Real.log S + Real.log 2 := by field_simp
        _ ≤ _ := by linarith
    simpa only [K, Real.log_div hYp.ne' hS.ne'] using h.le.trans h1
  have hrad (j : ℕ) : 2 * M j = Y / (2 : ℝ) ^ j := by dsimp [M]; rw [pow_succ]; ring
  have hMlow {j : ℕ} (hj : j ∈ range K) : 50 * h ≤ M j := by
    have h := (lt_div_iff₀ hlog2).mp (Nat.lt_ceil.mp (mem_range.mp hj))
    rw [← Real.log_pow] at h
    have hp := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h
    calc
      _ = S / 2 := by dsimp [S]; ring
      _ ≤ (Y / (2 : ℝ) ^ j) / 2 :=
        div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
          (by simpa only [mul_comm S] using ((lt_div_iff₀ hS).mp hp).le)) (by norm_num)
      _ = _ := by rw [← hrad]; ring
  have hMhi (j : ℕ) : M j ≤ Y / 2 := by
    dsimp [M]
    exact div_le_div_of_nonneg_left hYp.le (by norm_num) (by rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)])
  have hcover (x : ℝ) (hx : x ∈ Set.Ioc S Y) : ∃ j ∈ range K, x ∈ W j := by
    have hxp := hS.trans hx.1
    have hratio : 1 ≤ Y / x := (le_div_iff₀ hxp).mpr (by simpa using hx.2)
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
    have hratio' : Y / x < Y / S := div_lt_div_of_pos_left hYp hS hx.1
    have hjlog := Real.log_lt_log (by positivity) (hjlo.trans_lt hratio')
    rw [Real.log_pow] at hjlog
    refine ⟨j, mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ hlog2).mpr hjlog)), ?_⟩
    change M j ≤ x ∧ x ≤ 2 * M j
    rw [hrad]
    constructor
    · dsimp [M]
      apply (div_le_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ hxp).mp hjhi
      nlinarith only [h]
    · have h := (le_div_iff₀ hxp).mp hjlo
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h])
  have hpt : ∀ x : ℝ, (Set.Ioc S Y).indicator f x ≤ ∑ j ∈ range K, (W j).indicator f x := by
    intro x
    have hnon (j : ℕ) : 0 ≤ (W j).indicator f x := Set.indicator_nonneg (fun y _ => hfn y) _
    by_cases hx : x ∈ Set.Ioc S Y
    · obtain ⟨j, hj, hjW⟩ := hcover x hx
      rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem (f := f) hjW]
      exact single_le_sum (fun i _ => hnon i) hj
    · rw [Set.indicator_of_notMem hx]
      exact sum_nonneg (fun i _ => hnon i)
  have hi (j : ℕ) : Integrable ((W j).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (hfI _ _)
  have hi₀ : Integrable ((Set.Ioc S Y).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((hfI S Y).mono_set Set.Ioc_subset_Icc_self)
  rw [integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
  calc
    _ ≤ ∫ x, ∑ j ∈ range K, (W j).indicator f x :=
      integral_mono hi₀ (integrable_finsetSum _ fun j _ => hi j) hpt
    _ = ∑ j ∈ range K, ∫ x in W j, f x := by
      rw [integral_finsetSum _ (fun j _ => hi j)]
      exact sum_congr rfl fun j _ => integral_indicator measurableSet_Icc
    _ ≤ ∑ _j ∈ range K, V := sum_le_sum (fun j hj => hblock (M j) (hMlow hj) (hMhi j))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount hV

/-- PP1993 p. 48 display 25, the zero sum `∑_ρ M^(2β) Θ^2/(1 + Θ^2 γ^2)` over the zeros
`ρ = β + iγ` of `L(s, χ)` with `β ≥ 1/2` and `|γ| ≤ Y`, counted with multiplicity.
The weight is within a factor 2 of `min(Θ^2, 1/γ^2)` and stays right at `γ = 0`. -/
def zeroWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M Θ Y : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y,
    (analyticOrderNatAt χ.LFunction ρ : ℝ) * M ^ (2 * ρ.re) * (Θ ^ 2 / (1 + Θ ^ 2 * ρ.im ^ 2))

/-- Statement of the next LEAF, PP1993 p. 48 display 25, the conclusion: for a good χ,
display 22 at `x` and `x + Θx` inserted into display 24 and the mean value
`∫_M^(3M) x^(ρ + ρ') ≪ M^(1+β+β') / (1 + |γ - γ'|)` bound `∫_M^(3M) |∑_{x<n≤x+Θx}|^2` by
`M L^6` times the zero sum `zeroWeight` plus `qQ + 1`; the term `qQ` carries the zeros with
`β < 1/2`. QUESTION: the note does not transcribe display 25, which is stated with
`N(σ, 20M/(qQ), χ)` and `N(σ, K, χ)`; this zero sum is the line before it, from which
display 25 follows by partial summation in σ and a dyadic split in K at `20M/(qQ)`. -/
def StmtB13 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Qs Y ε →
    ¬ badChar N Y ε A χ → ∀ M Θ : ℝ,
    50 * ((q : ℝ) * Qs Y ε) ≤ M → M ≤ Y / 2 →
    (q : ℝ) * Qs Y ε / (64 * M) ≤ Θ → Θ ≤ 4 * ((q : ℝ) * Qs Y ε) / M →
    ∫ x in Set.Icc M (3 * M), ‖shortDelta χ x Θ‖ ^ 2 ≤
      C * M * Real.log N ^ 6 * (zeroWeight χ M Θ Y + (q : ℝ) * Qs Y ε + 1)

/-- PP1993 page 48 before display 25. The coefficient of a zero in the
relative window is bounded by the squared weight used in the density step. -/
private theorem relative_zero_coefficient {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖ ^ 2 ≤
      10 * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) := by
  have hρ : ρ ≠ 0 := by intro h; simp [h] at hρ0
  have hx : 0 < 1 + θ := by linarith
  have hsmall := LeanLab.Perelli1996.WindowZeroS142.window_zero_bound (1 + θ) θ hθ
    (by linarith) ρ hρ
  have hsmall' : ‖((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)‖ ≤ θ := by
    rw [show 1 + θ - θ = (1 : ℝ) by ring, Complex.ofReal_one, Complex.one_cpow,
      Real.one_rpow, max_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))] at hsmall
    simpa using hsmall
  let z := ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  have hnorm : ‖(((1 + θ : ℝ) : ℂ) ^ ρ)‖ ≤ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    calc
      _ ≤ (1 + θ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hρ1
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  have him : ‖z‖ * |ρ.im| ≤ 3 := by
    calc
      _ ≤ ‖z‖ * ‖ρ‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (norm_nonneg _)
      _ = ‖(((1 + θ : ℝ) : ℂ) ^ ρ - 1)‖ := by dsimp [z]; rw [norm_div]; field_simp
      _ ≤ ‖(((1 + θ : ℝ) : ℂ) ^ ρ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; linarith [hnorm]
  have ha := pow_le_pow_left₀ (norm_nonneg _) hsmall' 2
  have hb := pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (abs_nonneg _)) him 2
  rw [mul_pow, sq_abs] at hb
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  change ‖z‖ ^ 2 * (1 + θ ^ 2 * ρ.im ^ 2) ≤ 10 * θ ^ 2
  nlinarith only [ha, mul_le_mul_of_nonneg_left hb (sq_nonneg θ)]

set_option maxHeartbeats 800000 in
/-- PP1993 page 48 before display 25. The mean square of a finite family of
relative zero increments is controlled by the multiplicity weighted zero sum.
The unit height count is the only input about the family. -/
private theorem relative_zero_mean (Z : Finset ℂ) (m : ℂ → ℕ) {M θ Y B : ℝ}
    (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ Y)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (∫ x in Set.Icc M (3 * M), ‖∑ ρ ∈ Z, (m ρ : ℂ) *
          (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)‖ ^ 2) ≤
      3600 * M * B * (1 + Real.log (⌈2 * Y⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * M ^ (2 * ρ.re) * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) := by
  let b (ρ : ℂ) : ℂ := ((((1 + θ : ℝ) : ℂ) ^ ρ - 1) / ρ)
  let a (ρ : ℂ) : ℂ := (m ρ : ℂ) * b ρ
  let w (ρ : ℂ) : ℝ := ‖b ρ‖ * M ^ (ρ.re - 1)
  let K := ⌈2 * Y⌉₊
  let L := 1 + Real.log ((K : ℝ) + 1)
  let D (x : ℝ) := ‖∑ ρ ∈ Z, a ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2
  have hrow (ρ : ℂ) (hρ : ρ ∈ Z) :
      (∑ z ∈ Z, (m z : ℝ) / max 1 |ρ.im - z.im|) ≤ 4 * B * L := by
    simp_rw [abs_sub_comm ρ.im]
    refine LeanLab.PerelliPintz1992.Section6.zero_kernel_row_bound Z (fun z => (m z : ℝ)) Complex.im ρ.im B K
      (fun _ _ => Nat.cast_nonneg _) hB ?_ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ hρ).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hm := LeanLab.PerelliPintz1992.Section6.finite_zero_mean_square_bound Z a hM (fun ρ hρ => ⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2.1⟩)
  have hpow (ρ z : ℂ) : M ^ (ρ.re + z.re - 2) =
      M ^ (ρ.re - 1) * M ^ (z.re - 1) := by
    rw [← Real.rpow_add hM]
    congr 1
    ring
  have hmm (ρ z : ℂ) :
      ‖a ρ‖ * ‖a z‖ * M ^ (ρ.re + z.re - 2) =
        (m ρ : ℝ) * (m z : ℝ) * w ρ * w z := by
    simp only [a, w, norm_mul, Complex.norm_natCast, hpow]
    ring
  simp_rw [hmm] at hm
  have hschur := LeanLab.PerelliPintz1992.Section6.weighted_zero_pair_schur Z (fun z => (m z : ℝ)) w Complex.im (4 * B * L)
    (fun _ _ => Nat.cast_nonneg _) hrow
  change (1 / M) * (∫ x in M / 2..3 * M, D x) ≤ _ at hm
  have hD : (∫ x in M / 2..3 * M, D x) ≤
      M * (40 * B * L * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2) := by
    rw [one_div, ← div_eq_inv_mul] at hm
    have h := hm.trans (mul_le_mul_of_nonneg_left hschur (by norm_num))
    have h := (div_le_iff₀ hM).mp h
    convert h using 1
    ring
  have hDc : ContinuousOn D (Set.Icc (M / 2) (3 * M)) := by
    apply ContinuousOn.pow _ 2
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro ρ _
    refine ContinuousOn.const_mul ?_ _
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (by linarith [hx.1]))).continuousWithinAt
  have hDi : IntegrableOn D (Set.Icc (M / 2) (3 * M)) :=
    hDc.integrableOn_Icc
  have hpt (x : ℝ) (hx : x ∈ Set.Icc M (3 * M)) :
      ‖∑ ρ ∈ Z, (m ρ : ℂ) *
          (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)‖ ^ 2 = x ^ 2 * D x := by
    have hx0 : 0 < x := hM.trans_le hx.1
    have he (ρ : ℂ) : (m ρ : ℂ) * (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ) =
        (x : ℂ) * (a ρ * (x : ℂ) ^ (ρ - 1)) := by
      have hpow : (x : ℂ) ^ ρ = (x : ℂ) ^ (ρ - 1) * (x : ℂ) := by
        nth_rw 1 [show ρ = (ρ - 1) + 1 by ring]
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'), Complex.cpow_one]
      rw [show x + θ * x = x * (1 + θ) by ring, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hx0.le (by linarith), hpow]
      unfold a b
      ring
    simp_rw [he, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
      mul_pow, D]
  have hI : (∫ x in Set.Icc M (3 * M), x ^ 2 * D x) ≤
      (3 * M) ^ 2 * (∫ x in M / 2..3 * M, D x) := by
    have hb : (∫ x in Set.Icc M (3 * M), D x) ≤ ∫ x in M / 2..3 * M, D x := by
      rw [intervalIntegral.integral_of_le (by linarith : M / 2 ≤ 3 * M),
        ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set hDi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith) le_rfl))
    have hmono := setIntegral_mono_on (μ := volume)
      ((continuous_pow 2 |>.continuousOn.mul hDc).integrableOn_Icc.mono_set
        (Set.Icc_subset_Icc (by linarith : M / 2 ≤ M) le_rfl))
      ((hDi.mono_set (Set.Icc_subset_Icc (by linarith : M / 2 ≤ M) le_rfl)).const_mul ((3 * M) ^ 2))
      measurableSet_Icc (fun x (hx : x ∈ Set.Icc M (3 * M)) =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2) (sq_nonneg _))
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hW : M ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2 ≤
      10 * ∑ ρ ∈ Z, (m ρ : ℝ) * M ^ (2 * ρ.re) * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun ρ hρ => ?_
    have hp : M ^ 2 * (M ^ (ρ.re - 1)) ^ 2 = M ^ (2 * ρ.re) := by
      rw [← Real.rpow_natCast (M ^ (ρ.re - 1)) 2, ← Real.rpow_mul hM.le,
        ← Real.rpow_two, ← Real.rpow_add hM]
      congr 1
      push_cast
      ring
    calc
      _ =  M ^ 2 * (M ^ (ρ.re - 1)) ^ 2 * (m ρ : ℝ) * ‖b ρ‖ ^ 2 := by dsimp [w]; ring
      _ ≤ _ := by
        rw [hp]
        have hb : ‖b ρ‖ ^ 2 ≤ 10 * (θ ^ 2 / (1 + θ ^ 2 * ρ.im ^ 2)) :=
          relative_zero_coefficient hθ hθ1 (hZ ρ hρ).1 (hZ ρ hρ).2.1
        have hmb := mul_le_mul_of_nonneg_left hb
          (show 0 ≤ M ^ (2 * ρ.re) * (m ρ : ℝ) by positivity)
        nlinarith only [hmb]
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  refine hI.trans ((mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans ?_)
  have hL : 0 ≤ L := by
    have hlog := Real.log_nonneg (show 1 ≤ (K : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) K])
    dsimp [L]
    linarith
  calc
    _ = 360 * M * B * L * (M ^ 2 * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hW (show 0 ≤ 360 * M * B * L by positivity) using 1
      dsimp [L]
      ring

/-- PP1993 page 48 display 22. Reflection of a strip zero and conjugation
show that a good character has no strip zero near the origin. -/
private theorem good_zero_away {N Y ε A : ℝ} {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hgood : ¬ badChar N Y ε A χ)
    (hrect : 1 / Real.log Y ≤ rectWidth ε A N) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (ht : |ρ.im| ≤ Y) :
    1 / Real.log Y ≤ ‖ρ‖ := by
  by_contra! h
  let z := 1 - (starRingEnd ℂ) ρ
  have hzr : z.re = 1 - ρ.re := by simp [z]
  have hzi : z.im = ρ.im := by simp [z]
  have hzc : (starRingEnd ℂ) z = 1 - ρ := by simp [z]
  have hzne : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hzr
    linarith
  have hzeros := LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hρ hre0 hre1
  have hconj := LeanLab.HelfgottMajor.ZeroCount1623.LFunction_inv_conj χ hzne
  rw [hzc, hzeros] at hconj
  have hz : χ.LFunction z = 0 := by
    apply (starRingEnd ℂ).injective
    simpa using hconj.symm
  refine hgood ⟨z, hz, ?_, ?_, ?_⟩
  · rw [hzr]
    have he : ρ.re ≤ ‖ρ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith
  · rw [hzr]; linarith
  · rwa [hzi]

/-- PP1993 page 48 before display 25. The two real endpoints differ by less
than one from their floor difference. The error in passing from the two
explicit formulas to a single relative window is therefore bounded. -/
private theorem short_delta_explicit (hEF : ExplicitFormulaHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (x θ : ℝ), 2 ≤ Y → (q : ℝ) ≤ Y → 4 ≤ x → 0 ≤ θ → x + θ * x ≤ 2 * Y →
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 / Real.log Y ≤ ‖ρ‖) →
      ‖shortDelta χ x θ +
        ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)‖ ≤ C * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hE⟩ := hEF
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  refine ⟨2 * C + (l ^ 2)⁻¹, by positivity, ?_⟩
  intro Y q inst χ x θ hY hq hx hθ hmid hz
  let y := x + θ * x
  let d := deltaChi χ
  let A (u : ℝ) := ∑ n ∈ kRange 0 u, (Λ n : ℂ) * χ n
  let Z (u : ℝ) := ∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (u : ℂ) ^ ρ / ρ
  have hxy : x ≤ y := by dsimp [y]; nlinarith [mul_nonneg hθ (show 0 ≤ x by linarith)]
  have hy : 4 ≤ y := hx.trans hxy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hA (u : ℝ) (hu : 0 ≤ u) :
      kRange 0 u = Finset.Ioc 0 ⌊u⌋₊ := by rw [Split398aMajorLeaves.kRange_eq_floor_Ioc (by norm_num) hu, Nat.floor_zero, zero_add]
  have hAadd : A y - A x = ∑ n ∈ kRange x (θ * x), (Λ n : ℂ) * χ n := by
    dsimp [A]
    rw [hA _ hx0, hA _ hy0, Split398aMajorLeaves.kRange_eq_floor_Ioc hx0 (by positivity)]
    have hsum := sum_Ioc_consecutive (fun n : ℕ => (Λ n : ℂ) * χ n)
      (Nat.zero_le ⌊x⌋₊) (Nat.floor_mono hxy)
    exact sub_eq_of_eq_add (by simpa only [y, add_comm] using hsum.symm)
  have hcount : ((kRange x (θ * x)).card : ℝ) = (⌊y⌋₊ : ℝ) - ⌊x⌋₊ := by
    rw [Split398aMajorLeaves.kRange_eq_floor_Ioc hx0 (by positivity), Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hxy)]
  have hδ : ‖d‖ ≤ 1 := by dsimp [d, deltaChi]; split_ifs <;> simp
  have hfloor : |y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊)| ≤ 1 := by
    have h1 := Nat.floor_le hy0
    have h2 := Nat.floor_le hx0
    have h3 := Nat.lt_floor_add_one y
    have h4 := Nat.lt_floor_add_one x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS : shortDelta χ x θ = (A y - d * (y : ℂ)) -
      (A x - d * (x : ℂ)) + d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ) := by
    unfold shortDelta
    rw [sum_sub_distrib, ← hAadd, sum_const, nsmul_eq_mul]
    have hcountC : ((kRange x (θ * x)).card : ℂ) = (⌊y⌋₊ : ℂ) - ⌊x⌋₊ := by exact_mod_cast hcount
    rw [hcountC]
    push_cast
    dsimp [d]
    ring
  have hfinite : (zeroSet χ 0 Y).Finite := by
    have hZ := LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y
    exact hZ.subset (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  have hZadd : (∑ᶠ ρ ∈ zeroSet χ 0 Y, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      (((((x + θ * x : ℝ) : ℂ) ^ ρ) - (x : ℂ) ^ ρ) / ρ)) = Z y - Z x := by
    dsimp [Z]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfinite, finsum_mem_eq_finite_toFinset_sum _ hfinite,
      finsum_mem_eq_finite_toFinset_sum _ hfinite, ← sum_sub_distrib]
    exact sum_congr rfl fun ρ _ => by dsimp [y]; ring
  have hE1 := hE Y q χ x hY hq hx (hxy.trans hmid) hz
  have hE2 := hE Y q χ y hY hq hy hmid hz
  have hlog : l ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hone : (1 : ℝ) ≤ (l ^ 2)⁻¹ * Real.log Y ^ 2 := by
    calc (1 : ℝ) = (l ^ 2)⁻¹ * l ^ 2 := (inv_mul_cancel₀ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlog 2) (by positivity)
  rw [hS, hZadd, show (A y - d * (y : ℂ) - (A x - d * (x : ℂ)) +
      d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ)) + (Z y - Z x) =
    ((A y - d * (y : ℂ) + Z y) - (A x - d * (x : ℂ) + Z x)) +
      d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ) by ring]
  have hErr : ‖d * ((y - x - ((⌊y⌋₊ : ℝ) - ⌊x⌋₊) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hδ hfloor (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hDiff : ‖(A y - d * (y : ℂ) + Z y) - (A x - d * (x : ℂ) + Z x)‖ ≤
      C * Real.log Y ^ 2 + C * Real.log Y ^ 2 :=
    (norm_sub_le _ _).trans (add_le_add hE2 hE1)
  exact (norm_add_le _ _).trans ((add_le_add hDiff hErr).trans (by linarith))

/-- PP1993 page 48 before display 25. The Jensen count on the right half
of the strip and reflection give a uniform unit height bound on the full
strip with multiplicities. -/
private theorem full_strip_unit_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Y : ℝ) (q : ℕ) [NeZero q],
      Real.exp 1 ≤ N → Y ≤ N → (q : ℝ) ≤ N →
      ∀ (χ : DirichletCharacter ℂ q) (τ : ℝ) (S : Finset ℂ),
        (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ Y ∧ |ρ.im - τ| ≤ 1 / 2) →
        (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ C * Real.log N := by
  let Z := LeanLab.PNTPort.DirichletZF.Z
  have hZ : 0 < Z := LeanLab.PNTPort.DirichletZF.Z_pos
  let C := (|Real.log (864 * Z)| + 3) / Real.log (7 / 6)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * C, by positivity, ?_⟩
  intro N Y q inst hN hYN hqN χ τ S hS
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hNp).mpr hN
  have hN1 : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases he : S = ∅
  · rw [he, sum_empty]
    positivity
  obtain ⟨ρ, hρ⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hτ : |τ| ≤ N + 1 := by
    have h := hS ρ hρ
    have h1 : |τ - ρ.im| ≤ 1 / 2 := by rw [abs_sub_comm]; exact h.2.2.2.2
    apply abs_le.mpr
    have h2 := abs_le.mp h1
    have h3 := abs_le.mp h.2.2.2.1
    constructor <;> linarith
  have hlog :
      Real.log (24 * Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) ≤ C * Real.log N := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hl : Real.log (24 * Z * q * (|τ| + 4) ^ 2) ≤
        Real.log (864 * Z) + 3 * Real.log N := by
      calc
        _ ≤ Real.log ((864 * Z) * N ^ 3) := by
          apply Real.log_le_log (by positivity)
          calc
            _ ≤ 24 * Z * N * (6 * N) ^ 2 := by
              gcongr
              linarith
            _ = _ := by ring
        _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hCl : Real.log (864 * Z) + 3 * Real.log N ≤ (|Real.log (864 * Z)| + 3) * Real.log N := by
      nlinarith [le_abs_self (Real.log (864 * Z)),
        mul_nonneg (abs_nonneg (Real.log (864 * Z))) (show 0 ≤ Real.log N - 1 by linarith)]
    exact (div_le_div_of_nonneg_right (hl.trans hCl) (by positivity)).trans_eq (by dsimp [C]; ring)
  let p : ℂ → Prop := fun z => 1 / 2 ≤ z.re
  let R := S.filter p
  let L := S.filter (fun z => ¬ p z)
  let e : ℂ ↪ ℂ := ⟨fun z => 1 - z, by intro a b hab; exact sub_right_inj.mp hab⟩
  have hR : (∑ z ∈ R, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ C * Real.log N := by
    refine (LeanLab.Perelli1996.Decomp582a.zero_order_window_bound q χ τ R ?_).trans hlog
    intro z hz
    obtain ⟨hzS, hzre⟩ := mem_filter.mp hz
    exact ⟨(hS z hzS).1, hzre, (hS z hzS).2.2.1, (hS z hzS).2.2.2.2⟩
  have hL : (∑ z ∈ L, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ C * Real.log N := by
    have hcount := LeanLab.Perelli1996.Decomp582a.zero_order_window_bound q χ⁻¹ (-τ) (L.map e) (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      obtain ⟨hwS, hwlow⟩ := mem_filter.mp hw
      obtain ⟨hzero, hre0, hre1, _, him⟩ := hS w hwS
      have hre : w.re < 1 / 2 := lt_of_not_ge hwlow
      change (χ⁻¹).LFunction (1 - w) = 0 ∧ _ ∧ _ ∧ _
      refine ⟨LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hzero hre0 hre1, ?_, ?_, ?_⟩
      · change 1 / 2 ≤ (1 - w).re
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      · change (1 - w).re < 1
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      · change |(1 - w).im - -τ| ≤ 1 / 2
        simp only [Complex.sub_im, Complex.one_im, zero_sub]
        convert him using 1
        rw [show -w.im - -τ = -(w.im - τ) by ring, abs_neg])
    have heq : (∑ z ∈ L.map e, (analyticOrderNatAt (χ⁻¹).LFunction z : ℝ)) =
        ∑ z ∈ L, (analyticOrderNatAt χ.LFunction z : ℝ) := by
      rw [sum_map]
      refine sum_congr rfl fun z hz => ?_
      have hzS := (mem_filter.mp hz).1
      have h := hS z hzS
      exact_mod_cast LeanLab.BhowmikGrimmelt2026.character_mult_reflection508 χ h.2.1 h.2.2.1
    rw [heq, abs_neg] at hcount
    exact hcount.trans hlog
  rw [← sum_filter_add_sum_filter_not S p]
  exact (add_le_add hR hL).trans_eq (by ring)

/-! ### The density estimate and the good character moment

The proofs of the intermediate bounds follow task804. They are local to this module
because the exact twin in MinorB14_804 imports Split398aMinor.
-/

/-- PP1993 page 48 display 26. The density power at the critical height
gives a logarithmic saving on the narrower lab good rectangle. -/
private theorem critical_height_power {ε A N Y σ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1 / 3) (hA : 0 < A) (hN : Real.exp 1 ≤ N)
    (hY : N ^ (7 / 12 + ε) ≤ Y) (hσ : 1 / 2 ≤ σ)
    (hgood : σ ≤ 1 - rectWidth ε A N) :
    Y ^ (2 * σ - 1) * (Y / Qs Y ε) ^ ((12 / 5 + ε / 4) * (1 - σ)) ≤
      4 * Y * Real.log N ^ (-(2 * A + 35)) := by
  let L := Real.log N
  let d := 12 / 5 + ε / 4
  let t := 1 / 6 + ε / 2
  let v := d * (1 - σ)
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hN
  have hLp : 0 < L := by linarith
  have hll : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hB : 0 < Bs ε A := by unfold Bs; positivity
  have hrect : 0 ≤ rectWidth ε A N := by unfold rectWidth; positivity
  have hs1 : σ ≤ 1 := by linarith
  have hv : 0 ≤ v := by dsimp [v, d]; positivity
  have hv2 : v ≤ 2 := by
    dsimp [v, d]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 3 - ε by linarith)
      (show 0 ≤ 1 - σ by linarith), mul_nonneg hε.le (show 0 ≤ σ - 1 / 2 by linarith)]
  have hYp : 0 < Y := (Real.rpow_pos_of_pos hNp _).trans_le hY
  have hly : (7 / 12 : ℝ) * L ≤ Real.log Y := by
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hY
    rw [Real.log_rpow hNp] at hl
    dsimp [L]
    nlinarith [mul_nonneg hε.le (show 0 ≤ Real.log N from hLp.le)]
  have hQ : Qs Y ε = Y ^ t / 2 := by
    rw [Qs, Real.sqrt_eq_rpow, Split398aMinor.Hs, ← Real.rpow_mul hYp.le]
    congr 2
    dsimp [t]
    ring
  have hratio : Y / Qs Y ε = 2 * Y ^ (1 - t) := by
    rw [hQ, Real.rpow_sub hYp, Real.rpow_one]
    ring
  have hd : 9 / 10 * ε ≤ 2 - d * (1 - t) := by
    dsimp [d, t]
    nlinarith [sq_nonneg ε]
  have hwidth : 3 * (2 * A + 25) * Real.log L ≤ ε * (1 - σ) * L := by
    have hw : rectWidth ε A N ≤ 1 - σ := by linarith
    have hp := mul_le_mul_of_nonneg_right hw (mul_nonneg hε.le hLp.le)
    convert hp using 1
    · unfold rectWidth Bs
      dsimp [L]
      field_simp [hε.ne', show Real.log N ≠ 0 from hLp.ne']
    · ring
  have ht : (2 * A + 35) * Real.log L ≤
      (2 - d * (1 - t)) * (1 - σ) * Real.log Y := by
    have hy0 : 0 ≤ Real.log Y := (by positivity : 0 ≤ (7 / 12 : ℝ) * L).trans hly
    calc
      _ ≤ (9 / 10 * (7 / 12) * (3 * (2 * A + 25))) * Real.log L :=
        mul_le_mul_of_nonneg_right (by linarith) hll
      _ ≤ (9 / 10 * (7 / 12)) * (ε * (1 - σ) * L) := by
        nlinarith only [hwidth]
      _ = (9 / 10 * ε) * (1 - σ) * ((7 / 12) * L) := by ring
      _ ≤ (9 / 10 * ε) * (1 - σ) * Real.log Y := by
        exact mul_le_mul_of_nonneg_left hly
          (mul_nonneg (by positivity) (by linarith))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (by linarith)) hy0
  have hex : 2 * σ - 1 + (1 - t) * v =
      1 - (2 - d * (1 - t)) * (1 - σ) := by dsimp [v]; ring
  have hp : Y ^ (-((2 - d * (1 - t)) * (1 - σ))) ≤
      L ^ (-(2 * A + 35)) := by
    rw [Real.rpow_def_of_pos hYp, Real.rpow_def_of_pos hLp]
    exact Real.exp_le_exp.mpr (by linarith)
  have htwo : (2 : ℝ) ^ v ≤ 4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hv2).trans_eq (by norm_num)
  change Y ^ (2 * σ - 1) * (Y / Qs Y ε) ^ v ≤ 4 * Y * L ^ (-(2 * A + 35))
  rw [hratio, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hYp.le _),
    ← Real.rpow_mul hYp.le]
  calc
    _ = (2 : ℝ) ^ v * Y ^ (2 * σ - 1 + (1 - t) * v) := by
      rw [Real.rpow_add hYp]
      ring
    _ = (2 : ℝ) ^ v * Y * Y ^ (-((2 - d * (1 - t)) * (1 - σ))) := by
      rw [hex, sub_eq_add_neg, Real.rpow_add hYp, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right htwo hYp.le) hp
      (Real.rpow_nonneg hYp.le _) (by positivity)

/-- PP1993 page 48 displays 25 and 26. The dyadic height loss from the
density bound is smaller than the reciprocal squared height saving. -/
private theorem dyadic_height_decay {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 3)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (j : ℕ) :
    (2 : ℝ) ^ ((j : ℝ) * ((12 / 5 + ε / 4) * (1 - σ) - 2)) ≤
      (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hmul : (12 / 5 + ε / 4) * (1 - σ) ≤ (3 / 2 : ℝ) := by
    have hd : (12 / 5 + ε / 4 : ℝ) ≤ 3 := by linarith
    calc
      _ ≤ 3 * (1 - σ) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ _ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg j)]

/-- PP1993 page 48 display 25. A dyadic height index bounds the smooth
reciprocal squared weight by the corresponding geometric weight. -/
private theorem height_index_weight {T Y γ : ℝ} (hT : 0 < T)
    {J : ℕ} (hJ : Y ≤ T * (2 : ℝ) ^ J) (hγ : |γ| ≤ Y) :
    ∃ j ≤ J, |γ| ≤ min Y (T * (2 : ℝ) ^ j) ∧
      1 / (1 + (γ / T) ^ 2) ≤ 4 / (2 : ℝ) ^ (2 * j) := by
  let p := fun j : ℕ => |γ| ≤ T * (2 : ℝ) ^ j
  have hp : ∃ j : ℕ, p j := ⟨J, hγ.trans hJ⟩
  let j := Nat.find hp
  have hj := Nat.find_spec hp
  refine ⟨j, Nat.find_min' hp (hγ.trans hJ), le_min hγ hj, ?_⟩
  rcases Nat.eq_zero_or_pos j with hzero | hpos
  · rw [hzero]
    simp only [mul_zero, pow_zero, div_one]
    exact (one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_right (sq_nonneg (γ / T)))).trans (by norm_num)
  · have hprev : T * (2 : ℝ) ^ (j - 1) < |γ| :=
      lt_of_not_ge (Nat.find_min hp (Nat.sub_lt hpos one_pos))
    have hpow : (2 : ℝ) ^ (j - 1) ≤ |γ| / T :=
      (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using hprev.le)
    have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      nth_rw 1 [show j = (j - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    -- Write the dyadic square directly to avoid a real exponent coercion.
    have hpow2 : (2 : ℝ) ^ (2 * j) ≤ 4 * (1 + (γ / T) ^ 2) := by
      rw [Nat.mul_comm, pow_mul, h2, mul_pow, ← sq_abs (γ / T), abs_div, abs_of_pos hT]
      have hh := pow_le_pow_left₀ (by positivity) hpow 2
      nlinarith
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hpow2)

set_option maxHeartbeats 2000000 in
/-- PP1993 page 48 display 26. The density count implies the uniform
good character bound for the common smooth weight. CONDITIONAL ON the
density estimate in page 47 display 18. -/
private theorem good_character_zero_density (hD : DensityHyp) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
            (Y ^ (2 * ρ.re - 1) / (1 + (((q : ℝ) * Qs Y ε) * ρ.im / Y) ^ 2))) ≤
        K * Y * Real.log N ^ (-(2 * A + 10)) := by
  intro ε A hε hε' hA
  obtain ⟨C, hC, hCount⟩ := hD (ε / 4) (by positivity)
  obtain ⟨N0, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).eventually_ge_atTop 64)
  let B := 16 * 2 ^ 14 * Real.exp 2 * C
  refine ⟨48 * B, max N0 (Real.exp 1), ?_⟩
  intro N Y hN hYlo hYN q inst hqQ
  have hNexp := (le_max_right N0 (Real.exp 1)).trans hN
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hNexp
  have hN1 : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  let L := Real.log N
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hNexp
  have hLp : 0 < L := by linarith
  have hY64 : 64 ≤ Y := (hn N ((le_max_left N0 _).trans hN)).trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (show (7 / 12 : ℝ) ≤ 7 / 12 + ε by linarith)).trans hYlo)
  have hYp : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hLY := Real.log_le_log hYp hYN
  let Q := Qs Y ε
  let h := (q : ℝ) * Q
  let T := Y / h
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hQpos : 0 < Q := by dsimp [Q, Qs, Split398aMinor.Hs]; positivity
  have hQ1 : 1 ≤ Q := by
    have hs := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hY64 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h4 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4] at hs
    have hs' := Real.sqrt_le_sqrt (hs.trans
      (Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 3 : ℝ) ≤ 1 / 3 + ε by linarith)))
    rw [show Real.sqrt 4 = 2 by norm_num] at hs'
    dsimp [Q, Qs, Split398aMinor.Hs]
    linarith
  have hh1 : 1 ≤ h := one_le_mul_of_one_le_of_one_le hq1 hQ1
  have hhp : 0 < h := by linarith
  have hQ2 : Q ^ 2 ≤ Y / 4 := by
    dsimp [Q, Qs, Split398aMinor.Hs]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
    exact div_le_div_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hY1
      (show 1 / 3 + ε ≤ (1 : ℝ) by linarith)).trans_eq (Real.rpow_one _)) (by norm_num)
  have hhY : h ≤ Y / 4 := (mul_le_mul_of_nonneg_right hqQ hQpos.le).trans
    ((by ring : Q * Q = Q ^ 2).le.trans hQ2)
  have hT2 : 2 ≤ T := (le_div_iff₀ hhp).mpr (by linarith)
  have hTp : 0 < T := by linarith
  have hqY : (q : ℝ) ≤ Y := by
    have hp : (q : ℝ) ≤ h := by dsimp [h]; exact le_mul_of_one_le_right hq0.le hQ1
    linarith
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Y / T) (by norm_num : (1 : ℝ) < 2)
  have hJ' : Y ≤ T * (2 : ℝ) ^ J := by
    simpa only [mul_comm] using ((div_le_iff₀ hTp).mp hJ.le)
  let d := 12 / 5 + ε / 4
  let κ := fun j : ℕ => min Y (T * (2 : ℝ) ^ j)
  let σ := fun i : ℕ => 1 / 2 + (i : ℝ) / L
  let I := (range (⌈L⌉₊ + 1)).filter (fun i => σ i ≤ 1 - rectWidth ε A N)
  let H := range (J + 1)
  let Z₀ (χ : DirichletCharacter ℂ q) : (zeroSet χ (1 / 2) Y).Finite :=
    (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y).subset
      (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  let S (χ : DirichletCharacter ℂ q) :=
    if badChar N Y ε A χ then ∅ else (Z₀ χ).toFinset
  let F (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℝ := analyticOrderNatAt χ.LFunction ρ
  let P (i j : ℕ) (ρ : ℂ) := σ i ≤ ρ.re ∧ |ρ.im| ≤ κ j
  let U (i j : ℕ) := Real.exp 2 * Y ^ (2 * σ i - 1) * (4 / (2 : ℝ) ^ (2 * j))
  have hs (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      ¬ badChar N Y ε A χ ∧ ρ ∈ zeroSet χ (1 / 2) Y := by
    by_cases hc : ¬ badChar N Y ε A χ
    · exact ⟨hc, (Z₀ χ).mem_toFinset.mp (by simpa [S, hc] using hρ)⟩
    · have hc' : badChar N Y ε A χ := not_not.mp hc
      simp [S, hc'] at hρ
  have hσ₀ (i : ℕ) : 1 / 2 ≤ σ i := by
    dsimp [σ]
    exact le_add_of_nonneg_right (by positivity)
  have hrect : 0 ≤ rectWidth ε A N := by
    unfold rectWidth Bs
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hL1)) hLp.le
  have hκ (j : ℕ) : 2 ≤ κ j := le_min (by linarith)
    (hT2.trans (le_mul_of_one_le_right hTp.le (one_le_pow₀ (by norm_num))))
  have hpoint (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ S χ) :
      F χ ρ * (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2)) ≤
        ∑ i ∈ I, ∑ j ∈ H, if P i j ρ then F χ ρ * U i j else 0 := by
    obtain ⟨hgood, hzero⟩ := hs χ ρ hρ
    obtain ⟨hz, hβ, _, hβ1, hγ⟩ := hzero
    have hβg : ρ.re < 1 - rectWidth ε A N := by
      exact lt_of_not_ge (fun hh => hgood ⟨ρ, hz, hh, hβ1, hγ⟩)
    let i := ⌊(ρ.re - 1 / 2) * L⌋₊
    have hi1 : σ i ≤ ρ.re := by
      dsimp [σ]
      have hf := Nat.floor_le (show 0 ≤ (ρ.re - 1 / 2) * L by nlinarith)
      have he := (div_le_iff₀ hLp).mpr (show (i : ℝ) ≤ (ρ.re - 1 / 2) * L from hf)
      linarith
    have hi2 : ρ.re ≤ σ i + 1 / L := by
      have hf := Nat.lt_floor_add_one ((ρ.re - 1 / 2) * L)
      have he := (le_div_iff₀ hLp).mpr (show (ρ.re - 1 / 2) * L ≤ (i : ℝ) + 1 from hf.le)
      dsimp [σ]
      rw [add_div] at he
      linarith
    have hi : i ∈ I := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hi1.trans hβg.le⟩
      have hiL : (i : ℝ) ≤ L := by
        have hf := Nat.floor_le (show 0 ≤ (ρ.re - 1 / 2) * L by nlinarith)
        have hh := mul_le_mul_of_nonneg_right (show ρ.re - 1 / 2 ≤ 1 by linarith) hLp.le
        linarith
      have hj : i ≤ ⌈L⌉₊ := by exact_mod_cast hiL.trans (Nat.le_ceil L)
      omega
    obtain ⟨j, hj, hjρ, hjw⟩ := height_index_weight hTp hJ' hγ
    have hjH : j ∈ H := mem_range.mpr (by omega)
    have hPow : Y ^ (2 * ρ.re - 1) ≤ Real.exp 2 * Y ^ (2 * σ i - 1) := by
      have he : (2 * (ρ.re - σ i)) * Real.log Y ≤ 2 := by
        calc
          _ ≤ (2 * (ρ.re - σ i)) * L :=
            mul_le_mul_of_nonneg_left hLY (by linarith)
          _ ≤ _ := by
            have hh := (le_div_iff₀ hLp).mp (show ρ.re - σ i ≤ 1 / L by linarith)
            nlinarith
      have ht : Y ^ (2 * (ρ.re - σ i)) ≤ Real.exp 2 := by
        rw [Real.rpow_def_of_pos hYp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        _ = Y ^ (2 * (ρ.re - σ i)) * Y ^ (2 * σ i - 1) := by
          rw [← Real.rpow_add hYp]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
    have hw' : 1 / (1 + (h * ρ.im / Y) ^ 2) ≤ 4 / (2 : ℝ) ^ (2 * j) := by
      have hratio : ρ.im / T = h * ρ.im / Y := by dsimp [T]; field_simp
      rwa [hratio] at hjw
    have hsingle : F χ ρ * (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2)) ≤ F χ ρ * U i j := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hPow hw' (by positivity) (by positivity)) (by dsimp [F]; positivity)
    have hPP : P i j ρ := ⟨hi1, hjρ⟩
    let f (l k : ℕ) : ℝ := if P l k ρ then F χ ρ * U l k else 0
    have hf (l k : ℕ) : 0 ≤ f l k := by
      dsimp [f]
      split_ifs
      · dsimp [F, U]
        positivity
      · exact le_rfl
    refine hsingle.trans ?_
    calc
      _ = f i j := (ite_eq_left hPP).symm
      _ ≤ (∑ k ∈ H, f i k) := single_le_sum (fun k _ => hf i k) hjH
      _ ≤ (∑ l ∈ I, ∑ k ∈ H, f l k) :=
        single_le_sum (fun l _ => sum_nonneg (fun k _ => hf l k)) hi
  let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
  have hsum1 :
      (∑ χ ∈ G, ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, F χ ρ *
        (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2))) ≤
      ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S χ,
        ∑ i ∈ I, ∑ j ∈ H, if P i j ρ then F χ ρ * U i j else 0 := by
    dsimp only [G]
    rw [sum_filter]
    refine sum_le_sum fun χ _ => ?_
    by_cases hc : badChar N Y ε A χ
    · simp [S, hc]
    · rw [ite_eq_left hc, finsum_mem_eq_finite_toFinset_sum _ (Z₀ χ)]
      have hS : S χ = (Z₀ χ).toFinset := by dsimp [S]; rw [ite_eq_right hc]
      rw [← hS]
      exact sum_le_sum (hpoint χ)
  have hsum2 :
      (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ S χ,
        ∑ i ∈ I, ∑ j ∈ H, if P i j ρ then F χ ρ * U i j else 0) =
      ∑ i ∈ I, ∑ j ∈ H, U i j *
        ∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (S χ).filter (P i j), F χ ρ := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ i ∈ I, ∑ j ∈ H,
          ∑ ρ ∈ S χ, if P i j ρ then F χ ρ * U i j else 0 := by
        apply sum_congr rfl
        intro χ _
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = ∑ i ∈ I, ∑ j ∈ H, ∑ χ : DirichletCharacter ℂ q,
          ∑ ρ ∈ S χ, if P i j ρ then F χ ρ * U i j else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [mul_sum, sum_filter]
        refine sum_congr rfl fun χ _ => sum_congr rfl fun ρ _ => ?_
        split_ifs <;> simp [mul_comm]
  have hcolumn (i : ℕ) (hi : i ∈ I) (j : ℕ) :
      U i j * (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ (S χ).filter (P i j), F χ ρ) ≤
        B * Y * L ^ (-(2 * A + 21)) * (3 / 4 : ℝ) ^ j := by
    have hi' : σ i ≤ 1 - rectWidth ε A N := (mem_filter.mp hi).2
    have hi1 : σ i ≤ 1 := by linarith
    let e := d * (1 - σ i)
    have he : 0 ≤ e := by dsimp [e, d]; positivity
    have hcap := hCount q (κ j) (σ i) (hκ j) (hσ₀ i) hi1 (fun χ => (S χ).filter (P i j)) (by
      intro χ ρ hρ
      obtain ⟨hρS, hp⟩ := mem_filter.mp hρ
      have hz := (hs χ ρ hρS).2
      exact ⟨hz.1, hp.1, hz.2.2.2.1, hp.2⟩)
    have hqκ : (q : ℝ) * κ j ≤ (Y / Q) * (2 : ℝ) ^ j := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hq0.le).trans_eq ?_
      dsimp [T, h]; field_simp
    have hlog : Real.log ((q : ℝ) * κ j) ≤ 2 * L := by
      have ht : 0 < (q : ℝ) * κ j := mul_pos hq0 (by linarith [hκ j])
      have hv : (q : ℝ) * κ j ≤ N * N :=
        mul_le_mul (hqY.trans hYN) ((min_le_left _ _).trans hYN) (by linarith [hκ j]) hNp.le
      exact (Real.log_le_log ht hv).trans_eq (by rw [Real.log_mul hNp.ne' hNp.ne']; dsimp [L]; ring)
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * κ j) := Real.log_nonneg (by
      nlinarith [mul_le_mul hq1 (hκ j) (by norm_num : (0 : ℝ) ≤ 2) hq0.le])
    have hpower : ((q : ℝ) * κ j) ^ e ≤ (Y / Q) ^ e * ((2 : ℝ) ^ j) ^ e := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity [show 0 < κ j by linarith [hκ j]]) hqκ he
    have hdecay : ((2 : ℝ) ^ j) ^ e / (2 : ℝ) ^ (2 * j) ≤ (3 / 4 : ℝ) ^ j := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_sub (by norm_num)]
      push_cast
      have hEq : (j : ℝ) * e - 2 * j = (j : ℝ) * (e - 2) := by ring
      rw [hEq]
      refine (dyadic_height_decay hε hε' (hσ₀ i) hi1 j).trans ?_
      have hc : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
        exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [show -(j : ℝ) / 2 = (-(1 / 2) : ℝ) * j by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hc _
    have hcrit := critical_height_power hε hε' hA hNexp hYlo (hσ₀ i) hi'
    have hcrit' : Y ^ (2 * σ i - 1) * (Y / Q) ^ e ≤
        4 * Y * L ^ (-(2 * A + 35)) := hcrit
    have hl14 : L ^ 14 * L ^ (-(2 * A + 35)) = L ^ (-(2 * A + 21)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      push_cast
      congr 1
      ring
    have hU0 : 0 ≤ U i j := by dsimp [U]; positivity
    calc
      _ ≤ U i j * (C * ((q : ℝ) * κ j) ^ e * Real.log ((q : ℝ) * κ j) ^ 14) :=
        mul_le_mul_of_nonneg_left hcap hU0
      _ ≤ U i j * (C * ((Y / Q) ^ e * ((2 : ℝ) ^ j) ^ e) * (2 * L) ^ 14) := by
        gcongr
      _ = 4 * Real.exp 2 * C * (2 * L) ^ 14 *
          (Y ^ (2 * σ i - 1) * (Y / Q) ^ e) * (((2 : ℝ) ^ j) ^ e / 2 ^ (2 * j)) := by
        dsimp [U]; ring
      _ ≤ 4 * Real.exp 2 * C * (2 * L) ^ 14 *
          (4 * Y * L ^ (-(2 * A + 35))) * (3 / 4 : ℝ) ^ j := by gcongr
      _ = _ := by rw [mul_pow]; dsimp [B]; rw [← hl14]; ring
  have hGeom : (∑ j ∈ H, (3 / 4 : ℝ) ^ j) ≤ 4 := by
    dsimp [H]
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hn : 0 ≤ (3 / 4 : ℝ) ^ (J + 1) := by positivity
    apply (div_le_iff_of_neg (by norm_num : (3 / 4 : ℝ) - 1 < 0)).mpr
    linarith
  have hIcard : (I.card : ℝ) ≤ 3 * L := by
    have hc := card_filter_le (range (⌈L⌉₊ + 1)) (fun i => σ i ≤ 1 - rectWidth ε A N)
    rw [card_range] at hc
    have hh : (I.card : ℝ) ≤ (⌈L⌉₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.ceil_lt_add_one hLp.le]
  have hsBound :
      (∑ χ ∈ G, ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, F χ ρ *
        (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2))) ≤
      B * Y * L ^ (-(2 * A + 21)) * (4 * (3 * L)) := by
    rw [hsum2] at hsum1
    refine hsum1.trans ?_
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ H, B * Y * L ^ (-(2 * A + 21)) * (3 / 4 : ℝ) ^ j :=
        sum_le_sum fun i hi => sum_le_sum fun j _ => hcolumn i hi j
      _ = B * Y * L ^ (-(2 * A + 21)) * ((∑ j ∈ H, (3 / 4 : ℝ) ^ j) * I.card) := by
        simp only [← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by gcongr
  have hratio : (q : ℝ) / q.totient ≤ 4 * L :=
    (LeanLab.Perelli1996.TotientRatio320.ratio_le_log q (NeZero.pos q)).trans
      (by linarith [Real.log_le_log hq0 (hqY.trans hYN)])
  have hLp2 : L ^ 2 * L ^ (-(2 * A + 21)) = L ^ (-(2 * A + 19)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
    push_cast
    congr 1
    ring
  calc
    _ ≤ (4 * L) * (B * Y * L ^ (-(2 * A + 21)) * (4 * (3 * L))) :=
      mul_le_mul hratio hsBound (by
        exact sum_nonneg fun χ _ => finsum_nonneg fun ρ => finsum_nonneg fun _ => by
          dsimp [F]; positivity) (by positivity)
    _ = 48 * B * Y * L ^ (-(2 * A + 19)) := by rw [← hLp2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by dsimp [B]; positivity)

/-- PP1993 page 48 before display 25. After the Gallagher normalization the
right strip zero weight has an upper bound independent of the relative
window and of the dyadic lower endpoint. -/
private theorem zero_weight_scaled {M Y h θ β γ : ℝ}
    (hM : 0 < M) (hMY : M ≤ Y) (hh : 0 < h) (hθ : 0 ≤ θ)
    (hθM : θ * M ≤ 4 * h) (hβ : 1 / 2 ≤ β) :
    M / h ^ 2 * (M ^ (2 * β) * (θ ^ 2 / (1 + θ ^ 2 * γ ^ 2))) ≤
      17 * (Y ^ (2 * β - 1) / (1 + (h * γ / Y) ^ 2)) := by
  have hY : 0 < Y := hM.trans_le hMY
  let w := (M * θ / h) ^ 2
  let v := (h * γ / Y) ^ 2
  let z := θ * γ
  have hw : w ≤ 16 := by
    have h := (div_le_iff₀ hh).mpr (show M * θ ≤ 4 * h by simpa only [mul_comm M θ] using hθM)
    dsimp [w]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)
  have hwv : w * v ≤ z ^ 2 := by
    calc
      _ = (M / Y) ^ 2 * z ^ 2 := by dsimp [w, v, z]; field_simp
      _ ≤ 1 ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ((div_le_one hY).mpr hMY) 2) (sq_nonneg _)
      _ = _ := by simp
  have he : w / (1 + z ^ 2) ≤ 17 / (1 + v) := by
    apply (div_le_div_iff₀ (by positivity) (by dsimp [v]; positivity)).mpr
    nlinarith only [hw, hwv, sq_nonneg z]
  have hp : M ^ (2 * β) * M = M ^ (2 * β - 1) * M ^ 2 := by
    calc
      _ = M ^ (2 * β) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = M ^ (2 * β + 1) := (Real.rpow_add hM _ _).symm
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_add hM]
        congr 1
        ring
  have hbase : M ^ (2 * β - 1) ≤ Y ^ (2 * β - 1) :=
    Real.rpow_le_rpow hM.le hMY (by linarith)
  calc
    _ = M ^ (2 * β - 1) * (w / (1 + z ^ 2)) := by
      rw [show M / h ^ 2 * (M ^ (2 * β) * (θ ^ 2 / (1 + θ ^ 2 * γ ^ 2))) =
          (M ^ (2 * β) * M) * (θ ^ 2 / (h ^ 2 * (1 + θ ^ 2 * γ ^ 2))) by
          field_simp]
      rw [hp]
      dsimp [w, z]
      field_simp
    _ ≤ Y ^ (2 * β - 1) * (17 / (1 + v)) :=
      mul_le_mul hbase he (by dsimp [w]; positivity) (Real.rpow_nonneg hY.le _)
    _ = _ := by dsimp [v]; ring

/-- PP1993 page 48 displays 25 and 26. A single nonnegative sum per good
character dominates its normalized right strip zero weights for every
eligible window. This lets a character sum precede the density estimate. -/
private theorem uniform_zeroWeight_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {M Y h θ : ℝ} (hM : 0 < M) (hMY : M ≤ Y) (hh : 0 < h) (hθ : 0 ≤ θ)
    (hθM : θ * M ≤ 4 * h) :
    M / h ^ 2 * zeroWeight χ M θ Y ≤
      17 * ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y,
        (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2)) := by
  have hf : (zeroSet χ (1 / 2) Y).Finite :=
    (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ Y).subset
      (fun ρ hρ => ⟨hρ.1, hρ.2.2⟩)
  unfold zeroWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf,
    mul_sum, mul_sum]
  refine sum_le_sum fun ρ hρ => ?_
  have hz := (hf.mem_toFinset.mp hρ).2.1
  have H := mul_le_mul_of_nonneg_left (zero_weight_scaled (γ := ρ.im) hM hMY hh hθ hθM hz)
    (show 0 ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) by positivity)
  nlinarith only [H]

set_option maxHeartbeats 1300000 in
/-- PP1993 pages 47 and 48 displays 21 and 23 to 26. Gallagher, the window
reduction and the weighted right strip zero estimate bound the good character energy.
CONDITIONAL ON those inputs, the relative zero window and the short window bound. -/
private theorem character_moment_of_relative_window
    (h9 : StmtB9) (h11 : StmtB11) (h12 : StmtB12) (hZ : StmtB13)
    (hW : ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
            (Y ^ (2 * ρ.re - 1) / (1 + (((q : ℝ) * Qs Y ε) * ρ.im / Y) ^ 2))) ≤
        K * Y * Real.log N ^ (-(2 * A + 10))) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∫ η in Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε)),
            ‖W2 Y χ η‖ ^ 2) ≤ K * Y * Real.log N ^ (-(2 * A + 3)) := by
  intro ε A hε hε' hA
  obtain ⟨Cg, hCg, hg⟩ := h9
  obtain ⟨Cw, hCw, hw⟩ := h12
  obtain ⟨Cz, hCz, hZ⟩ := hZ
  obtain ⟨Nz, hz⟩ := hZ ε A hε hA
  obtain ⟨Ce, Ne, he⟩ := h11 ε A hε hε' hA
  obtain ⟨K, Nw, hWeight⟩ := hW ε A hε hε' hA
  let δ := (1 - 3 * ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N₁, h1⟩ := Filter.eventually_atTop.mp
    (Split398aMajor.log_rpow_le_eventually (2 * A + 10) (by norm_num : (0 : ℝ) < 7 / 72)
      (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₂, h2⟩ := Filter.eventually_atTop.mp
    (Split398aMajor.log_rpow_le_eventually (2 * A + 5) (show 0 < 7 / 12 * δ by positivity) one_pos)
  obtain ⟨N₃, h3⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).eventually_ge_atTop 4096)
  refine ⟨Cg * (Cw * Cz * (17 * |K| + 2) + Cw + |Ce|),
    max (max (max Nz Ne) Nw) (max (max N₁ N₂) (max N₃ (Real.exp 1))), ?_⟩
  intro N Y hN hlow hYN q inst hqQ
  have hNwall := (le_max_left _ _).trans hN
  have hNz := (le_max_left Nz Ne).trans ((le_max_left _ _).trans hNwall)
  have hNe := (le_max_right Nz Ne).trans ((le_max_left _ _).trans hNwall)
  have hNw := (le_max_right _ _).trans hNwall
  have hNnum := (le_max_right _ _).trans hN
  have hN1 := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hNnum)
  have hN2 := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hNnum)
  have hN3 := (le_max_left N₃ (Real.exp 1)).trans ((le_max_right _ _).trans hNnum)
  have hExp := (le_max_right N₃ (Real.exp 1)).trans ((le_max_right _ _).trans hNnum)
  let L := Real.log N
  let Q := Qs Y ε
  let h := (q : ℝ) * Q
  let E := Y * L ^ (-(2 * A + 3))
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hExp
  have hNge : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hExp
  have hLp : 0 < L := by linarith
  have hYlow : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hNge (by linarith)).trans hlow
  have hYlarge := (h3 N hN3).trans hYlow
  have hY1 : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hLY : Real.log Y ≤ L := Real.log_le_log hYp hYN
  have hLY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hQ : Q = Y ^ (1 / 6 + ε / 2) / 2 := by
    dsimp [Q, Qs]
    rw [Split398aMinor.Hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hYp.le]
    congr 2
    ring
  have hQlow : Y ^ (1 / 6 : ℝ) / 2 ≤ Q := by
    rw [hQ]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) (by norm_num)
  have hQ2 : 2 ≤ Q := by
    have hx := Real.rpow_le_rpow (by norm_num) hYlarge (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have hx' : (4096 : ℝ) ^ (1 / 6 : ℝ) = 4 := by
      rw [show (4096 : ℝ) = (4 : ℝ) ^ (6 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hx'] at hx
    linarith
  have hh2 : 2 ≤ h := by
    dsimp [h]
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith) (show 0 ≤ Q by linarith)]
  have hhp : 0 < h := by linarith
  have hLow : L ^ (2 * A + 10) ≤ Q := by
    have ht : N ^ (7 / 72 : ℝ) ≤ Y ^ (1 / 6 : ℝ) := by
      rw [show (7 / 72 : ℝ) = 7 / 12 * (1 / 6) by norm_num, Real.rpow_mul hNp.le]
      exact Real.rpow_le_rpow (by positivity) hYlow (by norm_num)
    exact (h1 N hN1).trans ((by linarith : 1 / 2 * N ^ (7 / 72 : ℝ) ≤
      Y ^ (1 / 6 : ℝ) / 2).trans hQlow)
  have hEdge1 : (q : ℝ) * h ≤ Q ^ 3 := by
    have hq2 : (q : ℝ) * q ≤ Q * Q := mul_le_mul hqQ hqQ (by linarith) (by linarith)
    dsimp [h]
    nlinarith [mul_le_mul_of_nonneg_right hq2 (show 0 ≤ Q by linarith)]
  have hEdge2 : Q ^ 3 ≤ Y / Y ^ δ := by
    rw [hQ, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le]
    have hh : (1 / 6 + ε / 2) * (3 : ℝ) = 1 - δ := by dsimp [δ]; ring
    push_cast
    rw [hh, Real.rpow_sub hYp, Real.rpow_one]
    have hy0 : 0 ≤ Y / Y ^ δ := by positivity
    norm_num
    linarith
  have hEdge3 : L ^ (2 * A + 5) ≤ Y ^ δ := by
    have hh := h2 N hN2
    rw [one_mul, Real.rpow_mul hNp.le] at hh
    exact hh.trans (Real.rpow_le_rpow (by positivity) hYlow hδ.le)
  have hLowFinal : (q : ℝ) * (L ^ 7 * Y * (h + 1) / h ^ 2) ≤ 2 * E := by
    have hL7 : L ^ 7 * L ^ (2 * A + 3) = L ^ (2 * A + 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      push_cast
      congr 1
      ring
    have hc : L ^ 7 * (h + 1) ≤ 2 * h * Q * L ^ (-(2 * A + 3)) := by
      rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ = (h + 1) * L ^ (2 * A + 10) := by rw [← hL7]; ring
        _ ≤ (2 * h) * Q := mul_le_mul (by linarith) hLow (by positivity) (by linarith)
    calc
      _ = (Y / (h * Q)) * (L ^ 7 * (h + 1)) := by
        have hQp : 0 < Q := by linarith
        dsimp [h]
        field_simp
      _ ≤ (Y / (h * Q)) * (2 * h * Q * L ^ (-(2 * A + 3))) :=
        mul_le_mul_of_nonneg_left hc (by positivity [show 0 < Q by linarith])
      _ = 2 * E := by
        have hQp : 0 < Q := by linarith
        dsimp [E]
        field_simp
  have hEdgeFinal : (q : ℝ) * (h * L ^ 2) ≤ E := by
    have hL2 : L ^ 2 * L ^ (2 * A + 3) = L ^ (2 * A + 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      push_cast
      congr 1
      ring
    dsimp [E]
    rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = ((q : ℝ) * h) * L ^ (2 * A + 5) := by rw [← hL2]; ring
      _ ≤ (Y / Y ^ δ) * Y ^ δ :=
        mul_le_mul (hEdge1.trans hEdge2) hEdge3 (by positivity) (by positivity)
      _ = Y := div_mul_cancel₀ _ (by positivity)
  let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
  let F (χ : DirichletCharacter ℂ q) := ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y,
    (analyticOrderNatAt χ.LFunction ρ : ℝ) * (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2))
  let Near (χ : DirichletCharacter ℂ q) := 1 / h ^ 2 *
    ∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2
  let W := (q : ℝ) / q.totient
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hF0 (χ : DirichletCharacter ℂ q) : 0 ≤ F χ := by
    dsimp [F]
    exact finsum_nonneg fun ρ => finsum_nonneg fun _ => by positivity
  have hCcard : W * G.card ≤ q := by
    have hc := card_le_univ G
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hc
    calc
      _ ≤ W * q.totient := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hW0
      _ = _ := by dsimp [W]; field_simp
  have hNear : W * ∑ χ ∈ G, Near χ ≤ |Ce| * E := by
    have hh := he N Y hNe hlow hYN q hqQ
    change W * (∑ χ : DirichletCharacter ℂ q, Near χ) ≤ Ce * Y * L ^ (-(2 * A + 3)) at hh
    have hgU : (∑ χ ∈ G, Near χ) ≤ ∑ χ : DirichletCharacter ℂ q, Near χ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun χ _ _ => by
        dsimp [Near]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hgU hW0).trans
      ((by simpa only [E, mul_assoc] using hh : _ ≤ Ce * E).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hE))
  have hSumF : W * ∑ χ ∈ G, F χ ≤ |K| * Y * L ^ (-(2 * A + 10)) := by
    have hh := hWeight N Y hNw hlow hYN q hqQ
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hYp.le) (by positivity))
  let V (χ : DirichletCharacter ℂ q) := Cz * L ^ 6 * (17 * h ^ 2 * F χ + Y * (h + 1))
  have hV0 (χ : DirichletCharacter ℂ q) : 0 ≤ V χ := by dsimp [V]; positivity [hF0 χ]
  have hLong (χ : DirichletCharacter ℂ q) (hχ : χ ∈ G) :
      (1 / h ^ 2) * (∫ x in Set.Icc (100 * h) Y, ‖winSum Y χ x (h / 2)‖ ^ 2) ≤
        Cw * Cz * (L ^ 7 * (17 * F χ + Y * (h + 1) / h ^ 2)) + Cw * (h * L ^ 2) := by
    by_cases hy : 100 * h ≤ Y
    · have hwindow := hw Y h (V χ) q χ hh2 hy (hV0 χ) (by
        intro M θ hM hMY hlo hhi
        have hMp : 0 < M := by linarith
        have hθ : 0 ≤ θ := (by positivity : 0 ≤ h / (64 * M)).trans hlo
        have hθM := (le_div_iff₀ hMp).mp hhi
        have hvo := uniform_zeroWeight_bound χ hMp (show M ≤ Y by linarith) hhp hθ hθM
        change M / h ^ 2 * zeroWeight χ M θ Y ≤ 17 * F χ at hvo
        have hvo' : M * zeroWeight χ M θ Y ≤ 17 * h ^ 2 * F χ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < h ^ 2)] at hvo
          nlinarith only [hvo]
        have hx := hz N Y hNz hlow hYN q χ hqQ (mem_filter.mp hχ).2 M θ hM hMY hlo hhi
        refine hx.trans ?_
        dsimp [V]
        calc
          _ = Cz * L ^ 6 * (M * zeroWeight χ M θ Y + M * (h + 1)) := by dsimp [L, h, Q]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add hvo' (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
            (by positivity))
      calc
        _ ≤ (1 / h ^ 2) * (Cw * Real.log Y * V χ + Cw * h ^ 3 * Real.log Y ^ 2) :=
          mul_le_mul_of_nonneg_left hwindow (by positivity)
        _ ≤ (1 / h ^ 2) * (Cw * L * V χ + Cw * h ^ 3 * L ^ 2) := by
          gcongr
          exact hV0 χ
        _ = _ := by dsimp [V]; field_simp
    · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hy), setIntegral_empty, mul_zero]
      positivity [hF0 χ]
  have hpoint (χ : DirichletCharacter ℂ q) (hχ : χ ∈ G) :
      (∫ η in Set.Icc (-(1 / h)) (1 / h), ‖W2 Y χ η‖ ^ 2) ≤
        Cg * (Cw * Cz * (L ^ 7 * (17 * F χ + Y * (h + 1) / h ^ 2)) +
          Cw * (h * L ^ 2) + Near χ) := by
    have hg' := hg Y h q χ hY1 hh2
    refine hg'.trans ?_
    dsimp [Near]
    have hn := hLong χ hχ
    calc
      _ = Cg * ((1 / h ^ 2) * (∫ x in Set.Icc (100 * h) Y, ‖winSum Y χ x (h / 2)‖ ^ 2) +
          (1 / h ^ 2) * (∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) hCg.le
  have hSum : W * (∑ χ ∈ G, ∫ η in Set.Icc (-(1 / h)) (1 / h), ‖W2 Y χ η‖ ^ 2) ≤
      Cg * (Cw * Cz * ((17 * L ^ 7) * (W * ∑ χ ∈ G, F χ) +
        (W * G.card) * (L ^ 7 * Y * (h + 1) / h ^ 2)) +
        Cw * ((W * G.card) * (h * L ^ 2)) + W * ∑ χ ∈ G, Near χ) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hpoint) hW0).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hFdec : (17 * L ^ 7) * (W * ∑ χ ∈ G, F χ) ≤ 17 * |K| * E := by
    refine (mul_le_mul_of_nonneg_left hSumF (by positivity)).trans_eq ?_
    dsimp [E]
    rw [← Real.rpow_natCast, show (-(2 * A + 3) : ℝ) = (7 : ℕ) + -(2 * A + 10) by push_cast; ring,
      Real.rpow_add hLp]
    ring
  have hLow' := (mul_le_mul_of_nonneg_right hCcard
    (show 0 ≤ L ^ 7 * Y * (h + 1) / h ^ 2 by positivity)).trans hLowFinal
  have hEdge' := (mul_le_mul_of_nonneg_right hCcard
    (show 0 ≤ h * L ^ 2 by positivity)).trans hEdgeFinal
  refine hSum.trans ?_
  calc
    _ ≤ Cg * (Cw * Cz * (17 * |K| * E + 2 * E) + Cw * E + |Ce| * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hFdec hLow') (by positivity))
        (mul_le_mul_of_nonneg_left hEdge' hCw.le)) hNear) hCg.le
    _ = _ := by dsimp [E, L]; ring

/-- PP1993 pages 46 and 47 displays 14 and 15. The arc energy is at most
twice the sum of the model energy and the remainder energy. -/
private theorem arc_energy_split (N Y ε A : ℝ) (q a : ℕ) :
    arcS2 N Y ε A q a ≤
      2 * (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
        ‖((ArithmeticFunction.moebius q : ℂ) / q.totient) * T2 Y (α - (a : ℝ) / q)‖ ^ 2) +
      2 * (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
        ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2) := by
  let S := fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A
  let u (α : ℝ) : ℂ := ((ArithmeticFunction.moebius q : ℂ) / q.totient) * T2 Y (α - (a : ℝ) / q)
  let v (α : ℝ) : ℂ := R2 Y q a (α - (a : ℝ) / q)
  have huc : Continuous u := by
    unfold u T2 phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hvc : Continuous v := by
    unfold v R2 T2 secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hs : MeasurableSet S := measurableSet_Icc.inter (measurableSet_minorArcs N Y ε A)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f S :=
    hf.integrableOn_Icc.mono_set Set.inter_subset_left
  have hi1 := hi (secondPoly_continuous Y)
  have hiu : IntegrableOn (fun α => 2 * ‖u α‖ ^ 2) S := (hi (huc.norm.pow 2)).const_mul 2
  have hiv : IntegrableOn (fun α => 2 * ‖v α‖ ^ 2) S := (hi (hvc.norm.pow 2)).const_mul 2
  have hpt (α : ℝ) : ‖secondPoly Y α‖ ^ 2 ≤ 2 * ‖u α‖ ^ 2 + 2 * ‖v α‖ ^ 2 := by
    have he := display15_split Y q a (α - (a : ℝ) / q)
    rw [show (a : ℝ) / q + (α - (a : ℝ) / q) = α by ring] at he
    change secondPoly Y α = u α + v α at he
    rw [he]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u α) (v α)) 2
    nlinarith [sq_nonneg (‖u α‖ - ‖v α‖)]
  have hmain := setIntegral_mono_on hi1 (hiu.add hiv) hs (fun α _ => hpt α)
  change (∫ α in S, ‖secondPoly Y α‖ ^ 2) ≤ ∫ α in S, 2 * ‖u α‖ ^ 2 + 2 * ‖v α‖ ^ 2 at hmain
  rw [integral_add hiu hiv, integral_const_mul, integral_const_mul] at hmain
  exact hmain

/-! ## Wiring -/

end

end LeanLab.Halupczok2012.Split398aMinor
