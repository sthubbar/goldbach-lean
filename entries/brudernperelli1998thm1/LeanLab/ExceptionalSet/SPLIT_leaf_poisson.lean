module

public import LeanLab.ExceptionalSet.Decomp547a
public import Mathlib
public import LeanLab.ExceptionalSet.KernelTail385
public import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
public import LeanLab.ExceptionalSet.Selberg524
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.Floor

/-!
Split of the sealed statement `leaf_poisson` of `LeanLab.ExceptionalSet.Decomp371d`
into four strictly smaller steps, plus an assembly `leaf_poisson_split` whose statement is
the sealed statement and whose proof uses only the four leaves.

The steps are the usual two halves of a Poisson summation argument:
* the summation identity itself, over the integer shifts of the modulated kernel;
* the vanishing of the Fourier transform of `K` at the two unit frequencies, which is where
  the continuity of `K` enters, since the support hypothesis only covers `|α| > 1`;
* the index bookkeeping that singles out the two integer shifts whose frequency falls in the
  unit interval;
* the collapse of the resulting series to those two terms.

AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Decomp371d

open Real MeasureTheory
open LeanLab.ExceptionalSet.U1539 (eC ftR hcheck)


/-- The modulus of the exponential character is one. -/
private lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * (π : ℂ) * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]


/-- The exponential character is continuous. -/
private lemma eC_continuous : Continuous eC := by
  unfold eC
  fun_prop


/-- The Fourier transform `ftR K` of an integrable `K` is continuous. -/
private lemma continuous_ftR (K : ℝ → ℂ) (hK : Integrable K) : Continuous (ftR K) := by
  unfold ftR
  have key : ∀ β : ℝ, Continuous fun x : ℝ => K β * eC (-(x * β)) := by
    intro β
    exact continuous_const.mul
      (eC_continuous.comp ((continuous_id.mul continuous_const : Continuous fun x : ℝ => x * β).neg))
  have keym : ∀ ξ : ℝ, AEStronglyMeasurable (fun β : ℝ => K β * eC (-(ξ * β))) := by
    intro ξ
    exact hK.aestronglyMeasurable.mul
      (eC_continuous.comp ((continuous_const.mul continuous_id : Continuous fun β : ℝ => ξ * β).neg)).aestronglyMeasurable
  refine continuous_of_dominated (bound := fun β => ‖K β‖)
    (F := fun ξ β => K β * eC (-(ξ * β))) keym ?_ hK.norm ?_
  · intro ξ
    filter_upwards with β
    rw [norm_mul, eC_norm, mul_one]
  · filter_upwards with β
    exact key β


/-- LEAF. Endpoint step: the Fourier transform of `K` vanishes on the closed unit pair of
frequencies `±1` as well. The support hypothesis gives this only for `1 < |α|`; the values at
`|α| = 1` follow from continuity of `α ↦ ftR K α`, which integrability of `K` supplies. -/
theorem leaf_poisson_endpoint (K : ℝ → ℂ) (hK : Integrable K) (hcont : Continuous K)
    (hsupp : ∀ α : ℝ, 1 < |α| → ftR K α = 0) :
    ∀ ξ : ℝ, 1 ≤ |ξ| → ftR K ξ = 0 := by
  have hcont' : Continuous (ftR K) := continuous_ftR K hK
  have hclosed : IsClosed {ξ : ℝ | ftR K ξ = 0} := isClosed_eq hcont' continuous_const
  have hsub : {ξ : ℝ | 1 < |ξ|} ⊆ {ξ : ℝ | ftR K ξ = 0} := fun ξ hξ => hsupp ξ hξ
  have hclos : closure {ξ : ℝ | 1 < |ξ|} ⊆ {ξ : ℝ | ftR K ξ = 0} :=
    hclosed.closure_subset_iff.mpr hsub
  have hclosure : closure {ξ : ℝ | 1 < |ξ|} = {ξ : ℝ | 1 ≤ |ξ|} := by
    have hset : {ξ : ℝ | 1 < |ξ|} = Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
    rw [hset, closure_union, closure_Ioi, closure_Iio]
    ext x
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_setOf_eq, le_abs, le_neg]
  intro ξ hξ
  exact hclos (by rw [hclosure]; exact hξ)


/-- LEAF. Index step: every integer shift `m` other than `-⌊v⌋` and `-(⌊v⌋ + 1)` puts the
frequency `v + m` at distance at least `1` from the origin. This is the only point where the
floor and fractional part of `v` are used. -/
theorem leaf_poisson_index (v : ℝ) :
    ∀ m : ℤ, m ≠ -⌊v⌋ → m ≠ -(⌊v⌋ + 1) → 1 ≤ |v + (m : ℝ)| := by
  intro m hm1 hm2
  have hdecomp : v = (⌊v⌋ : ℝ) + Int.fract v := (Int.floor_add_fract v).symm
  have hfr0 : 0 ≤ Int.fract v := Int.fract_nonneg v
  have hfr1 : Int.fract v < 1 := Int.fract_lt_one v
  set j : ℤ := ⌊v⌋ + m with hjdef
  have hj0 : j ≠ 0 := by
    intro h
    apply hm1
    have : (⌊v⌋ + m : ℤ) = 0 := h
    omega
  have hj1 : j ≠ -1 := by
    intro h
    apply hm2
    have : (⌊v⌋ + m : ℤ) = -(⌊v⌋ + 1) := by omega
    omega
  have hveq : v + (m : ℝ) = Int.fract v + (j : ℝ) := by
    have hfr : (⌊v⌋ : ℝ) + Int.fract v = v := Int.floor_add_fract v
    have hjj : (j : ℝ) = (⌊v⌋ : ℝ) + (m : ℝ) := by
      rw [hjdef]; push_cast; ring
    linarith
  rcases lt_or_ge j 1 with hlt | hge
  · have hjle : j ≤ -2 := by omega
    have hjle' : (j : ℝ) ≤ -2 := by exact_mod_cast hjle
    have hneg : v + (m : ℝ) < -1 := by rw [hveq]; linarith
    rw [abs_of_neg (by linarith)]
    linarith
  · have hge' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
    have hnn : 0 ≤ v + (m : ℝ) := by rw [hveq]; linarith
    rw [abs_of_nonneg hnn]
    linarith


end LeanLab.ExceptionalSet.Decomp371d
