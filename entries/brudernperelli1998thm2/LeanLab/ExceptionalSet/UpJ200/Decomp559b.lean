module

public import LeanLab.ExceptionalSet.SPLIT_Decomp559b_leaf_near_zero_selected

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)





end LeanLab.ExceptionalSet.UpJ200.Decomp559b

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- P0082 page 358 display 9. Two selected conductors in the same
bounded range and real interval are equal.
CONDITIONAL ON the two explicit SelectedRealZero premises. -/
theorem selected_conductor_unique656 (a P : ℝ) (r s : ℕ)
    (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) (hs : 1 ≤ s) (hsP : (s : ℝ) ≤ P)
    (h : SelectedRealZero a P r) (h' : SelectedRealZero a P s) : r = s := by
  rcases h with ⟨hrone, hfree⟩ | ⟨hrzero, χ, β, hχ, hχ2, hχne, hβpos, hβlo, hβone, hβzero, huniq⟩
  · rcases h' with ⟨hsone, _⟩ | ⟨hszero, ψ, σ, hψ, _, _, _, hσlo, hσone, hσzero, _⟩
    · exact hrone.trans hsone.symm
    · exact False.elim (hfree s hszero ψ hs hsP hψ σ hσlo hσone hσzero)
  · rcases h' with ⟨_, hfree⟩ | ⟨hszero, ψ, σ, hψ, _, _, _, hσlo, hσone, hσzero, _⟩
    · exact False.elim (hfree r hrzero χ hr hrP hχ β hβlo hβone hβzero)
    · exact (huniq s hszero ψ hs hsP hψ σ hσlo hσone hσzero).1.symm

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (R1 Sp eC majorArcs)

/-- P0082 page 357 display 7. Reflection of the major arcs about one half
conjugates the integrand at an integer frequency. The coefficient is real.
This symmetry identity also holds for the extended real cutoff parameters. -/
theorem R1_im_eq_zero656 (P X : ℝ) (m : ℤ) : (R1 P X m).im = 0 := by
  classical
  have heconj (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
    unfold eC
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  have heperiod (t : ℝ) (k : ℤ) : eC (t + (k : ℝ)) = eC t := by
    unfold eC
    rw [show (2 * π * Complex.I * ((t + (k : ℝ) : ℝ) : ℂ)) =
      2 * π * Complex.I * t + k * (2 * π * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hereflect (t : ℝ) (k : ℤ) : eC ((k : ℝ) - t) = (starRingEnd ℂ) (eC t) := by
    rw [heconj, show (k : ℝ) - t = -t + k by ring, heperiod]
  have hs (x : ℝ) : Sp P X (1 - x) = (starRingEnd ℂ) (Sp P X x) := by
    simp only [Sp, map_sum, map_mul, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    rw [show (1 - x) * (p : ℝ) = (p : ℝ) - x * p by ring]
    simpa only [Int.cast_natCast] using hereflect (x * p) (p : ℤ)
  have hm (x : ℝ) : eC (-((1 - x) * m)) = (starRingEnd ℂ) (eC (-(x * m))) := by
    rw [show -((1 - x) * (m : ℝ)) = ((-m : ℤ) : ℝ) - (-(x * m)) by push_cast; ring]
    exact hereflect (-(x * m)) (-m)
  have hstep (x : ℝ) (hx : x ∈ majorArcs P X) : 1 - x ∈ majorArcs P X := by
    rcases hx with ⟨q, a, hq1, hqP, hcop, hdist⟩
    refine ⟨q, (q : ℤ) - a, hq1, hqP, ?_, ?_⟩
    · simpa only [Int.gcd_self_sub_left] using hcop
    · have heq : (q : ℝ) * (1 - x) - (((q : ℤ) - a : ℤ) : ℝ) =
          -((q : ℝ) * x - a) := by push_cast; ring
      simpa only [heq, abs_neg] using hdist
  let A := majorArcs P X ∩ Icc (0 : ℝ) 1
  let f := fun x : ℝ => Sp P X x ^ 2 * eC (-(x * m))
  have hA : MeasurableSet A := by dsimp [A, majorArcs]; measurability
  have hmem (x : ℝ) : 1 - x ∈ A ↔ x ∈ A := by
    constructor
    · rintro ⟨hmajor, h0, h1⟩
      refine ⟨?_, by linarith, by linarith⟩
      simpa using hstep (1 - x) hmajor
    · rintro ⟨hmajor, h0, h1⟩
      exact ⟨hstep x hmajor, by linarith, by linarith⟩
  have hf (x : ℝ) : f (1 - x) = (starRingEnd ℂ) (f x) := by
    simp only [f, hs, hm, map_mul, map_pow]
  have hreflect (x : ℝ) : A.indicator f (1 - x) = (starRingEnd ℂ) (A.indicator f x) := by
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mpr hx), hf]
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x).mp hx), map_zero]
  have hi := integral_sub_left_eq_self (A.indicator f) volume (1 : ℝ)
  simp_rw [hreflect] at hi
  rw [integral_conj, integral_indicator hA] at hi
  change (starRingEnd ℂ) (R1 P X m) = R1 P X m at hi
  have him := congrArg Complex.im hi
  simp only [Complex.conj_im] at him
  linarith

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
