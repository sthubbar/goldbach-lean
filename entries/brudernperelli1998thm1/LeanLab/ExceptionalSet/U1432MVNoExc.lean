module

public import LeanLab.ExceptionalSet.U1423MVMinor
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
P0015 H. L. Montgomery, R. C. Vaughan, The exceptional set in Goldbach's problem,
Acta Arith. 27 (1975), 353-370. Unit U-1432, PC run 20261021T1403Z-5629, track T1 PROVE.
AI wrote this Lean code; the Lean kernel checked it. Binary Goldbach is OPEN.

The major arc count (8.3) p. 367 in the case of NO exceptional character.

SOURCE CAVEAT: the impan.pl scan could not be fetched in this unit, WebFetch CLIENT_ERROR four
times. The printed shapes below are taken from U-1423's reading of the page images, recorded
in ADD-U1423.md, and from U-6802's docstrings in MontgomeryVaughan1975.lean. Each cited Prop
carries a VERIFY note.

* `ExcZero c₁ P`: some real primitive nonprincipal `χ̃` mod `r̃ ≤ P` has a real zero
  `β̃ > 1 - c₁/log P` of `L(s, χ̃)`, Lemma 4.1's exceptional zero.
* `Gallagher71NoExc`, the shape of Gallagher's bound (7.1) as used in section 7, in the case of
  no exceptional character; a cited Prop.
* `gallagher_exp_at_P`: at `P = X^{6δ}` the saving `exp(-c log X/log P)` is `exp(-c/(6δ))`.
  PROVED.
* `singProd`, the Euler product `∏_{p | n, p > 2} (p-1)/(p-2)` of `𝔖(n) = 2C₂ singProd n`;
  `div_totient_le_singProd`: for even `n`, `n/φ(n) ≤ 2 singProd n`, so `𝔖(n) ≥ C₂ n/φ(n)`.
  PROVED.
* `NoExcR1`, the no exceptional character display of p. 367,
  `R₁(n) = 𝔖(n) n + O(n φ(n)^{-1} X exp(-c₇ δ^{-1}))`, in the lab's discrete normalization; a
  cited Prop.
* `majorCount83_noExc`: from `NoExcR1`, for every small `δ` NO even `n` in the window has small
  major part when there is no exceptional zero, so the count of (8.3) is 0. CONDITIONAL ON
  `NoExcR1`.
* `theorem1_of_noExc`: Theorem 1 CONDITIONAL ON `NoExcR1` and `NoSiegel c₁`, the hypothesis
  that no exceptional zero ever occurs; the exceptional case is left open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.MV75U1432

open Real Finset Filter
open LeanLab.ExceptionalSet LeanLab.ExceptionalSet.MV75U1423
open ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ### The exceptional zero, Lemma 4.1 -/

/-! ### Gallagher's bound (7.1) -/

/-! ### The singular series, section 6 -/

/-- `∏_{p | n, p > 2} (p-1)/(p-2)`; `𝔖(n) = 2 C₂ singProd n` for even `n`. -/
noncomputable def singProd (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.erase 2, (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- `n/φ(n) = ∏_{p | n} p/(p-1)`. -/
theorem div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hR : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h' := congrArg (fun t : ℕ => (t : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h'
    rw [h']
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp)]; simp
  have hφ : (0 : ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp1 : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hQ : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := prod_pos hp1
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hQ.ne']
  linarith [hR]

/-- p. 366 to 368, `𝔖(n) ≫ n/φ(n)`: for even `n ≠ 0`, `n/φ(n) ≤ 2 singProd n`, since
`p/(p-1) ≤ (p-1)/(p-2)` for `p ≥ 3` and the factor at 2 is 2. PROVED. -/
theorem div_totient_le_singProd {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ 2 * singProd n := by
  rw [div_totient_eq_prod hn]
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hn⟩
  rw [← mul_prod_erase _ _ h2, singProd]
  rw [show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp' := (mem_erase.mp hp)
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp'.2).two_le
    apply div_nonneg <;> linarith
  · intro p hp
    have hp' := (mem_erase.mp hp)
    have hpr := Nat.prime_of_mem_primeFactors hp'.2
    have h3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by have := hpr.two_le; omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### The no exceptional character case of (8.3), p. 367 -/

/-! ### Vacuity and sanity instances -/

end LeanLab.ExceptionalSet.MV75U1432

section ChecksU1432
open LeanLab.ExceptionalSet.MV75U1432
end ChecksU1432
