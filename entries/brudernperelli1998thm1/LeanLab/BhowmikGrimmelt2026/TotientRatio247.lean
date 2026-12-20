module

public import Mathlib
public import LeanLab.ExceptionalSet.WeightedGallagher264
public import LeanLab.ChenExplicit.Reductions
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import LeanLab.Perelli1996.Series320
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Pairing
public import Batteries.Tactic.Lemma
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.GCongr
public import LeanLab.HardyLittlewood1923.U1503LogDeriv
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import LeanLab.HardyLittlewood1923.U1482ZeroCount
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Data.Rat.Lemmas
public import LeanLab.ExceptionalSet.BG2026MinorCont
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
Elementary arithmetic for the twisted Ramanujan bound in Pintz Part I page 11 display 4.3.
This supplies the totient ratio step for the fixed data coefficient bound.
The induced Gauss sum identities remain OPEN in Decomp247a.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.BhowmikGrimmelt2026

/-- Multiplying a modulus by m increases its totient by at most a factor m.
Source: elementary helper for Pintz Part I page 11 display 4.3. -/
theorem totient_mul_le247 (m n : ℕ) : Nat.totient (m * n) ≤ m * Nat.totient n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m; simp
    by_cases hm1 : m = 1
    · subst m; simp
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hklt : m / p < m := Nat.div_lt_self hmpos hp.one_lt
    have hmk : p * (m / p) = m := Nat.mul_div_cancel' hpm
    have hrec := ih (m / p) hklt
    have hprime : Nat.totient (p * (m / p * n)) ≤ p * Nat.totient (m / p * n) := by
      by_cases hd : p ∣ m / p * n
      · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
        exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
    calc
      Nat.totient (m * n) = Nat.totient (p * (m / p * n)) := by rw [← mul_assoc, hmk]
      _ ≤ p * Nat.totient (m / p * n) := hprime
      _ ≤ p * (m / p * Nat.totient n) := Nat.mul_le_mul_left p hrec
      _ = m * Nat.totient n := by rw [← mul_assoc, hmk]

/-- Dividing a positive modulus by a positive divisor gives a totient ratio at most that divisor.
Source: elementary helper for Pintz Part I page 11 display 4.3. -/
theorem totient_divisor_ratio247 (q d : ℕ) (hq : 0 < q) (hd : d ∣ q) (hdpos : 0 < d) :
    (Nat.totient q : ℝ) / (Nat.totient (q / d) : ℝ) ≤ d := by
  have hquot : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hd) hdpos
  have hphi : (0 : ℝ) < Nat.totient (q / d) := by exact_mod_cast Nat.totient_pos.mpr hquot
  apply (div_le_iff₀ hphi).mpr
  have h := totient_mul_le247 d (q / d)
  rw [Nat.mul_div_cancel' hd] at h
  exact_mod_cast h

open Filter Topology

end LeanLab.BhowmikGrimmelt2026
