module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_exceptional_series728

/-!
P0015 page 365 display 6.20. The mixed coefficient vanishes when the
frequency is not coprime to the primitive conductor.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroCross728
open Real Finset
open Lemma3MV617Integral

/-- LEAF. P0015 page 365 display 6.20, from Lemma 5.4 on pages 358 and 359.
Class MEDIUM. At a frequency not coprime to the primitive conductor,
every mixed coefficient vanishes. -/
theorem cross_coefficient_zero728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (n : ℕ) (hn : 1 ≤ n) (hcn : ¬ Nat.Coprime n r) (q : ℕ) :
    crossWeight χ q n = 0 := by
  classical
  by_cases hq : q = 0
  · subst q
    exact crossWeight_of_tau χ n (tauInd_zero χ)
  by_cases hrq : r ∣ q
  swap
  · exact crossWeight_of_tau χ n (tauInd_of_not_dvd χ hrq)
  by_cases hμ : (ArithmeticFunction.moebius q : ℤ) = 0
  · simp [crossWeight, hμ]
  have hsq : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hcop : Nat.Coprime (q / Nat.gcd q n) n :=
    Nat.coprime_div_gcd_of_squarefree hsq (by omega)
  have hnd : ¬ r ∣ q / Nat.gcd q n := by
    intro hdiv
    exact hcn (Nat.Coprime.coprime_dvd_left hdiv hcop).symm
  letI : NeZero q := ⟨hq⟩
  have hcond : (DirichletCharacter.changeLevel hrq χ).conductor = r := by
    rw [DirichletCharacter.conductor_changeLevel, hχ]
  have hz := Lemma2MVSplit.mv_lemma54_case1 q (DirichletCharacter.changeLevel hrq χ)
    (by omega) (-(n : ℤ)) (by simpa only [hcond, Int.natAbs_neg, Int.natAbs_natCast] using hnd)
  have heq : ramanujanInd χ q n =
      Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel hrq χ) (-(n : ℤ)) := by
    rw [ramanujanInd, dif_pos hrq]
    unfold Lemma2MVSplit.rem66_cchi
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    push_cast
    ring
  rw [← heq] at hz
  simp [crossWeight, hz]

end LeanLab.ExceptionalSet.UpJ200.NearZeroCross728
