module

public import LeanLab.ExceptionalSet.SPLIT_near_zero_induced_coefficient728

/-!
P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
The absolutely convergent exceptional singular series has the stated Euler product.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.NearZeroSeries728
open Real Finset
open Lemma3MV617Integral NearZeroCoefficient728
open DQDisplay21P0082 (twistedSing)
open Lemma2MVSplit (ramanujan)

/-- LEAF. P0015 page 365 display 6.16 tilde and P0082 page 359 display 12.
Class MEDIUM. The conductor factor and the coprime ordinary Euler product
give the full absolutely convergent exceptional singular series. -/
theorem exceptional_series728 (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
      HasSum (fun q : ℕ => excWeight χ q n) ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
  classical
  refine ⟨(NearZeroConvergence728.exceptional_coefficients_summable728 r χ hχ hsq n hn).1, ?_⟩
  let c : ℂ := χ (-1) * (r : ℂ) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2
  have hOrd := NearZeroEuler728.coprime_coefficient_euler728 r n hn
  have hS : HasSum ((fun q : ℕ => excWeight χ q n) ∘ fun k : ℕ => r * k)
      (c * (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
        DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ)) := by
    convert hOrd.mul_left c using 1
    funext k
    exact exceptional_coefficient_multiple728 r χ hχ hsq n k
  have hinj : Function.Injective (fun k : ℕ => r * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos r) hab
  have hsupp : ∀ q ∉ Set.range (fun k : ℕ => r * k), excWeight χ q n = 0 := by
    intro q hq
    apply excWeight_of_tau χ n
    apply tauInd_of_not_dvd χ
    rintro ⟨k, hk⟩
    exact hq ⟨k, hk.symm⟩
  rw [hinj.hasSum_iff hsupp] at hS
  have hreal : (((χ (-1)).re : ℝ) : ℂ) = χ (-1) := by
    have hQ := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
    rcases hQ (-1) with h | h | h <;> simp [h]
  have hphi : (r.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  have hg : Nat.gcd r n = Int.gcd (n : ℤ) r := by
    simp [Int.gcd_natCast_natCast, Nat.gcd_comm]
  have hc : c = (((χ (-1)).re * (ArithmeticFunction.moebius (r / Int.gcd (n : ℤ) r) : ℝ) *
      ((r : ℝ) / ((r.totient : ℝ) * (r / Int.gcd (n : ℤ) r).totient)) : ℝ) : ℂ) := by
    dsimp [c]
    rw [ramanujan_neg_nat728 r n (NeZero.pos r),
      LeanLab.Perelli1996.Ramanujan400.ramanujanSum_formula r n (NeZero.pos r), hg]
    push_cast
    rw [hreal]
    field_simp [hphi]
  have hvalue : c * (((∏' p : Nat.Primes, if p.1 ∣ r then 1 else
      DQDisplay21P0082.singFactor (n : ℤ) p.1) : ℝ) : ℂ) =
      ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
    rw [hc]
    unfold twistedSing
    push_cast
    rfl
  exact hvalue ▸ hS

end LeanLab.ExceptionalSet.UpJ200.NearZeroSeries728
