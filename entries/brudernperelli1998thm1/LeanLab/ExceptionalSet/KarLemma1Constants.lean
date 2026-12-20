module

public import Mathlib

/-! Numerical constants for the mean value induction. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Both costs of the fixed-prime step fit strictly inside the multiplier
in Vinogradov's Theorem 1. -/
theorem vinogradov_step_constant (n : ℕ) (hn : 12 ≤ n) :
    let D := n*(n+1)/2
    let F := n*(n+1)/4+1
    4 * ((n+F)^(2*n) * n.factorial * 2^(n*n) + (n-1)^(2*(n+F))) < (20*n)^D := by
  intro D F
  have hD : D*2 = n*(n+1) := Nat.div_mul_cancel n.two_dvd_mul_add_one
  have hF : 2*F ≤ D+2 := by dsimp [F,D]; omega
  have hD5 : 5*n ≤ D := by nlinarith [Nat.mul_le_mul_left n hn]
  have hF2 : n+F ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
  have hsq (a : ℕ) (ha : 4 ≤ a) : a^2 ≤ 2^a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [pow_succ 2]
      nlinarith [Nat.mul_le_mul_left a ha]
  have hreg : (n+F)^(2*n) * n.factorial * 2^(n*n) ≤ (4*n)^D := by
    have hhead : (n+F)^(2*n) * n.factorial ≤ n^D := by
      calc
        _ ≤ (n^2)^(2*n) * n^n := Nat.mul_le_mul (Nat.pow_le_pow_left hF2 _) n.factorial_le_pow
        _ = n^(5*n) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ n^D := Nat.pow_le_pow_right (by omega) hD5
    have htwo : 2^(n*n) ≤ 4^D := by
      calc
        _ ≤ 2^(2*D) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        _ = 4^D := by rw [pow_mul]; norm_num
    simpa only [mul_pow, mul_comm (4^D)] using Nat.mul_le_mul hhead htwo
  have hbad : (n-1)^(2*(n+F)) ≤ (4*n)^D := by
    calc
      _ ≤ n^(2*(n+F)) := Nat.pow_le_pow_left (by omega) _
      _ ≤ n^(2*(n+1)+D) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n^2)^(n+1) * n^D := by rw [pow_add, pow_mul]
      _ ≤ (2^n)^(n+1) * n^D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hsq n (by omega)) _)
      _ = _ := by rw [← pow_mul, ← hD, mul_comm D 2, pow_mul, mul_pow]; norm_num
  have h8 : 8 < 5^D := lt_of_lt_of_le (by decide : 8 < 5^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 8 * (4*n)^D := by omega
    _ < 5^D * (4*n)^D := Nat.mul_lt_mul_of_pos_right h8 (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; omega

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
