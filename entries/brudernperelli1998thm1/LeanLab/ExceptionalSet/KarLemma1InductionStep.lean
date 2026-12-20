module

public import LeanLab.ExceptionalSet.KarLemma1Recurrence
public import LeanLab.ExceptionalSet.KarLemma1Constants
public import LeanLab.ExceptionalSet.KarLemma1Scales

/-! The quantitative induction step. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Substitution of the shorter mean value and rounding loses less than the
per-step factor in Karacuba's Lemma 1. -/
theorem intervalPowerMoment_induction_step {n p P k : ℕ} [hp : Fact p.Prime]
    (hn : 12 ≤ n) (hnp : n < p) (hP : 0 < P) (hPp : P ≤ p^n)
    (hlo : (P:ℝ)^(1/(n:ℝ)) ≤ p) (hup : (p:ℝ) ≤ 2*(P:ℝ)^(1/(n:ℝ)))
    (C E : ℝ) (hC : 0 < C) :
    let D := n*(n+1)/2
    let F := n*(n+1)/4+1
    let b := F+k
    let M := P/p+1
    0 ≤ E → E ≤ D →
    (1+(p:ℝ)/P)^(2*(n+b)) ≤ 2 →
    intervalPowerMoment n M b ≤ C * (M:ℝ)^(2*(b:ℝ)-D+E) →
    intervalPowerMoment n P (n+F+k) <
      (20*(n:ℝ))^D * (C * (P:ℝ)^(2*((b:ℝ)+n)-D+E*(1-1/(n:ℝ)))) := by
  classical
  intro D F b M hE hED hr hJ
  let t := 2*(b:ℝ)-D+E
  let T := 2*((b:ℝ)+n)-D+E*(1-1/(n:ℝ))
  let L := n*(n-1)/2
  let J := intervalPowerMoment n M b
  let q := (P:ℝ)/p
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hDi : D*2 = n*(n+1) := Nat.div_mul_cancel n.two_dvd_mul_add_one
  have hD : 2*(D:ℝ) = n*((n:ℝ)+1) := by exact_mod_cast (by omega : 2*D = n*(n+1))
  have hFi : D ≤ 2*F := by dsimp [D,F]; omega
  have hFb : F ≤ b := Nat.le_add_right _ _
  have hFb' : (D:ℝ) ≤ 2*b := by exact_mod_cast (by omega : D ≤ 2*b)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hmax : 2*(n:ℝ)+t ≤ (2*(n+b):ℕ) := by dsimp [t]; push_cast; linarith
  have hM : (0:ℝ) < M := by dsimp [M]; positivity
  have hshort := interval_shortening_rpow hP hp.out.pos hr t ht (by linarith : t ≤ (2*(n+b):ℕ))
  have hlong := interval_shortening_rpow hP hp.out.pos hr (2*(n:ℝ)+t) (by positivity) hmax
  have hJ1 : J ≤ C * (2*q^t) := hJ.trans (mul_le_mul_of_nonneg_left hshort hC.le)
  have hJ2 : (M:ℝ)^(2*n) * J ≤ C * (2*q^(2*(n:ℝ)+t)) := by
    calc
      _ ≤ (M:ℝ)^(2*n) * (C * (M:ℝ)^t) := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = C * (M:ℝ)^(2*(n:ℝ)+t) := by
        rw [Real.rpow_add hM (2*(n:ℝ)) t, ← Real.rpow_natCast (M:ℝ) (2*n)]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlong hC.le
  have hEn : E ≤ (n:ℝ)*n := by nlinarith [show 1 ≤ (n:ℝ) by linarith [show (12:ℝ) ≤ n by exact_mod_cast hn]]
  have hreg := vinogradov_regular_scale hP' hp' hn' hD hE hEn (b := (b:ℝ)) hup
  have hbad := vinogradov_restricted_scale hP' (by exact_mod_cast hp.out.one_le) hE
    (show (D:ℝ) ≤ 2*F+1 by exact_mod_cast (show D ≤ 2*F+1 by omega))
    (show (b:ℝ) = (F:ℝ)+k by simp [b]) hlo
  change (p:ℝ)^(2*(b:ℝ)) * ((P:ℝ)^(n:ℝ) * (p:ℝ)^((D:ℝ)-n)) * q^t ≤
    (2:ℝ)^((n:ℝ)*n) * (P:ℝ)^T at hreg
  change (p:ℝ)^(2*((n:ℝ)-1)) * (p:ℝ)^(2*(k:ℝ)) * p * q^(2*(n:ℝ)+t) ≤ (P:ℝ)^T at hbad
  have hLi : L+n = D := by
    have he : n*(n-1)+2*n = n*(n+1) := by
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one]; have := Nat.le_mul_self n; omega
    dsimp [L,D]; omega
  have hL : (L:ℝ) = (D:ℝ)-n := by exact_mod_cast (show (L:ℤ) = (D:ℤ)-n by omega)
  have hR :
      (p:ℝ)^(2*b) * ((P:ℝ)^n * ((n.factorial * p^L : ℕ):ℝ) * J) ≤
        2 * n.factorial * (2:ℝ)^(n*n) * (C * (P:ℝ)^T) := by
    calc
      _ ≤ (p:ℝ)^(2*b) * ((P:ℝ)^n * ((n.factorial * p^L : ℕ):ℝ) * (C*(2*q^t))) := by gcongr
      _ = (2*(n.factorial:ℝ)*C) * ((p:ℝ)^(2*(b:ℝ)) * ((P:ℝ)^(n:ℝ) * (p:ℝ)^((D:ℝ)-n)) * q^t) := by
        rw [← hL, Real.rpow_natCast, Real.rpow_natCast, show 2*(b:ℝ) = (2*b:ℕ) by push_cast; ring,
          Real.rpow_natCast]
        push_cast
        ring
      _ ≤ (2*(n.factorial:ℝ)*C) * ((2:ℝ)^((n:ℝ)*n) * (P:ℝ)^T) :=
        mul_le_mul_of_nonneg_left hreg (by positivity)
      _ = _ := by rw [show (n:ℝ)*n = (n*n:ℕ) by push_cast; ring, Real.rpow_natCast]; ring
  have hB :
      (p:ℝ)^(2*(n-1)) * (((n-1:ℕ):ℝ)^(2*(n+F)) * (p:ℝ)^(2*k) * (p * ((M:ℝ)^(2*n) * J))) ≤
      2 * ((n-1:ℕ):ℝ)^(2*(n+F)) * (C * (P:ℝ)^T) := by
    calc
      _ ≤ (p:ℝ)^(2*(n-1)) * (((n-1:ℕ):ℝ)^(2*(n+F)) * (p:ℝ)^(2*k) * (p * (C*(2*q^(2*(n:ℝ)+t))))) := by
        gcongr
      _ = (2*((n-1:ℕ):ℝ)^(2*(n+F))*C) *
        ((p:ℝ)^(2*((n:ℝ)-1)) * (p:ℝ)^(2*(k:ℝ)) * p * q^(2*(n:ℝ)+t)) := by
        rw [show 2*((n:ℝ)-1) = (2*(n-1):ℕ) by rw [Nat.cast_mul,Nat.cast_sub (by omega)]; norm_num,
          show 2*(k:ℝ) = (2*k:ℕ) by push_cast; ring, Real.rpow_natCast, Real.rpow_natCast]
        ring
      _ ≤ (2*((n-1:ℕ):ℝ)^(2*(n+F))*C) * (P:ℝ)^T := mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = _ := by ring
  have hrec := intervalPowerMoment_recurrence (n := n) (F := F) (k := k) (by omega) hnp hPp
    (show 0 < F+k by dsimp [F]; omega)
  refine hrec.trans_lt ?_
  have hconst : (4:ℝ) * (((n+F:ℕ):ℝ)^(2*n) * n.factorial * (2:ℝ)^(n*n) +
      ((n-1:ℕ):ℝ)^(2*(n+F))) < (20*(n:ℝ))^D := by exact_mod_cast vinogradov_step_constant n hn
  calc
    _ ≤ 2 * (((n+F:ℕ):ℝ)^(2*n) * (2*n.factorial*(2:ℝ)^(n*n)*(C*(P:ℝ)^T)) +
        2*((n-1:ℕ):ℝ)^(2*(n+F))*(C*(P:ℝ)^T)) := by gcongr
    _ = (4 * (((n+F:ℕ):ℝ)^(2*n)*n.factorial*(2:ℝ)^(n*n) + ((n-1:ℕ):ℝ)^(2*(n+F)))) *
      (C*(P:ℝ)^T) := by ring
    _ < _ := mul_lt_mul_of_pos_right hconst (mul_pos hC (Real.rpow_pos_of_pos hP' _))

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
