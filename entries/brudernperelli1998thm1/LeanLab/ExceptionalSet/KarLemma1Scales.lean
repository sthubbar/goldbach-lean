module

public import Mathlib

/-! Scaling exponents in Vinogradov's mean value induction. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- The regular weight saves the required fraction of the preceding excess
exponent. A prime within a factor two of the root costs at most two to n squared. -/
theorem vinogradov_regular_scale {P p n D b E : ℝ} (hP : 0 < P) (hp : 0 < p)
    (hn : 0 < n) (hD : 2*D = n*(n+1)) (hE : 0 ≤ E) (hEn : E ≤ n*n)
    (hup : p ≤ 2*P^(1/n)) :
    p^(2*b) * (P^n * p^(D-n)) * (P/p)^(2*b-D+E) ≤
      (2:ℝ)^(n*n) * P^(2*(b+n)-D+E*(1-1/n)) := by
  let t := 2*b-D+E
  have hpow : p^(2*b) * (P^n * p^(D-n)) * (P/p)^t =
      P^(n+t) * p^(n*n-E) := by
    have he : n*n-E = 2*b + (D-n) - t := by dsimp [t]; nlinarith
    rw [he, Real.rpow_sub hp (2*b+(D-n)) t, Real.rpow_add hp (2*b) (D-n), Real.rpow_add hP, Real.div_rpow hP.le hp.le]
    ring
  rw [hpow]
  have htemp : p^(n*n-E) ≤ (2:ℝ)^(n*n) * P^((1/n)*(n*n-E)) := by
    calc
      _ ≤ (2*P^(1/n))^(n*n-E) := Real.rpow_le_rpow hp.le hup (by linarith)
      _ = (2:ℝ)^(n*n-E) * P^((1/n)*(n*n-E)) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hP.le _), Real.rpow_mul hP.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_nonneg hP.le _)
  calc
    _ ≤ P^(n+t) * ((2:ℝ)^(n*n) * P^((1/n)*(n*n-E))) :=
      mul_le_mul_of_nonneg_left htemp (Real.rpow_nonneg hP.le _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hP]
      congr 2
      dsimp [t]
      field_simp
      ring

/-- The restricted classes gain the same power saving from the lower bound on p. -/
theorem vinogradov_restricted_scale {P p n D b F k E : ℝ} (hP : 0 < P) (hp : 1 ≤ p)
    (hE : 0 ≤ E) (hF : D ≤ 2*F+1) (hb : b = F+k) (hlo : P^(1/n) ≤ p) :
    p^(2*(n-1)) * p^(2*k) * p * (P/p)^(2*n+(2*b-D+E)) ≤
      P^(2*(b+n)-D+E*(1-1/n)) := by
  have hpos : 0 < p := by linarith
  let t := 2*n+(2*b-D+E)
  have he : D-2*F-1-E = (2*(n-1)+2*k+1)-t := by dsimp [t]; linarith
  have hpow : p^(2*(n-1)) * p^(2*k) * p * (P/p)^t = P^t * p^(D-2*F-1-E) := by
    rw [he, Real.rpow_sub hpos, Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_one,
      Real.div_rpow hP.le hpos.le]
    ring
  rw [hpow]
  have hneg : p^(D-2*F-1-E) ≤ P^((1/n)*(-E)) := by
    calc
      _ ≤ p^(-E) := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
      _ ≤ (P^(1/n))^(-E) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hP _) hlo (by linarith)
      _ = _ := (Real.rpow_mul hP.le _ _).symm
  refine (mul_le_mul_of_nonneg_left hneg (Real.rpow_nonneg hP.le _)).trans (le_of_eq ?_)
  rw [← Real.rpow_add hP]
  congr 1
  dsimp [t]
  ring


/-- A single rounding factor bounds all real powers up to the largest moment
order, for the actual length obtained from integer division. -/
theorem interval_shortening_rpow {P p K : ℕ} (hP : 0 < P) (hp : 0 < p)
    (hr : (1 + (p:ℝ)/P)^K ≤ 2) (a : ℝ) (ha : 0 ≤ a) (haK : a ≤ K) :
    ((P/p+1 : ℕ):ℝ)^a ≤ 2 * ((P:ℝ)/p)^a := by
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hm : ((P/p+1 : ℕ):ℝ) ≤ ((P:ℝ)/p) * (1+(p:ℝ)/P) := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (P:ℝ)/p+1 := add_le_add_left Nat.cast_div_le 1
      _ = _ := by field_simp
  have h1 : (1:ℝ) ≤ 1 + p/P := by linarith [div_nonneg hp'.le hP'.le]
  have hpow : (1+(p:ℝ)/P)^a ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le h1 haK).trans (by simpa only [Real.rpow_natCast] using hr)
  calc
    _ ≤ (((P:ℝ)/p) * (1+(p:ℝ)/P))^a := Real.rpow_le_rpow (by positivity) hm ha
    _ = ((P:ℝ)/p)^a * (1+(p:ℝ)/P)^a := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_comm (2:ℝ)]; gcongr


end LeanLab.ExceptionalSet.U1539.KaracubaSplit
