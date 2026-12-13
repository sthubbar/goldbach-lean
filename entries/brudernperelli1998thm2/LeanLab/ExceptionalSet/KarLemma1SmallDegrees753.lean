module

public import LeanLab.ExceptionalSet.KarLemma1Induction

/-! The explicitly bounded power sum count for degrees down to two.
AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- The fixed prime multiplier fits the printed constant in every degree at least two. -/
private theorem step_constant (n : ℕ) (hn : 2 ≤ n) :
    let D := n*(n+1)/2
    let F := n*(n+1)/4+1
    4 * ((n+F)^(2*n) * n.factorial * 2^(n*n) + (n-1)^(2*(n+F))) < (20*n)^D := by
  by_cases h12 : 12 ≤ n
  · exact vinogradov_step_constant n h12
  · have h11 : n ≤ 11 := by omega
    interval_cases n <;> norm_num [Nat.factorial]

/-- The trivial moment already lies below the printed bound in the elementary range. -/
private theorem short_range (n l b P : ℕ) (hn : 2 ≤ n)
    (hl : 0 < l) (hP : 0 < P) (hrange : P < (20 * n) ^ max n l) :
    (P : ℝ) ^ (2*b) <
      (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2 +
          ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  let D : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2
  let q : ℝ := 1 - 1 / (n : ℝ)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hD : 0 < D := by dsimp [D]; positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    exact sub_nonneg.mpr ((div_le_one hnpos).mpr (by linarith))
  have hq1 : q < 1 := by dsimp [q]; linarith [one_div_pos.mpr hnpos]
  have hsave : 0 < 1 - q ^ l := sub_pos.mpr (pow_lt_one₀ hq hq1 (by omega))
  have hweight : (max n l : ℕ) * (1 - q ^ l) ≤ (l : ℝ) := by
    rcases le_total l n with h | h
    · rw [max_eq_left h]
      have hbern := one_add_mul_sub_le_pow (show -1 ≤ q by linarith) l
      have heq : q - 1 = -(1 / (n : ℝ)) := by dsimp [q]; ring
      rw [heq] at hbern
      have hs : 1 - q ^ l ≤ (l : ℝ) / n := by
        simp only [one_div, mul_neg] at hbern
        rw [div_eq_mul_inv]
        linarith
      have := (le_div_iff₀ hnpos).mp hs
      linarith
    · rw [max_eq_right h]
      nlinarith [mul_nonneg hlpos.le (pow_nonneg hq l)]
  have hlength : (P : ℝ) < (20 * n : ℝ) ^ (max n l) := by exact_mod_cast hrange
  have hbase : (1 : ℝ) ≤ 20 * n := by linarith
  have hfactor : (P : ℝ) ^ (D * (1 - q ^ l)) < (20 * n : ℝ) ^ (D * l) := by
    refine (Real.rpow_lt_rpow hPpos.le hlength (mul_pos hD hsave)).trans_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hbase
    nlinarith [mul_le_mul_of_nonneg_left hweight hD.le]
  let E : ℝ := (2 * b : ℝ) - D + D * q ^ l
  change _ < (20 * n : ℝ) ^ (D * l) * (P : ℝ) ^ E
  have he : D * (1 - q ^ l) + E = (2 * b : ℕ) := by dsimp [E]; push_cast; ring
  calc
    (P : ℝ) ^ (2 * b) = (P : ℝ) ^ (D * (1 - q ^ l) + E) := by rw [he, Real.rpow_natCast]
    _ = (P : ℝ) ^ (D * (1 - q ^ l)) * (P : ℝ) ^ E := Real.rpow_add hPpos _ _
    _ < _ := mul_lt_mul_of_pos_right hfactor (Real.rpow_pos_of_pos hPpos _)

/-- Prime and rounding bounds in the large length range of the mean value induction. -/
private theorem prime_and_rounding (n l P : ℕ) (hn : 2 ≤ n)
    (hlarge : (20 * n) ^ max n l ≤ P) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ P ≤ p ^ n ∧ (p : ℝ) ≤ 2 * (P : ℝ) ^ (1 / (n : ℝ)) ∧
      (1 + (p : ℝ) / P) ^ (2 * (n*l + ⌊((n * (n+1) : ℕ) : ℝ) / 4 + 1⌋₊)) ≤ 2 := by
  let t := max n l
  let b := n*l + ⌊((n * (n+1) : ℕ) : ℝ) / 4 + 1⌋₊
  have hnt : n ≤ t := le_max_left _ _
  have hlt : l ≤ t := le_max_right _ _
  have hn1 : 1 ≤ n := by omega
  have hbase : 1 ≤ 20*n := by omega
  have hP1 : 1 ≤ P := (Nat.one_le_pow _ _ (by omega)).trans hlarge
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  let y := (P : ℝ) ^ (1 / (n : ℝ))
  have hy : y ^ n = (P : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]
    simp [hnpos.ne']
  have hyn : 20 * n ≤ y := by
    apply le_of_not_gt
    intro h
    have hlt' := pow_lt_pow_left₀ h (by dsimp [y]; positivity) (by omega : n ≠ 0)
    rw [hy] at hlt'
    have hle : (20 * n)^n ≤ P := (Nat.pow_le_pow_right (by omega) hnt).trans hlarge
    exact (not_lt_of_ge (show (20*(n:ℝ))^n ≤ P by exact_mod_cast hle)) hlt'
  have hy2 : (2:ℝ) ≤ y := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn1]
  have hf : 2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hy2)
  obtain ⟨p, hp, hplo, hphi⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ (by omega)
  have hyp : y < (p : ℝ) := (Nat.lt_floor_add_one y).trans_le
    (by exact_mod_cast (show ⌊y⌋₊ + 1 ≤ p by omega))
  have hpn : n < p := by exact_mod_cast (show (n : ℝ) < p by linarith)
  have hup : (p : ℝ) ≤ 2*y := (show (p:ℝ) ≤ 2*(⌊y⌋₊:ℝ) by exact_mod_cast hphi).trans
    (by linarith [Nat.floor_le (by linarith : 0 ≤ y)])
  have hpow : P ≤ p^n := by
    exact_mod_cast (hy ▸ pow_le_pow_left₀ (by linarith : 0 ≤ y) hyp.le n : (P:ℝ) ≤ (p:ℝ)^n)
  refine ⟨p, hp, hpn, hpow, hup, ?_⟩
  have hF : ⌊((n * (n+1) : ℕ) : ℝ) / 4 + 1⌋₊ ≤ n*n := by
    apply Nat.floor_le_of_le
    push_cast
    have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  have hb : b ≤ 2*n*t := by
    have := Nat.mul_le_mul_left n hlt
    have := Nat.mul_le_mul_left n hnt
    dsimp [b]
    nlinarith
  have hsquare (r : ℕ) (hr : 3 ≤ r) : (12*n*r)^2 ≤ (20*n)^r := by
    induction r, hr using Nat.le_induction with
    | base =>
      have h := Nat.mul_le_mul_left (n*n) hn1
      nlinarith
    | succ r hr ih =>
      have h2 : 12*n*(r+1) ≤ 2*(12*n*r) := by nlinarith
      calc
        _ ≤ (2*(12*n*r))^2 := Nat.pow_le_pow_left h2 2
        _ = (12*n*r)^2 * 4 := by ring
        _ ≤ (20*n)^r * (20*n) := Nat.mul_le_mul ih (by omega)
        _ = _ := (pow_succ _ _).symm
  have hbP : (6*b)^2 ≤ P := by
    by_cases ht : 3 ≤ t
    · exact (Nat.pow_le_pow_left (by nlinarith : 6*b ≤ 12*n*t) 2).trans
        ((hsquare t ht).trans hlarge)
    · have hn2 : n = 2 := by omega
      have ht2 : t = 2 := by omega
      have hl2 : l ≤ 2 := by omega
      have hP' : 1600 ≤ P := by
        change (20 * n) ^ t ≤ P at hlarge
        rw [hn2, ht2] at hlarge
        norm_num at hlarge
        exact hlarge
      have hfloor : ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ≤ 2 := by
        rw [hn2]
        have hval : (((2 * (2 + 1) : ℕ) : ℝ) / 4 + 1) = (5 / 2 : ℝ) := by norm_num
        rw [hval]
        have hlt : ⌊(5 / 2 : ℝ)⌋₊ < 3 :=
          (Nat.floor_lt (by norm_num : 0 ≤ (5 / 2 : ℝ))).mpr (by norm_num)
        omega
      have hl4 : n * l ≤ 4 := by rw [hn2]; omega
      have hb6 : b ≤ 6 := by dsimp [b]; omega
      exact (Nat.pow_le_pow_left (by omega : 6*b ≤ 36) 2).trans (by omega)
  have hroot : y ≤ Real.sqrt P := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP1)
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 2 ≤ n by omega)
  have hbroot : (6:ℝ)*b ≤ Real.sqrt P := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast hbP)
  have hmul : (3:ℝ)*b*p ≤ P := by
    nlinarith [mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 3*(b:ℝ)),
      mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 6*(b:ℝ)),
      mul_le_mul_of_nonneg_right hbroot (Real.sqrt_nonneg P), Real.sq_sqrt hPpos.le]
  change (1 + (p : ℝ) / P) ^ (2*b) ≤ 2
  calc
    _ ≤ (Real.exp ((p : ℝ) / P)) ^ (2*b) := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp ((p : ℝ)/P)]) _
    _ = Real.exp ((2*b : ℕ) * ((p : ℝ)/P)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (2/3) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ hPpos]
      push_cast
      linarith
    _ ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.log_two_gt_d9]
/-- Substitution of the shorter mean value and rounding loses less than the
per-step factor in Karacuba's Lemma 1. -/
private theorem induction_step {n p P k : ℕ} [hp : Fact p.Prime]
    (hn : 2 ≤ n) (hnp : n < p) (hP : 0 < P) (hPp : P ≤ p^n)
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
  have hEn : E ≤ (n:ℝ)*n := by nlinarith [show 1 ≤ (n:ℝ) by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]]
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
      ((n-1:ℕ):ℝ)^(2*(n+F))) < (20*(n:ℝ))^D := by exact_mod_cast step_constant n hn
  calc
    _ ≤ 2 * (((n+F:ℕ):ℝ)^(2*n) * (2*n.factorial*(2:ℝ)^(n*n)*(C*(P:ℝ)^T)) +
        2*((n-1:ℕ):ℝ)^(2*(n+F))*(C*(P:ℝ)^T)) := by gcongr
    _ = (4 * (((n+F:ℕ):ℝ)^(2*n)*n.factorial*(2:ℝ)^(n*n) + ((n-1:ℕ):ℝ)^(2*(n+F)))) *
      (C*(P:ℝ)^T) := by ring
    _ < _ := mul_lt_mul_of_pos_right hconst (mul_pos hC (Real.rpow_pos_of_pos hP' _))

/-- The bound of Karacuba 1971, page 243, Lemma 1 at the least moment order,
extended to every degree at least two. -/
theorem intervalPowerMoment_vinogradov_from_two (n l P : ℕ) (hn : 2 ≤ n) (hl : 0 < l) (hP : 0 < P) :
    let b := n*l+⌊((n*(n+1):ℕ):ℝ)/4+1⌋₊
    let D := ((n*(n+1):ℕ):ℝ)/2
    intervalPowerMoment n P b < (20*(n:ℝ))^(D*l) *
      (P:ℝ)^(2*(b:ℝ)-D+D*(1-1/(n:ℝ))^l) := by
  classical
  by_cases h12 : 12 ≤ n
  · exact intervalPowerMoment_vinogradov n l P h12 hl hP
  intro bPrinted dPrinted
  let D := n*(n+1)/2
  let F := n*(n+1)/4+1
  let B (l : ℕ) := n*l+F
  let C (l : ℕ) := ((20*(n:ℝ))^D)^l
  let q : ℝ := 1-1/(n:ℝ)
  let E (l : ℕ) := (D:ℝ)*q^l
  let R (l P : ℕ) := C l * (P:ℝ)^(2*(B l:ℝ)-D+E l)
  have hfloor : ⌊((n*(n+1):ℕ):ℝ)/4+1⌋₊ = F := by
    rw [Nat.floor_add_one (by positivity), Nat.floor_div_ofNat, Nat.floor_natCast]
  have hd : dPrinted = (D:ℝ) := by
    apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    exact_mod_cast (Nat.div_mul_cancel n.two_dvd_mul_add_one).symm
  have hc (a : ℕ) : (20*(n:ℝ))^(dPrinted*(a:ℝ)) = C a := by
    rw [hd, Real.rpow_mul (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  have triv (r N : ℕ) : intervalPowerMoment n N r ≤ (N:ℝ)^(2*r) := by
    have base : intervalPowerMoment n N 0 = 1 := by simp only [intervalPowerMoment,Fintype.sum_unique,ite_true]
    simpa only [Nat.add_zero, base, mul_one] using intervalPowerMoment_add_le n N r 0
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hnpos).mpr (by linarith))
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [one_div_pos.mpr hnpos]
  have step (a : ℕ) (ih : ∀ N : ℕ, 0 < N → intervalPowerMoment n N (B a) ≤ R a N)
      (N : ℕ) (hN : 0 < N) : intervalPowerMoment n N (B (a+1)) < R (a+1) N := by
    by_cases hr : N < (20*n)^max n (a+1)
    · have h := short_range n (a+1) (B (a+1)) N hn (by omega) hN hr
      change _ < (20*(n:ℝ))^(dPrinted*((a+1:ℕ):ℝ)) * (N:ℝ)^(2*(B (a+1):ℝ)-dPrinted+dPrinted*q^(a+1)) at h
      rw [hc, hd] at h
      exact (triv _ _).trans_lt h
    · obtain ⟨p,prime,hnp,hpow,hup,hrnd⟩ := prime_and_rounding n (a+1) N hn (by omega)
      have : Fact p.Prime := ⟨prime⟩
      have hrange : (N:ℝ)^(1/(n:ℝ)) ≤ p := by
        calc
          _ ≤ ((p:ℝ)^n)^(1/(n:ℝ)) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) (by positivity)
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp [hnpos.ne']
      have hlen : B (a+1) = n + (F+n*a) := by dsimp [B]; rw [Nat.mul_succ]; omega
      have hlen' : n+F+n*a = B (a+1) := by omega
      have hb : F+n*a = B a := Nat.add_comm _ _
      rw [hfloor] at hrnd
      change (1+(p:ℝ)/N)^(2*B (a+1)) ≤ 2 at hrnd
      rw [hlen] at hrnd
      have hIH := ih (N/p+1) (Nat.zero_lt_succ _)
      change intervalPowerMoment n (N/p+1) (B a) ≤ C a * ((N/p+1:ℕ):ℝ)^(2*(B a:ℝ)-D+E a) at hIH
      rw [← hb] at hIH
      have h := induction_step (n := n) (k := n*a) hn hnp hN hpow hrange hup
        (C a) (E a) (by dsimp [C]; positivity)
        (by dsimp [E]; positivity)
        (by dsimp [E]; exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1) (Nat.cast_nonneg D)).trans_eq (mul_one _))
        hrnd hIH
      change intervalPowerMoment n N (n+F+n*a) < (20*(n:ℝ))^D *
        (C a * (N:ℝ)^(2*((F+n*a:ℕ)+ (n:ℝ))-D+E a*(1-1/(n:ℝ)))) at h
      rw [hlen', hb] at h
      refine h.trans_le (le_of_eq ?_)
      have he : E (a+1) = E a*q := by simp [E,pow_succ,mul_assoc]
      have hbr : (B (a+1):ℝ) = (B a:ℝ)+n := by
        rw [hlen, hb, Nat.cast_add]; ring
      dsimp only [R]
      rw [hbr,he,show C (a+1) = (20*(n:ℝ))^D * C a from by simp [C,pow_succ,mul_comm]]
      ring
  have weak (a : ℕ) : ∀ N : ℕ, 0 < N → intervalPowerMoment n N (B a) ≤ R a N := by
    induction a with
    | zero =>
      intro N _
      simpa [R,C,E, ← Real.rpow_natCast, Nat.cast_mul] using triv (B 0) N
    | succ a ih => exact fun N hN => (step a ih N hN).le
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  change intervalPowerMoment n P (n*(a+1)+⌊((n*(n+1):ℕ):ℝ)/4+1⌋₊) <
    (20*(n:ℝ))^(dPrinted*((a+1:ℕ):ℝ)) * (P:ℝ)^(2*(bPrinted:ℝ)-dPrinted+dPrinted*q^(a+1))
  dsimp only [bPrinted]
  rw [hfloor,hc,hd]
  exact step a (weak a) P hP



end LeanLab.ExceptionalSet.U1539.KaracubaSplit
