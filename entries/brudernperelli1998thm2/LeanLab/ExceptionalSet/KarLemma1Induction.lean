module

public import LeanLab.ExceptionalSet.KarLemma1InductionStep
public import LeanLab.ExceptionalSet.KarLemma1Range

/-! Vinogradov's strict bound for the count at the least exponent. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Karacuba 1971, page 243, Lemma 1 at the least moment order, as an
unconditional bound for the integer solution count. -/
theorem intervalPowerMoment_vinogradov (n l P : ℕ) (hn : 12 ≤ n) (hl : 0 < l) (hP : 0 < P) :
    let b := n*l+⌊((n*(n+1):ℕ):ℝ)/4+1⌋₊
    let D := ((n*(n+1):ℕ):ℝ)/2
    intervalPowerMoment n P b < (20*(n:ℝ))^(D*l) *
      (P:ℝ)^(2*(b:ℝ)-D+D*(1-1/(n:ℝ))^l) := by
  classical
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
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hnpos).mpr (by linarith))
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [one_div_pos.mpr hnpos]
  have step (a : ℕ) (ih : ∀ N : ℕ, 0 < N → intervalPowerMoment n N (B a) ≤ R a N)
      (N : ℕ) (hN : 0 < N) : intervalPowerMoment n N (B (a+1)) < R (a+1) N := by
    by_cases hr : N < (20*n)^max n (a+1)
    · have h := karLemma1_trivial_range n (a+1) (B (a+1)) N hn (by omega) hN hr
      change _ < (20*(n:ℝ))^(dPrinted*((a+1:ℕ):ℝ)) * (N:ℝ)^(2*(B (a+1):ℝ)-dPrinted+dPrinted*q^(a+1)) at h
      rw [hc, hd] at h
      exact (triv _ _).trans_lt h
    · obtain ⟨p,prime,hnp,hpow,hup,hrnd⟩ := karLemma1_prime_and_rounding n (a+1) N hn (by omega)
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
      have h := intervalPowerMoment_induction_step (n := n) (k := n*a) hn hnp hN hpow hrange hup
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
