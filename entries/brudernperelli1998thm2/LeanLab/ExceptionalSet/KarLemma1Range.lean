module

public import LeanLab.ExceptionalSet.Decomp1539a

/-! Elementary range of Karacuba 1971, page 243, Lemma 1.
AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- The trivial moment already lies below the printed bound in the elementary range. -/
theorem karLemma1_trivial_range (n l b P : ℕ) (hn : 12 ≤ n)
    (hl : 0 < l) (hP : 0 < P) (hrange : P < (20 * n) ^ max n l) :
    (P : ℝ) ^ (2*b) <
      (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2 +
          ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  let D : ℝ := ((n * (n + 1) : ℕ) : ℝ) / 2
  let q : ℝ := 1 - 1 / (n : ℝ)
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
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

/-- The bound on page 243 holds at every moment when the length is below
`(20 n) ^ max n l`. The trivial integral bound suffices in this range. -/
theorem karLemma1_elementary_range (n l b P : ℕ) (hn : 12 ≤ n)
    (hl : 0 < l) (hP : 0 < P) (hrange : P < (20 * n) ^ max n l) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^
          (2 * b) <
      (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2 +
          ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  have hpoint (α : Fin n → ℝ) :
      ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1))‖ ≤ (P:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_eC]
  let box := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict box) :=
    ⟨by simp [box, Real.volume_Icc_pi]⟩
  refine lt_of_le_of_lt ?_ (karLemma1_trivial_range n l b P hn hl hP hrange)
  calc
    _ ≤ ∫ _α in box, (P:ℝ)^(2*b) := MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => by positivity) (MeasureTheory.integrable_const _)
      (Filter.Eventually.of_forall fun α => pow_le_pow_left₀ (norm_nonneg _) (hpoint α) _)
    _ = _ := by simp [box, MeasureTheory.Measure.real, Real.volume_Icc_pi]

/-- At degree twelve and the second induction level the elementary count which
fixes twelve coordinates loses eleven twenty-fourths of a power of P. -/
theorem fixed_twelve_coordinates_insufficient (C : ℝ) :
    ∀ᶠ P : ℕ in Filter.atTop,
      C * (P : ℝ) ^ ((128 : ℝ) - 78 + 78 * (1 - 1 / (12 : ℝ)) ^ 2) <
        (P : ℝ) ^ (116 : ℝ) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 11/24)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hpow.eventually (Filter.eventually_gt_atTop C),
    Filter.eventually_gt_atTop (0 : ℕ)] with P hC hP
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  change C < (P : ℝ) ^ (11/24 : ℝ) at hC
  calc
    _ < (P : ℝ) ^ (11/24 : ℝ) * (P : ℝ) ^ ((128 : ℝ) - 78 + 78 * (1 - 1 / (12 : ℝ)) ^ 2) :=
      mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hp _)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- Prime and rounding bounds in the large length range of the mean value induction. -/
theorem karLemma1_prime_and_rounding (n l P : ℕ) (hn : 12 ≤ n)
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
    have hr : (12 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℝ)-2)]
  have hb : b ≤ 2*n*t := by
    have := Nat.mul_le_mul_left n hlt
    have := Nat.mul_le_mul_left n hnt
    dsimp [b]
    nlinarith
  have hsquare (r : ℕ) (hr : 4 ≤ r) : (16*n*r)^2 ≤ (20*n)^r := by
    induction r, hr using Nat.le_induction with
    | base =>
      have h0 : 16*n*4 ≤ (20*n)^2 := by nlinarith
      simpa [← pow_mul] using Nat.pow_le_pow_left h0 2
    | succ r hr ih =>
      have h2 : 16*n*(r+1) ≤ 2*(16*n*r) := by nlinarith
      calc
        _ ≤ (2*(16*n*r))^2 := Nat.pow_le_pow_left h2 2
        _ = (16*n*r)^2 * 4 := by ring
        _ ≤ (20*n)^r * (20*n) := Nat.mul_le_mul ih (by omega)
        _ = _ := (pow_succ _ _).symm
  have hbP : (8*b)^2 ≤ P := (Nat.pow_le_pow_left (by nlinarith : 8*b ≤ 16*n*t) 2).trans
    ((hsquare t (by omega)).trans hlarge)
  have hroot : y ≤ Real.sqrt P := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP1)
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 2 ≤ n by omega)
  have hbroot : (8:ℝ)*b ≤ Real.sqrt P := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast hbP)
  have hmul : (4:ℝ)*b*p ≤ P := by
    nlinarith [mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 4*(b:ℝ)),
      mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 8*(b:ℝ)),
      mul_le_mul_of_nonneg_right hbroot (Real.sqrt_nonneg P), Real.sq_sqrt hPpos.le]
  change (1 + (p : ℝ) / P) ^ (2*b) ≤ 2
  calc
    _ ≤ (Real.exp ((p : ℝ) / P)) ^ (2*b) := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp ((p : ℝ)/P)]) _
    _ = Real.exp ((2*b : ℕ) * ((p : ℝ)/P)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1/2) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ hPpos]
      push_cast
      linarith
    _ ≤ 2 := by
      rw [← Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.log_two_gt_d9]
end LeanLab.ExceptionalSet.U1539.KaracubaSplit
