module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import LeanLab.LPZ2007.ZeroFamily373
public import LeanLab.LPZ2007.Density637837GrahamLeaves
public import LeanLab.LanguascoPintzZaccagnini2007.JutilaLeftLine864
public import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
public import LeanLab.LPZ2007.Detector407
public import LeanLab.LPZ2007.Pseudo407
public import LeanLab.PNTPort.BVMax.CoprimeHarm
public import LeanLab.HeathBrown1985.DivisorEps
public import LeanLab.PNTPort.BV.PolyaVinogradov
public import LeanLab.PNTPort.DirichletZF.Growth
public import LeanLab.ChenExplicit.Bridge
public import LeanLab.HardyLittlewood1923.ExponentialMellin
public import LeanLab.HeathBrown1985.Elementary

/-!
The detector and averaged Gram estimates of Jutila 1977 pages 48 to 54.
DOI https://doi.org/10.7146/math.scand.a-11701.
The detector estimates reuse the finite arguments from DetectorMass780.
The coefficient energy uses Graham 1978 page 84.
DOI https://doi.org/10.1016/0022-314x%2878%2990010-0.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.Density637

open Finset Real Complex

attribute [local instance] Classical.propDecidable

/-- Jutila page 54, C of n and chi, with R equal to D to the one hundredth.
The product is psi of gcd n r. Only squarefree r coprime to q occur. -/
noncomputable def pseudo (D : ℝ) (q n : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 ⌊D ^ (1 / 100 : ℝ)⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q),
    (∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℝ))) / r

/-- Jutila page 50, display 2.11, the constant detector term.
At n equal to one every pseudcharacter factor equals one. -/
theorem pseudo_one (D : ℝ) (q : ℕ) :
    pseudo D q 1 =
      ∑ r ∈ (Icc 1 ⌊D ^ (1 / 100 : ℝ)⌋₊).filter
        (fun r => Squarefree r ∧ Nat.Coprime r q), (1 : ℝ) / r := by
  simp [pseudo]

/-- Jutila page 50, display 2.9, and page 52, the finite polynomial support.
The parameters are z1 equal to D to the 57 over 100 and Y equal to D to the 28 over 25. -/
noncomputable def support (D : ℝ) : Finset ℕ :=
  (Icc 1 ⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊).filter
    (fun n => D ^ (57 / 100 : ℝ) < (n : ℝ))

/-- Jutila page 50, display 2.9, divided by log D.
The sieve coefficient is the proved data definition from Detector407. -/
noncomputable def coefficient (X H D : ℝ) (n : ℕ) : ℂ :=
  (Detector407.sieveCoefficient (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) n : ℂ) *
    (Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) : ℂ) *
      (n : ℂ) ^ (-(1 - H / Real.log X) : ℂ) / (Real.log D : ℂ)

/-- Jutila pages 53 and 54, display 3.7, the character dependent vector.
The coefficient magnitude q over phi q is included in the vector itself. -/
noncomputable def vector (X H D : ℝ)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  ((z.1 : ℝ) / z.1.totient : ℂ) * (pseudo D z.1 n : ℂ) * z.2.1 n *
    (n : ℂ) ^ (-(z.2.2 - (1 - H / Real.log X : ℂ)))

/-- Jutila page 52, display 3.3, the positive smoothing weight.
The pseudcharacter factors are retained in the evaluation vectors. -/
noncomputable def window (ξ η : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (-(n : ℝ) / Real.exp η) - Real.exp (-(n : ℝ) / Real.exp ξ)) / n

/-- Jutila page 52, display 3.3, positivity on the polynomial support. -/
theorem window_pos {ξ η : ℝ} (hξη : ξ < η) {n : ℕ} (hn : 0 < n) :
    0 < window ξ η n := by
  apply div_pos
  · exact Detector407.exponential_window_pos (Real.exp_pos _)
      (Real.exp_lt_exp.mpr hξη) (by exact_mod_cast hn)
  · exact_mod_cast hn

/-- Jutila page 50, display 2.9, every polynomial index is positive. -/
theorem support_pos {D : ℝ} {n : ℕ} (hn : n ∈ support D) : 0 < n := by
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1

end LeanLab.LPZ2007.Density637

namespace LeanLab.LPZ2007.SplitDensity837

open Finset Real Complex Filter MeasureTheory
open scoped Topology

attribute [local instance] Classical.propDecidable Classical.decEq

/-- P0045 pages 4 and 5, display 8, and Jutila page 51, the bounded modulus case.
For bounded modulus and height the exceptional strip eventually contains no zeros.
This follows from finiteness and the strict inequality Re rho less than one. -/
theorem bounded_moduli_empty837 (H T M : ℝ) :
    ∃ X0 : ℝ, ∀ X P : ℝ, X0 ≤ X → P ≤ M → EZero X H T P = ∅ := by
  let S := EZero (Real.exp 1) 1 T M
  have hfinite : S.Finite := ZeroFamily373.EZero_finite _ _ _ _
  have hlim : Tendsto (fun X : ℝ => H / Real.log X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hgap : ∀ᶠ X : ℝ in atTop, ∀ z ∈ S, H / Real.log X < 1 - z.2.2.re := by
    apply hfinite.eventually_all.2
    intro z hz
    have hlt := ZeroFamily373.primitive_zero_re_lt_one hz.1 z.2.1 hz.2.2.1 hz.2.2.2.1
    exact hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - z.2.2.re))
  have hsmall : ∀ᶠ X : ℝ in atTop, H / Real.log X < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 (hgap.and hsmall)
  refine ⟨X0, fun X P hX hP => Set.eq_empty_iff_forall_notMem.2 ?_⟩
  intro z hz
  obtain ⟨hg, hs⟩ := hX0 X hX
  have hzS : z ∈ S := by
    refine ⟨hz.1, hz.2.1.trans hP, hz.2.2.1, hz.2.2.2.1, ?_, hz.2.2.2.2.2⟩
    simp only [Real.log_exp, div_one, sub_self]
    linarith [hz.2.2.2.2.1]
  have := hg z hzS
  linarith [hz.2.2.2.2.1]

open Classical in
/-- Jutila 1977 pages 50 to 52, displays 2.11 and 3.2.
The coprime squarefree reciprocal mass is at least half the coprime
harmonic lower bound, uniformly in the modulus and cutoff. -/
theorem jutila_squarefree_harmonic837 (q Q : ℕ) (hq : 1 ≤ q) :
    (q.totient : ℝ) / q * Real.log (Q + 1) ≤
      2 * ∑ r ∈ (Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime r q), (1 : ℝ) / r := by
  classical
  let U := (Icc 1 Q).filter (fun n => Nat.Coprime n q)
  let S := (Icc 1 Q).filter (fun r => Squarefree r ∧ Nat.Coprime r q)
  choose b a hba hsq using fun n : ℕ => exists_sq_mul_squarefree n
  let f (n : ℕ) := (b n, a n)
  have hmap (n) (hn : n ∈ U) : f n ∈ (Icc 1 Q) ×ˢ S := by
    obtain ⟨hI, hc⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hI
    have ha : a n ∣ n := ⟨b n ^ 2, (hba n).symm.trans (mul_comm _ _)⟩
    have hb : b n ∣ n := ⟨b n * a n, (hba n).symm.trans (by ring)⟩
    have hap : 0 < a n := Nat.pos_of_dvd_of_pos ha hn1
    have hbp : 0 < b n := Nat.pos_of_dvd_of_pos hb hn1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hbp, (Nat.le_of_dvd hn1 hb).trans hnQ⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hap, (Nat.le_of_dvd hn1 ha).trans hnQ⟩, hsq n,
        Nat.Coprime.of_dvd_left ha hc⟩⟩
  have hinj : Set.InjOn f U := by
    intro n _ m _ he
    have hb := congrArg Prod.fst he
    have ha := congrArg Prod.snd he
    exact (hba n).symm.trans ((congrArg₂ (fun i j : ℕ => i ^ 2 * j) hb ha).trans (hba m))
  let g (z : ℕ × ℕ) : ℝ := (1 / ((z.1 : ℝ) * z.1)) * (1 / (z.2 : ℝ))
  have hs : 0 ≤ ∑ r ∈ S, (1 : ℝ) / r := by positivity
  have htwo : (∑ i ∈ Icc 1 Q, 1 / ((i : ℝ) * i)) ≤ 2 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    · have hp : 1 ≤ Q := by omega
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have hh := LeanLab.ChenExplicit.sum_inv_sq_le 2 (Q + 1) (by decide)
      norm_num at hh ⊢
      linarith
  calc _ ≤ ∑ n ∈ U, (1 : ℝ) / n := LeanLab.PNTPort.BVMax.coprime_harm_ge q Q hq
       _ = ∑ z ∈ U.image f, g z := by
         rw [sum_image hinj]
         apply sum_congr rfl
         intro n _
         have he : (b n : ℝ) ^ 2 * a n = n := by exact_mod_cast hba n
         change 1 / (n : ℝ) = 1 / ((b n : ℝ) * b n) * (1 / (a n : ℝ))
         calc _ = 1 / ((b n : ℝ) ^ 2 * a n) := congrArg (fun v : ℝ => 1 / v) he.symm
              _ = _ := by rw [sq, one_div, mul_inv]; ring
       _ ≤ ∑ z ∈ (Icc 1 Q) ×ˢ S, g z := by
         apply sum_le_sum_of_subset_of_nonneg
         · exact image_subset_iff.mpr hmap
         · intro z _ _
           dsimp [g]
           positivity
       _ = (∑ i ∈ Icc 1 Q, 1 / ((i : ℝ) * i)) * ∑ r ∈ S, (1 : ℝ) / r := by
         rw [sum_product, sum_mul]
         exact sum_congr rfl fun i _ => by simp only [g, mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_right htwo hs

/-- Jutila 1977 pages 50 and 52, displays 2.11 and 3.2.
After the factor q over phi q the constant pseudocharacter coefficient
is at least log D over 200. No lower bound on phi q over q is needed. -/
theorem jutila_pseudo_one_lower837 {D : ℝ} (hD : 1 < D) (q : ℕ) (hq : 1 ≤ q) :
    Real.log D / 200 ≤ ((q : ℝ) / q.totient) * Density637.pseudo D q 1 := by
  rw [Density637.pseudo_one]
  let R := D ^ (1 / 100 : ℝ)
  have hRp : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hlog : (1 / 100 : ℝ) * Real.log D ≤ Real.log ((⌊R⌋₊ : ℝ) + 1) := by
    rw [← Real.log_rpow (by linarith : 0 < D)]
    exact Real.log_le_log hRp (Nat.lt_floor_add_one R).le
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := jutila_squarefree_harmonic837 q ⌊R⌋₊ hq
  have hprod := mul_le_mul_of_nonneg_left hlog (div_nonneg hφ.le hqR.le)
  have htotal := mul_le_mul_of_nonneg_left (hprod.trans hh) (div_nonneg hqR.le hφ.le)
  have hc : ((q : ℝ) / q.totient) * ((q.totient : ℝ) / q * (1 / 100 * Real.log D)) =
      1 / 100 * Real.log D := by field_simp
  rw [hc] at htotal
  dsimp [R] at htotal
  linarith only [htotal]

/-- Jutila 1977 pages 50 to 52, displays 2.9 and 3.2.
The common horizontal shift cancels in each nonzero Fourier index. -/
theorem jutila_detector_term837 (X H D : ℝ)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) {n : ℕ} (hn : 0 < n) :
    Density637.coefficient X H D n * Density637.vector X H D z n =
      (Detector407.sieveCoefficient (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) n : ℂ) *
        (Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) : ℂ) *
        ((z.1 : ℝ) / z.1.totient : ℂ) * (Density637.pseudo D z.1 n : ℂ) * z.2.1 n *
        (n : ℂ) ^ (-z.2.2) / (Real.log D : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℂ) ^ (-(1 - H / Real.log X) : ℂ) *
      (n : ℂ) ^ (-(z.2.2 - (1 - H / Real.log X : ℂ))) = (n : ℂ) ^ (-z.2.2) := by
    rw [← Complex.cpow_add _ _ hn0]
    congr 1
    ring
  unfold Density637.coefficient Density637.vector
  rw [← he]
  ring

/-- Jutila 1977 pages 50 to 52, displays 2.11 and 3.2.
The normalized constant term of the smoothed polynomial is bounded
below by exp of minus one over 200 uniformly in the character. -/
theorem jutila_detector_one837 (X H : ℝ) {D : ℝ} (hD : 1 < D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) :
    Real.exp (-1) / 200 ≤ ‖Density637.coefficient X H D 1 * Density637.vector X H D z 1‖ := by
  have hDp : 0 < D := by linarith
  have hlog := Real.log_pos hD
  have hY : 1 ≤ D ^ (28 / 25 : ℝ) := Real.one_le_rpow hD.le (by norm_num)
  have hsm : Real.exp (-1) ≤ Real.exp (-(1 : ℝ) / D ^ (28 / 25 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm := jutila_pseudo_one_lower837 hD z.1 hq
  have he := Detector407.sieveCoefficient_small (z1 := D ^ (57 / 100 : ℝ)) (z2 := D ^ (29 / 50 : ℝ)) (n := 1)
    (by simpa only [Nat.cast_one] using (Real.one_le_rpow hD.le (by norm_num : (0 : ℝ) ≤ 57 / 100)))
  rw [jutila_detector_term837 _ _ _ _ (by decide), he]
  have hp : 0 ≤ Density637.pseudo D z.1 1 := by rw [Density637.pseudo_one]; positivity
  simp only [ite_true, Nat.cast_one, Complex.ofReal_one, one_mul, Complex.one_cpow, mul_one,
    map_one, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_pos hlog, abs_of_pos (Real.exp_pos _)]
  have hφ : (0 : ℝ) < z.1.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < z.1 := by exact_mod_cast hq
  rw [abs_of_nonneg (Nat.cast_nonneg z.1), Complex.norm_natCast]
  rw [le_div_iff₀ hlog]
  have hprod := mul_le_mul hsm hm (by positivity) (Real.exp_pos _).le
  linarith only [hprod]

/-- Jutila 1977 page 49, displays 2.5 and 2.6.
The logarithmic sieve weight has absolute value at most one. -/
theorem jutila_weight_abs837 {z1 z2 : ℝ} (h1 : 0 < z1) (hz : z1 < z2) (d : ℕ) :
    |Detector407.sieveWeight z1 z2 d| ≤ 1 := by
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  unfold Detector407.sieveWeight
  split_ifs with ha hb
  · exact hμ
  · have hdp : (0 : ℝ) < d := lt_trans h1 (lt_of_not_ge ha)
    have hlog := Real.log_pos ((one_lt_div h1).mpr hz)
    have hratio : Real.log (z2 / d) ≤ Real.log (z2 / z1) :=
      Real.log_le_log (div_pos (h1.trans hz) hdp) (div_le_div_of_nonneg_left (h1.trans hz).le h1 (le_of_not_ge ha))
    have hpos := Real.log_nonneg ((one_le_div hdp).mpr hb)
    rw [abs_div, abs_mul, abs_of_pos hlog, abs_of_nonneg hpos, div_le_one hlog]
    exact (mul_le_of_le_one_left hpos hμ).trans hratio
  · simp

/-- Jutila 1977 pages 49 and 50. The absolute divisor coefficient is at
most the upper sieve cutoff for every integer, uniformly in that integer. -/
theorem jutila_sieve_abs837 {z1 z2 : ℝ} (h1 : 0 < z1) (hz : z1 < z2) (n : ℕ) :
    |Detector407.sieveCoefficient z1 z2 n| ≤ z2 := by
  classical
  let S := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2)
  have hsub : S ⊆ Icc 1 ⌊z2⌋₊ := by
    intro d hd
    obtain ⟨hn, hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hn, Nat.le_floor hb⟩
  have heq : Detector407.sieveCoefficient z1 z2 n =
      ∑ d ∈ S, Detector407.sieveWeight z1 z2 d := by
    unfold Detector407.sieveCoefficient
    symm
    apply sum_subset (filter_subset _ _)
    intro d hn hd
    apply Detector407.sieveWeight_large hz.le
    exact lt_of_not_ge fun h => hd (mem_filter.mpr ⟨hn, h⟩)
  rw [heq]
  calc _ ≤ ∑ d ∈ S, |Detector407.sieveWeight z1 z2 d| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum fun d _ => jutila_weight_abs837 h1 hz d
       _ = S.card := by simp
       _ ≤ (⌊z2⌋₊ : ℝ) := by exact_mod_cast (show S.card ≤ ⌊z2⌋₊ by simpa using card_le_card hsub)
       _ ≤ z2 := Nat.floor_le (h1.trans hz).le

/-- Jutila 1977 pages 50 and 54. Each pseudocharacter summand has absolute
value at most one. The whole coefficient costs at most the r cutoff. -/
theorem jutila_pseudo_abs837 {D : ℝ} (hD : 0 ≤ D) (q n : ℕ) :
    |Density637.pseudo D q n| ≤ D ^ (1 / 100 : ℝ) := by
  classical
  let R := D ^ (1 / 100 : ℝ)
  let S := (Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q)
  have hterm (r : ℕ) (hr : r ∈ S) :
      |(∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℝ))) / r| ≤ 1 := by
    have hrp := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hgp := Nat.gcd_pos_of_pos_right n hrp
    have hprod := Nat.le_of_dvd hgp (Nat.prod_primeFactors_dvd (Nat.gcd n r))
    rw [abs_div, show |(r : ℝ)| = r from abs_of_nonneg (Nat.cast_nonneg r), div_le_one (by exact_mod_cast hrp : (0 : ℝ) < r),
      abs_prod]
    calc _ ≤ ∏ p ∈ (Nat.gcd n r).primeFactors, (p : ℝ) := by
             apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
             intro p hp
             have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
             exact abs_le.mpr ⟨by linarith, by linarith⟩
         _ ≤ r := by
             rw [← Nat.cast_prod]
             exact_mod_cast hprod.trans (Nat.le_of_dvd hrp (Nat.gcd_dvd_right _ _))
  unfold Density637.pseudo
  calc _ ≤ ∑ r ∈ S, |(∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℝ))) / r| :=
          abs_sum_le_sum_abs _ _
       _ ≤ ∑ _ ∈ S, (1 : ℝ) := sum_le_sum hterm
       _ = S.card := by simp
       _ ≤ (⌊R⌋₊ : ℝ) := by
         have hh : S.card ≤ (Icc 1 ⌊R⌋₊).card := card_le_card (filter_subset _ _)
         simp at hh
         exact_mod_cast hh
       _ ≤ _ := Nat.floor_le (Real.rpow_nonneg hD _)

/-- Jutila 1977 pages 50 to 52. The normalized smoothed terms have a
uniform exponential majorant whenever the zero is in the right half plane. -/
theorem jutila_detector_majorant837 (X H : ℝ) {D : ℝ} (hD : Real.exp 1 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) (hqD : (z.1 : ℝ) ≤ D)
    (hρ : 0 ≤ z.2.2.re) {n : ℕ} (hn : 0 < n) :
    ‖Density637.coefficient X H D n * Density637.vector X H D z n‖ ≤
      D ^ 3 * Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) := by
  have hD1 : 1 < D := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hDp : 0 < D := by linarith
  have hL : 1 ≤ Real.log D := (Real.le_log_iff_exp_le hDp).mpr hD
  have hp : (D ^ (57 / 100 : ℝ)) < D ^ (29 / 50 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
  have hw := (jutila_sieve_abs837 (Real.rpow_pos_of_pos hDp _) hp n).trans
    (show D ^ (29 / 50 : ℝ) ≤ D by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num : (29 / 50 : ℝ) ≤ 1))
  have hpseudo := (jutila_pseudo_abs837 hDp.le z.1 n).trans
    (show D ^ (1 / 100 : ℝ) ≤ D by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num : (1 / 100 : ℝ) ≤ 1))
  have hφ : (1 : ℝ) ≤ z.1.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (z.1 : ℝ) / z.1.totient ≤ D := (div_le_self (Nat.cast_nonneg _) hφ).trans hqD
  have hpow : ‖(n : ℂ) ^ (-z.2.2)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hqabs : |(z.1 : ℝ)| = (z.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [jutila_detector_term837 _ _ _ _ hn]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    hqabs, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < Real.log D)]
  apply (div_le_self (by positivity) hL).trans
  calc _ ≤ D * Real.exp (-(n : ℝ) / D ^ (28 / 25 : ℝ)) * D * D * 1 * 1 := by
             gcongr
             exact z.2.1.norm_le_one _
       _ = _ := by ring

/-- Jutila 1977 page 52, before display 3.2. The exponential tail above
the floor of Y times A is at most Y plus one times exp of minus A. -/
theorem jutila_exponential_tail837 {Y : ℝ} (hY : 0 < Y) (A : ℝ) :
    Summable (fun k : ℕ => Real.exp (-((⌊Y * A⌋₊ + 1 + k : ℕ) : ℝ) / Y)) ∧
    (∑' k : ℕ, Real.exp (-((⌊Y * A⌋₊ + 1 + k : ℕ) : ℝ) / Y)) ≤
      (Y + 1) * Real.exp (-A) := by
  let t := Real.exp (-(1 / Y))
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hY))
  have hg := summable_geometric_of_lt_one ht.le ht1
  have hdom (k : ℕ) : Real.exp (-((⌊Y * A⌋₊ + 1 + k : ℕ) : ℝ) / Y) ≤ Real.exp (-A) * t ^ k := by
    dsimp [t]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    rw [div_le_iff₀ hY]
    have hfloor := Nat.lt_floor_add_one (Y * A)
    field_simp
    linarith
  have hs := (hg.mul_left (Real.exp (-A))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hdom
  refine ⟨hs, ?_⟩
  apply (hs.tsum_le_tsum hdom (hg.mul_left _)).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht.le ht1, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hexp := Real.add_one_le_exp (1 / Y)
  have hratio : t ≤ Y / (Y + 1) := by
    dsimp [t]
    rw [Real.exp_neg]
    have h := inv_anti₀ (by positivity : 0 < 1 / Y + 1) hexp
    exact h.trans_eq (by field_simp; ring)
  rw [inv_le_comm₀ (by linarith : 0 < 1 - t) (by positivity : 0 < Y + 1)]
  have hh := (le_div_iff₀ (by positivity : 0 < Y + 1)).mp hratio
  rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < Y + 1)]
  linarith

/-- Jutila 1977 page 52, the upper truncation before display 3.2.
The entire omitted tail of the smoothed detector has norm at most two
over D, uniformly in the right half plane and the permitted conductors. -/
theorem jutila_detector_tail837 (X H : ℝ) {D : ℝ} (hD : Real.exp 6 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) (hqD : (z.1 : ℝ) ≤ D)
    (hρ : 0 ≤ z.2.2.re) :
    let K := ⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊
    let f := fun n => Density637.coefficient X H D n * Density637.vector X H D z n
    Summable (fun k : ℕ => f (K + 1 + k)) ∧
      ‖∑' k : ℕ, f (K + 1 + k)‖ ≤ 2 / D := by
  intro K f
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  have hD1 : Real.exp 1 ≤ D := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 6)).trans hD
  have hone : 1 ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)).trans hD
  have hL := (Real.le_log_iff_exp_le hD0).mpr hD
  let Y := D ^ (28 / 25 : ℝ)
  have hY : 0 < Y := Real.rpow_pos_of_pos hD0 _
  obtain ⟨hg, htail⟩ := jutila_exponential_tail837 hY (Real.log D ^ 2)
  have hdom (k : ℕ) : ‖f (K + 1 + k)‖ ≤ D ^ 3 * Real.exp (-((K + 1 + k : ℕ) : ℝ) / Y) :=
    jutila_detector_majorant837 X H hD1 z hq hqD hρ (by omega)
  have hs := Summable.of_norm_bounded (hg.mul_left (D ^ 3)) hdom
  refine ⟨hs, ?_⟩
  have hex : Real.exp (-(Real.log D ^ 2)) ≤ (D ^ 6)⁻¹ := by
    rw [← Real.exp_log hD0] at ⊢
    rw [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
    norm_num
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log D) (by linarith : 0 ≤ Real.log D - 6)]
  have hY2 : Y ≤ D ^ 2 := by
    rw [show D ^ 2 = D ^ (2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have hy' : Y + 1 ≤ 2 * D ^ 2 := by nlinarith [sq_nonneg (D - 1)]
  calc _ ≤ ∑' k : ℕ, ‖f (K + 1 + k)‖ := norm_tsum_le_tsum_norm hs.norm
       _ ≤ ∑' k : ℕ, D ^ 3 * Real.exp (-((K + 1 + k : ℕ) : ℝ) / Y) :=
         hs.norm.tsum_le_tsum hdom (hg.mul_left _)
       _ ≤ D ^ 3 * ((Y + 1) * Real.exp (-(Real.log D ^ 2))) := by
         rw [tsum_mul_left]
         exact mul_le_mul_of_nonneg_left htail (by positivity)
       _ ≤ D ^ 3 * ((2 * D ^ 2) * (D ^ 6)⁻¹) := by
         gcongr
       _ = 2 / D := by field_simp

/-- Jutila 1977 pages 50 and 52, displays 2.9 and 3.2. The full smoothed
series is the sum of its constant term, the finite detector and the
exponential tail. This identity uses the native support and coefficients. -/
theorem jutila_detector_decomposition837 (X H : ℝ) {D : ℝ} (hD : Real.exp 6 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hq : 1 ≤ z.1) (hqD : (z.1 : ℝ) ≤ D)
    (hρ : 0 ≤ z.2.2.re) :
    let K := ⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊
    let f := fun n => Density637.coefficient X H D n * Density637.vector X H D z n
    Summable f ∧ (∑' n, f n) = f 1 + (∑ n ∈ Density637.support D, f n) +
      ∑' k : ℕ, f (K + 1 + k) := by
  classical
  intro K f
  obtain ⟨hs, _⟩ := jutila_detector_tail837 X H hD z hq hqD hρ
  have hs' : Summable (fun k => f (k + (K + 1))) := by simpa only [Nat.add_comm] using hs
  have hf := (summable_nat_add_iff (K + 1)).mp hs'
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hD
  have hL : 6 ≤ Real.log D := (Real.le_log_iff_exp_le hD0).mpr hD
  have hD1 : 1 ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)).trans hD
  have hY := Real.one_le_rpow hD1 (by norm_num : (0 : ℝ) ≤ 28 / 25)
  have hZ := Real.one_le_rpow hD1 (by norm_num : (0 : ℝ) ≤ 57 / 100)
  have hK : 1 ≤ K := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hY (by nlinarith))
  have hin : 1 ∈ range (K + 1) := by simp; omega
  have hsub : Density637.support D ⊆ (range (K + 1)).erase 1 := by
    intro n hn
    obtain ⟨hm, hz⟩ := mem_filter.mp hn
    obtain ⟨_, hhi⟩ := mem_Icc.mp hm
    apply mem_erase.mpr
    refine ⟨?_, mem_range.mpr (Nat.lt_succ_of_le hhi)⟩
    rintro rfl
    norm_num at hz
    linarith
  have hlow : ∑ n ∈ Density637.support D, f n = ∑ n ∈ (range (K + 1)).erase 1, f n := by
    apply sum_subset hsub
    intro n hn hnot
    have hz : (n : ℝ) ≤ D ^ (57 / 100 : ℝ) := by
      by_contra hh
      have hgt := lt_of_not_ge hh
      have hn1 : 1 ≤ n := by exact_mod_cast (le_trans hZ hgt.le)
      have hh' := mem_range.mp (mem_erase.mp hn).2
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, Nat.lt_succ_iff.mp hh'⟩, hgt⟩)
    have he := Detector407.sieveCoefficient_small (z2 := D ^ (29 / 50 : ℝ)) hz
    simp [f, Density637.coefficient, he, (mem_erase.mp hn).1]
  refine ⟨hf, ?_⟩
  rw [hlow, add_sum_erase _ _ hin]
  simpa only [Nat.add_comm] using (Summable.sum_add_tsum_nat_add (K + 1) hf).symm

/-- Jutila 1977 pages 50 to 52, Lemma 6 and display 3.2.
Smallness of the full smoothed series at the zero implies the exact
finite detector bound. The contour estimate is the analytic hypothesis. -/
theorem jutila_zero_detector_of_smooth837
    (hsmooth : ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ, ∀ X P : ℝ,
      X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
        ∀ z ∈ EZero X H T P,
          ‖∑' n, Density637.coefficient X H (P ^ 2 * T) n *
            Density637.vector X H (P ^ 2 * T) z n‖ ≤ Real.exp (-1) / 800) :
    ∃ c : ℝ, 0 < c ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
          c ≤ ‖∑ n ∈ Density637.support (P ^ 2 * T), Density637.coefficient X H (P ^ 2 * T) n *
            Density637.vector X H (P ^ 2 * T) z n‖ := by
  refine ⟨Real.exp (-1) / 400, by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨Xc, D0, hc⟩ := hsmooth H T hH hT
  let M := max D0 (max (Real.exp 6) (1600 / Real.exp (-1)))
  obtain ⟨Xb, hb⟩ := bounded_moduli_empty837 H T M
  refine ⟨max Xc (max Xb (Real.exp H)), ?_⟩
  intro X P hX hP hTP hPX z hz
  have hmax := (le_max_right Xc (max Xb (Real.exp H))).trans hX
  have hPM : M ≤ P := by
    by_contra hh
    rw [hb X P ((le_max_left _ _).trans hmax) (le_of_not_ge hh)] at hz
    exact hz.elim
  let D := P ^ 2 * T
  have hPD : P ≤ D := by
    dsimp [D]
    have hh := mul_le_mul_of_nonneg_left hT (sq_nonneg P)
    nlinarith
  have hMD := hPM.trans hPD
  have hbase := (le_max_right D0 (max (Real.exp 6) (1600 / Real.exp (-1)))).trans hMD
  have hlarge := (le_max_left (Real.exp 6) (1600 / Real.exp (-1))).trans hbase
  have hpoint := hc X P ((le_max_left _ _).trans hX) hP hTP hPX ((le_max_left _ _).trans hMD) z hz
  have hqx := hz.2.1.trans hPD
  have hXp : 0 < X := (Real.exp_pos H).trans_le ((le_max_right _ _).trans hmax)
  have hL := (Real.le_log_iff_exp_le hXp).mpr ((le_max_right _ _).trans hmax)
  have hρ : 0 ≤ z.2.2.re := by
    have hh := (div_le_one (by linarith : 0 < Real.log X)).mpr hL
    linarith [hz.2.2.2.2.1]
  obtain ⟨_, hdec⟩ := jutila_detector_decomposition837 X H hlarge z hz.1 hqx hρ
  obtain ⟨_, htail⟩ := jutila_detector_tail837 X H hlarge z hz.1 hqx hρ
  have hconst := jutila_detector_one837 X H
    ((Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 6)).trans_le hlarge) z hz.1
  have ht : 2 / D ≤ Real.exp (-1) / 800 := by
    rw [div_le_iff₀ ((Real.exp_pos _).trans_le hlarge)]
    have hh := (div_le_iff₀ (Real.exp_pos _)).mp ((le_max_right _ _).trans hbase)
    linarith
  let f := fun n => Density637.coefficient X H D n * Density637.vector X H D z n
  let S := ∑ n ∈ Density637.support D, f n
  let E := ∑' k : ℕ, f (⌊D ^ (28 / 25 : ℝ) * Real.log D ^ 2⌋₊ + 1 + k)
  have heq : f 1 = (∑' n, f n) - S - E := by
    change (∑' n, f n) = f 1 + S + E at hdec
    rw [hdec]
    abel
  have htri : ‖f 1‖ ≤ ‖∑' n, f n‖ + ‖S‖ + ‖E‖ := by
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  change Real.exp (-1) / 200 ≤ ‖f 1‖ at hconst
  change ‖∑' n, f n‖ ≤ _ at hpoint
  change ‖E‖ ≤ _ at htail
  change _ ≤ ‖S‖
  linarith only [hconst, hpoint, htri, htail.trans ht]

theorem detector_gamma_extension {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {w : ℂ | -1 < w.re} ∧
      ∀ w : ℂ, -1 < w.re → w ≠ 0 → g w = χ.LFunction (ρ + w) * Complex.Gamma w := by
  let f := fun w : ℂ => χ.LFunction (ρ + w)
  have hf : Differentiable ℂ f :=
    (DirichletCharacter.differentiable_LFunction hχ).comp (by fun_prop)
  have hs : {w : ℂ | -1 < w.re} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine ⟨fun w => dslope f 0 w * Complex.Gamma (w + 1), ?_, ?_⟩
  · apply ((Complex.differentiableOn_dslope hs).mpr hf.differentiableOn).mul
    intro w hw
    have hG : DifferentiableAt ℂ Complex.Gamma (w + 1) := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have he := congrArg Complex.re hn
      simp at he
      change -1 < w.re at hw
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hG.comp w (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v + 1) w)).differentiableWithinAt
  · intro w _ hw
    change dslope f 0 w * Complex.Gamma (w + 1) = f w * Complex.Gamma w
    rw [dslope_of_ne _ hw, slope_def_field, show f 0 = 0 by simpa [f] using hρ,
      sub_zero, sub_zero, Complex.Gamma_add_one w hw]
    field_simp
open Set in
theorem vertical_integral_shift {a b : ℝ} (hab : a ≤ b) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {w : ℂ | w.re ∈ Icc a b})
    (ha : Integrable (fun t : ℝ => f ((a : ℂ) + t * I)))
    (hb : Integrable (fun t : ℝ => f ((b : ℂ) + t * I)))
    (hdec : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ x ∈ Icc a b,
      ‖f ((x : ℂ) + (t : ℂ) * I)‖ ≤ ε ∧ ‖f ((x : ℂ) - (t : ℂ) * I)‖ ≤ ε) :
    (∫ t : ℝ, f ((a : ℂ) + t * I)) = ∫ t : ℝ, f ((b : ℂ) + t * I) := by
  let left := fun T : ℝ => ∫ t in -T..T, f ((a : ℂ) + (t : ℂ) * I)
  let right := fun T : ℝ => ∫ t in -T..T, f ((b : ℂ) + (t : ℂ) * I)
  let bottom := fun T : ℝ => ∫ x in a..b, f ((x : ℂ) - (T : ℂ) * I)
  let top := fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)
  have hrect (T : ℝ) : bottom T - top T + I * right T - I * left T = 0 := by
    have hc := integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) - (T : ℂ) * I) ((b : ℂ) + (T : ℂ) * I) (hf.mono ?_)
    · simpa [left, right, bottom, top, smul_eq_mul, sub_eq_add_neg] using hc
    · intro w hw
      have hx := hw.1
      simpa [Set.uIcc_of_le hab] using hx
  have hnorm (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T : ℝ in atTop, ‖bottom T‖ ≤ ε ∧ ‖top T‖ ≤ ε := by
    have hdel : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
    filter_upwards [hdec _ hdel] with T hT
    have hscale : (b - a) * (ε / (b - a + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < b - a + 1)]
      nlinarith
    refine ⟨?_, ?_⟩
    · exact (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x hx => (hT x (by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩)).2)).trans
        (by simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hscale)
    · exact (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x hx => (hT x (by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩)).1)).trans
        (by simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using hscale)
  have hbottom : Tendsto bottom atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun T => hε.trans_le (norm_nonneg _),
        fun ε hε => (hnorm (ε / 2) (by linarith)).mono fun T hT => hT.1.trans_lt (by linarith)⟩
  have htop : Tendsto top atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun T => hε.trans_le (norm_nonneg _),
        fun ε hε => (hnorm (ε / 2) (by linarith)).mono fun T hT => hT.2.trans_lt (by linarith)⟩
  have hl := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hr := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbottom.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
  change Tendsto (fun T => bottom T - top T + I * right T - I * left T) atTop _ at hlim
  have h0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun T => (hrect T).symm)
  simp only [sub_self, zero_add, sub_eq_zero] at h0
  exact (mul_left_cancel₀ Complex.I_ne_zero h0).symm
theorem detector_scale_saving {P T q : ℝ} (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hq0 : 0 ≤ q) (hq : q ≤ P) :
    q * (P ^ 2 * T) ^ (3 / 5 : ℝ) * (P ^ 2 * T) ^ (-(28 / 25) * (99 / 100) : ℝ) ≤
      (P ^ 2 * T) ^ (-(11 / 1250) : ℝ) := by
  let D := P ^ 2 * T
  have hDp : 0 < D := by dsimp [D]; positivity
  have hP2 : P ^ 2 ≤ D := by dsimp [D]; exact le_mul_of_one_le_right (sq_nonneg _) hT
  have hP' : P ≤ D ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by linarith) hDp.le).mpr hP2
  calc
    _ ≤ D ^ (1 / 2 : ℝ) * D ^ (3 / 5 : ℝ) * D ^ (-(28 / 25) * (99 / 100) : ℝ) := by
      gcongr
      exact hq.trans hP'
    _ = _ := by
      rw [← Real.rpow_add hDp, ← Real.rpow_add hDp]
      norm_num [D]

theorem detector_support_scale :
    ∃ D0 : ℝ, Real.exp 1 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      D ^ (28 / 25 : ℝ) * Real.log D ^ 2 ≤ D ^ (5 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (r := (13 / 200 : ℝ)) (by norm_num)).bound
    (c := 1) zero_lt_one
  obtain ⟨D0, hD0⟩ := eventually_atTop.mp h
  refine ⟨max (Real.exp 1) D0, le_max_left _ _, fun D hD => ?_⟩
  have hDe := (le_max_left (Real.exp 1) D0).trans hD
  have hDp := (Real.exp_pos _).trans_le hDe
  have hD1 : 1 ≤ D := le_trans (by simp [Real.one_le_exp_iff]) hDe
  have hL := hD0 D ((le_max_right _ _).trans hD)
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.log_nonneg hD1),
    abs_of_nonneg (Real.rpow_nonneg hDp.le _)] at hL
  calc
    _ ≤ D ^ (28 / 25 : ℝ) * (D ^ (13 / 200 : ℝ)) ^ 2 := by gcongr; exact Real.log_nonneg hD1
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDp.le, ← Real.rpow_add hDp]
      norm_num

theorem detector_support_weight {D X H : ℝ} (hD : 1 ≤ D) (hX : 1 < X) (hH : 0 ≤ H)
    (hDX : D ≤ X ^ (3 / 2 : ℝ))
    (hx : D ^ (28 / 25 : ℝ) * Real.log D ^ 2 ≤ D ^ (5 / 4 : ℝ)) :
    (D ^ (28 / 25 : ℝ) * Real.log D ^ 2) ^ (2 * H / Real.log X) ≤
      Real.exp ((15 / 4 : ℝ) * H) := by
  have hDp : 0 < D := by linarith
  have hXp : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hp : 0 ≤ 2 * H / Real.log X := by positivity
  calc
    _ ≤ (D ^ (5 / 4 : ℝ)) ^ (2 * H / Real.log X) :=
      Real.rpow_le_rpow (by positivity) hx hp
    _ ≤ ((X ^ (3 / 2 : ℝ)) ^ (5 / 4 : ℝ)) ^ (2 * H / Real.log X) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hXp.le _), ← Real.rpow_mul hXp.le,
        Real.rpow_def_of_pos hXp]
      congr 1
      field_simp
      ring

/-- Jutila page 48 displays 2.1 and 2.2. Expand the finite Euler factors.
The divisor mask from the sieve weight and the mask from a subset of
primes combine at their least common multiple. -/
noncomputable def detectorMultiplier (D : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  ∑ r ∈ (Icc 1 ⌊D ^ (1 / 100 : ℝ)⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q),
    (∑ d ∈ Icc 1 ⌊D ^ (29 / 50 : ℝ)⌋₊,
      (Detector407.sieveWeight (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) d : ℂ) *
        ∑ u ∈ r.primeFactors.powerset,
          let m := Nat.lcm d (∏ p ∈ u, p)
          (∏ p ∈ u, -(p : ℂ)) * χ m * (m : ℂ) ^ (-s)) / r

theorem detector_subset_product_bound {r : ℕ} (hr : Squarefree r) :
    (∑ u ∈ r.primeFactors.powerset, ∏ p ∈ u, (p : ℝ)) ≤ (r : ℝ) ^ 2 := by
  rw [← Finset.prod_one_add]
  calc
    _ ≤ ∏ p ∈ r.primeFactors, (p : ℝ) ^ 2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      nlinarith
    _ = _ := by rw [Finset.prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]

theorem detector_subset_prod_pos {r : ℕ} {u : Finset ℕ}
    (hu : u ∈ r.primeFactors.powerset) : 0 < ∏ p ∈ u, p :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_powerset.mp hu hp)).pos)

/-- Jutila page 50 after display 2.11. A bound on the finite multiplier
on the closed right half plane. The simpler square of R suffices at the
family scale used here. -/
theorem detector_multiplier_bound {D : ℝ} (hD : 1 < D) {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖detectorMultiplier D χ s‖ ≤ D ^ (3 / 5 : ℝ) := by
  classical
  let R := D ^ (1 / 100 : ℝ)
  let Z := D ^ (29 / 50 : ℝ)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hlow : 0 < D ^ (57 / 100 : ℝ) := by positivity
  have hlt : D ^ (57 / 100 : ℝ) < Z :=
    Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
  unfold detectorMultiplier
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _r ∈ (Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q), Z * R := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hrI, hsq, _⟩ := mem_filter.mp hr
      have hr1 := (mem_Icc.mp hrI).1
      have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr1
      have hrR : (r : ℝ) ≤ R := (Nat.le_floor_iff hR).mp (mem_Icc.mp hrI).2
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hr0]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _d ∈ Icc 1 ⌊Z⌋₊, (r : ℝ) ^ 2 := by
          apply sum_le_sum
          intro d hd
          have hd1 := (mem_Icc.mp hd).1
          have habs := jutila_weight_abs837 hlow hlt d
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsum :
              ‖∑ u ∈ r.primeFactors.powerset,
                  (∏ p ∈ u, -(p : ℂ)) * χ (Nat.lcm d (∏ p ∈ u, p)) *
                    (Nat.lcm d (∏ p ∈ u, p) : ℂ) ^ (-s)‖ ≤ (r : ℝ) ^ 2 := by
            apply (norm_sum_le _ _).trans
            refine (sum_le_sum ?_).trans (detector_subset_product_bound hsq)
            intro u hu
            have hm : 0 < Nat.lcm d (∏ p ∈ u, p) := Nat.lcm_pos hd1 (detector_subset_prod_pos hu)
            have hpow : ‖(Nat.lcm d (∏ p ∈ u, p) : ℂ) ^ (-s)‖ ≤ 1 := by
              rw [Complex.norm_natCast_cpow_of_pos hm, Complex.neg_re]
              exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (neg_nonpos.mpr hs)
            simp only [norm_mul, norm_prod, norm_neg, Complex.norm_natCast]
            calc
              _ ≤ (∏ p ∈ u, (p : ℝ)) * 1 * 1 := by
                gcongr
                exact DirichletCharacter.norm_le_one χ _
              _ = _ := by ring
          exact (mul_le_mul habs hsum (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ ≤ Z * R * r := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have hz : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le hZ
          calc
            (⌊Z⌋₊ : ℝ) * (r : ℝ) ^ 2 ≤ Z * (r : ℝ) ^ 2 := by gcongr
            _ = Z * r * r := by ring
            _ ≤ _ := by gcongr
    _ ≤ R * (Z * R) := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hZ hR)
      refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le hR
    _ = _ := by
      dsimp [R, Z]
      rw [← Real.rpow_add (by positivity : 0 < D), ← Real.rpow_add (by positivity : 0 < D)]
      norm_num

theorem subset_primes_prod_dvd {r n : ℕ} (hn : n ≠ 0) {u : Finset ℕ}
    (hu : u ∈ r.primeFactors.powerset) :
    (∏ p ∈ u, p) ∣ n ↔ ∀ p ∈ u, p ∣ n := by
  constructor
  · intro hd p hp
    exact (Finset.dvd_prod_of_mem _ hp).trans hd
  · intro hd
    refine (Finset.prod_dvd_prod_of_subset _ _ id ?_).trans (Nat.prod_primeFactors_dvd n)
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_powerset.mp hu hp),
      hd p hp, hn⟩

/-- Jutila page 48, the finite Euler factor expansion of the pseudocharacter. -/
theorem detector_pseudocharacter_expand {r n : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) :
    (∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℂ))) =
      ∑ u ∈ r.primeFactors.powerset,
        if (∏ p ∈ u, p) ∣ n then ∏ p ∈ u, -(p : ℂ) else 0 := by
  classical
  have hg : (Nat.gcd n r).primeFactors = r.primeFactors.filter (fun p => p ∣ n) := by
    ext p
    simp only [Nat.mem_primeFactors, mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hp, ⟨hpn, hpr⟩, _⟩
      exact ⟨⟨hp, hpr, hr⟩, hpn⟩
    · rintro ⟨⟨hp, hpr, _⟩, hpn⟩
      exact ⟨hp, ⟨hpn, hpr⟩, Nat.gcd_ne_zero_right hr⟩
  rw [hg, Finset.prod_filter]
  calc
    _ = ∏ p ∈ r.primeFactors, (1 + if p ∣ n then -(p : ℂ) else 0) := by
      apply prod_congr rfl
      intro p _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.prod_one_add]
      apply sum_congr rfl
      intro u hu
      by_cases h : (∏ p ∈ u, p) ∣ n
      · rw [if_pos h]
        apply prod_congr rfl
        intro p hp
        rw [if_pos ((subset_primes_prod_dvd hn hu).mp h p hp)]
      · rw [if_neg h]
        have hh : ∃ p ∈ u, ¬ p ∣ n := by
          by_contra hh
          push Not at hh
          exact h ((subset_primes_prod_dvd hn hu).mpr hh)
        obtain ⟨p, hp, hpn⟩ := hh
        exact prod_eq_zero hp (if_neg hpn)

theorem detector_sieve_divisor_expand {z1 z2 : ℝ} (hz2 : 0 ≤ z2)
    (h12 : z1 < z2) {n : ℕ} (hn : n ≠ 0) :
    Detector407.sieveCoefficient z1 z2 n =
      ∑ d ∈ Icc 1 ⌊z2⌋₊, if d ∣ n then Detector407.sieveWeight z1 z2 d else 0 := by
  classical
  rw [← Finset.sum_filter, Detector407.sieveCoefficient]
  refine (sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩) ?_).symm
  intro d hd hd'
  have hd0 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hbig : z2 < (d : ℝ) := by
    by_contra h
    push Not at h
    exact hd' (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, Nat.le_floor h⟩, Nat.dvd_of_mem_divisors hd⟩)
  have hbig1 : ¬ (d : ℝ) ≤ z1 := by linarith
  simp [Detector407.sieveWeight, hbig.not_ge, hbig1]

theorem tsum_dvd_mask {m : ℕ} (hm : 0 < m) (f : ℕ → ℂ) :
    (∑' n, if m ∣ n then f n else 0) = ∑' k, f (m * k) := by
  refine tsum_eq_tsum_of_ne_zero_bij (i := fun k => m * (k : ℕ)) ?_ ?_ ?_
  · intro a b h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hm h)
  · intro n hn
    have hd : m ∣ n := by
      by_contra h
      exact hn (if_neg h)
    obtain ⟨k, rfl⟩ := hd
    exact ⟨⟨k, by simpa only [Function.mem_support, ite_eq_left (dvd_mul_right m k)] using hn⟩, rfl⟩
  · intro k
    exact if_pos (dvd_mul_right m k)

theorem chi_series_mask {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) {m : ℕ} (hm : 0 < m) :
    (∑' n : ℕ, if m ∣ n then χ n * (n : ℂ) ^ (-s) else 0) =
      (χ m * (m : ℂ) ^ (-s)) * χ.LFunction s := by
  rw [tsum_dvd_mask hm, DirichletCharacter.LFunction_eq_LSeries _ hs, LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun he => by rw [he, Complex.zero_re] at hs; linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hk.ne', Nat.cast_mul, Nat.cast_mul, map_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    push_cast
    simp only [Complex.cpow_neg, div_eq_mul_inv]
    ring

noncomputable def detectorRaw (D : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (Detector407.sieveCoefficient (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) n : ℂ) *
    (Density637.pseudo D q n : ℂ) * χ n

theorem detector_raw_expand (D : ℝ) (hD : 1 < D) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ≠ 0) :
    detectorRaw D χ n =
      ∑ r ∈ (Icc 1 ⌊D ^ (1 / 100 : ℝ)⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q),
        (∑ d ∈ Icc 1 ⌊D ^ (29 / 50 : ℝ)⌋₊,
          (Detector407.sieveWeight (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) d : ℂ) *
            ∑ u ∈ r.primeFactors.powerset,
              (∏ p ∈ u, -(p : ℂ)) *
                (if Nat.lcm d (∏ p ∈ u, p) ∣ n then χ n else 0)) / r := by
  classical
  have hZ : 0 ≤ D ^ (29 / 50 : ℝ) := by positivity
  have h12 : D ^ (57 / 100 : ℝ) < D ^ (29 / 50 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)
  rw [detectorRaw, detector_sieve_divisor_expand hZ h12 hn, Density637.pseudo]
  push_cast
  simp_rw [div_eq_mul_inv, mul_sum, sum_mul]
  apply sum_congr rfl
  intro r hr
  have hr0 : r ≠ 0 := (mem_filter.mp hr).2.1.ne_zero
  apply sum_congr rfl
  intro d hd
  rw [detector_pseudocharacter_expand hr0 hn]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro u hu
  simp only [Nat.lcm_dvd_iff]
  by_cases h₁ : d ∣ n <;> by_cases h₂ : (∏ p ∈ u, p) ∣ n <;> simp [h₁, h₂] <;> ring

/-- Jutila page 48 display 2.2, summed over the auxiliary squarefree
indices, for the exact multiplier of the native detector. -/
theorem detector_dirichlet_factor {D : ℝ} (hD : 1 < D) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    (∑' n, detectorRaw D χ n * (n : ℂ) ^ (-s)) = χ.LFunction s * detectorMultiplier D χ s := by
  classical
  let R := (Icc 1 ⌊D ^ (1 / 100 : ℝ)⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q)
  let Z := Icc 1 ⌊D ^ (29 / 50 : ℝ)⌋₊
  let weights (r d : ℕ) (u : Finset ℕ) : ℂ :=
    (Detector407.sieveWeight (D ^ (57 / 100 : ℝ)) (D ^ (29 / 50 : ℝ)) d : ℂ) *
      (∏ p ∈ u, -(p : ℂ)) / r
  let m (d : ℕ) (u : Finset ℕ) := Nat.lcm d (∏ p ∈ u, p)
  let f (d : ℕ) (u : Finset ℕ) (n : ℕ) :=
    if m d u ∣ n then χ n * (n : ℂ) ^ (-s) else 0
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun he => by rw [he, Complex.zero_re] at hs; linarith)
  have hnorm : Summable (fun n : ℕ => ‖χ n * (n : ℂ) ^ (-s)‖) := by
    have h := ((DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hs).norm
    convert h using 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_neg, div_eq_mul_inv]
  have hsum (r d : ℕ) (u : Finset ℕ) : Summable (fun n => weights r d u * f d u n) := by
    refine (Summable.of_norm_bounded hnorm (f := f d u) fun n => ?_).mul_left _
    dsimp [f]
    split_ifs <;> simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  have hterm (n : ℕ) : detectorRaw D χ n * (n : ℂ) ^ (-s) =
      ∑ r ∈ R, ∑ d ∈ Z, ∑ u ∈ r.primeFactors.powerset, weights r d u * f d u n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0, f]
    · rw [detector_raw_expand D hD χ n hn.ne']
      dsimp [R, Z, weights, f]
      simp only [div_eq_mul_inv, sum_mul, mul_sum]
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro u hu
      dsimp [m]
      split_ifs <;> ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun r _ => summable_sum (fun d _ => summable_sum fun u _ =>
      hsum r d u))]
  unfold detectorMultiplier
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  apply sum_congr rfl
  intro r hr
  rw [Summable.tsum_finsetSum (fun d _ => summable_sum fun u _ => hsum r d u)]
  apply sum_congr rfl
  intro d hd
  rw [Summable.tsum_finsetSum (fun u _ => hsum r d u)]
  apply sum_congr rfl
  intro u hu
  rw [tsum_mul_left, chi_series_mask χ hs (Nat.lcm_pos (mem_Icc.mp hd).1
      (detector_subset_prod_pos hu))]
  dsimp [weights, m]
  ring

theorem detector_gamma_strip {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 3 / 2) :
    ‖Complex.Gamma z‖ ≤
      (3 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
        ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|)) := by
  have hu : 1 ≤ ‖z + 1‖ := by
    have h := Complex.re_le_norm (z + 1)
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hp : ‖z + 1‖ ^ (z.re - 1 / 2) ≤ 3 * (1 + |z.im|) := by
    calc
      _ ≤ ‖z + 1‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
      _ = ‖z + 1‖ := Real.rpow_one _
      _ ≤ |(z + 1).re| + |(z + 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
        rw [abs_of_nonneg (by linarith : 0 ≤ z.re + 1)]
        linarith [abs_nonneg z.im]
  have h := LeanLab.HardyLittlewood1923.Task52.gamma_vertical h1 h2
  calc
    _ ≤ Real.sqrt (2 * Real.pi) * Real.exp (5 / 2) *
        (3 * (1 + |z.im|)) * Real.exp (-(Real.pi * |z.im| / 2)) := by
      exact h.trans (by gcongr)
    _ = _ := by ring_nf

/-- Jutila page 50 display 2.11. The Gamma kernel on the shifted line has
an integrable envelope uniform over zeros with real part near one. -/
theorem detector_gamma_shift_bound {β : ℝ} (hβ : 199 / 200 ≤ β) (hβ1 : β ≤ 1) (t : ℝ) :
    ‖Complex.Gamma (((1 / 200 - β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
        ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
  let z : ℂ := ((1 / 200 - β : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hzre : z.re = 1 / 200 - β := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hnorm : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have hr := Complex.abs_re_le_norm z
    rw [hzre, abs_of_nonpos (by linarith : 1 / 200 - β ≤ 0)] at hr
    linarith
  have hnorm1 : (1 / 200 : ℝ) ≤ ‖z + 1‖ := by
    have hr := Complex.re_le_norm (z + 1)
    simp only [Complex.add_re, Complex.one_re, hzre] at hr
    linarith
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hz1 : z + 1 ≠ 0 := by intro h; rw [h, norm_zero] at hnorm1; norm_num at hnorm1
  have hshift : ‖Complex.Gamma (z + 1 + 1)‖ = ‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖) := by
    rw [Complex.Gamma_add_one _ hz1, Complex.Gamma_add_one z hz0]
    simp only [norm_mul]
  have h := detector_gamma_strip (z := z + 1 + 1)
    (by simp only [Complex.add_re, Complex.one_re, hzre]; linarith)
    (by simp only [Complex.add_re, Complex.one_re, hzre]; linarith)
  rw [hshift] at h
  simp only [Complex.add_im, Complex.one_im, add_zero, hzim] at h
  change ‖Complex.Gamma z‖ ≤ _
  have hlo : (1 / 200 : ℝ) * ((1 / 2 : ℝ) * ‖Complex.Gamma z‖) ≤
      ‖z + 1‖ * (‖z‖ * ‖Complex.Gamma z‖) :=
    mul_le_mul hnorm1 (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      (by positivity) (norm_nonneg _)
  linarith only [hlo.trans h]

open Set in
theorem detector_envelope_integrable :
    Integrable (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)) := by
  let δ := Real.pi / 2
  have hδ : 0 < δ := by positivity
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
      (by norm_num) (by norm_num) hδ
  have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-δ * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
      (by norm_num) (by norm_num) hδ
  have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-δ * t)) (Ioi 0) := by
    simpa only [Real.rpow_one, Real.rpow_two] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (by norm_num) (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => (1 + t) ^ 2 * Real.exp (-δ * t)) (Ioi 0) := by
    convert (h0.add (h1.const_mul 2)).add h2 using 1
    funext t
    simp only [Pi.add_apply]
    ring
  have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-δ * |t|)) (Ioi 0) :=
    hp.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-δ * |t|)) (Iio 0) := by
    have hp' : IntegrableOn (fun t : ℝ => (1 + t) ^ 2 * Real.exp (-δ * t)) (Ioi (-(0 : ℝ))) := by
      simpa only [neg_zero] using hp
    refine (MeasureTheory.IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) hp').congr_fun ?_ measurableSet_Iio
    intro t ht
    dsimp only
    rw [abs_of_neg ht]
  rw [← integrableOn_univ, ← (Iic_union_Ioi (a := (0 : ℝ))), integrableOn_union]
  exact ⟨(integrableOn_Iic_iff_integrableOn_Iio).mpr hneg, hpos⟩

theorem detector_gamma_horizontal {z : ℂ} (hlo : -1 < z.re) (hhi : z.re ≤ 1)
    (ht : 1 ≤ |z.im|) :
    ‖Complex.Gamma z‖ ≤
      (1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
        ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|)) := by
  let B := (3 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) *
    ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|))
  suffices h : ‖Complex.Gamma z‖ ≤ B by dsimp [B] at h; nlinarith [norm_nonneg (Complex.Gamma z)]
  have hz : 1 ≤ ‖z‖ := ht.trans (Complex.abs_im_le_norm _)
  have hz1 : 1 ≤ ‖z + 1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (z + 1))
  have hn : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hn1 : z + 1 ≠ 0 := by intro h; rw [h, norm_zero] at hz1; norm_num at hz1
  by_cases h : 1 / 2 ≤ z.re
  · exact detector_gamma_strip h (hhi.trans (by norm_num))
  by_cases h' : -(1 / 2 : ℝ) ≤ z.re
  · have hG := detector_gamma_strip (z := z + 1) (by simp; linarith) (by simp; linarith)
    rw [Complex.Gamma_add_one _ hn, norm_mul] at hG
    simp only [Complex.add_im, Complex.one_im, add_zero] at hG
    exact (le_mul_of_one_le_left (norm_nonneg _) hz).trans hG
  · have hG := detector_gamma_strip (z := z + 1 + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
    rw [Complex.Gamma_add_one _ hn1, Complex.Gamma_add_one _ hn] at hG
    simp only [norm_mul] at hG
    simp only [Complex.add_im, Complex.one_im, add_zero] at hG
    exact (le_mul_of_one_le_left (norm_nonneg _) hz).trans
      ((le_mul_of_one_le_left (by positivity) hz1).trans hG)

theorem detector_envelope_tendsto :
    Tendsto (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.pi / 2) (by positivity)
  have hmajor : Tendsto (fun t : ℝ => 4 * t ^ 2 * Real.exp (-(Real.pi / 2) * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, mul_zero, mul_assoc] using h.const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [abs_of_nonneg (by linarith)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  nlinarith [sq_nonneg (t - 1)]

/-- Jutila page 50 display 2.11. The pole cancelled by the L zero lets the
two vertical integrals agree. The right end is the line of absolute
convergence and the left end keeps the L argument at positive real part. -/
theorem detector_integrals_equal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {ρ : ℂ} (hρ : χ.LFunction ρ = 0)
    (hβ : 199 / 200 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    {M : ℂ → ℂ} (hM : Differentiable ℂ M) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z : ℂ, 0 ≤ z.re → ‖M z‖ ≤ B) {Y : ℝ} (hY : 1 ≤ Y) :
    let l (t : ℝ) : ℂ := ((1 / 200 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let r (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
    (∫ t : ℝ, χ.LFunction (ρ + l t) * M (ρ + l t) * Complex.Gamma (l t) * (Y : ℂ) ^ l t) =
      ∫ t : ℝ, χ.LFunction (ρ + r t) * M (ρ + r t) * Complex.Gamma (r t) * (Y : ℂ) ^ r t := by
  dsimp only
  obtain ⟨g, hg, hge⟩ := detector_gamma_extension hχ hρ
  let A := 1 / 200 - ρ.re
  have hAlo : -1 < A := by dsimp [A]; linarith
  have hAhi : A < 0 := by dsimp [A]; linarith
  have hA1 : A ≤ 1 := by linarith
  have hYp : 0 < Y := by linarith
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hYp.ne'
  let f (z : ℂ) := g z * M (ρ + z) * (Y : ℂ) ^ z
  have hfeq {z : ℂ} (hz : A ≤ z.re) (hz0 : z ≠ 0) :
      f z = χ.LFunction (ρ + z) * M (ρ + z) * Complex.Gamma z * (Y : ℂ) ^ z := by
    dsimp only [f]
    rw [hge z (hAlo.trans_le hz) hz0]
    ring
  have hf : DifferentiableOn ℂ f {z : ℂ | z.re ∈ Set.Icc A 1} := by
    refine ((hg.mono fun _ hz => hAlo.trans_le hz.1).mul ?_).mul ?_
    · exact (hM.comp (by fun_prop)).differentiableOn
    · exact (differentiable_id.const_cpow (Or.inl hY0)).differentiableOn
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let K := 200 * (q : ℝ) * (2 + |ρ.im|) * B * Cγ * Y
  let F (t : ℝ) := (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  have hK : 0 ≤ K := by dsimp [K, Cγ]; positivity
  have hmain {z : ℂ} (hzA : A ≤ z.re) (hz1 : z.re ≤ 1) (hz0 : z ≠ 0)
      (hG : ‖Complex.Gamma z‖ ≤ Cγ * ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|))) :
      ‖f z‖ ≤ K * F z.im := by
    have hreal : 1 / 200 ≤ (ρ + z).re := by simp only [Complex.add_re]; dsimp [A] at hzA; linarith
    have hreal' : (ρ + z).re ≤ 2 := by simp only [Complex.add_re]; linarith
    have hnorm : ‖ρ + z‖ ≤ (2 + |ρ.im|) * (1 + |z.im|) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ (ρ + z).re), Complex.add_im]
      calc
        _ ≤ 2 + |ρ.im| + |z.im| := by linarith [abs_add_le ρ.im z.im]
        _ ≤ _ := by nlinarith [abs_nonneg z.im, mul_nonneg (abs_nonneg ρ.im) (abs_nonneg z.im)]
    have hL := LeanLab.PNTPort.DirichletZF.norm_LFunction_le hχ
      (s := ρ + z) (by linarith)
    have hL' : ‖χ.LFunction (ρ + z)‖ ≤ 200 * (q : ℝ) * ((2 + |ρ.im|) * (1 + |z.im|)) := by
      refine hL.trans ?_
      rw [div_le_iff₀ (by linarith : 0 < (ρ + z).re)]
      calc
        _ ≤ (q : ℝ) * ((2 + |ρ.im|) * (1 + |z.im|)) := by gcongr
        _ = (200 * (q : ℝ) * ((2 + |ρ.im|) * (1 + |z.im|))) * (1 / 200 : ℝ) := by ring
        _ ≤ _ := by gcongr
    have hscale : ‖(Y : ℂ) ^ z‖ ≤ Y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hYp]
      exact (Real.rpow_le_rpow_of_exponent_le hY hz1).trans_eq (Real.rpow_one Y)
    rw [hfeq hzA hz0]
    simp only [norm_mul]
    calc
      _ ≤ (200 * (q : ℝ) * ((2 + |ρ.im|) * (1 + |z.im|))) * B *
          (Cγ * ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|))) * Y := by
        gcongr
        exact hbound _ (by linarith)
      _ = _ := by dsimp [K, F]; ring
  have hleftG (t : ℝ) :
      ‖Complex.Gamma ((A : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) :=
    detector_gamma_shift_bound hβ hβ1 t
  have hrightG (t : ℝ) :
      ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ≤
        Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
    have h := detector_gamma_strip (z := 1 + (t : ℂ) * Complex.I) (by norm_num) (by norm_num)
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at h
    refine h.trans ?_
    dsimp [Cγ]
    gcongr
    norm_num
  have hne {x : ℝ} (hx : x ≠ 0) (t : ℝ) : (x : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro he
    exact hx (by simpa using congrArg Complex.re he)
  have hline {x : ℝ} (hx : x ∈ Set.Icc A 1) (hx0 : x ≠ 0)
      (hG : ∀ t : ℝ, ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|))) :
      Integrable (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    have hc : Continuous (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I)) :=
      hf.continuousOn.comp_continuous (by fun_prop) (fun t => by simpa)
    refine Integrable.mono' (detector_envelope_integrable.const_mul K) hc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have h := hmain (z := (x : ℂ) + (t : ℂ) * Complex.I) (by simpa using hx.1)
      (by simpa using hx.2) (hne hx0 t) (by simpa using hG t)
    simpa [F] using h
  have hhor : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ x ∈ Set.Icc A 1,
      ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖f ((x : ℂ) - (t : ℂ) * Complex.I)‖ ≤ ε := by
    intro ε hε
    have hlim : Tendsto (fun t => K * F t) atTop (𝓝 0) := by
      simpa only [mul_zero] using detector_envelope_tendsto.const_mul K
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with t ht ht1 x hx
    have one_side (y : ℝ) (hy : |y| = t) :
        ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε := by
      let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hzre : z.re = x := by simp [z]
      have hzim : z.im = y := by simp [z]
      have hz0 : z ≠ 0 := by
        intro hz
        rw [hz, Complex.zero_im] at hzim
        rw [← hzim, abs_zero] at hy
        linarith
      have h := hmain (z := z) (by simpa [hzre] using hx.1) (by simpa [hzre] using hx.2) hz0
        (detector_gamma_horizontal (by rw [hzre]; exact hAlo.trans_le hx.1)
          (by rw [hzre]; exact hx.2) (by rwa [hzim, hy]))
      have he : F z.im = F t := by
        dsimp [F]
        rw [hzim, hy, abs_of_nonneg (by linarith : 0 ≤ t)]
      exact h.trans (he ▸ ht.le)
    have ht0 : 0 ≤ t := by linarith
    exact ⟨one_side t (abs_of_nonneg ht0), by
      simpa [sub_eq_add_neg, neg_mul] using one_side (-t) (by simp [abs_of_nonneg ht0])⟩
  have h := vertical_integral_shift hA1 f hf
    (hline ⟨le_rfl, hA1⟩ hAhi.ne hleftG)
    (hline ⟨hA1, le_rfl⟩ one_ne_zero hrightG) hhor
  have hleft (t : ℝ) := hfeq (z := (A : ℂ) + (t : ℂ) * Complex.I) (by simp) (hne hAhi.ne t)
  have hright (t : ℝ) := hfeq (z := 1 + (t : ℂ) * Complex.I) (by simpa) (hne one_ne_zero t)
  simp only [Complex.ofReal_one, hleft, hright] at h
  exact h

/-- Jutila page 50 display 2.11 before the shift. Absolute convergence
allows termwise Gamma inversion on the line of real part one. -/
theorem detector_mellin_right_line {a : ℕ → ℂ} (ha0 : a 0 = 0) (ρ : ℂ)
    {Y : ℝ} (hY : 0 < Y)
    (ha : Summable (fun n : ℕ => ‖a n * (n : ℂ) ^ (-(ρ + 1))‖)) :
    let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ, (∑' n, a n * (n : ℂ) ^ (-(ρ + w t))) *
          Complex.Gamma (w t) * (Y : ℂ) ^ w t) =
      ∑' n : ℕ, a n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) := by
  dsimp only
  let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  let g (t : ℝ) := Complex.Gamma (w t)
  let K (t : ℝ) := g t * (Y : ℂ) ^ w t
  let F (n : ℕ) (t : ℝ) := a n * (n : ℂ) ^ (-(ρ + w t)) * K t
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hwre (t) : (w t).re = 1 := by simp [w]
  have hg : Integrable g := by
    have he := LeanLab.HardyLittlewood1923.Task52.gamma_kernel_integrable
      (σ := (1 : ℝ)) (by norm_num) (by norm_num) (z := (1 : ℂ)) (by norm_num)
    simpa [g, w] using he
  have hK : Integrable K := by
    have hcp : Continuous (fun t => (Y : ℂ) ^ w t) :=
      Continuous.const_cpow (by dsimp [w]; fun_prop) (Or.inl hY0)
    refine Integrable.mono' (hg.norm.mul_const Y) (hg.aestronglyMeasurable.mul hcp.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    change ‖g t * (Y : ℂ) ^ w t‖ ≤ _
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hwre, Real.rpow_one]
  have hf (n t) : ‖F n t‖ = ‖a n * (n : ℂ) ^ (-(ρ + 1))‖ * ‖K t‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, ha0]
    · simp only [F, norm_mul, Complex.norm_natCast_cpow_of_pos hn,
        Complex.neg_re, Complex.add_re, Complex.one_re, hwre]
  have hi (n : ℕ) : Integrable (F n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [F, ha0] using (integrable_zero : Integrable (fun _ : ℝ => (0 : ℂ)))
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hc : Continuous (fun t : ℝ => a n * (n : ℂ) ^ (-(ρ + w t))) :=
        continuous_const.mul (Continuous.const_cpow (by dsimp [w]; fun_prop) (Or.inl hn0))
      exact Integrable.mono' (hK.norm.const_mul _) (hc.aestronglyMeasurable.mul hK.aestronglyMeasurable)
        (Eventually.of_forall fun t => (hf n t).le)
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simpa only [hf, integral_const_mul] using ha.mul_right (∫ t, ‖K t‖)
  have hleft :
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ, (∑' n, a n * (n : ℂ) ^ (-(ρ + w t))) *
          Complex.Gamma (w t) * (Y : ℂ) ^ w t) =
      ∑' n, (1 / (2 * (Real.pi : ℂ))) * ∫ t, F n t := by
    have hfun (t : ℝ) : (∑' n, a n * (n : ℂ) ^ (-(ρ + w t))) *
        Complex.Gamma (w t) * (Y : ℂ) ^ w t = ∑' n, F n t := by
      simp only [F, ← tsum_mul_right, K, g, mul_assoc]
    simp_rw [hfun]
    rw [← integral_tsum_of_summable_integral_norm hi hsum, ← tsum_mul_left]
  rw [hleft]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [F, ha0]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (t) : F n t = (a n * (n : ℂ) ^ (-ρ)) *
      (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w t) * g t := by
    dsimp [F, K]
    rw [neg_add, Complex.cpow_add _ _ hn0, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hnR.le hY.le, Complex.cpow_neg (Y : ℂ)]
    push_cast
    simp only [inv_inv, div_eq_mul_inv]
    ring
  simp_rw [he, mul_assoc (a n * (n : ℂ) ^ (-ρ)), integral_const_mul]
  rw [← mul_left_comm]
  have hinv := LeanLab.HardyLittlewood1923.Task52.gamma_mellin_inverse
    (σ := (1 : ℝ)) (by norm_num) (by norm_num) (div_pos hnR hY)
  simpa only [mellinInv, smul_eq_mul, Complex.real_smul, ← neg_div, Complex.ofReal_div,
    Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_ofNat, w, g] using
    congrArg (fun v : ℂ => a n * (n : ℂ) ^ (-ρ) * v) hinv

/-- Jutila page 53, integrating one of the two logarithmic smoothing
parameters in the principal residue. The antiderivative gains a factor
equal to the inverse norm of the shift. -/
theorem averaged_exponential_norm {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : ℂ} (hs : s ≠ 0) (hsre : 0 ≤ s.re) :
    ‖(∫ t in a..b, Complex.exp (-s * (t : ℂ))) / ((b - a : ℝ) : ℂ)‖ ≤
      2 / (‖s‖ * (b - a)) := by
  have he {t : ℝ} (ht : 0 ≤ t) : ‖Complex.exp (-s * (t : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsre) ht
  rw [integral_exp_mul_complex (neg_ne_zero.mpr hs), norm_div, norm_div, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hab.le), div_div]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (by linarith [he ha, he (ha.trans hab.le)]))
    (by positivity)

/-- Jutila page 53, the Gamma factor and one logarithmic average at a
nonzero shift. Their product gives inverse square decay in the shift. -/
theorem principal_residue_inverse_square {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : ℂ} (hs : s ≠ 0) (hsre : 0 ≤ s.re) (hsre' : s.re ≤ 1 / 2) :
    ‖Complex.Gamma (-s) *
        ((∫ t in a..b, Complex.exp (-s * (t : ℂ))) / ((b - a : ℝ) : ℂ))‖ ≤
      2 * (Real.Gamma (1 / 2) + Real.Gamma (3 / 2)) / (‖s‖ ^ 2 * (b - a)) := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hG := LeanLab.PNTPort.ZetaZeros.norm_Gamma_strip_le (s := -s + 1)
    (by simp; linarith) (by simp; linarith)
  rw [Complex.Gamma_add_one _ (neg_ne_zero.mpr hs), norm_mul, norm_neg] at hG
  have hG' : ‖Complex.Gamma (-s)‖ ≤ (Real.Gamma (1 / 2) + Real.Gamma (3 / 2)) / ‖s‖ := by
    rw [le_div_iff₀ hs0, mul_comm]
    exact hG
  have hnonneg : 0 ≤ (Real.Gamma (1 / 2) + Real.Gamma (3 / 2)) / ‖s‖ :=
    (norm_nonneg _).trans hG'
  rw [norm_mul]
  refine (mul_le_mul hG' (averaged_exponential_norm ha hab hs hsre) (norm_nonneg _) hnonneg).trans_eq ?_
  field_simp

/-- Jutila page 54 after the definition of the pseudocharacter weight.
At a common level the inverse of one primitive character times the other
is principal exactly when the original characters agree. -/
theorem primitive_pair_principal_iff {r r' m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ r')
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hr : r ∣ m) (hr' : r' ∣ m) :
    (DirichletCharacter.changeLevel hr χ)⁻¹ * DirichletCharacter.changeLevel hr' ψ = 1 ↔
      (⟨r, χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r', ψ⟩ := by
  constructor
  · intro h
    have hlift := inv_mul_eq_one.mp h
    have hlevel : r = r' := by
      calc
        r = χ.conductor := hχ.symm
        _ = (DirichletCharacter.changeLevel hr χ).conductor :=
          (DirichletCharacter.conductor_changeLevel χ hr).symm
        _ = (DirichletCharacter.changeLevel hr' ψ).conductor := congrArg _ hlift
        _ = ψ.conductor := DirichletCharacter.conductor_changeLevel ψ hr'
        _ = r' := hψ
    subst r'
    have hh := DirichletCharacter.changeLevel_injective hr hlift
    subst ψ
    rfl
  · intro h
    cases h
    exact inv_mul_cancel _

theorem coprime_moebius_mask {m n : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      if n.Coprime m then 1 else 0 := by
  classical
  have hg : (n.gcd m).divisors = m.divisors.filter (· ∣ n) := by
    ext d
    have hgm : n.gcd m ≠ 0 := Nat.gcd_ne_zero_right hm
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdn, hdm⟩, _⟩
      exact ⟨⟨hdm, hm⟩, hdn⟩
    · rintro ⟨⟨hdm, _⟩, hdn⟩
      exact ⟨⟨hdn, hdm⟩, hgm⟩
  rw [← sum_filter, ← hg, ← Int.cast_sum]
  have hd := ArithmeticFunction.coe_mul_zeta_apply
    (f := (ArithmeticFunction.moebius : ArithmeticFunction ℤ)) (x := n.gcd m)
  rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at hd
  rw [← hd]
  simp [Nat.Coprime]

theorem sum_interval_multiple_image {d : ℕ} (hd : 0 < d) (y : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 y).filter (d ∣ ·), f n) = ∑ k ∈ Icc 1 (y / d), f (d * k) := by
  have himage : (Icc 1 (y / d)).image (d * ·) = (Icc 1 y).filter (d ∣ ·) := by
    ext n
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hky⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1,
        mul_comm d k ▸ (Nat.le_div_iff_mul_le hd).mp hky⟩, dvd_mul_right _ _⟩
    · rintro ⟨⟨hn1, hny⟩, ⟨k, rfl⟩⟩
      have hk : 1 ≤ k := by
        by_contra hk
        have hk0 : k = 0 := by omega
        simp [hk0] at hn1
      exact ⟨k, ⟨hk, (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hny)⟩, rfl⟩
  rw [← himage, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hd hab

/-- Jutila page 54. A partial sum of a nonprincipal character at its
possibly imprimitive level is bounded by the Pólya and Vinogradov estimate
at the conductor with a divisor factor. -/
theorem imprimitive_character_prefix {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (y : ℕ) :
    ‖∑ n ∈ Icc 1 y, χ n‖ ≤
      (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor)) := by
  classical
  let q := χ.conductor
  let ψ := χ.primitiveCharacter
  let μ (d : ℕ) : ℂ := ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos m)
  haveI : NeZero q := ⟨hq0.ne'⟩
  have hq : 1 < q := lt_of_le_of_ne hq0 (Ne.symm (mt χ.eq_one_iff_conductor_eq_one.mpr hχ))
  have hlift (n : ℕ) : χ n = ψ n * ∑ d ∈ m.divisors, if d ∣ n then μ d else 0 := by
    rw [coprime_moebius_mask (NeZero.ne m)]
    by_cases h : n.Coprime m
    · rw [ite_eq_left h, mul_one]
      simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)).symm
    · rw [ite_eq_right h, mul_zero]
      exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n m).mp h)
  have hmask (d n : ℕ) : ψ n * (if d ∣ n then μ d else 0) =
      if d ∣ n then μ d * ψ n else 0 := by split_ifs <;> simp [mul_comm]
  have heq : (∑ n ∈ Icc 1 y, χ n) =
      ∑ d ∈ m.divisors, (μ d * ψ d) * ∑ k ∈ Icc 1 (y / d), ψ k := by
    simp_rw [hlift, Finset.mul_sum, hmask]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter, sum_interval_multiple_image (Nat.pos_of_mem_divisors hd)]
    apply sum_congr rfl
    intro k hk
    rw [Nat.cast_mul, map_mul, mul_assoc]
  have Hbound (n : ℕ) : ‖∑ k ∈ Icc 1 n, ψ k‖ ≤ Real.sqrt q * (1 + Real.log q) :=
    LeanLab.PNTPort.BV.polya_vinogradov_Icc hq χ.primitiveCharacter_isPrimitive n
  have hμ (d : ℕ) : ‖μ d‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or d with hd | hd | hd <;> simp [μ, hd]
  rw [heq]
  calc
    _ ≤ ∑ d ∈ m.divisors, ‖(μ d * ψ d) * ∑ k ∈ Icc 1 (y / d), ψ k‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors, Real.sqrt q * (1 + Real.log q) := by
      apply sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Hbound (y / d))
      exact (mul_le_of_le_one_left (norm_nonneg _) (hμ d)).trans (DirichletCharacter.norm_le_one _ _)
    _ = _ := by simp [q]

/-- Jutila page 54. On a positive line the L function of a nonprincipal
character has the conductor saving from the imprimitive partial sum bound. -/
theorem norm_imprimitive_LFunction_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤
      ((m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))) * ‖s‖ / s.re := by
  open LeanLab.PNTPort.DirichletZF in
  rw [LFunction_eq_integral hχ hs, norm_mul]
  let B := (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
  have hint : IntegrableOn (fun t : ℝ => B * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
  have hle : ‖∫ t in Set.Ioi (1 : ℝ), LeanLab.PNTPort.DirichletZF.A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Set.Ioi (1 : ℝ), B * t ^ (-(s.re + 1)) := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hr : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hr]
    exact mul_le_mul_of_nonneg_right (imprimitive_character_prefix χ hχ ⌊t⌋₊) (Real.rpow_nonneg ht0.le _)
  have hval : (∫ t in Set.Ioi (1 : ℝ), B * t ^ (-(s.re + 1))) = B / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring]
    field_simp
  calc
    _ ≤ ‖s‖ * (B / s.re) := by rw [← hval]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := by dsimp [B]; ring

/-- Jutila page 54. The product of the primitive character values is
represented by a single character at the common product level. -/
theorem common_level_cross_apply {q q' : ℕ} [NeZero q] [NeZero q']
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q') (n : ℕ) :
    (DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹) (n : ZMod (q * q')) =
        χ (n : ZMod q) * star (ψ (n : ZMod q')) := by
  haveI : NeZero (q * q') := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  rw [MulChar.mul_apply, ← MulChar.star_apply']
  by_cases hc : n.Coprime (q * q')
  · have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Nat.dvd_mul_right q q')
      (Nat.isCoprime_iff_coprime.mpr hc)
    have hψ := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (Nat.dvd_mul_left q' q)
      (Nat.isCoprime_iff_coprime.mpr hc)
    simp only [Int.cast_natCast] at hχ hψ
    rw [hχ, hψ]
  · have hnu : ¬IsUnit (n : ZMod (q * q')) := mt (ZMod.isUnit_iff_coprime _ _).mp hc
    rw [MulChar.map_nonunit _ hnu, zero_mul]
    rw [Nat.coprime_mul_iff_right, not_and_or] at hc
    rcases hc with h | h
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp h), zero_mul]
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q').mp h), star_zero, mul_zero]

theorem spaced_sum_one_side {ι : Type*} {δ : ℝ} (hδ : 0 < δ)
    (s : Finset ι) (x : ι → ℝ) (hx : ∀ j ∈ s, δ ≤ x j)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |x j - x k|) :
    (∑ j ∈ s, (1 : ℝ) / x j ^ 2) ≤ 2 / δ ^ 2 := by
  classical
  let m (j : ι) := ⌊x j / δ⌋₊
  have hm (j) (hj : j ∈ s) : 1 ≤ m j :=
    Nat.le_floor (by simpa using (one_le_div hδ).mpr (hx j hj))
  have hmi (j) (hj : j ∈ s) : (m j : ℝ) ≤ x j / δ :=
    Nat.floor_le (div_nonneg (hδ.le.trans (hx j hj)) hδ.le)
  have hinj : Set.InjOn m s := by
    intro j hj k hk he
    by_contra hne
    have hjlt : x j / δ < (m j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hklt : x k / δ < (m k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : (m j : ℝ) = m k := by exact_mod_cast he
    have hdiff : |x j / δ - x k / δ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hmi j hj, hmi k hk]
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hdiff
    exact (not_lt_of_ge (hsep j hj k hk hne)) hdiff
  let Q := (s.image m).sup id
  have hsubset : s.image m ⊆ Icc 1 Q := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr ⟨hm j hj, Finset.le_sup (f := id) hz⟩
  calc
    _ ≤ ∑ j ∈ s, (1 : ℝ) / ((m j : ℝ) ^ 2 * δ ^ 2) := by
      apply sum_le_sum
      intro j hj
      have hmul : (m j : ℝ) * δ ≤ x j := (le_div_iff₀ hδ).mp (hmi j hj)
      apply div_le_div_of_nonneg_left zero_le_one (by
        have hj' := hm j hj
        positivity)
      rw [← mul_pow]
      gcongr
    _ = (1 / δ ^ 2) * ∑ m' ∈ s.image m, (1 : ℝ) / (m' : ℝ) ^ 2 := by
      rw [sum_image hinj, mul_sum]
      apply sum_congr rfl
      intro j hj
      field_simp
    _ ≤ (1 / δ ^ 2) * ∑ m' ∈ Icc 1 Q, (1 : ℝ) / (m' : ℝ) ^ 2 := by
      gcongr
    _ ≤ _ := by
      have hQ : (∑ m' ∈ Icc 1 Q, (1 : ℝ) / (m' : ℝ) ^ 2) ≤ 2 := by
        by_cases h : Q = 0
        · simp [h]
        · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot
            (by omega : 1 < Q + 1)]
          have h1 := LeanLab.ChenExplicit.sum_inv_sq_le 2 (Q + 1) (by decide)
          norm_num [pow_two] at h1 ⊢
          linarith
      calc
        _ ≤ (1 / δ ^ 2) * 2 := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = _ := by ring

/-- Jutila page 53, the sum over separated ordinates after the two
smoothing integrals. Inverse square weights have a total bound independent
of the size of the selected family. -/
theorem separated_inverse_square {ι : Type*} [DecidableEq ι] {δ : ℝ} (hδ : 0 < δ)
    (s : Finset ι) (x : ι → ℝ) {j : ι} (hj : j ∈ s)
    (hsep : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → δ ≤ |x u - x v|) :
    (∑ k ∈ s.erase j, (1 : ℝ) / (x k - x j) ^ 2) ≤ 4 / δ ^ 2 := by
  classical
  let U := (s.erase j).filter (fun k => x j ≤ x k)
  let V := (s.erase j).filter (fun k => ¬ x j ≤ x k)
  have hl (k) (hk : k ∈ s.erase j) :
      δ ≤ |x k - x j| := hsep k (mem_of_mem_erase hk) j hj (ne_of_mem_erase hk)
  have hU := spaced_sum_one_side hδ U (fun k => x k - x j)
    (fun k hk => by
      have hh := hl k (mem_filter.mp hk).1
      rwa [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hk).2)] at hh)
    (fun u hu v hv hne => by
      have hh := hsep u (mem_of_mem_erase (mem_filter.mp hu).1)
        v (mem_of_mem_erase (mem_filter.mp hv).1) hne
      simpa only [sub_sub_sub_cancel_right] using hh)
  have hV := spaced_sum_one_side hδ V (fun k => x j - x k)
    (fun k hk => by
      have hh := hl k (mem_filter.mp hk).1
      rwa [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hk).2)), neg_sub] at hh)
    (fun u hu v hv hne => by
      have hh := hsep u (mem_of_mem_erase (mem_filter.mp hu).1)
        v (mem_of_mem_erase (mem_filter.mp hv).1) hne
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm (x v) (x u)] using hh)
  have hV' : (∑ k ∈ V, (1 : ℝ) / (x k - x j) ^ 2) ≤ 2 / δ ^ 2 := by
    refine le_trans ?_ hV
    apply le_of_eq
    apply sum_congr rfl
    intro k hk
    congr 1
    ring
  calc
    _ = (∑ k ∈ U, (1 : ℝ) / (x k - x j) ^ 2) +
        ∑ k ∈ V, (1 : ℝ) / (x k - x j) ^ 2 := by
      exact (sum_filter_add_sum_filter_not (s.erase j) (fun k => x j ≤ x k) _).symm
    _ ≤ 2 / δ ^ 2 + 2 / δ ^ 2 := add_le_add hU hV'
    _ = _ := by ring

/-- Jutila page 49 Lemma 5, upper bound used for the principal diagonal
on pages 53 and 54. Attaching squarefree divisors of q to coprime indices
gives a uniform upper bound with the totient normalization. -/
theorem coprime_harmonic_upper (q Q : ℕ) (hq : 1 ≤ q) :
    ((q : ℝ) / q.totient) *
      (∑ r ∈ (Icc 1 Q).filter (fun r => r.Coprime q), (1 : ℝ) / r) ≤
        Real.exp 4 * (1 + Real.log (q * Q : ℕ)) := by
  classical
  let S := (Icc 1 Q).filter (fun r => r.Coprime q)
  let U := q.primeFactors.powerset
  let d (u : Finset ℕ) := ∏ p ∈ u, p
  have hqd (u) (hu : u ∈ U) : d u ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hu)).trans (Nat.prod_primeFactors_dvd q)
  have hd0 (u) (hu : u ∈ U) : 0 < d u := detector_subset_prod_pos hu
  have hi (u) (hu : u ∈ U) : (d u).primeFactors = u := by
    dsimp [d]
    exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hu hp))
  let f (v : Finset ℕ × ℕ) := d v.1 * v.2
  have hmap : (U ×ˢ S).image f ⊆ Icc 1 (q * Q) := by
    intro n hn
    obtain ⟨⟨u, r⟩, hmem, rfl⟩ := mem_image.mp hn
    obtain ⟨hu, hr⟩ := mem_product.mp hmem
    obtain ⟨hrI, _⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨Nat.mul_pos (hd0 u hu) (mem_Icc.mp hrI).1,
      Nat.mul_le_mul (Nat.le_of_dvd hq (hqd u hu)) (mem_Icc.mp hrI).2⟩
  have hinj : Set.InjOn f (U ×ˢ S : Finset (Finset ℕ × ℕ)) := by
    rintro ⟨u, r⟩ hu ⟨v, t⟩ hv h
    obtain ⟨huU, hrS⟩ := mem_product.mp hu
    obtain ⟨hvU, htS⟩ := mem_product.mp hv
    have hrq := (mem_filter.mp hrS).2
    have htq := (mem_filter.mp htS).2
    change d u * r = d v * t at h
    have hdu : d u ∣ d v := by
      have hdiv : d u ∣ d v * t := h ▸ dvd_mul_right (d u) r
      exact (Nat.Coprime.of_dvd_left (hqd u huU) htq.symm).dvd_of_dvd_mul_right hdiv
    have hdv : d v ∣ d u := by
      have hdiv : d v ∣ d u * r := h.symm ▸ dvd_mul_right (d v) t
      exact (Nat.Coprime.of_dvd_left (hqd v hvU) hrq.symm).dvd_of_dvd_mul_right hdiv
    have hd := Nat.dvd_antisymm hdu hdv
    have huv : u = v := by rw [← hi u huU, ← hi v hvU, hd]
    subst v
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hd0 u huU) h)
  have hsum :
      (∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) * (∑ r ∈ S, (1 : ℝ) / r) ≤
        1 + Real.log (q * Q : ℕ) := by
    rw [Finset.prod_one_add, sum_mul]
    calc
      _ = ∑ v ∈ U ×ˢ S, (1 : ℝ) / f v := by
        rw [sum_product]
        apply sum_congr rfl
        intro u hu
        rw [mul_sum]
        apply sum_congr rfl
        intro r hr
        simp [f, d, Finset.prod_inv_distrib, one_div, mul_comm]
      _ = ∑ n ∈ (U ×ˢ S).image f, (1 : ℝ) / n := by rw [sum_image hinj]
      _ ≤ ∑ n ∈ Icc 1 (q * Q), (1 : ℝ) / n :=
        sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
      _ ≤ _ := by
        simpa only [one_div] using HeathBrown1985.sum_inv_Icc_le_log (q * Q)
  have hprod : ((q : ℝ) / q.totient) ≤ Real.exp 4 *
      ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [← LeanLab.PNTPort.BVMax.prod_primeFactors_eq q hq]
    have hp (p) (hp : p ∈ q.primeFactors) : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hlocal (p) (hp' : p ∈ q.primeFactors) :
        (p : ℝ) / (p - 1) ≤ Real.exp (2 / (p : ℝ) ^ 2) * (1 + (p : ℝ)⁻¹) := by
      have hp2 := hp p hp'
      have hden : 0 < (p : ℝ) - 1 := by linarith
      have hpp : 0 < (p : ℝ) := by linarith
      have hq' : (p : ℝ) / (p - 1) ≤ (1 + 2 / (p : ℝ) ^ 2) * (1 + (p : ℝ)⁻¹) := by
        rw [div_le_iff₀ hden]
        field_simp
        nlinarith
      exact hq'.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans_eq'
        (add_comm _ _)) (by positivity))
    have hquad : (∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 := by
      calc
        _ ≤ ∑ p ∈ Icc 2 q, (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (fun p hp' =>
            mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp').two_le,
              Nat.le_of_mem_primeFactors hp'⟩) (fun _ _ _ => by positivity)
        _ ≤ _ := by
          rw [← Finset.Ico_add_one_right_eq_Icc]
          have h := LeanLab.ChenExplicit.sum_inv_sq_le 2 (q + 1) (by decide)
          norm_num [pow_two] at h ⊢
          linarith
    calc
      _ ≤ ∏ p ∈ q.primeFactors, Real.exp (2 / (p : ℝ) ^ 2) * (1 + (p : ℝ)⁻¹) :=
        prod_le_prod₀ (fun p hp' => div_nonneg (by positivity) (by linarith [hp p hp'])) hlocal
      _ = Real.exp (2 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) ^ 2) *
          ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
        rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
        congr 2
        apply sum_congr rfl
        intro p _
        ring
      _ ≤ _ := by gcongr; linarith
  have hnonneg : 0 ≤ ∑ r ∈ S, (1 : ℝ) / r := by positivity
  calc
    _ ≤ (Real.exp 4 * ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)) *
        (∑ r ∈ S, (1 : ℝ) / r) := mul_le_mul_of_nonneg_right hprod hnonneg
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)

/-- Jutila pages 52 and 53. A bounded partial sum contributes at most
its bound times the initial weight under decreasing nonnegative smoothing.
This is the real weighted summation estimate for a residue remainder. -/
theorem norm_tsum_mul_le_of_partial_sums (f w : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m, ‖∑ n ∈ range m, f n‖ ≤ C) (hw : Antitone w)
    (hw0 : ∀ n, 0 ≤ w n) (hsum : Summable fun n => f n * w n) :
    ‖∑' n, f n * w n‖ ≤ C * w 0 := by
  let A (m : ℕ) := ∑ n ∈ range m, f n
  have habel :
      ∀ m, (∑ n ∈ range m, f n * w n) =
        A m * w m + ∑ n ∈ range m, A (n + 1) * (w n - w (n + 1)) := by
    intro m
    induction m with
    | zero => simp [A]
    | succ m ih =>
      rw [sum_range_succ (f := fun n => f n * w n), ih, sum_range_succ]
      have hA : A (m + 1) = A m + f m := sum_range_succ f m
      rw [hA]
      ring
  have htel (m : ℕ) : (∑ n ∈ range m, (w n - w (n + 1))) = w 0 - w m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have hfinite (m : ℕ) : ‖∑ n ∈ range m, f n * w n‖ ≤ C * w 0 := by
    rw [habel m]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ C * w m + ∑ n ∈ range m, C * (w n - w (n + 1)) := by
        have h1 : ‖A m * w m‖ ≤ C * w m := by
          rw [norm_mul, Real.norm_of_nonneg (hw0 _)]
          exact mul_le_mul_of_nonneg_right (hf m) (hw0 m)
        apply add_le_add h1
        refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
        have hn : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw (Nat.le_succ _))
        rw [norm_mul, Real.norm_of_nonneg hn]
        exact mul_le_mul_of_nonneg_right (hf _) hn
      _ = _ := by rw [← mul_sum, htel]; ring
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat.norm (Eventually.of_forall hfinite)

/-- Jutila page 53, the periodic remainder after removing the mean.
Partial sums of the centered periodic sequence have a bound given by one
period and the original uniform bound. -/
theorem periodic_centered_partial_sums (f : ℕ → ℝ) {d : ℕ} (hd : 0 < d)
    (hperiod : ∀ n, f (n + d) = f n) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, ‖f n‖ ≤ B) (m : ℕ) :
    ‖∑ n ∈ range m, (f n - (∑ k ∈ range d, f k) / d)‖ ≤ 2 * B * d := by
  let μ := (∑ k ∈ range d, f k) / (d : ℝ)
  let g (n : ℕ) := f n - μ
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hμ : ‖μ‖ ≤ B := by
    dsimp [μ]
    rw [abs_div, abs_of_pos hdR, div_le_iff₀ hdR]
    calc
      _ ≤ ∑ k ∈ range d, B := (norm_sum_le _ _).trans (sum_le_sum fun k _ => hf k)
      _ = _ := by simp [mul_comm]
  have hzero : ∑ n ∈ range d, g n = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    dsimp [μ]
    field_simp
    ring
  have hper : ∀ n, g (n + d) = g n := fun n => by simp [g, hperiod n]
  have hstrip (n : ℕ) : ∑ k ∈ range (n + d), g k = ∑ k ∈ range n, g k := by
    rw [sum_range_add, LeanLab.PNTPort.DirichletZF.sum_range_shift_of_periodic g hper n,
      hzero, add_zero]
  have hmod : ∀ n, ∑ k ∈ range n, g k = ∑ k ∈ range (n % d), g k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < d
      · rw [Nat.mod_eq_of_lt hn]
      · have he : n = (n - d) + d := by omega
        conv_lhs => rw [he, hstrip, ih _ (by omega)]
        rw [← Nat.add_mod_right, ← he]
  change ‖∑ n ∈ range m, g n‖ ≤ _
  rw [hmod]
  calc
    _ ≤ ∑ k ∈ range (m % d), ‖g k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (m % d), 2 * B := by
      apply sum_le_sum
      intro k _
      exact (norm_sub_le _ _).trans (by linarith [hf k, hμ])
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [mul_comm (2 * B)]
      gcongr
      exact_mod_cast (Nat.mod_lt m hd).le

theorem coprime_indicator_period (q n : ℕ) :
    (if Nat.Coprime (n + q) q then (1 : ℝ) else 0) =
      if Nat.Coprime n q then 1 else 0 := by
  simp

theorem coprime_indicator_sum (q K : ℕ) :
    (∑ n ∈ range (K * q), if Nat.Coprime n q then (1 : ℝ) else 0) =
      (K : ℝ) * (q.totient : ℝ) := by
  let f (n : ℕ) : ℝ := if Nat.Coprime n q then 1 else 0
  have hq : (∑ n ∈ range q, f n) = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    dsimp [f]
    simp only [Nat.coprime_comm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (∑ n ∈ range (K * q), f n) = _
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add,
      LeanLab.PNTPort.DirichletZF.sum_range_shift_of_periodic f (coprime_indicator_period q),
      hq, ih]
    push_cast
    ring

/-- Jutila page 53, divisor mask average for the principal character.
Over a complete multiple of the joint period the mean of a divisor mask
with a coprimality condition is phi of q divided by q and the divisor. -/
theorem coprime_divisor_mask_sum {q d : ℕ} (hd : 0 < d) (hcop : d.Coprime q) (K : ℕ) :
    (∑ n ∈ range (K * q * d), if d ∣ n ∧ n.Coprime q then (1 : ℝ) else 0) =
      (K : ℝ) * q.totient := by
  let T := (range (K * q)).filter (fun n => n.Coprime q)
  let S := (range (K * q * d)).filter (fun n => d ∣ n ∧ n.Coprime q)
  have he : T.image (fun n => n * d) = S := by
    ext n
    constructor
    · intro hn
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
      obtain ⟨hu', hc⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hu') hd),
        dvd_mul_left d u, Nat.coprime_mul_iff_left.mpr ⟨hc, hcop⟩⟩
    · intro hn
      obtain ⟨hn', hnd, hnc⟩ := mem_filter.mp hn
      obtain ⟨u, rfl⟩ := hnd
      have hu : u < K * q := (Nat.mul_lt_mul_right hd).mp (by simpa [Nat.mul_comm] using mem_range.mp hn')
      refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hu, ?_⟩, Nat.mul_comm _ _⟩
      exact (Nat.coprime_mul_iff_left.mp hnc).2
  rw [← sum_filter]
  change (∑ n ∈ S, (1 : ℝ)) = _
  rw [← he, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  rw [sum_filter]
  exact coprime_indicator_sum q K

noncomputable def pseudoCore (r n : ℕ) : ℝ :=
  ∏ p ∈ (Nat.gcd n r).primeFactors, (1 - (p : ℝ))

noncomputable def pairEulerPrime (r r' p : ℕ) : ℝ :=
  if p ∈ r.primeFactors ∧ p ∈ r'.primeFactors then (1 - (p : ℝ)) ^ 2 - 1 else -(p : ℝ)

theorem pseudoCore_filter {r n : ℕ} (hr : r ≠ 0) :
    pseudoCore r n = ∏ p ∈ r.primeFactors.filter (fun p => p ∣ n), (1 - (p : ℝ)) := by
  unfold pseudoCore
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hp, ⟨hpn, hpr⟩, _⟩
    exact ⟨⟨hp, hpr, hr⟩, hpn⟩
  · rintro ⟨⟨hp, hpr, _⟩, hpn⟩
    exact ⟨hp, ⟨hpn, hpr⟩, Nat.gcd_ne_zero_right hr⟩

/-- Jutila page 48 Lemma 2 in the page 54 model. The product of two
pseudocharacters has the divisor coefficients of their joint Euler product. -/
theorem pseudo_pair_expansion {r r' n : ℕ} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    pseudoCore r n * pseudoCore r' n =
      ∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
        if (∏ p ∈ u, p) ∣ n then ∏ p ∈ u, pairEulerPrime r r' p else 0 := by
  classical
  let A := r.primeFactors
  let B := r'.primeFactors
  let f (p : ℕ) : ℝ := if p ∣ n then 1 - p else 1
  have hA :
      pseudoCore r n = ∏ p ∈ A ∪ B, if p ∈ A then f p else 1 := by
    rw [pseudoCore_filter hr, prod_filter, prod_union_eq_left (fun p _ hp => ite_eq_right hp)]
    apply prod_congr rfl
    intro p hp
    rw [ite_eq_left hp]
  have hB :
      pseudoCore r' n = ∏ p ∈ A ∪ B, if p ∈ B then f p else 1 := by
    rw [pseudoCore_filter hr', prod_filter, prod_union_eq_right (fun p _ hp => ite_eq_right hp)]
    apply prod_congr rfl
    intro p hp
    rw [ite_eq_left hp]
  rw [hA, hB, ← prod_mul_distrib]
  calc
    _ = ∏ p ∈ A ∪ B, (1 + if p ∣ n then pairEulerPrime r r' p else 0) := by
      apply prod_congr rfl
      intro p hp
      by_cases hpn : p ∣ n <;> by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B
      all_goals
        first
        | exfalso; exact (mem_union.mp hp).elim hpa hpb
        | simp only [f, pairEulerPrime, show r.primeFactors = A from rfl,
            show r'.primeFactors = B from rfl, hpn, hpa, hpb, true_and, false_and,
            and_false, and_true, ite_true, ite_false] <;> ring
    _ = _ := by
      rw [Finset.prod_one_add]
      apply sum_congr rfl
      intro u hu
      have hs : (∏ p ∈ u, p) ∣ n ↔ ∀ p ∈ u, p ∣ n := by
        constructor
        · intro hd p hp
          exact (Finset.dvd_prod_of_mem _ hp).trans hd
        · intro hd
          rcases eq_or_ne n 0 with rfl | hn
          · exact dvd_zero _
          · refine (Finset.prod_dvd_prod_of_subset _ _ id ?_).trans (Nat.prod_primeFactors_dvd n)
            intro p hp
            have hprime : p.Prime := by
              rcases mem_union.mp (mem_powerset.mp hu hp) with h | h
              · exact Nat.prime_of_mem_primeFactors h
              · exact Nat.prime_of_mem_primeFactors h
            exact Nat.mem_primeFactors.mpr ⟨hprime, hd p hp, hn⟩
      by_cases h : (∏ p ∈ u, p) ∣ n
      · rw [ite_eq_left h]
        apply prod_congr rfl
        intro p hp
        exact ite_eq_left (hs.mp h p hp)
      · rw [ite_eq_right h]
        have hh : ∃ p ∈ u, ¬ p ∣ n := by
          by_contra hh
          push Not at hh
          exact h (hs.mpr hh)
        obtain ⟨p, hp, hpn⟩ := hh
        exact prod_eq_zero hp (ite_eq_right hpn)

theorem pseudo_core_norm_div {r n : ℕ} (hr : 0 < r) :
    ‖pseudoCore r n / r‖ ≤ 1 := by
  have hgp := Nat.gcd_pos_of_pos_right n hr
  have hprod := Nat.le_of_dvd hgp (Nat.prod_primeFactors_dvd (Nat.gcd n r))
  rw [Real.norm_eq_abs, abs_div, show |(r : ℝ)| = r from abs_of_nonneg (Nat.cast_nonneg r),
    div_le_one (by exact_mod_cast hr), pseudoCore, abs_prod]
  calc
    _ ≤ ∏ p ∈ (Nat.gcd n r).primeFactors, (p : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ r := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod.trans (Nat.le_of_dvd hr (Nat.gcd_dvd_right _ _))

theorem coprime_pseudo_pair_period (q r r' n : ℕ) :
    (if (n + q * r * r').Coprime q then
      pseudoCore r (n + q * r * r') / r * (pseudoCore r' (n + q * r * r') / r') else 0) =
      if n.Coprime q then pseudoCore r n / r * (pseudoCore r' n / r') else 0 := by
  have hq : q ∣ q * r * r' := (dvd_mul_right q r).trans (dvd_mul_right _ _)
  have hr : r ∣ q * r * r' := (dvd_mul_left r q).trans (dvd_mul_right _ _)
  have hr' : r' ∣ q * r * r' := dvd_mul_left _ _
  simp only [Nat.add_coprime_iff_left hq]
  rcases hr with ⟨u, hu⟩
  rcases hr' with ⟨v, hv⟩
  unfold pseudoCore
  rw [show Nat.gcd (n + q * r * r') r = Nat.gcd n r by
        rw [hu, Nat.gcd_add_mul_left_left],
      show Nat.gcd (n + q * r * r') r' = Nat.gcd n r' by
        rw [hv, Nat.gcd_add_mul_left_left]]

theorem coprime_pseudo_pair_mean {q r r' : ℕ} (hq : 0 < q)
    (hr : Squarefree r) (hr' : Squarefree r') (hqr : r.Coprime q) (hqr' : r'.Coprime q) :
    (∑ n ∈ range (q * r * r'), if n.Coprime q then
      pseudoCore r n / r * (pseudoCore r' n / r') else 0) / (q * r * r' : ℕ) =
      ((q.totient : ℝ) / q) * (if r = r' then (r.totient : ℝ) else 0) / (r * r' : ℕ) := by
  classical
  let S := (r.primeFactors ∪ r'.primeFactors).powerset
  let d (u : Finset ℕ) := ∏ p ∈ u, p
  let c (u : Finset ℕ) := ∏ p ∈ u, pairEulerPrime r r' p
  have hd (u : Finset ℕ) (hu : u ∈ S) : d u ∣ r * r' := by
    apply (Finset.prod_dvd_prod_of_subset _ _ id ?_).trans (Nat.prod_primeFactors_dvd _)
    intro p hp
    rcases mem_union.mp (mem_powerset.mp hu hp) with hp | hp
    · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hprime, hdiv.trans (dvd_mul_right _ _),
        Nat.mul_ne_zero hr.ne_zero hr'.ne_zero⟩
    · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hprime, hdiv.trans (dvd_mul_left _ _),
        Nat.mul_ne_zero hr.ne_zero hr'.ne_zero⟩
  have hdp (u : Finset ℕ) (hu : u ∈ S) : 0 < d u :=
    Nat.pos_of_dvd_of_pos (hd u hu) (Nat.mul_pos (Nat.pos_of_ne_zero hr.ne_zero) (Nat.pos_of_ne_zero hr'.ne_zero))
  have hpair (n : ℕ) : (if n.Coprime q then pseudoCore r n / r * (pseudoCore r' n / r') else 0) =
      (∑ u ∈ S, if d u ∣ n ∧ n.Coprime q then c u else 0) / ((r : ℝ) * r') := by
    rw [div_mul_div_comm]
    by_cases h : n.Coprime q
    · rw [if_pos h, pseudo_pair_expansion hr.ne_zero hr'.ne_zero]
      congr 1
      apply sum_congr rfl
      intro u hu
      by_cases hd' : d u ∣ n
      · rw [if_pos hd', if_pos ⟨hd', h⟩]
      · rw [if_neg hd', if_neg (fun hh => hd' hh.1)]
    · rw [if_neg h]
      simp only [h, and_false, if_false, sum_const_zero, zero_div]
  simp_rw [hpair, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hcount (u : Finset ℕ) (hu : u ∈ S) :
      (∑ n ∈ range (q * r * r'), if d u ∣ n ∧ n.Coprime q then c u else 0) /
        (q * r * r' : ℕ) = ((q.totient : ℝ) / q) * (c u / d u) := by
    obtain ⟨k, hk⟩ := hd u hu
    have hcop := (Nat.coprime_mul_iff_left.mpr ⟨hqr, hqr'⟩).coprime_dvd_left (hd u hu)
    have he : q * r * r' = k * q * d u := by rw [mul_assoc, hk]; ac_rfl
    simp_rw [show ∀ n : ℕ, (if d u ∣ n ∧ n.Coprime q then c u else 0) =
        (if d u ∣ n ∧ n.Coprime q then (1 : ℝ) else 0) * c u from fun n => by split_ifs <;> simp]
    rw [← sum_mul, he, coprime_divisor_mask_sum (hdp u hu) hcop]
    have hk0 : k ≠ 0 := by
      intro heq
      rw [heq, mul_zero] at hk
      exact (Nat.mul_ne_zero hr.ne_zero hr'.ne_zero) hk
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hk0, Nat.cast_ne_zero.mpr hq.ne', Nat.cast_ne_zero.mpr (hdp u hu).ne']
  have hs : (∑ u ∈ S, c u / (d u : ℝ)) = if r = r' then (r.totient : ℝ) else 0 := by
    simpa only [S, c, d, pairEulerPrime, Nat.cast_prod] using Pseudo407.pseudcharacter_kernel_sum hr hr'
  rw [div_right_comm, Finset.sum_div, ← hs, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    exact hcount
  · push_cast
    rfl

noncomputable def residueAuxiliaries (D : ℝ) (q : ℕ) : Finset ℕ :=
  (Icc 1 ⌊D ^ (1 / 100 : ℝ)⌋₊).filter (fun r => Squarefree r ∧ r.Coprime q)

/-- Jutila pages 48 and 54. The multiplier for a pair of pseudocharacters
sums the finite Euler coefficients of their joint divisor masks. -/
noncomputable def residuePairMultiplier (D : ℝ) (q q' : ℕ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ∑ r ∈ residueAuxiliaries D q, ∑ r' ∈ residueAuxiliaries D q',
    (∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
      ((∏ p ∈ u, pairEulerPrime r r' p : ℝ) : ℂ) * χ (∏ p ∈ u, p : ℕ) *
        ((∏ p ∈ u, p : ℕ) : ℂ) ^ (-s)) / ((r : ℂ) * r')

theorem pair_divisor_pos {r r' : ℕ} {u : Finset ℕ}
    (hu : u ∈ (r.primeFactors ∪ r'.primeFactors).powerset) : 0 < ∏ p ∈ u, p := by
  apply Finset.prod_pos
  intro p hp
  rcases mem_union.mp (mem_powerset.mp hu hp) with h | h
  · exact (Nat.prime_of_mem_primeFactors h).pos
  · exact (Nat.prime_of_mem_primeFactors h).pos

theorem residue_pair_multiplier_differentiable (D : ℝ) (q q' : ℕ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) : Differentiable ℂ (residuePairMultiplier D q q' χ) := by
  unfold residuePairMultiplier
  apply Differentiable.fun_sum
  intro r hr
  apply Differentiable.fun_sum
  intro r' hr'
  apply Differentiable.div_const
  apply Differentiable.fun_sum
  intro u hu
  have hd : ((∏ p ∈ u, p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pair_divisor_pos hu).ne'
  exact ((differentiable_id.neg.const_cpow (Or.inl hd)).const_mul _)

theorem pair_mask_series {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 1 < s.re) {r r' : ℕ} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    (∑' n, (pseudoCore r n : ℂ) * (pseudoCore r' n : ℂ) * χ n * (n : ℂ) ^ (-s)) =
      χ.LFunction s * (∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
        ((∏ p ∈ u, pairEulerPrime r r' p : ℝ) : ℂ) * χ (∏ p ∈ u, p : ℕ) *
          ((∏ p ∈ u, p : ℕ) : ℂ) ^ (-s)) := by
  classical
  let U := (r.primeFactors ∪ r'.primeFactors).powerset
  let d (u : Finset ℕ) : ℕ := ∏ p ∈ u, p
  let c (u : Finset ℕ) : ℂ := ((∏ p ∈ u, pairEulerPrime r r' p : ℝ) : ℂ)
  let mask (u : Finset ℕ) (n : ℕ) : ℂ := if d u ∣ n then χ n * (n : ℂ) ^ (-s) else 0
  have hmask (u : Finset ℕ) : Summable (mask u) := by
    refine .of_norm_bounded (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun he => by rw [he, Complex.zero_re] at hs; linarith)
      simp [mask, Complex.zero_cpow hs0, Real.zero_rpow (show -s.re ≠ 0 by linarith)]
    · by_cases hd : d u ∣ n
      · rw [show mask u n = χ n * (n : ℂ) ^ (-s) from ite_eq_left hd, norm_mul,
          Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (DirichletCharacter.norm_le_one _ _)
      · rw [show mask u n = 0 from ite_eq_right hd, norm_zero]
        positivity
  have he (n : ℕ) : (pseudoCore r n : ℂ) * (pseudoCore r' n : ℂ) * χ n * (n : ℂ) ^ (-s) =
      ∑ u ∈ U, c u * mask u n := by
    rw [← Complex.ofReal_mul, pseudo_pair_expansion hr hr', Complex.ofReal_sum, sum_mul, sum_mul]
    apply sum_congr rfl
    intro u hu
    by_cases hd : d u ∣ n
    · simp [d, c, mask, hd, mul_assoc]
    · simp [d, c, mask, hd]
  simp_rw [he, Summable.tsum_finsetSum (fun u _ => (hmask u).mul_left (c u)), tsum_mul_left]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [show (∑' n, mask u n) = _ from chi_series_mask χ hs (pair_divisor_pos hu)]
  change _ = χ.LFunction s * (c u * χ (d u) * (d u : ℂ) ^ (-s))
  ring

/-- Jutila pages 48 and 54. In the half plane of absolute convergence
the bilinear Dirichlet series factors at the common character level. -/
theorem residue_pair_factor (D : ℝ) (q q' : ℕ) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1 < s.re) :
    (∑' n, (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χ n *
      (n : ℂ) ^ (-s)) = χ.LFunction s * residuePairMultiplier D q q' χ s := by
  classical
  let S := residueAuxiliaries D q
  let S' := residueAuxiliaries D q'
  let f (r r' n : ℕ) := (pseudoCore r n : ℂ) * (pseudoCore r' n : ℂ) * χ n * (n : ℂ) ^ (-s)
  have hr {u r : ℕ} (h : r ∈ residueAuxiliaries D u) : 0 < r := (mem_Icc.mp (mem_filter.mp h).1).1
  have hf (r r' : ℕ) (hr : 0 < r) (hr' : 0 < r') :
      Summable fun n => f r r' n / ((r : ℂ) * r') := by
    refine .of_norm_bounded (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun he => by rw [he, Complex.zero_re] at hs; linarith)
      simp [f, Complex.zero_cpow hs0, Real.zero_rpow (show -s.re ≠ 0 by linarith)]
    · rw [show f r r' n / ((r : ℂ) * r') =
          ((pseudoCore r n : ℂ) / r) * ((pseudoCore r' n : ℂ) / r') * χ n * (n : ℂ) ^ (-s) by
          dsimp [f]; ring]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
      apply mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h1 : ‖(pseudoCore r n : ℂ) / r‖ ≤ 1 := by
        norm_cast
        exact pseudo_core_norm_div hr
      have h2 : ‖(pseudoCore r' n : ℂ) / r'‖ ≤ 1 := by
        norm_cast
        exact pseudo_core_norm_div hr'
      have h3 := DirichletCharacter.norm_le_one χ (n : ZMod m)
      have h12 := (mul_le_of_le_one_left (norm_nonneg ((pseudoCore r' n : ℂ) / r')) h1).trans h2
      exact (mul_le_of_le_one_left (norm_nonneg (χ (n : ZMod m))) h12).trans h3
  have he (n : ℕ) : (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χ n *
      (n : ℂ) ^ (-s) = ∑ r ∈ S, ∑ r' ∈ S', f r r' n / ((r : ℂ) * r') := by
    change ((∑ r ∈ S, pseudoCore r n / r : ℝ) : ℂ) * ((∑ r' ∈ S', pseudoCore r' n / r' : ℝ) : ℂ) *
      χ n * (n : ℂ) ^ (-s) = _
    push_cast
    simp_rw [sum_mul]
    apply sum_congr rfl
    intro r hu
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply sum_congr rfl
    intro r' hu'
    dsimp [f]
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun r h => summable_sum (fun r' h' => hf r r' (hr h) (hr h')))]
  unfold residuePairMultiplier
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro r hu
  rw [Summable.tsum_finsetSum (fun r' h' => hf r r' (hr hu) (hr h'))]
  apply sum_congr rfl
  intro r' hu'
  rw [tsum_div_const]
  change ((∑' n, (pseudoCore r n : ℂ) * (pseudoCore r' n : ℂ) * χ n * (n : ℂ) ^ (-s)) /
    ((r : ℂ) * r')) = _
  rw [pair_mask_series χ hs (hr hu).ne' (hr hu').ne']
  ring

/-- Jutila page 54. On the closed right half plane the finite multiplier
for a pair costs at most the fourth power of the auxiliary cutoff. -/
theorem residue_pair_multiplier_bound {D : ℝ} (hD : 1 ≤ D) (q q' : ℕ) {m : ℕ}
    (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖residuePairMultiplier D q q' χ s‖ ≤ D ^ (1 / 25 : ℝ) := by
  classical
  let R := D ^ (1 / 100 : ℝ)
  let S := residueAuxiliaries D q
  let S' := residueAuxiliaries D q'
  let F (r r' : ℕ) := ∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
    ((∏ p ∈ u, pairEulerPrime r r' p : ℝ) : ℂ) * χ (∏ p ∈ u, p : ℕ) *
      ((∏ p ∈ u, p : ℕ) : ℂ) ^ (-s)
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have hmem {q r : ℕ} (hr : r ∈ residueAuxiliaries D q) :
      0 < r ∧ (r : ℝ) ≤ R ∧ Squarefree r := by
    have hm := mem_filter.mp hr
    exact ⟨(mem_Icc.mp hm.1).1,
      (by exact_mod_cast (mem_Icc.mp hm.1).2 : (r : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans (Nat.floor_le hR), hm.2.1⟩
  have hcard (q : ℕ) : (residueAuxiliaries D q).card ≤ R := by
    have hh : (residueAuxiliaries D q).card ≤ ⌊R⌋₊ := by
      unfold residueAuxiliaries
      exact (card_le_card (filter_subset _ _)).trans (by simp [R])
    exact (by exact_mod_cast hh : ((residueAuxiliaries D q).card : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans (Nat.floor_le hR)
  have hterm {r r' : ℕ} (hr : r ∈ S) (hr' : r' ∈ S') :
      ‖F r r' / ((r : ℂ) * r')‖ ≤ R ^ 2 := by
    have ⟨hr0, hrR, hrs⟩ := hmem hr
    have ⟨hr0', hrR', hrs'⟩ := hmem hr'
    have hF : ‖F r r'‖ ≤ (r : ℝ) ^ 2 * (r' : ℝ) ^ 2 := by
      let U := (r.primeFactors ∪ r'.primeFactors).powerset
      let c (u : Finset ℕ) := ∏ p ∈ u, pairEulerPrime r r' p
      let d (u : Finset ℕ) : ℕ := ∏ p ∈ u, p
      calc
        _ ≤ ∑ u ∈ U, ‖(c u : ℂ) * χ (d u) * (d u : ℂ) ^ (-s)‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ U, |c u| := by
          apply sum_le_sum
          intro u hu
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_natCast_cpow_of_pos (pair_divisor_pos hu), Complex.neg_re]
          refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ?_).trans
            (mul_le_of_le_one_right (abs_nonneg _) (DirichletCharacter.norm_le_one _ _))
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast pair_divisor_pos hu) (by linarith)
        _ ≤ _ := by
          refine (Pseudo407.pseudcharacter_kernel_absolute r r').trans ?_
          have hr'1 := detector_subset_product_bound hrs
          have hr'2 := detector_subset_product_bound hrs'
          rw [← Finset.prod_one_add] at hr'1 hr'2
          simpa only [add_comm] using mul_le_mul hr'1 hr'2 (by positivity) (by positivity)
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hd : 0 < (r : ℝ) * r' := by positivity
    calc
      _ ≤ ((r : ℝ) ^ 2 * (r' : ℝ) ^ 2) / ((r : ℝ) * r') := div_le_div_of_nonneg_right hF hd.le
      _ = (r : ℝ) * r' := by rw [← mul_pow, sq, mul_div_cancel_right₀ _ hd.ne']
      _ ≤ R ^ 2 := by rw [pow_two]; exact mul_le_mul hrR hrR' (Nat.cast_nonneg _) hR
  change ‖∑ r ∈ S, ∑ r' ∈ S', F r r' / ((r : ℂ) * r')‖ ≤ _
  calc
    _ ≤ ∑ r ∈ S, ∑ r' ∈ S', R ^ 2 :=
      (norm_sum_le _ _).trans (sum_le_sum fun r hr => (norm_sum_le _ _).trans (sum_le_sum (fun r' hr' => hterm hr hr')))
    _ ≤ R ^ 4 := by
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ R * (R * R ^ 2) := by
          gcongr
          · exact hcard q
          · exact hcard q'
        _ = _ := by ring
    _ = _ := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ D), show (1 / 100 : ℝ) * (4 : ℕ) = 1 / 25 by norm_num]

/-- Jutila page 49 Lemma 3 and page 53. At the principal pole the finite
bilinear multiplier is the matching-index totient sum. -/
theorem residue_pair_multiplier_one (D : ℝ) (q : ℕ) :
    residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) 1 =
      ∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2 := by
  classical
  let S := residueAuxiliaries D q
  have hlocal (r r' : ℕ) (hr : r ∈ S) (hr' : r' ∈ S) :
      (∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
        ((∏ p ∈ u, pairEulerPrime r r' p : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ (q * q)) (∏ p ∈ u, p : ℕ) *
          ((∏ p ∈ u, p : ℕ) : ℂ) ^ (-1 : ℂ)) =
      if r = r' then (r.totient : ℂ) else 0 := by
    have ⟨hsr, hcr⟩ := (mem_filter.mp hr).2
    have ⟨hsr', hcr'⟩ := (mem_filter.mp hr').2
    have he : (∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
        (∏ p ∈ u, pairEulerPrime r r' p) / (∏ p ∈ u, (p : ℝ))) =
        if r = r' then (r.totient : ℝ) else 0 := by
      simpa only [pairEulerPrime] using Pseudo407.pseudcharacter_kernel_sum hsr hsr'
    have hcast : (∑ u ∈ (r.primeFactors ∪ r'.primeFactors).powerset,
        ((∏ p ∈ u, pairEulerPrime r r' p : ℝ) : ℂ) / ((∏ p ∈ u, p : ℕ) : ℂ)) =
        if r = r' then (r.totient : ℂ) else 0 := by
      have hc := congrArg Complex.ofReal he
      by_cases h : r = r' <;> push_cast at hc <;> simpa [h, Nat.cast_prod] using hc
    rw [← hcast]
    apply sum_congr rfl
    intro u hu
    have hcop : (∏ p ∈ u, p).Coprime q := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      rcases mem_union.mp (mem_powerset.mp hu hp) with hp | hp
      · exact hcr.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      · exact hcr'.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have huunit : IsUnit ((∏ p ∈ u, p : ℕ) : ZMod (q * q)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_mul_iff_right.mpr ⟨hcop, hcop⟩)
    rw [MulChar.one_apply huunit, mul_one, Complex.cpow_neg_one, div_eq_mul_inv]
  unfold residuePairMultiplier
  refine sum_congr rfl fun r hr => ?_
  calc
    _ = ∑ r' ∈ S, (if r = r' then (r.totient : ℂ) else 0) / ((r : ℂ) * r') := by
      apply sum_congr rfl
      intro r' hr'
      rw [hlocal r r' hr hr']
    _ = _ := by
      rw [sum_eq_single_of_mem r hr]
      · simp [pow_two]
      · intro r' hr' hne
        simp [hne.symm]

/-- Jutila page 53, after display 3.6. The smoothing difference removes
the Gamma pole for the nonprincipal part of the bilinear integral. -/
theorem smoothing_difference_extension (ξ η : ℝ) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k {z : ℂ | -1 < z.re} ∧
      ∀ z : ℂ, -1 < z.re → z ≠ 0 →
        k z = (Complex.exp (z * η) - Complex.exp (z * ξ)) * Complex.Gamma z := by
  let g : ℂ → ℂ := fun z => Complex.exp (z * η) - Complex.exp (z * ξ)
  have hg : Differentiable ℂ g := by dsimp [g]; fun_prop
  have hs : {z : ℂ | -1 < z.re} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine ⟨fun z => dslope g 0 z * Complex.Gamma (z + 1), ?_, ?_⟩
  · apply ((Complex.differentiableOn_dslope hs).mpr hg.differentiableOn).mul
    intro z hz
    have hG : DifferentiableAt ℂ Complex.Gamma (z + 1) := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have he := congrArg Complex.re hn
      simp at he
      change -1 < z.re at hz
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hG.comp z (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v + 1) z)).differentiableWithinAt
  · intro z hz hz0
    change dslope g 0 z * Complex.Gamma (z + 1) = g z * Complex.Gamma z
    rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
      Complex.Gamma_add_one _ hz0]
    field_simp

/-- Jutila page 53, the contour shift for a bilinear term with no
principal pole. The left line is bounded away from the next Gamma pole. -/
theorem gram_exponential_diff_shift {a ξ η : ℝ} (ha : -(199 / 200 : ℝ) ≤ a)
    (ha' : a ≤ -(99 / 100 : ℝ)) (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | z.re ∈ Set.Icc a 1})
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z, z.re ∈ Set.Icc a 1 → ‖g z‖ ≤ B * (1 + |z.im|)) :
    let f (z : ℂ) := g z * (Complex.exp (z * η) - Complex.exp (z * ξ)) * Complex.Gamma z
    (∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)) = ∫ t : ℝ, f (1 + (t : ℂ) * Complex.I) := by
  dsimp only
  obtain ⟨k, hk, hke⟩ := smoothing_difference_extension ξ η
  let f (z : ℂ) := g z * k z
  have halo : -1 < a := by linarith
  have hahi : a < 0 := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hf : DifferentiableOn ℂ f {z : ℂ | z.re ∈ Set.Icc a 1} :=
    hg.mul (hk.mono fun z hz => halo.trans_le hz.1)
  have heq {z : ℂ} (hz : z.re ∈ Set.Icc a 1) (hz0 : z ≠ 0) :
      f z = g z * (Complex.exp (z * η) - Complex.exp (z * ξ)) * Complex.Gamma z := by
    dsimp [f]
    rw [hke z (halo.trans_le hz.1) hz0, mul_assoc]
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let K := B * (Real.exp η + Real.exp ξ) * Cγ
  let F (t : ℝ) := (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  have hmain {z : ℂ} (hz : z.re ∈ Set.Icc a 1) (hz0 : z ≠ 0)
      (hG : ‖Complex.Gamma z‖ ≤ Cγ * ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|))) :
      ‖f z‖ ≤ K * F z.im := by
    have hexp (u : ℝ) (hu : 0 ≤ u) : ‖Complex.exp (z * u)‖ ≤ Real.exp u := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hz.2 hu
    have hd := (norm_sub_le (Complex.exp (z * η)) (Complex.exp (z * ξ))).trans
      (add_le_add (hexp η hη) (hexp ξ hξ))
    rw [heq hz hz0, norm_mul, norm_mul]
    calc
      _ ≤ (B * (1 + |z.im|)) * (Real.exp η + Real.exp ξ) *
          (Cγ * ((1 + |z.im|) * Real.exp (-(Real.pi / 2) * |z.im|))) := by
        gcongr
        exact hbound _ hz
      _ = _ := by dsimp [K, F]; ring
  have hleftG (t : ℝ) : ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
    have h := detector_gamma_shift_bound (β := 1 / 200 - a) (by linarith) (by linarith) t
    rw [show (1 / 200 : ℝ) - (1 / 200 - a) = a by ring] at h
    exact h
  have hrightG (t : ℝ) : ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ≤
      Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
    have h := detector_gamma_strip (z := 1 + (t : ℂ) * Complex.I) (by norm_num) (by norm_num)
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at h
    refine h.trans ?_
    dsimp [Cγ]
    gcongr
    norm_num
  have hne {x : ℝ} (hx : x ≠ 0) (t : ℝ) : (x : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    exact hx (by simpa using congrArg Complex.re h)
  have hline {x : ℝ} (hx : x ∈ Set.Icc a 1) (hx0 : x ≠ 0)
      (hG : ∀ t : ℝ, ‖Complex.Gamma ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|))) :
      Integrable (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    have hc : Continuous (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * Complex.I)) :=
      hf.continuousOn.comp_continuous (by fun_prop) (fun t => by simpa)
    refine Integrable.mono' (detector_envelope_integrable.const_mul K) hc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    simpa [F] using hmain (by simpa using hx) (hne hx0 t) (by simpa using hG t)
  have hhor : ∀ ε > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ x ∈ Set.Icc a 1,
      ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε ∧
        ‖f ((x : ℂ) - (t : ℂ) * Complex.I)‖ ≤ ε := by
    intro ε hε
    have hlim : Tendsto (fun t => K * F t) atTop (𝓝 0) := by
      simpa only [mul_zero] using detector_envelope_tendsto.const_mul K
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with t ht ht1 x hx
    have hside (y : ℝ) (hy : |y| = t) : ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε := by
      let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hzre : z.re = x := by simp [z]
      have hzim : z.im = y := by simp [z]
      have hz0 : z ≠ 0 := by
        intro hz
        rw [hz, Complex.zero_im] at hzim
        rw [← hzim, abs_zero] at hy
        linarith
      have h := hmain (z := z) (by simpa [hzre] using hx) hz0
        (detector_gamma_horizontal (by rw [hzre]; exact halo.trans_le hx.1)
          (by rw [hzre]; exact hx.2) (by rwa [hzim, hy]))
      have he : F z.im = F t := by dsimp [F]; rw [hzim, hy, abs_of_nonneg (by linarith : 0 ≤ t)]
      exact h.trans (he ▸ ht.le)
    have ht0 : 0 ≤ t := by linarith
    exact ⟨hside t (abs_of_nonneg ht0), by
      simpa [sub_eq_add_neg, neg_mul] using hside (-t) (by simp [abs_of_nonneg ht0])⟩
  have h := vertical_integral_shift ha1 f hf
    (hline ⟨le_rfl, ha1⟩ hahi.ne hleftG) (hline ⟨ha1, le_rfl⟩ one_ne_zero hrightG) hhor
  have hleft (t : ℝ) := heq (z := (a : ℂ) + (t : ℂ) * Complex.I) (by simpa) (hne hahi.ne t)
  have hright (t : ℝ) := heq (z := 1 + (t : ℂ) * Complex.I) (by simpa) (hne one_ne_zero t)
  simpa only [Complex.ofReal_one, hleft, hright] using h

set_option maxHeartbeats 1000000 in
/-- Jutila pages 53 and 54. The bilinear product for distinct primitive
characters can move to the positive line at one hundredth in the L argument.
The continuation at the Gamma pole uses the smoothing difference. -/
theorem residue_nonprincipal_integrals_equal {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {D ξ η : ℝ} (hD : 1 ≤ D)
    (hξ : 0 ≤ ξ) (hη : 0 ≤ η) (q q' : ℕ) {ρ : ℂ} (hρ : 1 ≤ ρ.re)
    (hρ' : ρ.re ≤ 201 / 200) :
    let a := 1 / 100 - ρ.re
    let f (z : ℂ) := χ.LFunction (ρ + z) * residuePairMultiplier D q q' χ (ρ + z) *
      (Complex.exp (z * η) - Complex.exp (z * ξ)) * Complex.Gamma z
    (∫ t : ℝ, f ((a : ℂ) + (t : ℂ) * Complex.I)) = ∫ t : ℝ, f (1 + (t : ℂ) * Complex.I) := by
  dsimp only
  let a := 1 / 100 - ρ.re
  let g (z : ℂ) := χ.LFunction (ρ + z) * residuePairMultiplier D q q' χ (ρ + z)
  have ha : -(199 / 200 : ℝ) ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ -(99 / 100 : ℝ) := by dsimp [a]; linarith
  have hM := residue_pair_multiplier_differentiable D q q' χ
  have hg : DifferentiableOn ℂ g {z : ℂ | z.re ∈ Set.Icc a 1} :=
    (((DirichletCharacter.differentiable_LFunction hχ).comp (by fun_prop)).mul
      (hM.comp (by fun_prop))).differentiableOn
  let B := (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
  let C := 100 * B * D ^ (1 / 25 : ℝ) * (3 + |ρ.im|)
  have hcond : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos m)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hlog : 0 ≤ Real.log (χ.conductor : ℝ) := Real.log_nonneg (by exact_mod_cast hcond)
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (z : ℂ) (hz : z.re ∈ Set.Icc a 1) : ‖g z‖ ≤ C * (1 + |z.im|) := by
    have hmin : 1 / 100 ≤ (ρ + z).re := by
      have hh := hz.1
      dsimp [a] at hh
      simp only [Complex.add_re]
      linarith
    have hmax : (ρ + z).re ≤ 3 := by
      simp only [Complex.add_re]
      linarith [hz.2]
    have hn : ‖ρ + z‖ ≤ (3 + |ρ.im|) * (1 + |z.im|) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ (ρ + z).re), Complex.add_im]
      calc
        _ ≤ 3 + |ρ.im| + |z.im| := by linarith [abs_add_le ρ.im z.im]
        _ ≤ _ := by nlinarith [abs_nonneg z.im, mul_nonneg (abs_nonneg ρ.im) (abs_nonneg z.im)]
    have hL := norm_imprimitive_LFunction_le hχ (s := ρ + z) (by linarith)
    have hL' : ‖χ.LFunction (ρ + z)‖ ≤ 100 * B * ((3 + |ρ.im|) * (1 + |z.im|)) := by
      refine hL.trans ?_
      rw [div_le_iff₀ (by linarith : 0 < (ρ + z).re)]
      calc
        _ ≤ B * ((3 + |ρ.im|) * (1 + |z.im|)) := mul_le_mul_of_nonneg_left hn hB
        _ = (100 * B * ((3 + |ρ.im|) * (1 + |z.im|))) * (1 / 100 : ℝ) := by ring
        _ ≤ _ := by gcongr
    rw [show g z = _ from rfl, norm_mul]
    calc
      _ ≤ (100 * B * ((3 + |ρ.im|) * (1 + |z.im|))) * D ^ (1 / 25 : ℝ) :=
        mul_le_mul hL' (residue_pair_multiplier_bound hD q q' χ (by linarith)) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [C]; ring
  exact gram_exponential_diff_shift ha ha' hξ hη hg hC hbound

/-- Jutila page 54. After moving to the positive line, the nonprincipal
bilinear integral has the lower smoothing scale raised to the shifted real part. -/
theorem norm_residue_nonprincipal_integral_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {D ξ η : ℝ} (hD : 1 ≤ D)
    (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (q q' : ℕ) {ρ : ℂ} (hρ : 1 ≤ ρ.re)
    (hρ' : ρ.re ≤ 201 / 200) :
    let a := 1 / 100 - ρ.re
    let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
    let B := (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
    let f (z : ℂ) := χ.LFunction (ρ + z) * residuePairMultiplier D q q' χ (ρ + z) *
      (Complex.exp (z * η) - Complex.exp (z * ξ)) * Complex.Gamma z
    ‖∫ t : ℝ, f (1 + (t : ℂ) * Complex.I)‖ ≤
      (200 * B * D ^ (1 / 25 : ℝ) * (1 + |ρ.im|) * Real.exp (a * ξ) * Cγ) *
        ∫ t : ℝ, (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|) := by
  dsimp only
  rw [← residue_nonprincipal_integrals_equal hχ hD hξ (hξ.trans hξη) q q' hρ hρ']
  let a := 1 / 100 - ρ.re
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let B := (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
  let K := 200 * B * D ^ (1 / 25 : ℝ) * (1 + |ρ.im|) * Real.exp (a * ξ) * Cγ
  let F (t : ℝ) := (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  have hcond : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos m)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hlog : 0 ≤ Real.log (χ.conductor : ℝ) := Real.log_nonneg (by exact_mod_cast hcond)
    positivity
  change _ ≤ K * ∫ t, F t
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (detector_envelope_integrable.const_mul K)
  refine Eventually.of_forall fun t => ?_
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hre : (ρ + z).re = 1 / 100 := by simp [z, a]
  have him : (ρ + z).im = ρ.im + t := by simp [z]
  have ha : a ≤ 0 := by dsimp [a]; linarith
  have hn : ‖ρ + z‖ ≤ (1 + |ρ.im|) * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him, abs_of_nonneg (by norm_num : 0 ≤ (1 / 100 : ℝ))]
    nlinarith [abs_add_le ρ.im t, mul_nonneg (abs_nonneg ρ.im) (abs_nonneg t)]
  have hL := norm_imprimitive_LFunction_le hχ (s := ρ + z) (by rw [hre]; norm_num)
  have hL' : ‖χ.LFunction (ρ + z)‖ ≤ 100 * B * ((1 + |ρ.im|) * (1 + |t|)) := by
    refine hL.trans ?_
    rw [hre, div_le_iff₀ (by norm_num : 0 < (1 / 100 : ℝ))]
    calc
      _ ≤ B * ((1 + |ρ.im|) * (1 + |t|)) := mul_le_mul_of_nonneg_left hn hB
      _ = _ := by ring
  have hG : ‖Complex.Gamma z‖ ≤ Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
    have h := detector_gamma_shift_bound (β := 1 / 200 - a) (by dsimp [a]; linarith)
      (by dsimp [a]; linarith) t
    rw [show (1 / 200 : ℝ) - (1 / 200 - a) = a by ring] at h
    exact h
  have hexp (u : ℝ) (hu : ξ ≤ u) : ‖Complex.exp (z * u)‖ ≤ Real.exp (a * ξ) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hzre]
    exact mul_le_mul_of_nonpos_left hu ha
  have hd := (norm_sub_le (Complex.exp (z * η)) (Complex.exp (z * ξ))).trans
    (add_le_add (hexp η hξη) (hexp ξ le_rfl))
  change ‖χ.LFunction (ρ + z) * residuePairMultiplier D q q' χ (ρ + z) *
        (Complex.exp (z * η) - Complex.exp (z * ξ)) * Complex.Gamma z‖ ≤ K * F t
  simp only [norm_mul]
  calc
    _ ≤ (100 * B * ((1 + |ρ.im|) * (1 + |t|))) * D ^ (1 / 25 : ℝ) *
        (Real.exp (a * ξ) + Real.exp (a * ξ)) *
        (Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|))) := by
      gcongr
      exact residue_pair_multiplier_bound hD q q' χ (by rw [hre]; norm_num)
    _ = _ := by dsimp [K, F]; ring

/-- Jutila page 53, the unaveraged bilinear series before shifting.
Its absolute Mellin representation uses the same finite multiplier
for principal and nonprincipal characters at the common level. -/
theorem residue_mellin_right_line {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {D Y : ℝ} (hD : 1 ≤ D) (hY : 0 < Y) (q q' : ℕ) {ρ : ℂ} (hρ : 0 < ρ.re) :
    let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
        Complex.Gamma (w t) * (Y : ℂ) ^ w t) =
      ∑' n : ℕ, (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χ n *
        (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) := by
  dsimp only
  let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  let a (n : ℕ) := if n = 0 then 0 else
    (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χ n
  let R := D ^ (1 / 100 : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have hDb : 0 ≤ D := by linarith
  have hn (n : ℕ) : ‖a n‖ ≤ R ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha0, norm_zero]
      exact sq_nonneg _
    rw [show a n = _ from ite_eq_right hn.ne', norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ (R * R) * 1 := by
        have h1 := jutila_pseudo_abs837 hDb q n
        have h2 := jutila_pseudo_abs837 hDb q' n
        have h3 := DirichletCharacter.norm_le_one χ (n : ZMod m)
        gcongr
      _ = _ := by ring
  have hsum : Summable (fun n : ℕ => ‖a n * (n : ℂ) ^ (-(ρ + 1))‖) := by
    refine .of_norm_bounded ((Real.summable_nat_rpow.mpr
      (show -(ρ.re + 1) < -1 by linarith)).mul_left (R ^ 2)) ?_
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp only [ha0, zero_mul, norm_zero]
      positivity
    · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_natCast_cpow_of_pos hnpos,
        Complex.neg_re, Complex.add_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hn n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfactor (t : ℝ) : (∑' n, a n * (n : ℂ) ^ (-(ρ + w t))) =
      χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) := by
    have hre : 1 < (ρ + w t).re := by simp [w]; linarith
    rw [← residue_pair_factor D q q' χ hre]
    apply tsum_congr
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : -(ρ + w t) ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h, Complex.zero_re] at hre; linarith)
      simp only [ha0, Nat.cast_zero, Complex.zero_cpow hs0, zero_mul, mul_zero]
    · simp [a, hn.ne']
  have h := detector_mellin_right_line ha0 ρ hY hsum
  change (1 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, (∑' n, a n * (n : ℂ) ^ (-(ρ + w t))) * Complex.Gamma (w t) * (Y : ℂ) ^ w t) = _ at h
  simp only [hfactor] at h
  change (1 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
        Complex.Gamma (w t) * (Y : ℂ) ^ w t) = _
  rw [h]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : -ρ ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h, Complex.zero_re] at hρ; linarith)
    simp only [ha0, Nat.cast_zero, Complex.zero_cpow hs0, zero_mul, mul_zero]
  · simp [a, hn.ne']

theorem residue_right_integrable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ ≠ 1) {D Y : ℝ} (hD : 1 ≤ D) (hY : 0 < Y)
    (q q' : ℕ) {ρ : ℂ} (hρ : 1 ≤ ρ.re) (hρ' : ρ.re ≤ 201 / 200) :
    let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
    Integrable fun t : ℝ => χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
      Complex.Gamma (w t) * (Y : ℂ) ^ w t := by
  dsimp only
  let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  let B := (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
  let Cγ := 3 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let K := B * (3 + |ρ.im|) * D ^ (1 / 25 : ℝ) * Cγ * Y
  let F (t : ℝ) := (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  have hcond : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos m)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hlog : 0 ≤ Real.log (χ.conductor : ℝ) := Real.log_nonneg (by exact_mod_cast hcond)
    positivity
  have hc₁ : Continuous (fun t : ℝ => χ.LFunction (ρ + w t)) :=
    (DirichletCharacter.differentiable_LFunction hχ).continuous.comp (by dsimp [w]; fun_prop)
  have hc₂ : Continuous (fun t : ℝ => residuePairMultiplier D q q' χ (ρ + w t)) :=
    (residue_pair_multiplier_differentiable D q q' χ).continuous.comp (by dsimp [w]; fun_prop)
  have hΓ : Integrable (fun t : ℝ => Complex.Gamma (w t)) := by
    have h := LeanLab.HardyLittlewood1923.Task52.gamma_kernel_integrable
      (σ := (1 : ℝ)) (by norm_num) (by norm_num) (z := (1 : ℂ)) (by norm_num)
    simpa [w] using h
  have hc₄ : Continuous (fun t : ℝ => (Y : ℂ) ^ w t) :=
    Continuous.const_cpow (by dsimp [w]; fun_prop) (Or.inl (by exact_mod_cast hY.ne'))
  refine Integrable.mono' ((by
    have h := detector_envelope_integrable.const_mul K
    exact h) : Integrable fun t => K * F t)
    (((hc₁.mul hc₂).aestronglyMeasurable.mul hΓ.aestronglyMeasurable).mul hc₄.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  have hwre : (w t).re = 1 := by simp [w]
  have hwim : (w t).im = t := by simp [w]
  have hmin : 1 ≤ (ρ + w t).re := by simp [hwre]; linarith
  have hmax : (ρ + w t).re ≤ 3 := by simp [hwre]; linarith
  have hn : ‖ρ + w t‖ ≤ (3 + |ρ.im|) * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ (ρ + w t).re), Complex.add_im, hwim]
    calc
      _ ≤ 3 + |ρ.im| + |t| := by linarith [abs_add_le ρ.im t]
      _ ≤ _ := by nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg ρ.im) (abs_nonneg t)]
  have hL := norm_imprimitive_LFunction_le hχ (s := ρ + w t) (by linarith)
  have hL' : ‖χ.LFunction (ρ + w t)‖ ≤ B * ((3 + |ρ.im|) * (1 + |t|)) :=
    hL.trans ((div_le_self (by positivity) hmin).trans (mul_le_mul_of_nonneg_left hn hB))
  have hG : ‖Complex.Gamma (w t)‖ ≤ Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
    have h := detector_gamma_strip (z := w t) (by rw [hwre]; norm_num) (by rw [hwre]; norm_num)
    simpa only [Cγ, hwim] using h
  change ‖χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
    Complex.Gamma (w t) * (Y : ℂ) ^ w t‖ ≤ K * F t
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hwre, Real.rpow_one]
  calc
    _ ≤ (B * ((3 + |ρ.im|) * (1 + |t|))) * D ^ (1 / 25 : ℝ) *
        (Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|))) * Y := by
      gcongr
      exact residue_pair_multiplier_bound hD q q' χ (by linarith)
    _ = _ := by dsimp [K, F]; ring

/-- Jutila page 53, the nonprincipal smoothed bilinear series. The shifted
contour bounds it by the lower scale with a negative power. -/
theorem norm_residue_nonprincipal_smoothed_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {D ξ η : ℝ} (hD : 1 ≤ D)
    (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) (q q' : ℕ) {ρ : ℂ} (hρ : 1 ≤ ρ.re)
    (hρ' : ρ.re ≤ 201 / 200) :
    let a := 1 / 100 - ρ.re
    let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
    let B := (m.divisors.card : ℝ) * (Real.sqrt χ.conductor * (1 + Real.log χ.conductor))
    ‖∑' n : ℕ, (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χ n *
      (n : ℂ) ^ (-ρ) * ((Real.exp (-(n : ℝ) / Real.exp η) - Real.exp (-(n : ℝ) / Real.exp ξ) : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) * ((200 * B * D ^ (1 / 25 : ℝ) * (1 + |ρ.im|) * Real.exp (a * ξ) * Cγ) *
        ∫ t : ℝ, (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)) := by
  dsimp only
  let w (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  let A (n : ℕ) : ℂ := (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χ n * (n : ℂ) ^ (-ρ)
  let R := D ^ (1 / 100 : ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have hDb : 0 ≤ D := by linarith
  have hA (n : ℕ) : ‖A n‖ ≤ R ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hρ0 : -ρ ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h, Complex.zero_re] at hρ; linarith)
      simp only [A, Nat.cast_zero, Complex.zero_cpow hρ0, mul_zero, norm_zero]
      exact sq_nonneg _
    rw [show A n = _ from rfl, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    have h1 := jutila_pseudo_abs837 hDb q n
    have h2 := jutila_pseudo_abs837 hDb q' n
    have h3 := DirichletCharacter.norm_le_one χ (n : ZMod m)
    have h4 : (n : ℝ) ^ (-ρ.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    rw [pow_two]
    exact (mul_le_of_le_one_right (by positivity) h4).trans (
      (mul_le_of_le_one_right (by positivity) h3).trans (mul_le_mul h1 h2 (abs_nonneg _) hR))
  have hs {Y : ℝ} (hY : 0 < Y) : Summable fun n : ℕ => A n * (Real.exp (-(n : ℝ) / Y) : ℂ) := by
    have hx : |Real.exp (-1 / Y)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hY
    refine .of_norm_bounded ((summable_geometric_of_abs_lt_one hx).mul_left (R ^ 2)) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul,
      show -(n : ℝ) / Y = n * (-1 / Y) by ring]
    exact mul_le_mul_of_nonneg_right (hA n) (Real.exp_nonneg _)
  have hp (u : ℝ) (z : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ z = Complex.exp (z * u) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  have he (u : ℝ) : (∑' n, A n * (Real.exp (-(n : ℝ) / Real.exp u) : ℂ)) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
        Complex.Gamma (w t) * Complex.exp (w t * u) := by
    have h := (residue_mellin_right_line χ hD (Real.exp_pos u) q q' (by linarith : 0 < ρ.re)).symm
    simpa only [A, w, hp] using h
  have hI (u : ℝ) : Integrable (fun t : ℝ => χ.LFunction (ρ + w t) *
      residuePairMultiplier D q q' χ (ρ + w t) * Complex.Gamma (w t) * Complex.exp (w t * u)) := by
    have h := residue_right_integrable hχ hD (Real.exp_pos u) q q' hρ hρ'
    simpa only [w, hp] using h
  change ‖∑' n : ℕ, A n * ((Real.exp (-(n : ℝ) / Real.exp η) -
      Real.exp (-(n : ℝ) / Real.exp ξ) : ℝ) : ℂ)‖ ≤ _
  simp_rw [Complex.ofReal_sub, mul_sub]
  rw [(hs (Real.exp_pos η)).tsum_sub (hs (Real.exp_pos ξ)), he η, he ξ, ← mul_sub,
    ← integral_sub (hI η) (hI ξ), norm_mul]
  have hk : ∀ t : ℝ, χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
      Complex.Gamma (w t) * Complex.exp (w t * η) -
      χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
      Complex.Gamma (w t) * Complex.exp (w t * ξ) =
      χ.LFunction (ρ + w t) * residuePairMultiplier D q q' χ (ρ + w t) *
      (Complex.exp (w t * η) - Complex.exp (w t * ξ)) * Complex.Gamma (w t) := by
    intro t
    ring
  simp_rw [hk]
  rw [norm_div, norm_one]
  have hnπ : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnπ]
  exact mul_le_mul_of_nonneg_left (norm_residue_nonprincipal_integral_le hχ hD hξ hξη q q' hρ hρ') (by positivity)
noncomputable def meanExpWindow (a b : ℝ) (n : ℕ) : ℝ :=
  ((∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100))) -
    (∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)))) / n

theorem meanExpWindow_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (Real.exp (-(n : ℝ) / Real.exp b) - Real.exp (-(n : ℝ) / Real.exp a)) / n ≤
      meanExpWindow a b n ∧
    meanExpWindow a b n ≤ Real.exp (-(n : ℝ) / Real.exp (b + b / 100)) := by
  let f : ℝ → ℝ := fun r => Real.exp (-(n : ℝ) / Real.exp r)
  have hmono : Monotone f := by
    intro x y hxy
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr hxy)
  have hc : Continuous f :=
    (continuous_const.div Real.continuous_exp (fun x => Real.exp_ne_zero x)).rexp
  have hi {g : ℝ → ℝ} (hg : Continuous g) :
      IntervalIntegrable (fun u => f (g u)) volume 0 1 := (hc.comp hg).intervalIntegrable _ _
  have h1 : f b ≤ ∫ u in (0 : ℝ)..1, f (b + u * b / 100) := by
    calc
      f b = ∫ _ in (0 : ℝ)..1, f b := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable 0 1) (hi (by fun_prop))
        (fun u hu => hmono (by nlinarith [mul_nonneg hu.1 (ha.trans hab)]))
  have h2 : (∫ u in (0 : ℝ)..1, f (a - u * a / 100)) ≤ f a := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, f a := intervalIntegral.integral_mono_on zero_le_one
        (hi (by fun_prop)) (continuous_const.intervalIntegrable 0 1)
        (fun u hu => hmono (by nlinarith [mul_nonneg hu.1 ha]))
      _ = _ := by simp
  have h3 : (∫ u in (0 : ℝ)..1, f (b + u * b / 100)) ≤ f (b + b / 100) := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, f (b + b / 100) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hi (by fun_prop)) (continuous_const.intervalIntegrable 0 1)
          (fun u hu => hmono (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (ha.trans hab)]))
      _ = _ := by simp
  have h4 : 0 ≤ ∫ u in (0 : ℝ)..1, f (a - u * a / 100) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.exp_nonneg _)
  refine ⟨div_le_div_of_nonneg_right (sub_le_sub h1 h2) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanExpWindow]
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold meanExpWindow
    rw [div_le_iff₀ (by positivity)]
    exact (sub_le_self _ h4).trans (h3.trans
      (le_mul_of_one_le_right (Real.exp_nonneg _) hnR))

noncomputable def diagonalMajorant (M N : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(n : ℝ) / N) / max M n

theorem diagonal_majorant_properties {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    Antitone (diagonalMajorant M N) ∧ (∀ n, 0 ≤ diagonalMajorant M N n) ∧
      Summable (diagonalMajorant M N) ∧
      (∑' n, diagonalMajorant M N n) ≤ 1 / M + Real.log (1 + N) := by
  have hpos (n : ℕ) : 0 < max M (n : ℝ) := hM.trans_le (le_max_left _ _)
  have hnonneg (n : ℕ) : 0 ≤ diagonalMajorant M N n :=
    div_nonneg (Real.exp_pos _).le (hpos n).le
  refine ⟨?_, hnonneg, ?_⟩
  · intro m n hmn
    unfold diagonalMajorant
    apply div_le_div₀ (Real.exp_pos _).le ?_ (hpos m) ?_
    · apply Real.exp_le_exp.mpr
      gcongr
    · exact max_le_max_left _ (by exact_mod_cast hmn)
  let x := Real.exp (-1 / N)
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hx])
  have hsum : Summable fun n : ℕ => diagonalMajorant M N (n + 1) := by
    refine .of_norm_bounded hs.summable fun n => ?_
    rw [Real.norm_of_nonneg (hnonneg _), diagonalMajorant]
    have he : Real.exp (-((n + 1 : ℕ) : ℝ) / N) = x ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he]
    push_cast
    exact div_le_div_of_nonneg_left (pow_nonneg hx.le _) (by positivity) (le_max_right _ _)
  have hsum0 := (summable_nat_add_iff 1).mp hsum
  refine ⟨hsum0, ?_⟩
  rw [← hsum0.sum_add_tsum_nat_add 1]
  simp only [sum_range_one, diagonalMajorant, Nat.cast_zero, neg_zero, zero_div,
    Real.exp_zero, max_eq_left hM.le]
  apply add_le_add_right
  calc
    _ ≤ -Real.log (1 - x) := by
      rw [← hs.tsum_eq]
      exact hsum.tsum_le_tsum (fun n => by
        have he : Real.exp (-((n + 1 : ℕ) : ℝ) / N) = x ^ (n + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [he]
        push_cast
        exact div_le_div_of_nonneg_left (pow_nonneg hx.le _) (by positivity) (le_max_right _ _)) hs.summable
    _ = Real.log ((1 - x)⁻¹) := (Real.log_inv _).symm
    _ ≤ Real.log (1 + N) := by
      apply Real.log_le_log (inv_pos.mpr (sub_pos.mpr hx1))
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hx1)]
      have h : x ≤ N / (1 + N) := by
        have hle := Real.add_one_le_exp (1 / N)
        rw [show x = (Real.exp (1 / N))⁻¹ by rw [← Real.exp_neg]; dsimp [x]; congr 1; ring]
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hle hN.le
        calc 1 * (1 + N) = (1 / N + 1) * N := by field_simp
          _ ≤ _ := by simpa [mul_comm] using hmul
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith

theorem mean_window_le_diagonal_majorant {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    meanExpWindow a b n ≤ diagonalMajorant (Real.exp (a - a / 100)) (Real.exp (b + b / 100)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanExpWindow, diagonalMajorant]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let M := Real.exp (a - a / 100)
  let N := Real.exp (b + b / 100)
  let f : ℝ → ℝ := fun r => Real.exp (-(n : ℝ) / Real.exp r)
  have hm : 0 < M := Real.exp_pos _
  have hN : 0 < N := Real.exp_pos _
  have hmono : Monotone f := by
    intro x y hxy
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hnR.le (Real.exp_pos _) (Real.exp_le_exp.mpr hxy)
  have hc : Continuous f :=
    (continuous_const.div Real.continuous_exp (fun x => Real.exp_ne_zero x)).rexp
  have hhi : (∫ u in (0 : ℝ)..1, f (b + u * b / 100)) ≤ f (b + b / 100) := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, f (b + b / 100) :=
        intervalIntegral.integral_mono_on zero_le_one ((hc.comp (by fun_prop)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun u hu => hmono (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (ha.trans hab)]))
      _ = _ := by simp
  have hlo : f (a - a / 100) ≤ ∫ u in (0 : ℝ)..1, f (a - u * a / 100) := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, f (a - a / 100) := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable _ _) ((hc.comp (by fun_prop)).intervalIntegrable _ _)
        (fun u hu => hmono (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) ha]))
  calc
    _ ≤ (Real.exp (-(n : ℝ) / N) - Real.exp (-(n : ℝ) / M)) / n :=
      div_le_div_of_nonneg_right (sub_le_sub hhi hlo) hnR.le
    _ ≤ _ := by
      change _ ≤ Real.exp (-(n : ℝ) / N) / max M n
      by_cases h : M ≤ n
      · rw [max_eq_right h]
        exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hnR.le
      · rw [max_eq_left (le_of_not_ge h), div_le_div_iff₀ hnR hm]
        have hehe : -(n : ℝ) / M = -(n : ℝ) / N + (n / N - n / M) := by ring
        rw [hehe, Real.exp_add, ← mul_one_sub]
        have hle := Real.add_one_le_exp ((n : ℝ) / N - n / M)
        have hsub : 1 - Real.exp ((n : ℝ) / N - n / M) ≤ n / M := by
          linarith [div_nonneg hnR.le hN.le]
        calc
          _ ≤ (Real.exp (-(n : ℝ) / N) * (n / M)) * M := by gcongr
          _ = _ := by field_simp

theorem diagonal_pseudo_weighted_bound (q Q : ℕ) (hq : 0 < q) (w : ℕ → ℝ)
    (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) (hs : Summable w) :
    let S := (Icc 1 Q).filter (fun r => Squarefree r ∧ r.Coprime q)
    let F := fun n => if n.Coprime q then (∑ r ∈ S, pseudoCore r n / r) ^ 2 else 0
    (∑' n, F n * w n) ≤
      ((q.totient : ℝ) / q) * (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) * (∑' n, w n) +
        2 * q * (Q : ℝ) ^ 4 * w 0 := by
  classical
  dsimp only
  let S := (Icc 1 Q).filter (fun r => Squarefree r ∧ r.Coprime q)
  let f (r r' n : ℕ) := if n.Coprime q then pseudoCore r n / r * (pseudoCore r' n / r') else 0
  let μ (r r' : ℕ) := ((q.totient : ℝ) / q) *
    (if r = r' then (r.totient : ℝ) else 0) / (r * r' : ℕ)
  have hf (r r' : ℕ) (hr : 0 < r) (hr' : 0 < r') (n : ℕ) : ‖f r r' n‖ ≤ 1 := by
    by_cases h : n.Coprime q
    · rw [show f r r' n = _ from if_pos h, norm_mul]
      exact mul_le_one₀ (pseudo_core_norm_div hr) (norm_nonneg _) (pseudo_core_norm_div hr')
    · rw [show f r r' n = 0 from if_neg h, norm_zero]
      exact zero_le_one
  have hp {r} (hr : r ∈ S) : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hsquares {r} (hr : r ∈ S) : Squarefree r := (mem_filter.mp hr).2.1
  have hcop {r} (hr : r ∈ S) : r.Coprime q := (mem_filter.mp hr).2.2
  have hR {r} (hr : r ∈ S) : r ≤ Q := (mem_Icc.mp (mem_filter.mp hr).1).2
  have habs (r r' : ℕ) (hr : r ∈ S) (hr' : r' ∈ S) : Summable (fun n => f r r' n * w n) := by
    refine .of_norm_bounded hs fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (hw0 n)]
    exact mul_le_of_le_one_left (hw0 n) (hf r r' (hp hr) (hp hr') n)
  have hpair (r r' : ℕ) (hr : r ∈ S) (hr' : r' ∈ S) :
      (∑' n, f r r' n * w n) ≤ μ r r' * (∑' n, w n) + 2 * q * (Q : ℝ) ^ 2 * w 0 := by
    have hμ := coprime_pseudo_pair_mean hq (hsquares hr) (hsquares hr') (hcop hr) (hcop hr')
    change (∑ n ∈ range (q * r * r'), f r r' n) / (q * r * r' : ℕ) = μ r r' at hμ
    have hc (m : ℕ) : ‖∑ n ∈ range m, (f r r' n - μ r r')‖ ≤ 2 * (1 : ℝ) * (q * r * r' : ℕ) := by
      rw [← hμ]
      exact periodic_centered_partial_sums (f r r') (Nat.mul_pos (Nat.mul_pos hq (hp hr)) (hp hr'))
        (coprime_pseudo_pair_period q r r') zero_le_one (hf r r' (hp hr) (hp hr')) m
    have hscenter : Summable (fun n => (f r r' n - μ r r') * w n) := by
      simpa only [sub_mul] using (habs r r' hr hr').sub (hs.mul_left (μ r r'))
    have h := norm_tsum_mul_le_of_partial_sums (fun n => f r r' n - μ r r') w (by positivity) hc hw hw0 hscenter
    simp_rw [sub_mul] at h
    rw [(habs r r' hr hr').tsum_sub (hs.mul_left (μ r r')), tsum_mul_left, Real.norm_eq_abs] at h
    have h := (le_abs_self _).trans h
    have h' : 2 * (1 : ℝ) * (q * r * r' : ℕ) * w 0 ≤ 2 * q * (Q : ℝ) ^ 2 * w 0 := by
      have hrQ : (r : ℝ) ≤ Q := by exact_mod_cast hR hr
      have hr'Q : (r' : ℝ) ≤ Q := by exact_mod_cast hR hr'
      push_cast
      rw [mul_one, pow_two, mul_assoc (q : ℝ) (r : ℝ), ← mul_assoc (2 : ℝ) (q : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hrQ hr'Q (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity)) (hw0 0)
    linarith [h.trans h']
  have heq (n : ℕ) :
      (if n.Coprime q then (∑ r ∈ S, pseudoCore r n / r) ^ 2 else 0) * w n =
        ∑ r ∈ S, ∑ r' ∈ S, f r r' n * w n := by
    by_cases h : n.Coprime q
    · rw [if_pos h, pow_two, Finset.sum_mul, Finset.sum_mul]
      apply sum_congr rfl
      intro r hr
      rw [Finset.mul_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro r' hr'
      rw [show f r r' n = _ from if_pos h]
    · rw [if_neg h, zero_mul]
      simp only [show ∀ r r', f r r' n = 0 from fun r r' => if_neg h, zero_mul, sum_const_zero]
  change (∑' n, (if n.Coprime q then (∑ r ∈ S, pseudoCore r n / r) ^ 2 else 0) * w n) ≤ _
  rw [show (fun n => (if n.Coprime q then (∑ r ∈ S, pseudoCore r n / r) ^ 2 else 0) * w n) =
    (fun n => ∑ r ∈ S, ∑ r' ∈ S, f r r' n * w n) from funext heq]
  rw [Summable.tsum_finsetSum (fun r hr => summable_sum (fun r' hr' => habs r r' hr hr'))]
  calc
    _ = ∑ r ∈ S, ∑ r' ∈ S, ∑' n, f r r' n * w n := by
      apply sum_congr rfl
      intro r hr
      exact Summable.tsum_finsetSum (fun r' hr' => habs r r' hr hr')
    _ ≤ ∑ r ∈ S, ∑ r' ∈ S, (μ r r' * (∑' n, w n) + 2 * q * (Q : ℝ) ^ 2 * w 0) :=
      sum_le_sum fun r hr => sum_le_sum fun r' hr' => hpair r r' hr hr'
    _ ≤ _ := by
      have hsep : (∑ r ∈ S, ∑ r' ∈ S, (μ r r' * (∑' n, w n) + 2 * q * (Q : ℝ) ^ 2 * w 0)) =
          (∑ r ∈ S, ∑ r' ∈ S, μ r r') * (∑' n, w n) +
            (∑ _r ∈ S, ∑ _r' ∈ S, 2 * q * (Q : ℝ) ^ 2 * w 0) := by
        simp_rw [sum_add_distrib, Finset.sum_mul]
      have hμ' (r : ℕ) (hr : r ∈ S) : (∑ r' ∈ S, μ r r') =
          ((q.totient : ℝ) / q) * ((r.totient : ℝ) / (r : ℝ) ^ 2) := by
        rw [sum_eq_single_of_mem r hr]
        · simp [μ, pow_two, mul_div_assoc]
        · intro r' hr' hne
          simp [μ, hne.symm]
      rw [hsep, Finset.sum_congr rfl hμ', ← Finset.mul_sum]
      apply add_le_add_right
      simp only [sum_const, nsmul_eq_mul]
      have hcQ : (S.card : ℝ) ≤ Q := by
        exact_mod_cast (show S.card ≤ Q from (card_le_card (filter_subset _ _)).trans (by simp))
      calc
        _ = 2 * q * (Q : ℝ) ^ 2 * w 0 * (S.card : ℝ) ^ 2 := by ring
        _ ≤ 2 * q * (Q : ℝ) ^ 2 * w 0 * (Q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcQ 2)
            (mul_nonneg (by positivity) (hw0 0))
        _ = _ := by ring
variable {ι : Type*} in
theorem gram_at_index (s : Finset ι) (v : ι → ℂ) (x : ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, (x : ℂ) * v j * star (v k)).re =
      x * ‖∑ j ∈ s, v j‖ ^ 2 := by
  have hsum : (∑ j ∈ s, ∑ k ∈ s, (x : ℂ) * v j * star (v k)) =
      (x : ℂ) * ((∑ j ∈ s, v j) * star (∑ k ∈ s, v k)) := by
    simp only [star_sum, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  rw [hsum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

variable {ι : Type*} in
theorem finite_gram_eq (s : Finset ι) (u : Finset ℕ) (v : ι → ℕ → ℂ) (a : ℕ → ℝ) :
    (∑ j ∈ s, ∑ k ∈ s, ∑ n ∈ u, (a n : ℂ) * v j n * star (v k n)).re =
      ∑ n ∈ u, a n * ‖∑ j ∈ s, v j n‖ ^ 2 := by
  calc
    _ = (∑ n ∈ u, ∑ j ∈ s, ∑ k ∈ s, (a n : ℂ) * v j n * star (v k n)).re := by
      congr 1
      simp_rw [sum_comm (s := s) (t := u)]
    _ = _ := by
      rw [Complex.re_sum]
      exact sum_congr rfl (fun n _ => gram_at_index s (fun j => v j n) (a n))

variable {ι : Type*} in
theorem finite_gram_le_weighted_tsum (s : Finset ι) (u : Finset ℕ)
    (v : ι → ℕ → ℂ) (a b : ℕ → ℝ) (hab : ∀ n ∈ u, a n ≤ b n)
    (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ j ∈ s, ∀ k ∈ s, Summable fun n => (b n : ℂ) * v j n * star (v k n)) :
    (∑ j ∈ s, ∑ k ∈ s, ∑ n ∈ u, (a n : ℂ) * v j n * star (v k n)).re ≤
      (∑ j ∈ s, ∑ k ∈ s, ∑' n, (b n : ℂ) * v j n * star (v k n)).re := by
  have hsum : Summable fun n => ∑ j ∈ s, ∑ k ∈ s, (b n : ℂ) * v j n * star (v k n) :=
    summable_sum fun j hj => summable_sum fun k hk => hs j hj k hk
  have hreal : Summable fun n => b n * ‖∑ j ∈ s, v j n‖ ^ 2 := by
    simpa only [gram_at_index] using (Complex.hasSum_re hsum.hasSum).summable
  calc
    _ = ∑ n ∈ u, a n * ‖∑ j ∈ s, v j n‖ ^ 2 := finite_gram_eq s u v a
    _ ≤ ∑ n ∈ u, b n * ‖∑ j ∈ s, v j n‖ ^ 2 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hab n hn) (sq_nonneg _)
    _ ≤ ∑' n, b n * ‖∑ j ∈ s, v j n‖ ^ 2 :=
      hreal.sum_le_tsum u fun n _ => mul_nonneg (hb n) (sq_nonneg _)
    _ = _ := by
      simp_rw [← gram_at_index]
      rw [← Complex.re_tsum hsum, Summable.tsum_finsetSum]
      · congr 1
        apply sum_congr rfl
        intro j hj
        exact Summable.tsum_finsetSum (hs j hj)
      · intro j hj
        exact summable_sum (hs j hj)

theorem detector_vector_bound (X H D : ℝ) (hD : 0 ≤ D)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hρ : 1 - H / Real.log X ≤ z.2.2.re) {n : ℕ} (hn : 0 < n) :
    ‖Density637.vector X H D z n‖ ≤ ((z.1 : ℝ) / z.1.totient) * D ^ (1 / 100 : ℝ) := by
  have hpow : ‖(n : ℂ) ^ (-(z.2.2 - (1 - H / Real.log X : ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, ← Complex.ofReal_div, Complex.ofReal_re]
    linarith
  have hr : 0 ≤ (z.1 : ℝ) / z.1.totient := by positivity
  simp only [Density637.vector, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]
  calc
    _ ≤ ((z.1 : ℝ) / z.1.totient) * D ^ (1 / 100 : ℝ) * 1 * 1 := by
      gcongr
      · exact jutila_pseudo_abs837 hD z.1 n
      · exact DirichletCharacter.norm_le_one z.2.1 _
      · simpa only [Complex.ofReal_natCast, Complex.ofReal_div] using hpow
    _ = _ := by ring

/-- Jutila page 53 display 3.7 with the log scale averaged over displays 3.4 and 3.5.
The normalized measure on each smoothing interval has mass one. -/
noncomputable def averagedGramTerm (X H D : ℝ)
    (z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) : ℂ :=
  ∑' n, (meanExpWindow
    (Real.log (D ^ (57 / 100 : ℝ)))
    (Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)) n : ℂ) *
      Density637.vector X H D z n * star (Density637.vector X H D w n)

theorem averaged_gram_summable {a b X H D : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hD : 0 ≤ D) (z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hz : 1 - H / Real.log X ≤ z.2.2.re) (hw : 1 - H / Real.log X ≤ w.2.2.re) :
    Summable fun n => (meanExpWindow a b n : ℂ) * Density637.vector X H D z n *
      star (Density637.vector X H D w n) := by
  let E := Real.exp (b + b / 100)
  have hE : 0 < E := Real.exp_pos _
  have hgeom : Summable fun n : ℕ => Real.exp (-(n : ℝ) / E) := by
    have hbase : |Real.exp (-1 / E)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hE
    convert summable_geometric_of_abs_lt_one hbase using 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let C (p : ℕ) := ((p : ℝ) / p.totient) * D ^ (1 / 100 : ℝ)
  refine .of_norm_bounded (hgeom.mul_right (C z.1 * C w.1)) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanExpWindow]
    exact mul_nonneg (by dsimp [C]; positivity) (by dsimp [C]; positivity)
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hb : 0 ≤ meanExpWindow a b n := by
      refine le_trans (div_nonneg (sub_nonneg.mpr ?_) hnR.le)
        (meanExpWindow_bounds ha hab n).1
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hnR.le (Real.exp_pos _) (Real.exp_le_exp.mpr hab)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hb]
    calc
      _ ≤ Real.exp (-(n : ℝ) / E) * C z.1 * C w.1 := by
        gcongr
        · exact (meanExpWindow_bounds ha hab n).2
        · exact detector_vector_bound X H D hD z hz hn
        · exact detector_vector_bound X H D hD w hw hn
      _ = _ := by ring

/-- Jutila pages 53 and 54, display 3.7. At a positive index the weighted
product of the native vectors is a single Dirichlet term at the common level. -/
theorem weighted_gram_pair_term {q q' n : ℕ} [NeZero q] [NeZero q'] (hn : 0 < n)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q') (ρ ρ' : ℂ)
    (X H D b : ℝ) :
    let α : ℂ := 1 - H / Real.log X
    let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
    let s := (ρ - α) + star (ρ' - α) + 1
    ((b / n : ℝ) : ℂ) * Density637.vector X H D ⟨q, χ, ρ⟩ n *
      star (Density637.vector X H D ⟨q', ψ, ρ'⟩ n) =
      (((q : ℝ) / q.totient : ℝ) : ℂ) * (((q' : ℝ) / q'.totient : ℝ) : ℂ) *
        (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) *
        χψ (n : ZMod (q * q')) * (n : ℂ) ^ (-s) * b := by
  dsimp only
  let α : ℂ := 1 - H / Real.log X
  let u := ρ - α
  let v := ρ' - α
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_pos.ne
  have hcp : (starRingEnd ℂ) ((n : ℂ) ^ (-v)) = (n : ℂ) ^ (-(starRingEnd ℂ) v) := by
    simpa only [map_natCast, map_neg] using (Complex.cpow_conj (n : ℂ) (-v) harg).symm
  have hp : (n : ℂ) ^ (-u) * (n : ℂ) ^ (-(starRingEnd ℂ) v) / (n : ℂ) =
      (n : ℂ) ^ (-(u + (starRingEnd ℂ) v + 1)) := by
    calc
      _ = (n : ℂ) ^ (-u + -(starRingEnd ℂ) v) / (n : ℂ) ^ (1 : ℂ) := by
        rw [Complex.cpow_add _ _ hn0, Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_sub _ _ hn0]; congr 1; ring
  rw [common_level_cross_apply]
  simp only [Density637.vector, Complex.ofReal_div, Complex.ofReal_natCast, star_mul,
    Complex.star_def, map_div₀, map_natCast, Complex.conj_ofReal]
  change _ = _ * (n : ℂ) ^ (-(u + (starRingEnd ℂ) v + 1)) * b
  rw [hcp, ← hp]
  ring

/-- Jutila pages 52 to 54, displays 3.4 to 3.7. The averaged Gram entry is
the native bilinear Dirichlet series at the common character level, with
the two logarithmic averages in the numerator of the window. -/
theorem averaged_gram_pair_series {q q' : ℕ} [NeZero q] [NeZero q']
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q') (ρ ρ' : ℂ) (X H D : ℝ) :
    let α : ℂ := 1 - H / Real.log X
    let a := Real.log (D ^ (57 / 100 : ℝ))
    let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
    let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
    let s := (ρ - α) + star (ρ' - α) + 1
    averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q', ψ, ρ'⟩ =
      (((q : ℝ) / q.totient : ℝ) : ℂ) * (((q' : ℝ) / q'.totient : ℝ) : ℂ) *
        ∑' n : ℕ, (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) *
          χψ n * (n : ℂ) ^ (-s) *
          (((∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100))) -
            (∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)))) : ℝ) := by
  dsimp only
  rw [averagedGramTerm, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [meanExpWindow]
  · let a := Real.log (D ^ (57 / 100 : ℝ))
    let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
    let M := (∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100))) -
      (∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)))
    simpa only [meanExpWindow, M, a, b, mul_assoc] using weighted_gram_pair_term hn χ ψ ρ ρ' X H D M

/-- Jutila page 52, displays 3.4 and 3.5. The two logarithmic averages
can pass inside the smoothed series when its unsmoothed coefficients
are bounded. -/
theorem average_smooth_series_commutes {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {A : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ n, ‖A n‖ ≤ C) :
    let U (u : ℝ) := Real.exp (b + u * b / 100)
    let V (u : ℝ) := Real.exp (a - u * a / 100)
    (∑' n : ℕ, A n * ((((∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / U u)) -
      (∫ u in (0 : ℝ)..1, Real.exp (-(n : ℝ) / V u))) : ℝ) : ℂ)) =
    ∫ u in (0 : ℝ)..1, ∑' n : ℕ,
      A n * ((Real.exp (-(n : ℝ) / U u) - Real.exp (-(n : ℝ) / V u) : ℝ) : ℂ) := by
  dsimp only
  let U (u : ℝ) := Real.exp (b + u * b / 100)
  let V (u : ℝ) := Real.exp (a - u * a / 100)
  let N := Real.exp (b + b / 100)
  let f (n : ℕ) : C(ℝ, ℂ) := ⟨fun u => A n *
    ((Real.exp (-(n : ℝ) / U u) - Real.exp (-(n : ℝ) / V u) : ℝ) : ℂ), by
      have hU : Continuous (fun u => Real.exp (-(n : ℝ) / U u)) :=
        (continuous_const.div (show Continuous U from by unfold U; fun_prop) (fun _ => Real.exp_ne_zero _)).rexp
      have hV : Continuous (fun u => Real.exp (-(n : ℝ) / V u)) :=
        (continuous_const.div (show Continuous V from by unfold V; fun_prop) (fun _ => Real.exp_ne_zero _)).rexp
      exact continuous_const.mul (Complex.continuous_ofReal.comp (hU.sub hV))⟩
  let I : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 1, isCompact_uIcc⟩
  have hN : 0 < N := Real.exp_pos _
  have hgeom : Summable fun n : ℕ => Real.exp (-(n : ℝ) / N) := by
    have hbase : |Real.exp (-1 / N)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hN
    convert summable_geometric_of_abs_lt_one hbase using 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs : Summable fun n : ℕ => ‖(f n).restrict I‖ := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (2 * C))
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro u
    have hu : (u : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [I, TopologicalSpace.Compacts.coe_mk, Set.uIcc_of_le zero_le_one] using u.property
    have hU : U u ≤ N := by
      apply Real.exp_le_exp.mpr
      change b + (u : ℝ) * b / 100 ≤ b + b / 100
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (ha.trans hab)]
    have hV : V u ≤ N := by
      apply Real.exp_le_exp.mpr
      change a - (u : ℝ) * a / 100 ≤ b + b / 100
      nlinarith [mul_nonneg hu.1 ha, ha.trans hab]
    have he (W : ℝ) (hW : 0 < W) (hWN : W ≤ N) :
        Real.exp (-(n : ℝ) / W) ≤ Real.exp (-(n : ℝ) / N) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hW hWN
    change ‖A n * ((Real.exp (-(n : ℝ) / U u) - Real.exp (-(n : ℝ) / V u) : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ C * (Real.exp (-(n : ℝ) / N) + Real.exp (-(n : ℝ) / N)) := by
        apply mul_le_mul (hA _) _ (abs_nonneg _) hC
        calc
          _ ≤ Real.exp (-(n : ℝ) / U u) + Real.exp (-(n : ℝ) / V u) := by
            simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
              norm_sub_le (Real.exp (-(n : ℝ) / U u)) (Real.exp (-(n : ℝ) / V u))
          _ ≤ _ := add_le_add (he _ (Real.exp_pos _) hU) (he _ (Real.exp_pos _) hV)
      _ = _ := by ring
  have ht := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hs
  change _ = ∫ u in (0 : ℝ)..1, ∑' n, f n u
  rw [← ht]
  apply tsum_congr
  intro n
  have hU : Continuous (fun u => Real.exp (-(n : ℝ) / U u)) :=
    (continuous_const.div (show Continuous U from by unfold U; fun_prop) (fun _ => Real.exp_ne_zero _)).rexp
  have hV : Continuous (fun u => Real.exp (-(n : ℝ) / V u)) :=
    (continuous_const.div (show Continuous V from by unfold V; fun_prop) (fun _ => Real.exp_ne_zero _)).rexp
  change A n * (((_ - _) : ℝ) : ℂ) = ∫ u in (0 : ℝ)..1,
    A n * ((Real.exp (-(n : ℝ) / U u) - Real.exp (-(n : ℝ) / V u) : ℝ) : ℂ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_sub (hU.intervalIntegrable _ _) (hV.intervalIntegrable _ _)]

/-- Jutila pages 52 to 54, displays 3.4 to 3.7. The native Gram entry
is the integral of the smoothed bilinear series over the common unit interval. -/
theorem averaged_gram_pair_smoothing_integral {q q' : ℕ} [NeZero q] [NeZero q']
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q') (ρ ρ' : ℂ) (X H D : ℝ)
    (hD : Real.exp 1 ≤ D) (hρ : 1 - H / Real.log X ≤ ρ.re)
    (hρ' : 1 - H / Real.log X ≤ ρ'.re) :
    let α : ℂ := 1 - H / Real.log X
    let a := Real.log (D ^ (57 / 100 : ℝ))
    let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
    let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
    let s := (ρ - α) + star (ρ' - α) + 1
    averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q', ψ, ρ'⟩ =
      (((q : ℝ) / q.totient : ℝ) : ℂ) * (((q' : ℝ) / q'.totient : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..1, ∑' n : ℕ,
          (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) *
          χψ n * (n : ℂ) ^ (-s) *
          ((Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
            Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) : ℝ) : ℂ)) := by
  dsimp only
  let α : ℂ := 1 - H / Real.log X
  let a := Real.log (D ^ (57 / 100 : ℝ))
  let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
  let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
    (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
  let s := (ρ - α) + star (ρ' - α) + 1
  let A (n : ℕ) := (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) *
    χψ n * (n : ℂ) ^ (-s)
  let R := D ^ (1 / 100 : ℝ)
  have hDp : 0 < D := (Real.exp_pos _).trans_le hD
  have hL : 1 ≤ Real.log D := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD
  have hD1 : 1 < D := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have ha : 0 ≤ a := by dsimp [a]; rw [Real.log_rpow hDp]; positivity
  have hab : a ≤ b := by
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ D ^ (28 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hR : 0 ≤ R := Real.rpow_nonneg hDp.le _
  have hs : 1 ≤ s.re := by
    dsimp [s, α]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
      ← Complex.ofReal_div, Complex.ofReal_re]
    linarith
  have hA (n : ℕ) : ‖A n‖ ≤ R ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h, Complex.zero_re] at hs; linarith)
      simp only [A, Nat.cast_zero, Complex.zero_cpow hs0, mul_zero, norm_zero]
      exact sq_nonneg _
    rw [show A n = _ from rfl, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
    have h1 := jutila_pseudo_abs837 hDp.le q n
    have h2 := jutila_pseudo_abs837 hDp.le q' n
    have h3 := DirichletCharacter.norm_le_one χψ (n : ZMod (q * q'))
    have h4 : (n : ℝ) ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    rw [pow_two]
    exact (mul_le_of_le_one_right (by positivity) h4).trans (
      (mul_le_of_le_one_right (by positivity) h3).trans (mul_le_mul h1 h2 (abs_nonneg _) hR))
  rw [averaged_gram_pair_series]
  exact congrArg (fun y : ℂ => (((q : ℝ) / q.totient : ℝ) : ℂ) *
    (((q' : ℝ) / q'.totient : ℝ) : ℂ) * y) (average_smooth_series_commutes ha hab (sq_nonneg R) hA)

/-- Jutila page 54. A Gram entry for two distinct primitive characters
keeps the nonprincipal contour bound after both logarithmic averages. -/
theorem norm_averaged_gram_distinct_le {q q' : ℕ} [NeZero q] [NeZero q']
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ q')
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hd : (⟨q, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨q', ψ⟩)
    (ρ ρ' : ℂ) (X H D : ℝ) (hD : Real.exp 1 ≤ D)
    (hρ : 1 - H / Real.log X ≤ ρ.re) (hρ' : 1 - H / Real.log X ≤ ρ'.re)
    (hsmax : ρ.re + ρ'.re - 2 * (1 - H / Real.log X) + 1 ≤ 201 / 200) :
    let α : ℂ := 1 - H / Real.log X
    let a := Real.log (D ^ (57 / 100 : ℝ))
    let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
    let s := (ρ - α) + star (ρ' - α) + 1
    let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
    let B := ((q * q').divisors.card : ℝ) * (Real.sqrt χψ.conductor * (1 + Real.log χψ.conductor))
    ‖averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q', ψ, ρ'⟩‖ ≤
      (((q : ℝ) / q.totient) * ((q' : ℝ) / q'.totient)) *
        ((1 / (2 * Real.pi)) * ((200 * B * D ^ (1 / 25 : ℝ) * (1 + |s.im|) *
          Real.exp ((1 / 100 - s.re) * (a - a / 100)) * Cγ) *
          ∫ t : ℝ, (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|))) := by
  dsimp only
  let α : ℂ := 1 - H / Real.log X
  let a := Real.log (D ^ (57 / 100 : ℝ))
  let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
  let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
    (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
  let s := (ρ - α) + star (ρ' - α) + 1
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let B := ((q * q').divisors.card : ℝ) * (Real.sqrt χψ.conductor * (1 + Real.log χψ.conductor))
  let F (t : ℝ) := (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  let K := (1 / (2 * Real.pi)) * ((200 * B * D ^ (1 / 25 : ℝ) * (1 + |s.im|) *
    Real.exp ((1 / 100 - s.re) * (a - a / 100)) * Cγ) * ∫ t : ℝ, F t)
  let U (u : ℝ) := Real.exp (b + u * b / 100)
  let V (u : ℝ) := Real.exp (a - u * a / 100)
  let A (n : ℕ) := (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q' n : ℂ) * χψ n * (n : ℂ) ^ (-s)
  have hnp : χψ ≠ 1 := by
    intro h
    apply hd
    symm
    apply (primitive_pair_principal_iff ψ χ hψ hχ (Nat.dvd_mul_left q' q) (Nat.dvd_mul_right q q')).mp
    simpa only [χψ, mul_comm] using h
  have hsre : s.re = ρ.re + ρ'.re - 2 * (1 - H / Real.log X) + 1 := by
    dsimp [s, α]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
      ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  have hs : 1 ≤ s.re := by rw [hsre]; linarith
  have hs' : s.re ≤ 201 / 200 := by rwa [hsre]
  have hDp : 0 < D := (Real.exp_pos _).trans_le hD
  have hL : 1 ≤ Real.log D := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD
  have hD1 : 1 ≤ D := (Real.one_le_exp zero_le_one).trans hD
  have ha : 0 ≤ a := by dsimp [a]; rw [Real.log_rpow hDp]; positivity
  have hab : a ≤ b := by
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ D ^ (28 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hcond : 1 ≤ χψ.conductor := Nat.pos_of_dvd_of_pos χψ.conductor_dvd_level (NeZero.pos (q * q'))
  have hB : 0 ≤ B := by
    dsimp [B]
    have hlog : 0 ≤ Real.log (χψ.conductor : ℝ) := Real.log_nonneg (by exact_mod_cast hcond)
    positivity
  have hF : 0 ≤ ∫ t : ℝ, F t := integral_nonneg fun _ => by dsimp [F]; positivity
  rw [averaged_gram_pair_smoothing_integral χ ψ ρ ρ' X H D hD hρ hρ']
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  change _ * ‖∫ u in (0 : ℝ)..1, ∑' n : ℕ, A n *
    ((Real.exp (-(n : ℝ) / U u) - Real.exp (-(n : ℝ) / V u) : ℝ) : ℂ)‖ ≤ _ * K
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hbound (u : ℝ) (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
      ‖∑' n : ℕ, A n * ((Real.exp (-(n : ℝ) / U u) - Real.exp (-(n : ℝ) / V u) : ℝ) : ℂ)‖ ≤ K := by
    rw [Set.uIoc_of_le zero_le_one] at hu
    let ξ := a - u * a / 100
    let η := b + u * b / 100
    have hmin : a - a / 100 ≤ ξ := by dsimp [ξ]; nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) ha]
    have hξ : 0 ≤ ξ := by linarith
    have hξη : ξ ≤ η := by dsimp [ξ, η]; nlinarith [mul_nonneg hu.1.le ha, mul_nonneg hu.1.le (ha.trans hab)]
    have h := norm_residue_nonprincipal_smoothed_le hnp hD1 hξ hξη q q' hs hs'
    refine h.trans ?_
    dsimp only [K]
    have hexp : Real.exp ((1 / 100 - s.re) * ξ) ≤ Real.exp ((1 / 100 - s.re) * (a - a / 100)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin (by linarith))
    gcongr
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

theorem residue_totient_over_log {D : ℝ} (hD : Real.exp 1 ≤ D)
    {q : ℕ} (hq : 1 ≤ q) (hqD : (q : ℝ) ≤ D) :
    (q : ℝ) / q.totient ≤ (Real.exp 1 * (1 + 1 / Real.log 2)) * Real.log D := by
  have hL : 1 ≤ Real.log D := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard := HeathBrown1985.card_primeFactors_mul_log_two_le q hq
  have hlogq : Real.log q ≤ Real.log D := Real.log_le_log (by exact_mod_cast hq) hqD
  have hcard' : (q.primeFactors.card : ℝ) ≤ Real.log D / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    linarith
  calc
    _ ≤ Real.exp 1 * (1 + (q.primeFactors.card : ℝ)) := HeathBrown1985.div_totient_le q hq
    _ ≤ Real.exp 1 * (Real.log D + Real.log D / Real.log 2) := by gcongr
    _ = _ := by ring

/-- Jutila page 54. Distinct primitive characters contribute only the
shifted remainder. Its uniform decay permits an arbitrarily small coefficient
in the quadratic term of the averaged Gram estimate. -/
theorem norm_averaged_gram_distinct_small :
    ∀ δ : ℝ, 0 < δ → ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
      ∀ z ∈ EZero X H T P, ∀ w ∈ EZero X H T P,
      (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨w.1, w.2.1⟩ →
      ‖averagedGramTerm X H (P ^ 2 * T) z w‖ ≤
        δ * Real.exp (-(15 / 4 : ℝ) * H) * Real.log (P ^ 2 * T) ^ 2 := by
  intro δ hδ H T hH hT
  obtain ⟨Cd, hCd, hdiv⟩ := HeathBrown1985.card_divisors_le_rpow 100 (by norm_num)
  let Cφ := Real.exp 1 * (1 + 1 / Real.log 2)
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let F (t : ℝ) := (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  let C := Cφ ^ 2 * (1 / (2 * Real.pi)) * 200 * Cd * (1 + 2 * T) * Cγ * ∫ t : ℝ, F t
  have hF : 0 ≤ ∫ t : ℝ, F t := integral_nonneg fun _ => by dsimp [F]; positivity
  have hφp : 0 < Cφ := by
    dsimp [Cφ]
    have hlog := Real.log_pos one_lt_two
    positivity
  have hC : 0 ≤ C := by dsimp [C, Cγ]; positivity
  have hlittle := (isLittleO_log_rpow_atTop (r := (1 / 400 : ℝ)) (by norm_num)).bound
    (c := 1) zero_lt_one
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp hlittle
  have hlim : Tendsto (fun D : ℝ => (2 * C) * D ^ (-(1 / 400) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 400)).const_mul (2 * C)
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show
    0 < δ * Real.exp (-(15 / 4 : ℝ) * H) by positivity)))
  refine ⟨Real.exp (400 * H), max (Real.exp 1) (max D₁ D₂), ?_⟩
  intro X P hX hP hTP hPX hD z hz w hw hd
  rcases z with ⟨q, χ, ρ⟩
  rcases w with ⟨q', ψ, ρ'⟩
  let D := P ^ 2 * T
  let L := Real.log D
  let a := Real.log (D ^ (57 / 100 : ℝ))
  let α : ℂ := 1 - H / Real.log X
  let s := (ρ - α) + star (ρ' - α) + 1
  have hq : 0 < q := hz.1
  have hq' : 0 < q' := hw.1
  letI : NeZero q := ⟨hq.ne'⟩
  letI : NeZero q' := ⟨hq'.ne'⟩
  have hDe : Real.exp 1 ≤ D := (le_max_left _ _).trans hD
  have hDp : 0 < D := (Real.exp_pos _).trans_le hDe
  have hD1' : 1 ≤ D := (Real.one_le_exp zero_le_one).trans hDe
  have hL : 1 ≤ L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDe
  have hlogX := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hX)).mpr hX
  have hHlog : H / Real.log X ≤ 1 / 400 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log X)]
    linarith
  have hρ1 : ρ.re ≤ 1 := (ZeroFamily373.primitive_zero_re_lt_one hq χ hz.2.2.1 hz.2.2.2.1).le
  have hρ'1 : ρ'.re ≤ 1 := (ZeroFamily373.primitive_zero_re_lt_one hq' ψ hw.2.2.1 hw.2.2.2.1).le
  have hρ : 1 - H / Real.log X ≤ ρ.re := hz.2.2.2.2.1
  have hρ' : 1 - H / Real.log X ≤ ρ'.re := hw.2.2.2.2.1
  have hsmax : ρ.re + ρ'.re - 2 * (1 - H / Real.log X) + 1 ≤ 201 / 200 := by linarith
  have hsre : s.re = ρ.re + ρ'.re - 2 * (1 - H / Real.log X) + 1 := by
    dsimp [s, α]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
      ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  have hsmin : 1 ≤ s.re := by rw [hsre]; linarith
  have hsim : |s.im| ≤ 2 * T := by
    have he : s.im = ρ.im - ρ'.im := by
      dsimp [s, α]
      simp only [Complex.add_im, Complex.one_im, Complex.sub_im, Complex.star_def, Complex.conj_im,
        ← Complex.ofReal_div, Complex.ofReal_im]
      ring
    rw [he]
    calc
      _ ≤ |ρ.im| + |ρ'.im| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ρ.im (-ρ'.im)
      _ ≤ _ := by linarith [hz.2.2.2.2.2, hw.2.2.2.2.2]
  let χψ := DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
    (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) ψ)⁻¹
  let B := ((q * q').divisors.card : ℝ) * (Real.sqrt χψ.conductor * (1 + Real.log χψ.conductor))
  have hqq' : ((q * q' : ℕ) : ℝ) ≤ D := by
    push_cast
    calc
      _ ≤ P * P := mul_le_mul hz.2.1 hw.2.1 (Nat.cast_nonneg _) (by linarith)
      _ ≤ D := by dsimp [D]; rw [← pow_two]; exact le_mul_of_one_le_right (sq_nonneg _) hT
  have hP_D : P ≤ D := by
    dsimp [D]
    calc
      P ≤ P ^ 2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hT
  have hqD : (q : ℝ) ≤ D := hz.2.1.trans hP_D
  have hqD' : (q' : ℝ) ≤ D := hw.2.1.trans hP_D
  have hqφ : (q : ℝ) / q.totient ≤ Cφ * L := residue_totient_over_log hDe hq hqD
  have hqφ' : (q' : ℝ) / q'.totient ≤ Cφ * L := residue_totient_over_log hDe hq' hqD'
  have hcon : (χψ.conductor : ℝ) ≤ D := by
    have h : (χψ.conductor : ℝ) ≤ (q * q' : ℕ) := by
      exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos hq hq') χψ.conductor_dvd_level)
    exact h.trans hqq'
  have hcon0 : 0 < χψ.conductor := Nat.pos_of_dvd_of_pos χψ.conductor_dvd_level (Nat.mul_pos hq hq')
  have hB : B ≤ Cd * D ^ (51 / 100 : ℝ) * (1 + L) := by
    have hτ := hdiv (q * q') (Nat.mul_pos hq hq')
    have hτ' : ((q * q').divisors.card : ℝ) ≤ Cd * D ^ (1 / 100 : ℝ) := by
      refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hCd.le)
      norm_num
      have hb := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) (q * q')) hqq'
        (show (0 : ℝ) ≤ 1 / 100 by norm_num)
      simpa only [Nat.cast_mul] using hb
    have hlog : Real.log (χψ.conductor : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hcon0) hcon
    have hlog0 : 0 ≤ Real.log (χψ.conductor : ℝ) := Real.log_nonneg (by exact_mod_cast hcon0)
    calc
      _ ≤ (Cd * D ^ (1 / 100 : ℝ)) * (D ^ (1 / 2 : ℝ) * (1 + L)) := by
        dsimp [B]
        rw [← Real.sqrt_eq_rpow]
        gcongr
      _ = _ := by rw [mul_assoc Cd, ← mul_assoc (D ^ (1 / 100 : ℝ)), ← Real.rpow_add hDp]; norm_num; ring
  have hdec : Real.exp ((1 / 100 - s.re) * (a - a / 100)) ≤ D ^ (-(558657 / 1000000) : ℝ) := by
    dsimp [a]
    rw [Real.log_rpow hDp, Real.rpow_def_of_pos hDp]
    apply Real.exp_le_exp.mpr
    change (1 / 100 - s.re) * (57 / 100 * L - (57 / 100 * L) / 100) ≤ L * -(558657 / 1000000)
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmin) (show 0 ≤ L by linarith)]
  have hpair := norm_averaged_gram_distinct_le χ ψ hz.2.2.1 hw.2.2.1 hd ρ ρ' X H D hDe hρ hρ' hsmax
  change ‖averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q', ψ, ρ'⟩‖ ≤ _
  refine hpair.trans ?_
  change ((q : ℝ) / q.totient * ((q' : ℝ) / q'.totient)) * ((1 / (2 * Real.pi)) *
    ((200 * B * D ^ (1 / 25 : ℝ) * (1 + |s.im|) * Real.exp ((1 / 100 - s.re) * (a - a / 100)) * Cγ) *
      ∫ t : ℝ, F t)) ≤ _
  calc
    _ ≤ ((Cφ * L) * (Cφ * L)) * ((1 / (2 * Real.pi)) *
        ((200 * (Cd * D ^ (51 / 100 : ℝ) * (1 + L)) * D ^ (1 / 25 : ℝ) * (1 + 2 * T) *
          D ^ (-(558657 / 1000000) : ℝ) * Cγ) * ∫ t : ℝ, F t)) := by gcongr
    _ = C * (1 + L) * (D ^ (51 / 100 : ℝ) * D ^ (1 / 25 : ℝ) * D ^ (-(558657 / 1000000) : ℝ)) * L ^ 2 := by
      dsimp [C]
      ring
    _ ≤ C * (1 + L) * D ^ (-(1 / 200) : ℝ) * L ^ 2 := by
      gcongr
      rw [← Real.rpow_add hDp, ← Real.rpow_add hDp]
      exact Real.rpow_le_rpow_of_exponent_le hD1' (by norm_num)
    _ ≤ (2 * C) * D ^ (-(1 / 400) : ℝ) * L ^ 2 := by
      have hh := hD₁ D ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
      have hh' : L ≤ D ^ (1 / 400 : ℝ) := by
        simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log D from zero_le_one.trans hL),
          abs_of_nonneg (Real.rpow_nonneg hDp.le _)] using hh
      have hL' : 1 + L ≤ 2 * D ^ (1 / 400 : ℝ) := by
        linarith [Real.one_le_rpow hD1' (by norm_num : (0 : ℝ) ≤ 1 / 400)]
      calc
        _ ≤ C * (2 * D ^ (1 / 400 : ℝ)) * D ^ (-(1 / 200) : ℝ) * L ^ 2 := by gcongr
        _ = _ := by
          rw [show C * (2 * D ^ (1 / 400 : ℝ)) * D ^ (-(1 / 200) : ℝ) =
            (2 * C) * (D ^ (1 / 400 : ℝ) * D ^ (-(1 / 200) : ℝ)) by ring,
            ← Real.rpow_add hDp]
          norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (hD₂ D ((le_max_right _ _).trans ((le_max_right _ _).trans hD))).le (sq_nonneg _)

theorem sieveCoefficient_scale_t348 {z1 z2 : ℝ} {m n : ℕ}
    (hz1 : 1 < z1) (hzm : z1 < (m : ℝ)) (hmz : (m : ℝ) ≤ z2)
    (hn2 : 2 ≤ n) (hnm : n ≤ m) :
    Detector407.sieveCoefficient z1 z2 n =
      (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) *
        Detector407.sieveCoefficient z1 (m : ℝ) n := by
  have hz1p : 0 < z1 := by linarith
  have hmp : (0 : ℝ) < m := by linarith
  have hz2p : 0 < z2 := by linarith
  have hlog21 : Real.log (z2 / z1) ≠ 0 :=
    ne_of_gt (Real.log_pos ((one_lt_div hz1p).mpr (hzm.trans_le hmz)))
  have hlogm1 : Real.log ((m : ℝ) / z1) ≠ 0 :=
    ne_of_gt (Real.log_pos ((one_lt_div hz1p).mpr hzm))
  have hμsum : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
      (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
    have hn1 : n ≠ 1 := by omega
    simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply, if_neg hn1] using h
  have hdiff : ∀ d ∈ n.divisors,
      (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) *
          Detector407.sieveWeight z1 (m : ℝ) d -
        Detector407.sieveWeight z1 z2 d =
      -(Real.log (z2 / (m : ℝ)) / Real.log (z2 / z1)) *
        (ArithmeticFunction.moebius d : ℝ) := by
    intro d hd
    have hdp : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hdm : (d : ℝ) ≤ m := by
      exact_mod_cast (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hnm
    have hdz2 : (d : ℝ) ≤ z2 := hdm.trans hmz
    by_cases hdz1 : (d : ℝ) ≤ z1
    · rw [Detector407.sieveWeight_small hdz1, Detector407.sieveWeight_small hdz1]
      have hlog : Real.log ((m : ℝ) / z1) = Real.log (z2 / z1) - Real.log (z2 / (m : ℝ)) := by
        rw [Real.log_div hmp.ne' hz1p.ne', Real.log_div hz2p.ne' hz1p.ne',
          Real.log_div hz2p.ne' hmp.ne']
        ring
      rw [hlog]
      field_simp [hlog21]
      ring
    · have hdz1' : z1 ≤ (d : ℝ) := le_of_not_ge hdz1
      rw [Detector407.sieveWeight_transition hz1p hzm hdz1' hdm,
        Detector407.sieveWeight_transition hz1p (hzm.trans_le hmz) hdz1' hdz2]
      have hlog : Real.log ((m : ℝ) / d) = Real.log (z2 / d) - Real.log (z2 / (m : ℝ)) := by
        rw [Real.log_div hmp.ne' hdp.ne', Real.log_div hz2p.ne' hdp.ne',
          Real.log_div hz2p.ne' hmp.ne']
        ring
      rw [hlog]
      field_simp [hlog21, hlogm1]
      ring
  have hsum :
      (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) *
          Detector407.sieveCoefficient z1 (m : ℝ) n -
        Detector407.sieveCoefficient z1 z2 n = 0 := by
    unfold Detector407.sieveCoefficient
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff,
      ← Finset.mul_sum, hμsum, mul_zero]
  linarith

theorem sieveCoefficient_convex_bound_t348 {C : ℝ} (hC : 0 ≤ C)
    (hcut : ∀ t : ℕ, 1 ≤ t → ∀ m : ℕ,
      (∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
          (ArithmeticFunction.moebius d : ℝ)) ^ 2) ≤ C * (m : ℝ))
    {z1 z2 : ℝ} (hz1 : 1 < z1) (hz : z1 < z2) (m : ℕ) :
    (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2) ≤ C * (m : ℝ) := by
  classical
  have hz1p : 0 < z1 := by linarith
  have hz2p : 0 < z2 := by linarith
  have hlog21_pos : 0 < Real.log (z2 / z1) := Real.log_pos ((one_lt_div hz1p).mpr hz)
  let k0 := ⌊z1⌋₊
  let k1 := ⌊z2⌋₊
  have hk0 : 1 ≤ k0 := (Nat.le_floor_iff hz1p.le).mpr (by simpa using hz1.le)
  have hk01 : k0 ≤ k1 := Nat.floor_mono hz.le
  let r := k1 - k0
  let tL : ℕ → ℝ := fun j => if j = 0 then z1 else ((k0 + j : ℕ) : ℝ)
  let tR : ℕ → ℝ := fun j => if j = r then z2 else ((k0 + j + 1 : ℕ) : ℝ)
  let w : ℕ → ℝ := fun j => Real.log (tR j / tL j) / Real.log (z2 / z1)
  have htL_pos : ∀ j, 0 < tL j := by
    intro j
    dsimp [tL]
    split_ifs with hj
    · exact hz1p
    · exact_mod_cast (show 0 < k0 + j by omega)
  have htL_le_tR : ∀ j ∈ range (r + 1), tL j ≤ tR j := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    dsimp [tL, tR]
    split_ifs with h0 hr
    · exact hz.le
    · push_cast [h0, k0]
      linarith [Nat.lt_floor_add_one z1]
    · have : k0 + j = k1 := by omega
      rw [this]
      exact Nat.floor_le hz2p.le
    · push_cast
      linarith
  have hw_nonneg : ∀ j ∈ range (r + 1), 0 ≤ w j := by
    intro j hj
    dsimp [w]
    apply div_nonneg _ hlog21_pos.le
    exact Real.log_nonneg ((one_le_div (htL_pos j)).mpr (htL_le_tR j hj))
  have htele : ∀ a ≤ r,
      (∑ j ∈ Ico a (r + 1), w j) = Real.log (z2 / tL a) / Real.log (z2 / z1) := by
    intro a ha
    let F : ℕ → ℝ := fun j => if j = r + 1 then Real.log z2 else Real.log (tL j)
    have hstep : ∀ j ∈ Ico a (r + 1), Real.log (tR j / tL j) = F (j + 1) - F j := by
      intro j hj
      obtain ⟨_, hjhi⟩ := mem_Ico.mp hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp hjhi
      have hne : j ≠ r + 1 := by omega
      have hRpos : 0 < tR j := (htL_pos j).trans_le (htL_le_tR j (mem_range.mpr hjhi))
      rw [Real.log_div hRpos.ne' (htL_pos j).ne']
      dsimp [F, tR, tL]
      rw [if_neg hne]
      by_cases hjeq : j = r
      · subst hjeq
        simp
      · have hne1 : j + 1 ≠ r + 1 := by omega
        rw [if_neg hjeq, if_neg hne1]
        congr 2
    dsimp [w]
    rw [← sum_div, sum_congr rfl hstep, sum_Ico_eq_sub _ (by omega : a ≤ r + 1),
      sum_range_sub F (r + 1), sum_range_sub F a]
    have hFa : F a = Real.log (tL a) := by dsimp [F]; rw [if_neg (by omega)]
    have hFr : F (r + 1) = Real.log z2 := by dsimp [F]; simp
    rw [hFr, hFa, sub_sub_sub_cancel_right, Real.log_div hz2p.ne' (htL_pos a).ne']
  have hw_sum : (∑ j ∈ range (r + 1), w j) = 1 := by
    have h := htele 0 (Nat.zero_le r)
    rw [← Finset.range_eq_Ico] at h
    rw [h]
    dsimp [tL]
    exact div_self hlog21_pos.ne'
  have hweight : ∀ d : ℕ, 1 ≤ d →
      Detector407.sieveWeight z1 z2 d =
        ∑ j ∈ range (r + 1), w j * (if d ≤ k0 + j then (ArithmeticFunction.moebius d : ℝ) else 0) := by
    intro d hd
    by_cases hdz1 : (d : ℝ) ≤ z1
    · have hdk0 : d ≤ k0 := Nat.le_floor hdz1
      rw [Detector407.sieveWeight_small hdz1]
      have hcond : ∀ j ∈ range (r + 1),
          w j * (if d ≤ k0 + j then (ArithmeticFunction.moebius d : ℝ) else 0) =
            w j * (ArithmeticFunction.moebius d : ℝ) := by
        intro j _
        rw [if_pos (by omega)]
      rw [sum_congr rfl hcond, ← sum_mul, hw_sum, one_mul]
    · by_cases hdz2 : (d : ℝ) ≤ z2
      · have hdk0 : k0 < d := by
          by_contra hle
          exact hdz1 ((Nat.cast_le.mpr (not_lt.mp hle)).trans (Nat.floor_le hz1p.le))
        have hdk1 : d ≤ k1 := Nat.le_floor hdz2
        let a := d - k0
        have ha1 : 1 ≤ a := by omega
        have har : a ≤ r := by omega
        have hka : k0 + a = d := by omega
        rw [Detector407.sieveWeight_transition hz1p hz (le_of_not_ge hdz1) hdz2]
        have hfilt :
            (∑ j ∈ range (r + 1),
              w j * (if d ≤ k0 + j then (ArithmeticFunction.moebius d : ℝ) else 0)) =
            ∑ j ∈ Ico a (r + 1), w j * (ArithmeticFunction.moebius d : ℝ) := by
          simp_rw [mul_ite, mul_zero]
          rw [← sum_filter]
          apply sum_congr
          · ext j
            simp only [mem_filter, mem_range, mem_Ico]
            omega
          · intro _ _
            rfl
        rw [hfilt, ← sum_mul, htele a har]
        have htLa : tL a = (d : ℝ) := by
          dsimp [tL]
          rw [if_neg (by omega), hka]
        rw [htLa]
        ring
      · have hdk1 : k1 < d := by
          by_contra hle
          exact hdz2 ((Nat.cast_le.mpr (not_lt.mp hle)).trans (Nat.floor_le hz2p.le))
        rw [Detector407.sieveWeight_large hz.le (lt_of_not_ge hdz2)]
        symm
        apply sum_eq_zero
        intro j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [if_neg (by omega), mul_zero]
  have hcoeff : ∀ n ∈ Icc 2 m,
      Detector407.sieveCoefficient z1 z2 n =
        ∑ j ∈ range (r + 1), w j *
          (∑ d ∈ n.divisors.filter (fun d => d ≤ k0 + j),
            (ArithmeticFunction.moebius d : ℝ)) := by
    intro n _
    unfold Detector407.sieveCoefficient
    calc
      (∑ d ∈ n.divisors, Detector407.sieveWeight z1 z2 d) =
          ∑ d ∈ n.divisors, ∑ j ∈ range (r + 1),
            w j * (if d ≤ k0 + j then (ArithmeticFunction.moebius d : ℝ) else 0) :=
        sum_congr rfl fun d hd => hweight d (Nat.pos_of_mem_divisors hd)
      _ = ∑ j ∈ range (r + 1), ∑ d ∈ n.divisors,
            w j * (if d ≤ k0 + j then (ArithmeticFunction.moebius d : ℝ) else 0) := sum_comm
      _ = ∑ j ∈ range (r + 1), w j *
            (∑ d ∈ n.divisors.filter (fun d => d ≤ k0 + j),
              (ArithmeticFunction.moebius d : ℝ)) := by
        apply sum_congr rfl
        intro j _
        rw [← mul_sum, sum_filter]
  have hsq : ∀ n ∈ Icc 2 m,
      Detector407.sieveCoefficient z1 z2 n ^ 2 ≤
        ∑ j ∈ range (r + 1), w j *
          (∑ d ∈ n.divisors.filter (fun d => d ≤ k0 + j),
            (ArithmeticFunction.moebius d : ℝ)) ^ 2 := by
    intro n hn
    rw [hcoeff n hn]
    let x : ℕ → ℝ := fun j =>
      ∑ d ∈ n.divisors.filter (fun d => d ≤ k0 + j), (ArithmeticFunction.moebius d : ℝ)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (r + 1))
      (fun j => Real.sqrt (w j)) (fun j => Real.sqrt (w j) * x j)
    have hlhs :
        (∑ j ∈ range (r + 1), Real.sqrt (w j) * (Real.sqrt (w j) * x j)) =
          ∑ j ∈ range (r + 1), w j * x j := by
      apply sum_congr rfl
      intro j hj
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg j hj)]
    have hrhs1 : (∑ j ∈ range (r + 1), Real.sqrt (w j) ^ 2) = 1 := by
      rw [sum_congr rfl fun j hj => Real.sq_sqrt (hw_nonneg j hj), hw_sum]
    have hrhs2 :
        (∑ j ∈ range (r + 1), (Real.sqrt (w j) * x j) ^ 2) =
          ∑ j ∈ range (r + 1), w j * x j ^ 2 := by
      apply sum_congr rfl
      intro j hj
      rw [mul_pow, Real.sq_sqrt (hw_nonneg j hj)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  calc
    (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2)
        ≤ ∑ n ∈ Icc 2 m, ∑ j ∈ range (r + 1), w j *
            (∑ d ∈ n.divisors.filter (fun d => d ≤ k0 + j),
              (ArithmeticFunction.moebius d : ℝ)) ^ 2 := sum_le_sum hsq
    _ = ∑ j ∈ range (r + 1), w j *
          (∑ n ∈ Icc 2 m,
            (∑ d ∈ n.divisors.filter (fun d => d ≤ k0 + j),
              (ArithmeticFunction.moebius d : ℝ)) ^ 2) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    _ ≤ ∑ j ∈ range (r + 1), w j * (C * (m : ℝ)) := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hcut (k0 + j) (by omega) m) (hw_nonneg j hj)
    _ = C * (m : ℝ) := by rw [← sum_mul, hw_sum, one_mul]

theorem sieveCoefficient_eq_log_diff_t348 {z1 z2 : ℝ}
    (hz1 : 0 < z1) (hz : z1 < z2) (n : ℕ) :
    Detector407.sieveCoefficient z1 z2 n =
      ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z2 / d)) -
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d))) /
        Real.log (z2 / z1) := by
  classical
  have hz2 : 0 < z2 := hz1.trans hz
  have hlog21 : Real.log (z2 / z1) ≠ 0 := ne_of_gt (Real.log_pos ((one_lt_div hz1).mpr hz))
  rw [sum_filter, sum_filter, ← sum_sub_distrib, sum_div]
  unfold Detector407.sieveCoefficient
  apply sum_congr rfl
  intro d hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  by_cases h1 : (d : ℝ) ≤ z1
  · have h2 : (d : ℝ) ≤ z2 := h1.trans hz.le
    rw [Detector407.sieveWeight_small h1, if_pos h2, if_pos h1]
    have hlog : Real.log (z2 / d) - Real.log (z1 / d) = Real.log (z2 / z1) := by
      rw [Real.log_div hz2.ne' hdp.ne', Real.log_div hz1.ne' hdp.ne', Real.log_div hz2.ne' hz1.ne']
      ring
    rw [← mul_sub, hlog, mul_div_cancel_right₀ _ hlog21]
  · by_cases h2 : (d : ℝ) ≤ z2
    · rw [Detector407.sieveWeight_transition hz1 hz (le_of_not_ge h1) h2,
        if_pos h2, if_neg h1, sub_zero]
    · rw [Detector407.sieveWeight_large hz.le (lt_of_not_ge h2),
        if_neg h2, if_neg h1, sub_self, zero_div]

/-- Jutila page 49 display 2.7 and Lemma 4, and
Graham 1978 page 84 display 5. The index one is omitted as in Graham. -/
theorem graham_sieve_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 < z2 → ∀ m : ℕ,
      (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2) ≤
        C * (m : ℝ) / Real.log (z2 / z1) := by
  obtain ⟨C1, hC1, hcut⟩ := mobius_cutoff_energy_t348
  obtain ⟨C2, hC2, hsmall⟩ := graham_bilinear_small_prod_t348
  obtain ⟨C3, hC3, hlarge⟩ := graham_bilinear_large_prod_t348
  let Cg := max C2 C3
  have hCg : 0 < Cg := lt_of_lt_of_le hC2 (le_max_left _ _)
  have hbilin : ∀ a b : ℝ, 1 < a → a ≤ b → ∀ m : ℕ, b ≤ (m : ℝ) →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ a),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (a / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ b),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (b / e))) -
        (m : ℝ) * Real.log a| ≤ Cg * (m : ℝ) := by
    intro a b ha hab m hbm
    by_cases hprod : a * b ≤ (m : ℝ)
    · exact (hsmall a b ha hab m hprod).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · exact (hlarge a b ha hab m hbm (lt_of_not_ge hprod)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  let C := max C1 (1 + 4 * Cg)
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  have hmain : ∀ z1 z2 : ℝ, 1 < z1 → z1 < z2 → ∀ m : ℕ, z2 ≤ (m : ℝ) →
      (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2) ≤
        C * (m : ℝ) / Real.log (z2 / z1) := by
    intro z1 z2 hz1 hz m hzm
    have hz1p : 0 < z1 := by linarith
    have hz2 : 1 < z2 := hz1.trans hz
    have hlog21_pos : 0 < Real.log (z2 / z1) := Real.log_pos ((one_lt_div hz1p).mpr hz)
    by_cases hgap : Real.log (z2 / z1) < 1
    · have h1 := sieveCoefficient_convex_bound_t348 hC1.le hcut hz1 hz m
      have h2 : C1 * (m : ℝ) ≤ C * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      have h3 : C * (m : ℝ) ≤ C * (m : ℝ) / Real.log (z2 / z1) := by
        rw [le_div_iff₀ hlog21_pos]
        nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) m)]
      exact (h1.trans h2).trans h3
    · have hgap1 : 1 ≤ Real.log (z2 / z1) := le_of_not_gt hgap
      let L1 : ℕ → ℝ := fun n =>
        ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)
      let L2 : ℕ → ℝ := fun n =>
        ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z2),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z2 / d)
      have hexpand :
          (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2) =
            ((∑ n ∈ Icc 2 m, L2 n * L2 n) - 2 * (∑ n ∈ Icc 2 m, L1 n * L2 n) +
              (∑ n ∈ Icc 2 m, L1 n * L1 n)) / Real.log (z2 / z1) ^ 2 := by
        have hpt : ∀ n ∈ Icc 2 m,
            Detector407.sieveCoefficient z1 z2 n ^ 2 =
              (L2 n * L2 n - 2 * (L1 n * L2 n) + L1 n * L1 n) / Real.log (z2 / z1) ^ 2 := by
          intro n _
          rw [sieveCoefficient_eq_log_diff_t348 hz1p hz n, div_pow]
          congr 1
          dsimp [L1, L2]
          ring
        rw [sum_congr rfl hpt, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      have hb22 := (abs_le.mp (hbilin z2 z2 hz2 le_rfl m hzm)).2
      have hb12 := (abs_le.mp (hbilin z1 z2 hz1 hz.le m hzm)).1
      have hb11 := (abs_le.mp (hbilin z1 z1 hz1 le_rfl m (hz.le.trans hzm))).2
      have hlog_sub : Real.log z2 - Real.log z1 = Real.log (z2 / z1) :=
        (Real.log_div (by linarith) hz1p.ne').symm
      have hmlog : (m : ℝ) * Real.log z2 - (m : ℝ) * Real.log z1 =
          (m : ℝ) * Real.log (z2 / z1) := by
        rw [← mul_sub, hlog_sub]
      have hnum :
          (∑ n ∈ Icc 2 m, L2 n * L2 n) - 2 * (∑ n ∈ Icc 2 m, L1 n * L2 n) +
              (∑ n ∈ Icc 2 m, L1 n * L1 n) ≤
            (m : ℝ) * Real.log (z2 / z1) + 4 * Cg * (m : ℝ) := by
        dsimp [L1, L2]
        linarith [hmlog, hb22, hb12, hb11]
      rw [hexpand]
      calc
        ((∑ n ∈ Icc 2 m, L2 n * L2 n) - 2 * (∑ n ∈ Icc 2 m, L1 n * L2 n) +
            (∑ n ∈ Icc 2 m, L1 n * L1 n)) / Real.log (z2 / z1) ^ 2
            ≤ ((m : ℝ) * Real.log (z2 / z1) + 4 * Cg * (m : ℝ)) / Real.log (z2 / z1) ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ ((1 + 4 * Cg) * (m : ℝ)) / Real.log (z2 / z1) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hlog21_pos) hlog21_pos]
              have hC4 : 0 ≤ 4 * Cg * (m : ℝ) := by positivity
              have hL1 : 1 ≤ Real.log (z2 / z1) := le_of_not_gt hgap
              have hLle : Real.log (z2 / z1) ≤ Real.log (z2 / z1) ^ 2 := by
                nlinarith [mul_nonneg hlog21_pos.le (sub_nonneg.mpr hL1)]
              nlinarith [mul_le_mul_of_nonneg_left hLle hC4]
        _ ≤ C * (m : ℝ) / Real.log (z2 / z1) := by
              gcongr
              exact le_max_right _ _
  refine ⟨C, hC, ?_⟩
  intro z1 z2 hz1 hz m
  have hz1p : 0 < z1 := by linarith
  have hlog21_pos : 0 < Real.log (z2 / z1) := Real.log_pos ((one_lt_div hz1p).mpr hz)
  by_cases hm1 : (m : ℝ) ≤ z1
  · have hzero : (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2) = 0 := by
      apply sum_eq_zero
      intro n hn
      have hn2 := (mem_Icc.mp hn).1
      have hnm := (mem_Icc.mp hn).2
      have hnz1 : (n : ℝ) ≤ z1 := (Nat.cast_le.mpr hnm).trans hm1
      rw [Detector407.sieveCoefficient_small hnz1, if_neg (by omega)]
      norm_num
    rw [hzero]
    positivity
  · have hzm : z1 < (m : ℝ) := lt_of_not_ge hm1
    by_cases hm2 : z2 ≤ (m : ℝ)
    · exact hmain z1 z2 hz1 hz m hm2
    · have hmz2 : (m : ℝ) ≤ z2 := le_of_not_ge hm2
      have hlogm1_pos : 0 < Real.log ((m : ℝ) / z1) :=
        Real.log_pos ((one_lt_div hz1p).mpr hzm)
      have hlog_le : Real.log ((m : ℝ) / z1) ≤ Real.log (z2 / z1) :=
        Real.log_le_log (div_pos (by linarith) hz1p) (div_le_div_of_nonneg_right hmz2 hz1p.le)
      have hsc :
          (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 z2 n ^ 2) =
            (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) ^ 2 *
              (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 (m : ℝ) n ^ 2) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro n hn
        rw [sieveCoefficient_scale_t348 hz1 hzm hmz2 (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, mul_pow]
      rw [hsc]
      calc
        (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) ^ 2 *
            (∑ n ∈ Icc 2 m, Detector407.sieveCoefficient z1 (m : ℝ) n ^ 2)
            ≤ (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) ^ 2 *
                (C * (m : ℝ) / Real.log ((m : ℝ) / z1)) := by
              gcongr
              exact hmain z1 (m : ℝ) hz1 hzm m le_rfl
        _ = (Real.log ((m : ℝ) / z1) / Real.log (z2 / z1)) *
              (C * (m : ℝ) / Real.log (z2 / z1)) := by
              field_simp [hlogm1_pos.ne', hlog21_pos.ne']
        _ ≤ 1 * (C * (m : ℝ) / Real.log (z2 / z1)) := by
              gcongr
              exact (div_le_one hlog21_pos).mpr hlog_le
        _ = C * (m : ℝ) / Real.log (z2 / z1) := one_mul _

theorem reciprocal_energy_dyadic (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {G : ℝ} (hG : ∀ m : ℕ, (∑ n ∈ Icc 2 m, a n) ≤ G * m) :
    ∀ j k : ℕ, 1 ≤ k →
      (∑ n ∈ Ioc k (2 ^ j * k), a n / n) ≤ 2 * G * j := by
  intro j
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    let u := 2 ^ j * k
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by dsimp [u]; positivity)
    have hs : Ioc k (2 ^ (j + 1) * k) = Ioc k u ∪ Ioc u (2 * u) := by
      rw [Ioc_union_Ioc_eq_Ioc (by dsimp [u]; exact Nat.le_mul_of_pos_left k (by positivity))
        (by omega), pow_succ]
      congr 1
      dsimp [u]
      ring
    have hblock : (∑ n ∈ Ioc u (2 * u), a n / n) ≤ 2 * G := by
      have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu
      calc
        _ ≤ ∑ n ∈ Ioc u (2 * u), a n / u :=
          sum_le_sum fun n hn => div_le_div_of_nonneg_left (ha n) hu0
            (by exact_mod_cast (mem_Ioc.mp hn).1.le)
        _ ≤ ∑ n ∈ Icc 2 (2 * u), a n / u :=
          sum_le_sum_of_subset_of_nonneg (fun n hn => by
            rcases mem_Ioc.mp hn with ⟨hlo, hhi⟩
            exact mem_Icc.mpr ⟨by omega, hhi⟩) fun n _ _ => div_nonneg (ha n) hu0.le
        _ ≤ _ := by
          rw [← sum_div, div_le_iff₀ hu0]
          have h := hG (2 * u)
          push_cast at h
          linarith only [h]
    rw [hs, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    push_cast
    linarith [ih k hk]

theorem inner_window_lower {M N : ℝ} (hM : 0 < M) (hMN : 4 * M ≤ N)
    {n : ℕ} (hnM : M ≤ (n : ℝ)) (hnN : (n : ℝ) ≤ N) :
    min (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)) (Real.exp (-1) - Real.exp (-2)) / n ≤
      Density637.window (Real.log M) (Real.log N) n := by
  have hN : 0 < N := by linarith
  unfold Density637.window
  rw [Real.exp_log hM, Real.exp_log hN]
  simp only [neg_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  by_cases h : (n : ℝ) ≤ N / 2
  · refine min_le_left _ _ |>.trans (sub_le_sub ?_ ?_)
    · apply Real.exp_le_exp.mpr
      have hd : (n : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hN).mpr (by linarith)
      linarith
    · apply Real.exp_le_exp.mpr
      have hd : 1 ≤ (n : ℝ) / M := (one_le_div hM).mpr hnM
      linarith
  · refine min_le_right _ _ |>.trans (sub_le_sub ?_ ?_)
    · apply Real.exp_le_exp.mpr
      have hd : (n : ℝ) / N ≤ 1 := (div_le_one hN).mpr hnN
      linarith
    · apply Real.exp_le_exp.mpr
      have hd : 2 ≤ (n : ℝ) / M := (le_div_iff₀ hM).mpr (by linarith)
      linarith

/-- Jutila page 52 display 3.6. Apply the sieve energy to dyadic blocks
and use the lower bound for the inner endpoint weight. The sieve energy is
the Barban and Vehov estimate in Graham page 84 display 5, `graham_sieve_energy`. -/
theorem coefficient_energy :
    ∃ A D0 : ℝ, 0 < A ∧ ∀ X H D : ℝ, D0 ≤ D →
      1 / 2 ≤ 1 - H / Real.log X → 1 - H / Real.log X ≤ 1 →
      (∑ n ∈ Density637.support D, ‖Density637.coefficient X H D n‖ ^ 2 /
        Density637.window (Real.log (D ^ (57 / 100 : ℝ)))
          (Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)) n) ≤
      A * (D ^ (28 / 25 : ℝ) * Real.log D ^ 2) ^ (2 * H / Real.log X) /
        Real.log D ^ 2 := by
  obtain ⟨C, hC, hG⟩ := graham_sieve_energy
  obtain ⟨D0, hD0, hscale⟩ := detector_support_scale
  let κ := min (Real.exp (-(1 / 2 : ℝ)) - Real.exp (-1)) (Real.exp (-1) - Real.exp (-2))
  have hκ : 0 < κ := by
    dsimp [κ]
    exact lt_min (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨200 * C * (1 + (5 / 4) / Real.log 2) / κ, max D0 (Real.exp 4), by positivity, ?_⟩
  intro X H D hD hα₀ hα₁
  let L := Real.log D
  let M := D ^ (57 / 100 : ℝ)
  let Y := D ^ (28 / 25 : ℝ)
  let N := Y * L ^ 2
  let U := D ^ (29 / 50 : ℝ)
  let a (n : ℕ) := Detector407.sieveCoefficient M U n ^ 2
  let α := 1 - H / Real.log X
  have hDp : 0 < D := (Real.exp_pos _).trans_le ((le_max_right D0 _).trans hD)
  have hL : 4 ≤ L := (Real.le_log_iff_exp_le hDp).mpr ((le_max_right D0 _).trans hD)
  have hL0 : 0 < L := by linarith
  have hD1 : 1 < D := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le
    ((le_max_right D0 _).trans hD)
  have hM : 1 < M := Real.one_lt_rpow hD1 (by norm_num)
  have hMU : M < U := Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
  have hY : M ≤ Y := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hN : 4 * M ≤ N := by
    have hL2 : 4 ≤ L ^ 2 := by nlinarith
    calc
      _ ≤ 4 * Y := by gcongr
      _ ≤ _ := by dsimp [N]; rw [mul_comm 4]; gcongr
  have hN1 : 1 ≤ N := by linarith
  have hLN : Real.log N ≤ (5 / 4 : ℝ) * L := by
    have h := Real.log_le_log (by linarith : 0 < N) (hscale D ((le_max_left _ _).trans hD))
    rwa [Real.log_rpow hDp] at h
  have hlog : Real.log (U / M) = L / 100 := by
    dsimp [U, M, L]
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hDp, Real.log_rpow hDp]
    ring
  let G := 100 * C / L
  have ha (n) : 0 ≤ a n := sq_nonneg _
  have hg (m : ℕ) : (∑ n ∈ Icc 2 m, a n) ≤ G * m := by
    have hh := hG M U hM hMU m
    rw [hlog] at hh
    refine hh.trans_eq ?_
    dsimp [G]
    ring
  have hflo : 1 ≤ ⌊N⌋₊ := by exact (Nat.le_floor_iff (by linarith : 0 ≤ N)).mpr (by simpa)
  let j := Nat.log 2 ⌊N⌋₊ + 1
  have hNflo : ⌊N⌋₊ ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hj : (j : ℝ) ≤ (1 + (5 / 4) / Real.log 2) * L := by
    have hlow : (2 : ℝ) ^ Nat.log 2 ⌊N⌋₊ ≤ N := by
      have h : (((2 ^ Nat.log 2 ⌊N⌋₊ : ℕ)) : ℝ) ≤ (⌊N⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊N⌋₊ ≠ 0)
      simpa using h.trans (Nat.floor_le (by linarith : 0 ≤ N))
    have h := (Real.log_le_log (by positivity) hlow).trans hLN
    rw [Real.log_pow] at h
    dsimp [j]
    push_cast
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    have hh := (le_div_iff₀ hlog2).mpr h
    linarith
  have hsupp (n) (hn : n ∈ Density637.support D) : n ∈ Ioc 1 (2 ^ j * 1) := by
    obtain ⟨hI, hlo⟩ := mem_filter.mp hn
    have hn1 : 1 < n := by exact_mod_cast hM.trans hlo
    exact mem_Ioc.mpr ⟨hn1, by simpa using (mem_Icc.mp hI).2.trans hNflo⟩
  have hsum :
      (∑ n ∈ Density637.support D, a n / n) ≤ 200 * C * (1 + (5 / 4) / Real.log 2) := by
    calc
      _ ≤ ∑ n ∈ Ioc 1 (2 ^ j * 1), a n / n :=
        sum_le_sum_of_subset_of_nonneg hsupp fun n _ _ => div_nonneg (ha n) (Nat.cast_nonneg _)
      _ ≤ 2 * G * j := reciprocal_energy_dyadic a ha hg j 1 le_rfl
      _ ≤ 2 * G * ((1 + (5 / 4) / Real.log 2) * L) :=
        mul_le_mul_of_nonneg_left hj (by dsimp [G]; positivity)
      _ = _ := by dsimp [G]; field_simp; norm_num
  have hα : 1 / 2 ≤ α := hα₀
  have hp : 0 ≤ 2 - 2 * α := by dsimp [α]; linarith
  have hterm (n) (hn : n ∈ Density637.support D) :
      ‖Density637.coefficient X H D n‖ ^ 2 /
        Density637.window (Real.log M) (Real.log N) n ≤
          N ^ (2 - 2 * α) / (κ * L ^ 2) * (a n / n) := by
    obtain ⟨hI, hnM⟩ := mem_filter.mp hn
    have hn0 := Density637.support_pos hn
    have hnR : 0 < (n : ℝ) := by positivity
    have hnN : (n : ℝ) ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ N)).mp (mem_Icc.mp hI).2
    let b := Density637.window (Real.log M) (Real.log N) n
    have hb : κ / n ≤ b := inner_window_lower (by linarith) hN hnM.le hnN
    have hb0 : 0 < b := (div_pos hκ hnR).trans_le hb
    have he : Real.exp (-(n : ℝ) / Y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hnP : (n : ℝ) ^ (2 - 2 * α) ≤ N ^ (2 - 2 * α) :=
      Real.rpow_le_rpow hnR.le hnN hp
    have hpow : ((n : ℝ) ^ (-α)) ^ 2 =
        (n : ℝ) ^ (2 - 2 * α) / (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le, ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_sub hnR]
      push_cast
      congr 1
      ring
    have hnorm :
        ‖Density637.coefficient X H D n‖ ^ 2 ≤
          a n * (N ^ (2 - 2 * α) / (n : ℝ) ^ 2) / L ^ 2 := by
      unfold Density637.coefficient
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_of_pos hL0, Complex.norm_natCast_cpow_of_pos hn0]
      simp only [div_pow, mul_pow, sq_abs, Complex.neg_re, Complex.sub_re, Complex.one_re,
        ← Complex.ofReal_div, Complex.ofReal_re]
      change (a n * Real.exp (-(n : ℝ) / Y) ^ 2 * ((n : ℝ) ^ (-α)) ^ 2) / L ^ 2 ≤ _
      rw [hpow]
      calc
        _ ≤ (a n * 1 * (N ^ (2 - 2 * α) / (n : ℝ) ^ 2)) / L ^ 2 := by
          gcongr
          exact pow_le_one₀ (Real.exp_nonneg _) he
        _ = _ := by ring
    calc
      _ ≤ (a n * (N ^ (2 - 2 * α) / (n : ℝ) ^ 2) / L ^ 2) / (κ / n) :=
        (div_le_div_of_nonneg_right hnorm hb0.le).trans
          (div_le_div_of_nonneg_left (by positivity) (div_pos hκ hnR) hb)
      _ = _ := by field_simp
  change (∑ n ∈ Density637.support D, ‖Density637.coefficient X H D n‖ ^ 2 /
      Density637.window (Real.log M) (Real.log N) n) ≤ _
  calc
    _ ≤ ∑ n ∈ Density637.support D, N ^ (2 - 2 * α) / (κ * L ^ 2) * (a n / n) :=
      sum_le_sum hterm
    _ ≤ N ^ (2 - 2 * α) / (κ * L ^ 2) * (200 * C * (1 + (5 / 4) / Real.log 2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      have hαeq : 2 - 2 * α = 2 * H / Real.log X := by dsimp [α]; ring
      rw [hαeq]
      change _ = (200 * C * (1 + (5 / 4) / Real.log 2) / κ) *
        N ^ (2 * H / Real.log X) / L ^ 2
      field_simp
/-- Jutila page 53 following display 3.6 and page 54.
The finite Euler sum in Lemma 3 gives the mean of the principal diagonal.
A weighted period estimate bounds the remainder. -/
theorem diagonal_residue :
    ∃ C D0 : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
      ∀ z ∈ EZero X H T P,
        (averagedGramTerm X H (P ^ 2 * T) z z).re ≤ C * Real.log (P ^ 2 * T) ^ 2 := by
  classical
  let Cφ := Real.exp 1 * (1 + 1 / Real.log 2)
  refine ⟨12 * Real.exp 4 + 2 * Cφ ^ 2, Real.exp 1, by positivity, ?_⟩
  intro H T hH hT
  refine ⟨1, ?_⟩
  intro X P hX hP hTP hPX hD z hz
  rcases z with ⟨q, χ, ρ⟩
  let D := P ^ 2 * T
  let L := Real.log D
  let a := Real.log (D ^ (57 / 100 : ℝ))
  let b := Real.log (D ^ (28 / 25 : ℝ) * L ^ 2)
  let M := Real.exp (a - a / 100)
  let N := Real.exp (b + b / 100)
  let Q := ⌊D ^ (1 / 100 : ℝ)⌋₊
  let w := diagonalMajorant M N
  let φ := (q : ℝ) / q.totient
  let S := (Icc 1 Q).filter (fun r => Squarefree r ∧ r.Coprime q)
  let F (n : ℕ) := if n.Coprime q then (∑ r ∈ S, pseudoCore r n / r) ^ 2 else 0
  have hq : 0 < q := hz.1
  have hqP : (q : ℝ) ≤ P := hz.2.1
  have hρ : 1 - H / Real.log X ≤ ρ.re := hz.2.2.2.2.1
  have hDp : 0 < D := (Real.exp_pos _).trans_le hD
  have hD1 : 1 ≤ D := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hD
  have hL : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD
  have ha' : a = 57 / 100 * L := Real.log_rpow hDp _
  have hb' : b = 28 / 25 * L + 2 * Real.log L := by
    dsimp [b]
    rw [Real.log_mul (by positivity) (by positivity : L ^ 2 ≠ 0), Real.log_rpow hDp, Real.log_pow]
    rfl
  have ha : 0 ≤ a := by linarith
  have hab : a ≤ b := by linarith [Real.log_nonneg hL]
  have hM : 1 ≤ M := Real.one_le_exp (by linarith)
  have hN : 1 ≤ N := Real.one_le_exp (by linarith)
  have hM' : M = D ^ (5643 / 10000 : ℝ) := by
    change Real.exp (a - a / 100) = _
    rw [Real.rpow_def_of_pos hDp, ha']
    congr 1
    change 57 / 100 * L - 57 / 100 * L / 100 = L * (5643 / 10000)
    ring
  have hNlog : Real.log N ≤ 4 * L := by
    dsimp [N]
    rw [Real.log_exp, hb']
    linarith [Real.log_le_sub_one_of_pos (show 0 < L by linarith)]
  have ⟨hw, hw0, hws, hwt⟩ := diagonal_majorant_properties (show 0 < M by linarith) (show 0 < N by linarith)
  have hweights : (∑' n, w n) ≤ 6 * L := by
    refine hwt.trans ?_
    have hl : Real.log (1 + N) ≤ Real.log 2 + Real.log N := by
      rw [← Real.log_mul (by norm_num) (by linarith : N ≠ 0)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hm : 1 / M ≤ 1 := (div_le_one (by linarith)).mpr hM
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hqD' : (q : ℝ) ≤ D ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine hqP.trans ?_
    apply (Real.le_sqrt (by linarith) hDp.le).mpr
    exact le_mul_of_one_le_right (sq_nonneg P) hT
  have hQ : (Q : ℝ) ≤ D ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hqQ : ((q * Q : ℕ) : ℝ) ≤ D := by
    push_cast
    calc
      _ ≤ D ^ (1 / 2 : ℝ) * D ^ (1 / 100 : ℝ) := by gcongr
      _ = D ^ (51 / 100 : ℝ) := by rw [← Real.rpow_add hDp]; norm_num
      _ ≤ D := by simpa using Real.rpow_le_rpow_of_exponent_le hD1 (show (51 / 100 : ℝ) ≤ 1 by norm_num)
  have hqD : (q : ℝ) ≤ D := hqD'.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  have hQ0 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hD1 (by norm_num : (0 : ℝ) ≤ 1 / 100))
  have hφp : 0 < φ := div_pos (by exact_mod_cast hq) (by exact_mod_cast Nat.totient_pos.mpr hq)
  have hφ : φ ≤ Cφ * L := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcard := HeathBrown1985.card_primeFactors_mul_log_two_le q hq
    have hlogq : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq) hqD
    have hcard' : (q.primeFactors.card : ℝ) ≤ L / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    unfold Cφ
    calc
      _ ≤ Real.exp 1 * (1 + (q.primeFactors.card : ℝ)) := HeathBrown1985.div_totient_le q hq
      _ ≤ Real.exp 1 * (L + L / Real.log 2) := by gcongr
      _ = _ := by ring
  have harr : φ * (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) ≤ 2 * Real.exp 4 * L := by
    calc
      _ ≤ φ * (∑ r ∈ (Icc 1 Q).filter (fun r => r.Coprime q), (1 : ℝ) / r) := by
        apply mul_le_mul_of_nonneg_left _ hφp.le
        have ht (r : ℕ) (hr : r ∈ S) : (r.totient : ℝ) / (r : ℝ) ^ 2 ≤ 1 / r := by
          have hrp : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hr).1).1
          rw [div_le_div_iff₀ (by positivity) hrp]
          have htr : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
          nlinarith [mul_le_mul_of_nonneg_right htr hrp.le]
        refine (sum_le_sum ht).trans ?_
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr
          exact mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.2⟩
        · intro r _ _
          positivity
      _ ≤ Real.exp 4 * (1 + Real.log (q * Q : ℕ)) := coprime_harmonic_upper q Q hq
      _ ≤ _ := by
        have hlog := Real.log_le_log (by exact_mod_cast (Nat.mul_pos hq hQ0)) hqQ
        rw [mul_comm (2 : ℝ) (Real.exp 4), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by change 1 + Real.log (q * Q : ℕ) ≤ 2 * L; linarith)
          (Real.exp_nonneg _)
  have herr : (q : ℝ) * (Q : ℝ) ^ 4 * w 0 ≤ 1 := by
    simp only [w, diagonalMajorant, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero,
      max_eq_left (show 0 ≤ M by linarith)]
    rw [mul_one_div, div_le_one (by linarith)]
    calc
      _ ≤ D ^ (1 / 2 : ℝ) * (D ^ (1 / 100 : ℝ)) ^ 4 := by gcongr
      _ = D ^ (54 / 100 : ℝ) := by
        rw [← Real.rpow_mul_natCast hDp.le (1 / 100) 4, ← Real.rpow_add hDp]
        norm_num
      _ ≤ M := by
        rw [hM']
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  let z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ := ⟨q, χ, ρ⟩
  have hzs := averaged_gram_summable ha hab hDp.le z z hρ hρ
  have hFn (n : ℕ) : 0 ≤ F n := by dsimp [F]; split_ifs <;> positivity
  have hFw : Summable (fun n => F n * w n) := by
    refine .of_norm_bounded (hws.mul_left ((D ^ (1 / 100 : ℝ)) ^ 2)) ?_
    intro n
    have hps := jutila_pseudo_abs837 hDp.le q n
    change |∑ r ∈ S, pseudoCore r n / r| ≤ _ at hps
    have hh : F n ≤ (D ^ (1 / 100 : ℝ)) ^ 2 := by
      by_cases h : n.Coprime q
      · rw [show F n = (∑ r ∈ S, pseudoCore r n / r) ^ 2 from if_pos h, ← sq_abs]
        gcongr
      · rw [show F n = 0 from ite_eq_right h]
        exact sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (hFn n) (hw0 n))]
    exact mul_le_mul_of_nonneg_right hh (hw0 n)
  have hle (n : ℕ) :
      ((meanExpWindow a b n : ℂ) * Density637.vector X H D z n *
        star (Density637.vector X H D z n)).re ≤ φ ^ 2 * (F n * w n) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj']
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [meanExpWindow, Nat.cast_zero, div_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hFn 0) (hw0 0))
    have hpow : ‖(n : ℂ) ^ (-(ρ - (1 - ((H / Real.log X : ℝ) : ℂ))))‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, ← Complex.ofReal_div, Complex.ofReal_re]
      linarith
    by_cases h : n.Coprime q
    · have hv : ‖Density637.vector X H D z n‖ ≤ φ * |∑ r ∈ S, pseudoCore r n / r| := by
        simp only [Density637.vector, z, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [show |(q : ℝ) / q.totient| = φ from abs_of_nonneg hφp.le]
        have hbase : 0 ≤ φ * |Density637.pseudo D q n| := mul_nonneg hφp.le (abs_nonneg _)
        have hpseudo : Density637.pseudo D q n = ∑ r ∈ S, pseudoCore r n / r := rfl
        rw [← hpseudo]
        simpa only [← Complex.ofReal_natCast] using
          (mul_le_of_le_one_right (mul_nonneg hbase (norm_nonneg (χ (n : ZMod q)))) hpow).trans
            (mul_le_of_le_one_right hbase (DirichletCharacter.norm_le_one χ (n : ZMod q)))
      have hf : F n = |∑ r ∈ S, pseudoCore r n / r| ^ 2 :=
        (ite_eq_left h).trans (sq_abs _).symm
      rw [hf]
      calc
        _ ≤ w n * (φ * |∑ r ∈ S, pseudoCore r n / r|) ^ 2 :=
          mul_le_mul (mean_window_le_diagonal_majorant ha hab n)
            (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (hw0 n)
        _ = _ := by ring
    · have hχ : χ (n : ZMod q) = 0 := MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp h)
      simp [Density637.vector, z, F, h, hχ]
  have hmain := diagonal_pseudo_weighted_bound q Q hq w hw hw0 hws
  change (averagedGramTerm X H D z z).re ≤ (12 * Real.exp 4 + 2 * Cφ ^ 2) * L ^ 2
  change (∑' n, (meanExpWindow a b n : ℂ) * Density637.vector X H D z n *
    star (Density637.vector X H D z n)).re ≤ _
  rw [Complex.re_tsum hzs]
  calc
    _ ≤ φ ^ 2 * (∑' n, F n * w n) := by
      rw [← tsum_mul_left]
      exact ((Complex.hasSum_re hzs.hasSum).summable).tsum_le_tsum hle (hFw.mul_left _)
    _ ≤ φ ^ 2 * (((q.totient : ℝ) / q) * (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) * (∑' n, w n) +
        2 * q * (Q : ℝ) ^ 4 * w 0) := mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = (φ * (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2)) * (∑' n, w n) +
        2 * φ ^ 2 * ((q : ℝ) * (Q : ℝ) ^ 4 * w 0) := by
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hφR : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
      dsimp [φ]
      field_simp
    _ ≤ (2 * Real.exp 4 * L) * (6 * L) + 2 * (Cφ * L) ^ 2 * 1 := by
      apply add_le_add
      · exact mul_le_mul harr hweights (tsum_nonneg hw0) (by positivity)
      · have hcoef := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφp.le hφ 2) (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul hcoef herr
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) (hw0 0)) (by positivity)
    _ = _ := by ring

theorem norm_zeta_le_x9f3u {s : ℂ} (hs : 0 < s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 2 + ‖s‖ / s.re := by
  have hs1 : s ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h1; norm_num at h1
  have hpos : 0 < ‖s - 1‖ := by linarith
  have hz := LeanLab.PNTPort.DirichletZF.U1482.norm_gZ_le hs hs1
  rw [LeanLab.PNTPort.DirichletZF.U1482.gZ_of_ne hs1, norm_mul] at hz
  have hnum : ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s - 1‖ * (2 + ‖s‖ / s.re) := by
    refine hz.trans ?_
    have hle : 1 ≤ ‖s - 1‖ := h1
    have hmul : ‖s‖ * ‖s - 1‖ / s.re = ‖s - 1‖ * (‖s‖ / s.re) := by ring
    rw [hmul]
    nlinarith [norm_nonneg (s - 1), hs]
  calc
    ‖riemannZeta s‖ = (‖s - 1‖ * ‖riemannZeta s‖) / ‖s - 1‖ := by field_simp
    _ ≤ (‖s - 1‖ * (2 + ‖s‖ / s.re)) / ‖s - 1‖ :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 2 + ‖s‖ / s.re := by field_simp

theorem zeta_real_sum_upper_x9f3u (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hne : -σ ≠ 0 := by linarith
  have hrw : ∀ n : ℕ, 1 / (n : ℝ) ^ σ = (n : ℝ) ^ (-σ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [Nat.cast_zero, Real.zero_rpow hσ0.ne', Real.zero_rpow hne]; exact div_zero 1
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      rw [Real.rpow_neg hpos.le, one_div]
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < x) hxy (by linarith)
  have hintegrable : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-σ))
      (Set.Ioi ((1 : ℕ) : ℝ)) MeasureTheory.volume :=
    integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) (c := ((1 : ℕ) : ℝ)) (by norm_num)
  have hnonneg : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-σ) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by simpa using ht
    exact Real.rpow_nonneg (le_of_lt (by linarith : (0 : ℝ) < t)) _
  have hT := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ => t ^ (-σ)) 1 hanti hintegrable hnonneg
  have hint : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-σ) = 1 / (σ - 1) := by
    rw [integral_Ioi_rpow_of_lt (a := -σ) (by linarith) (c := ((1 : ℕ) : ℝ)) (by norm_num)]
    norm_num only [Nat.cast_one, Real.one_rpow]
    rw [show -σ + (1 : ℝ) = -(σ - 1) by ring, neg_div_neg_eq]
  have hsum1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ) := (summable_nat_add_iff 1).mpr hsum
  have e1 := Summable.tsum_eq_zero_add hsum
  have e2 := Summable.tsum_eq_zero_add hsum1
  have h0 : ((0 : ℕ) : ℝ) ^ (-σ) = 0 := by rw [Nat.cast_zero, Real.zero_rpow hne]
  simp only [hrw]
  calc ∑' n : ℕ, (n : ℝ) ^ (-σ)
      = ((0 : ℕ) : ℝ) ^ (-σ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := e1
    _ = 1 + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [e2, h0]; norm_num only [Nat.cast_one, Nat.cast_zero, Real.one_rpow, zero_add]
    _ ≤ 1 + 1 / (σ - 1) := by
        have hTT : ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) ≤ ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-σ) := hT
        rw [hint] at hTT; linarith
    _ = σ / (σ - 1) := by
        have h3 : σ - 1 ≠ 0 := by linarith
        field_simp [h3]; ring

theorem totient_prod_x9f3u (q : ℕ) (hq : 1 ≤ q) :
    (Nat.totient q : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := Nat.totient_eq_mul_prod_factors q
  have h' := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at h'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [h', mul_div_assoc, mul_comm, div_mul_cancel₀ _ hq0]

theorem coprime_euler_upper_x9f3u (q : ℕ) (hq : 1 ≤ q) (t : ℝ) (ht : 0 ≤ t) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-(1 + t)))) ≤
      ((Nat.totient q : ℝ) / q) * (q : ℝ) ^ t := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlocal (p : ℕ) (hp : p ∈ q.primeFactors) :
      1 - (p : ℝ) ^ (-(1 + t)) ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ t := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp2
    have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
    have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    let u := Real.log p * t
    have hu : 0 ≤ u := mul_nonneg (Real.log_nonneg (by linarith)) ht
    have hsmall : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hexp : (p : ℝ) ^ (-(1 + t)) = (p : ℝ)⁻¹ * Real.exp (-u) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]; dsimp [u]; ring_nf
    calc
      1 - (p : ℝ) ^ (-(1 + t)) = (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹ * (1 - Real.exp (-u)) := by rw [hexp]; ring
      _ ≤ (1 - (p : ℝ)⁻¹) + (1 - (p : ℝ)⁻¹) * u := by
        apply add_le_add le_rfl
        exact (mul_le_mul_of_nonneg_left hsmall hinv0).trans (mul_le_mul_of_nonneg_right (by linarith) hu)
      _ = (1 - (p : ℝ)⁻¹) * (1 + u) := by ring
      _ ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ t := by
        rw [Real.rpow_def_of_pos hp0]
        exact mul_le_mul_of_nonneg_left (by simpa [u, add_comm] using Real.add_one_le_exp u) (by linarith)
  have hnonneg (p : ℕ) (hp : p ∈ q.primeFactors) : 0 ≤ 1 - (p : ℝ) ^ (-(1 + t)) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith))
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ t := Finset.prod_le_prod₀ hnonneg hlocal
    _ = ((Nat.totient q : ℝ) / q) * (∏ p ∈ q.primeFactors, (p : ℝ)) ^ t := by
      rw [Finset.prod_mul_distrib, totient_prod_x9f3u q hq, Real.finsetProd_rpow]
      exact fun p _ => Nat.cast_nonneg p
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hrad ht) (by positivity)

theorem coprime_harmonic_upper_x9f3u (D R : ℝ) (hD : 4 ≤ D) (hR : R ≤ D)
    (q : ℕ) (hq : 1 ≤ q) (hqD : (q : ℝ) ≤ D) :
    (∑ n ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun n => Nat.Coprime n q), 1 / (n : ℝ)) ≤
      2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D := by
  classical
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  have hDpos : 0 < D := by linarith
  have hlog : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]; linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log D := by linarith
  let t := (Real.log D)⁻¹
  have ht : 0 < t := inv_pos.mpr hlogpos
  let σ := 1 + t
  have hσ : 1 < σ := by dsimp [σ]; linarith
  let f : ℕ → ℝ := fun n => if Nat.Coprime n q then 1 / (n : ℝ) ^ σ else 0
  have hf0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> positivity
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le hf0 _ (Real.summable_nat_rpow_inv.mpr hσ)
    intro n; dsimp [f]; split
    · simp only [one_div, le_refl]
    · positivity
  have hpowD : D ^ t = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hDpos]; dsimp [t]; rw [mul_inv_cancel₀ hlogpos.ne']
  let S := (Finset.Icc 1 ⌊R⌋₊).filter (fun n => Nat.Coprime n q)
  have hfinite : (∑ n ∈ S, 1 / (n : ℝ)) ≤ Real.exp 1 * ∑' n, f n := by
    calc
      _ ≤ ∑ n ∈ S, Real.exp 1 * f n := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hnIcc, hcop⟩ := Finset.mem_filter.mp hn
        have hn1 := (Finset.mem_Icc.mp hnIcc).1
        have hnR := (Nat.le_floor_iff' (by omega : n ≠ 0)).mp (Finset.mem_Icc.mp hnIcc).2
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have hnD : (n : ℝ) ≤ D := hnR.trans hR
        have hnPow := (Real.rpow_le_rpow hn0.le hnD ht.le).trans hpowD.le
        simp only [f, ite_eq_left hcop, show σ = 1 + t from rfl, Real.rpow_add hn0, Real.rpow_one]
        have hnPow0 : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn0 _
        field_simp; nlinarith [mul_le_mul_of_nonneg_left hnPow hn0.le]
      _ = Real.exp 1 * ∑ n ∈ S, f n := Finset.mul_sum .. |>.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum S (fun n _ => hf0 n)) (by positivity)
  have hterm (n : ℕ) : LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ q) n) (σ : ℂ) n = (f n : ℂ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hσ0 : σ ≠ 0 := by linarith
      simp [f, Real.zero_rpow hσ0]
    have hcpow : (↑((n : ℝ) ^ σ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [LSeries.term_of_ne_zero hn.ne', ← hcpow]
    by_cases hc : n.Coprime q
    · simp only [f, ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc)]
      push_cast; rfl
    · have hnu : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h)
      simp only [f, ite_eq_right hc, MulChar.map_nonunit _ hnu, zero_div, Complex.ofReal_zero]
  have hζ : riemannZeta (σ : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), Complex.ofReal_tsum]
    congr 1; funext n; push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hL : ((∑' n, f n : ℝ) : ℂ) =
      (((∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-σ))) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    calc
      _ = DirichletCharacter.LFunctionTrivChar q (σ : ℂ) := by
        rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ q)
          (by simpa using hσ), LSeries, Complex.ofReal_tsum]
        exact tsum_congr fun n => (hterm n).symm
      _ = _ := by
        rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by exact_mod_cast hσ.ne'), hζ]
        push_cast; congr 1; apply Finset.prod_congr rfl; intro p _
        rw [Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast, Complex.ofReal_neg]
  have hLreal := Complex.ofReal_injective hL
  have hζup : (∑' n : ℕ, 1 / (n : ℝ) ^ σ) ≤ 2 * Real.log D := by
    refine (zeta_real_sum_upper_x9f3u σ hσ).trans ?_
    have hidentity : σ / (σ - 1) = 1 + Real.log D := by dsimp [σ, t]; rw [add_sub_cancel_left]; field_simp; ring
    rw [hidentity]; linarith
  have hEuler := coprime_euler_upper_x9f3u q hq t ht.le
  have hpower : (q : ℝ) ^ t ≤ Real.exp 1 := (Real.rpow_le_rpow (Nat.cast_nonneg q) hqD ht.le).trans hpowD.le
  have hFup : (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-σ))) ≤ ((Nat.totient q : ℝ) / q) * Real.exp 1 :=
    hEuler.trans (mul_le_mul_of_nonneg_left hpower (by positivity))
  calc
    _ ≤ Real.exp 1 * ∑' n, f n := hfinite
    _ ≤ Real.exp 1 * (((Nat.totient q : ℝ) / q) * Real.exp 1 * (2 * Real.log D)) := by
      rw [hLreal]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hFup hζup (tsum_nonneg fun n => by positivity) (by positivity)
    _ = _ := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring

theorem LFunctionTrivChar_mul_self_x9f3u (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar (q * q) s = DirichletCharacter.LFunctionTrivChar q s := by
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]
  congr 1
  have hq0 : q ≠ 0 := NeZero.ne q
  have hpf : (q * q).primeFactors = q.primeFactors := by
    rw [Nat.primeFactors_mul hq0 hq0, Finset.union_self]
  rw [hpf]

theorem principal_rectangle_multiplier_x9f3u
    {D : ℝ} (hD : 1 < D) (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 ≤ s.re)
    (hs1 : s.re < 1) (hs0 : s ≠ 0)
    (ξ η a b H : ℝ) (ha : -1 < a) (hap : a < -s.re) (hb : 0 < b) (hH : |s.im| < H) :
    let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)
    RectangleIntegral' F ((a : ℂ) - (H : ℂ) * I) ((b : ℂ) + (H : ℂ) * I) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) *
        (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp ((-s) * (η : ℂ)) - Complex.exp ((-s) * (ξ : ℂ))) * Complex.Gamma (-s) := by
  intro F
  let p := -s
  let z := (a : ℂ) - (H : ℂ) * I
  let w := (b : ℂ) + (H : ℂ) * I
  have hH₀ : 0 < H := (abs_nonneg _).trans_lt hH
  have ha₀ : a < 0 := hap.trans_le (neg_nonpos.mpr hs)
  have hab : a ≤ b := ha₀.le.trans hb.le
  have hHH : -H ≤ H := by linarith
  have hzre : z.re = a := by simp [z, mul_re]
  have hwre : w.re = b := by simp [w, mul_re]
  have hzim : z.im = -H := by simp [z, mul_im]
  have hwim : w.im = H := by simp [w, mul_im]
  have hRe : z.re ≤ w.re := by simpa only [hzre, hwre] using hab
  have hIm : z.im ≤ w.im := by simpa only [hzim, hwim] using hHH
  have hrect : Rectangle z w ⊆ {v : ℂ | -1 < v.re} := by
    intro v hv
    have hx := (Complex.mem_reProdIm.mp hv).1
    rw [hzre, hwre, Set.uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hpre : p.re = -s.re := by simp [p]
  have hpim : p.im = -s.im := by simp [p]
  have hpRect : Rectangle z w ∈ 𝓝 p := by
    simp only [rectangle_mem_nhds_iff, hzre, hwre, hzim, hwim, Set.uIoo_of_le hab,
      Set.uIoo_of_le hHH, Complex.mem_reProdIm, mem_Ioo, hpre, hpim]
    obtain ⟨hl, hu⟩ := abs_lt.mp hH
    exact ⟨⟨hap, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h0Rect : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    simp only [rectangle_mem_nhds_iff, hzre, hwre, hzim, hwim, Set.uIoo_of_le hab,
      Set.uIoo_of_le hHH, Complex.mem_reProdIm, mem_Ioo, zero_re, zero_im]
    exact ⟨⟨ha₀, hb⟩, ⟨by linarith, hH₀⟩⟩
  let mult (v : ℂ) := residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + v)
  obtain ⟨k, hk, hke⟩ := smoothing_difference_extension ξ η
  let G (v : ℂ) := DirichletCharacter.LFunctionTrivChar₁ q (1 + s + v) * mult v * k v
  have hG : DifferentiableOn ℂ G {v : ℂ | -1 < v.re} := by
    have hL : DifferentiableOn ℂ (fun v : ℂ => DirichletCharacter.LFunctionTrivChar₁ q (1 + s + v))
        {v : ℂ | -1 < v.re} :=
      ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).comp
        (by fun_prop : Differentiable ℂ (fun v : ℂ => 1 + s + v))).differentiableOn
    have hM : DifferentiableOn ℂ mult {v : ℂ | -1 < v.re} :=
      ((residue_pair_multiplier_differentiable D q q (1 : DirichletCharacter ℂ (q * q))).comp
        (by fun_prop : Differentiable ℂ (fun v : ℂ => 1 + s + v))).differentiableOn
    exact (hL.mul hM).mul hk
  have hGmul (v : ℂ) (hv : v ≠ p) (h0 : v ≠ 0) (hre : -1 < v.re) : G v = (v - p) * F v := by
    let u := 1 + s + v
    have hne : u ≠ 1 := by
      intro h; apply hv; dsimp [u] at h; dsimp [p]; linear_combination h
    have hLupd : DirichletCharacter.LFunctionTrivChar₁ q u =
        (u - 1) * DirichletCharacter.LFunctionTrivChar q u := by
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne]
    have hkv : k v = (Complex.exp (v * (η : ℂ)) - Complex.exp (v * (ξ : ℂ))) * Complex.Gamma v := hke v hre h0
    change DirichletCharacter.LFunctionTrivChar₁ q u * mult v * k v = _
    rw [hLupd, hkv]
    change ((u - 1) * DirichletCharacter.LFunctionTrivChar q u * mult v *
      ((Complex.exp (v * (η : ℂ)) - Complex.exp (v * (ξ : ℂ))) * Complex.Gamma v)) =
      (v - p) * (DirichletCharacter.LFunctionTrivChar q u * mult v *
      ((Complex.exp (v * (η : ℂ)) - Complex.exp (v * (ξ : ℂ))) * Complex.Gamma v))
    have huv : u - 1 = v - p := by dsimp [u, p]; ring
    rw [huv]; ring
  have hp_gt : -1 < p.re := by rw [hpre]; linarith
  have hpne : p ≠ 0 := by dsimp [p]; exact neg_ne_zero.mpr hs0
  have hGU : ContinuousAt G p :=
    (hG.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp_gt)).continuousAt
  have hp0 : ∀ᶠ v in 𝓝[≠] p, v ≠ 0 := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hpne)
  have hres : residue F p = G p := by
    apply residue_eq_of_tendsto
    refine hGU.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hp0,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp_gt)]
      with v hv hv₀ hre
    exact hGmul v hv hv₀ hre
  have hGp : G p =
      (∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
        (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp ((-s) * (η : ℂ)) - Complex.exp ((-s) * (ξ : ℂ))) * Complex.Gamma (-s) := by
    have h1 : 1 + s + p = 1 := by dsimp [p]; ring
    have hL1 : DirichletCharacter.LFunctionTrivChar₁ q 1 =
        ∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹) := by simp [DirichletCharacter.LFunctionTrivChar₁]
    have hM1 : mult p = ∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2 := by
      change residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + p) = _
      rw [h1, residue_pair_multiplier_one D q]
    have hKp : k p = (Complex.exp (p * (η : ℂ)) - Complex.exp (p * (ξ : ℂ))) * Complex.Gamma p :=
      hke p hp_gt hpne
    change DirichletCharacter.LFunctionTrivChar₁ q (1 + s + p) * mult p * k p = _
    rw [h1, hL1, hM1, hKp]; dsimp [p]; ring
  let Fhat (v : ℂ) := G v / (v - p)
  have hbdr : Set.EqOn F Fhat (RectangleBorder z w) := by
    intro v hv
    have hvp : v ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hpRect (h ▸ hv)
    have hv₀ : v ≠ 0 := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds h0Rect (h ▸ hv)
    have hrectv : v ∈ Rectangle z w := rectangleBorder_subset_rectangle z w hv
    have hre : -1 < v.re := by
      have hx := (Complex.mem_reProdIm.mp hrectv).1
      rw [hzre, hwre, Set.uIcc_of_le hab] at hx
      exact ha.trans_le hx.1
    change F v = G v / (v - p)
    rw [hGmul v hvp hv₀ hre, mul_comm (v - p), mul_div_cancel_right₀ _ (sub_ne_zero.mpr hvp)]
  rw [RectangleIntegral'_congr hbdr, ← hGp]
  apply ResidueTheoremOnRectangleWithSimplePole hRe hIm hpRect
    ((Complex.differentiableOn_dslope hpRect).mpr (hG.mono hrect))
  intro v hv
  have hvp : v ≠ p := hv.2
  change G v / (v - p) - G p / (v - p) = dslope G p v
  rw [dslope_of_ne G hvp, slope_def_field, sub_div]

theorem principal_residue_multiplier_value_x9f3u
    {D : ℝ} (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 ≤ s.re) (hs1 : s.re < 1) (hs0 : s ≠ 0)
    (ξ η : ℝ) :
    let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)
    residue F (-s) =
      (∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
        (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp ((-s) * (η : ℂ)) - Complex.exp ((-s) * (ξ : ℂ))) * Complex.Gamma (-s) := by
  intro F
  let p := -s
  let mult (v : ℂ) := residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + v)
  obtain ⟨k, hk, hke⟩ := smoothing_difference_extension ξ η
  let G (v : ℂ) := DirichletCharacter.LFunctionTrivChar₁ q (1 + s + v) * mult v * k v
  have hG : DifferentiableOn ℂ G {v : ℂ | -1 < v.re} := by
    have hL : DifferentiableOn ℂ (fun v : ℂ => DirichletCharacter.LFunctionTrivChar₁ q (1 + s + v))
        {v : ℂ | -1 < v.re} :=
      ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).comp
        (by fun_prop : Differentiable ℂ (fun v : ℂ => 1 + s + v))).differentiableOn
    have hM : DifferentiableOn ℂ mult {v : ℂ | -1 < v.re} :=
      ((residue_pair_multiplier_differentiable D q q (1 : DirichletCharacter ℂ (q * q))).comp
        (by fun_prop : Differentiable ℂ (fun v : ℂ => 1 + s + v))).differentiableOn
    exact (hL.mul hM).mul hk
  have hGmul (v : ℂ) (hv : v ≠ p) (h0 : v ≠ 0) (hre : -1 < v.re) : G v = (v - p) * F v := by
    let u := 1 + s + v
    have hne : u ≠ 1 := by
      intro h; apply hv; dsimp [u] at h; dsimp [p]; linear_combination h
    have hLupd : DirichletCharacter.LFunctionTrivChar₁ q u =
        (u - 1) * DirichletCharacter.LFunctionTrivChar q u := by
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne]
    have hkv : k v = (Complex.exp (v * (η : ℂ)) - Complex.exp (v * (ξ : ℂ))) * Complex.Gamma v := hke v hre h0
    change DirichletCharacter.LFunctionTrivChar₁ q u * mult v * k v = _
    rw [hLupd, hkv]
    change ((u - 1) * DirichletCharacter.LFunctionTrivChar q u * mult v *
      ((Complex.exp (v * (η : ℂ)) - Complex.exp (v * (ξ : ℂ))) * Complex.Gamma v)) =
      (v - p) * (DirichletCharacter.LFunctionTrivChar q u * mult v *
      ((Complex.exp (v * (η : ℂ)) - Complex.exp (v * (ξ : ℂ))) * Complex.Gamma v))
    have huv : u - 1 = v - p := by dsimp [u, p]; ring
    rw [huv]; ring
  have hp_gt : -1 < p.re := by simp only [p, Complex.neg_re]; linarith
  have hpne : p ≠ 0 := by dsimp [p]; exact neg_ne_zero.mpr hs0
  have hGU : ContinuousAt G p :=
    (hG.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp_gt)).continuousAt
  have hp0 : ∀ᶠ v in 𝓝[≠] p, v ≠ 0 := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hpne)
  have hres : residue F p = G p := by
    apply residue_eq_of_tendsto
    refine hGU.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hp0,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp_gt)]
      with v hv hv₀ hre
    exact hGmul v hv hv₀ hre
  have hGp : G p =
      (∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
        (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp ((-s) * (η : ℂ)) - Complex.exp ((-s) * (ξ : ℂ))) * Complex.Gamma (-s) := by
    have h1 : 1 + s + p = 1 := by dsimp [p]; ring
    have hL1 : DirichletCharacter.LFunctionTrivChar₁ q 1 =
        ∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹) := by simp [DirichletCharacter.LFunctionTrivChar₁]
    have hM1 : mult p = ∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2 := by
      change residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + p) = _
      rw [h1, residue_pair_multiplier_one D q]
    have hKp : k p = (Complex.exp (p * (η : ℂ)) - Complex.exp (p * (ξ : ℂ))) * Complex.Gamma p :=
      hke p hp_gt hpne
    change DirichletCharacter.LFunctionTrivChar₁ q (1 + s + p) * mult p * k p = _
    rw [h1, hL1, hM1, hKp]; dsimp [p]; ring
  rw [show residue F (-s) = G p from hres, hGp]

theorem horizontal_exp_bound_x9f3u (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ H : ℝ in atTop,
      K * (1 + |H|) ^ 2 * Real.exp (-(Real.pi / 2) * |H|) ≤ B * (1 + H ^ 2)⁻¹ := by
  have hc : 0 < Real.pi / 2 := by positivity
  have hrpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (Real.pi / 2) hc
  have hlim : Filter.Tendsto (fun H : ℝ =>
      K * ((1 + |H|) ^ 2 * (1 + H ^ 2) * Real.exp (-(Real.pi / 2) * |H|))) atTop (𝓝 0) := by
    have hcomp : Filter.Tendsto (fun H : ℝ =>
        8 * K * (H ^ 4 * Real.exp (-(Real.pi / 2) * H))) atTop (𝓝 0) := by
      have h := hrpow.const_mul (8 * K)
      simpa [Real.rpow_natCast, mul_assoc] using h
    refine squeeze_zero' (Filter.Eventually.of_forall fun H => by
      have hH : 0 ≤ |H| := abs_nonneg H
      positivity) ?_ hcomp
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    rw [abs_of_nonneg (by linarith : 0 ≤ H)]
    have h1 : (1 + H) ^ 2 ≤ 4 * H ^ 2 := by nlinarith [sq_nonneg (H - 1)]
    have h2 : 1 + H ^ 2 ≤ 2 * H ^ 2 := by nlinarith [sq_nonneg (H - 1)]
    have hprod : (1 + H) ^ 2 * (1 + H ^ 2) ≤ 8 * H ^ 4 := by
      calc
        (1 + H) ^ 2 * (1 + H ^ 2) ≤ (4 * H ^ 2) * (2 * H ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 8 * H ^ 4 := by ring
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(Real.pi / 2) * H))
    have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ K)
    calc
      K * ((1 + H) ^ 2 * (1 + H ^ 2) * Real.exp (-(Real.pi / 2) * H))
          = K * ((1 + H) ^ 2 * (1 + H ^ 2) * Real.exp (-(Real.pi / 2) * H)) := rfl
      _ ≤ K * (8 * H ^ 4 * Real.exp (-(Real.pi / 2) * H)) := this
      _ = 8 * K * (H ^ 4 * Real.exp (-(Real.pi / 2) * H)) := by ring
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (gt_mem_nhds zero_lt_one)] with H hH hsmall
  have hH0 : 0 ≤ H := by linarith
  rw [abs_of_nonneg hH0]
  rw [abs_of_nonneg hH0] at hsmall
  have hpos : 0 < 1 + H ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hsmall' : K * (1 + H) ^ 2 * Real.exp (-(Real.pi / 2) * H) * (1 + H ^ 2) ≤ 1 := by
    nlinarith [le_of_lt hsmall]
  simpa only [mul_assoc] using hsmall'

theorem prime_product_two_le_x9f3u (q : ℕ) (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (2 : ℝ)) ≤ (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hstep : (∏ p ∈ q.primeFactors, (2 : ℝ)) ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
  exact hstep.trans hrad

theorem leaf_vertical_difference_x9f3u {f : ℂ → ℂ} {a b : ℝ} {R : ℂ}
    (ha : Integrable (fun v : ℝ => f ((a : ℂ) + v * I)))
    (hb : Integrable (fun v : ℝ => f ((b : ℂ) + v * I)))
    (hlower : Filter.Tendsto (fun H : ℝ => HIntegral f a b (-H)) Filter.atTop (𝓝 0))
    (hupper : Filter.Tendsto (fun H : ℝ => HIntegral f a b H) Filter.atTop (𝓝 0))
    (hrect : ∀ᶠ H : ℝ in Filter.atTop,
      RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) = R) :
    VerticalIntegral f b - VerticalIntegral f a = R := by
  have ha' : Filter.Tendsto (fun H : ℝ => VIntegral f a (-H) H) Filter.atTop
      (𝓝 (VerticalIntegral f a)) :=
    (intervalIntegral_tendsto_integral ha Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_smul I
  have hb' : Filter.Tendsto (fun H : ℝ => VIntegral f b (-H) H) Filter.atTop
      (𝓝 (VerticalIntegral f b)) :=
    (intervalIntegral_tendsto_integral hb Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_smul I
  have he (H : ℝ) : RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) =
      HIntegral f a b (-H) - HIntegral f a b H +
        VIntegral f b (-H) H - VIntegral f a (-H) H := by simp [RectangleIntegral]
  have hlim : Filter.Tendsto (fun H : ℝ => RectangleIntegral f ((a : ℂ) - I * H)
      ((b : ℂ) + I * H)) Filter.atTop (𝓝 (VerticalIntegral f b - VerticalIntegral f a)) := by
    simp only [he]
    simpa only [sub_self, zero_add] using ((hlower.sub hupper).add hb').sub ha'
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hrect))

theorem leaf_horizontal_decay_x9f3u {f : ℂ → ℂ} {a b B ε : ℝ} (hab : a ≤ b)
    (h : ∀ᶠ H : ℝ in Filter.atTop, ∀ x ∈ Set.Icc a b,
      ‖f ((x : ℂ) + (ε * H : ℝ) * I)‖ ≤ B * (1 + H ^ 2)⁻¹) :
    Filter.Tendsto (fun H : ℝ => HIntegral f a b (ε * H)) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ H : ℝ in Filter.atTop,
      ‖HIntegral f a b (ε * H)‖ ≤ (B * |b - a|) * (1 + H ^ 2)⁻¹ := by
    filter_upwards [h] with H hH
    unfold HIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * (1 + H ^ 2)⁻¹)
      (fun x hx => ?_)).trans_eq (by ring)
    rw [Set.uIoc_of_le hab] at hx
    exact hH x ⟨hx.1.le, hx.2⟩
  have ht : Filter.Tendsto (fun H : ℝ => (B * |b - a|) * (1 + H ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    have hinf : Filter.Tendsto (fun H : ℝ => 1 + H ^ 2) Filter.atTop Filter.atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hinf).const_mul (B * |b - a|)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hbound ht

set_option maxHeartbeats 1200000 in
theorem principal_vertical_shift_x9f3u
    {D : ℝ} (hD : 1 < D) (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 ≤ s.re)
    (hs02 : s.re ≤ 1 / 50) (hsne : s ≠ 0)
    (ξ η T0 : ℝ) (hξ0 : 0 ≤ ξ) (hξη : ξ ≤ η)
    (hT0 : 1 ≤ T0) (hsim : |s.im| ≤ 2 * T0) (hqT : (q : ℝ) * T0 ≤ D) :
    let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)
    VerticalIntegral' F 1 = VerticalIntegral' F (-(99 / 100)) + residue F (-s) := by
  intro F
  let a : ℝ := -(99 / 100)
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqD : (q : ℝ) ≤ D := by nlinarith [hq0, hT0, hqT]
  have hlogπ : 0 < Real.pi / 2 := by positivity
  obtain ⟨CL, hCL, hLshift⟩ := jutila_shifted_L_bound864 (1 / 100 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨Bhor, hBhor0, hBhor⟩ := horizontal_exp_bound_x9f3u
    (200 * ((D * (4 + T0) * D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|)) * Cγ))
    (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) (by positivity)))
  have hFcontLine (x : ℝ) (hxre : -1 < x) (hxne : 1 + s.re + x ≠ 1) (hx0 : x ≠ 0) :
      Continuous (fun u : ℝ => F ((x : ℂ) + (u : ℂ) * Complex.I)) := by
    let wl (u : ℝ) := (x : ℂ) + (u : ℂ) * Complex.I
    let zl (u : ℝ) := 1 + s + wl u
    have hwl : Continuous wl := by dsimp [wl]; fun_prop
    have hzl : Continuous zl := by dsimp [zl]; fun_prop
    have hLc : Continuous (fun u : ℝ => DirichletCharacter.LFunctionTrivChar q (zl u)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      have hne : zl u ≠ 1 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [zl, wl, Complex.add_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          Complex.ofReal_im] at hre
        have hre' : 1 + s.re + x = 1 := by simpa using hre
        exact hxne hre' 
      exact (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) (zl u)
        (Or.inl hne)).continuousAt.comp hzl.continuousAt
    have hMc : Continuous (fun u : ℝ =>
        residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (zl u)) :=
      (residue_pair_multiplier_differentiable D q q (1 : DirichletCharacter ℂ (q * q))).continuous.comp hzl
    have hGam : Continuous (fun u : ℝ => Complex.Gamma (wl u)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      exact (Complex.continuousAt_Gamma (wl u) (by
        intro n hn
        have hre := congrArg Complex.re hn
        simp only [wl, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_one, mul_zero, sub_zero, Complex.neg_re,
          Complex.natCast_re] at hre
        rcases Nat.eq_zero_or_pos n with hn0 | hnpos
        · subst hn0; simp at hre; exact hx0 hre
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
          linarith)).comp hwl.continuousAt
    have hEc : Continuous (fun u : ℝ =>
        Complex.exp (wl u * (η : ℂ)) - Complex.exp (wl u * (ξ : ℂ))) :=
      (Complex.continuous_exp.comp (hwl.mul continuous_const)).sub
        (Complex.continuous_exp.comp (hwl.mul continuous_const))
    change Continuous (fun u => DirichletCharacter.LFunctionTrivChar q (zl u) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (zl u) *
      ((Complex.exp (wl u * (η : ℂ)) - Complex.exp (wl u * (ξ : ℂ))) * Complex.Gamma (wl u)))
    exact (hLc.mul hMc).mul (hEc.mul hGam)
  have hboundRight (u : ℝ) :
      ‖F ((1 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (D * (4 + T0) * D ^ (1 / 25 : ℝ) * (Real.exp η + Real.exp ξ) * Cγ) *
          ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) := by
    let w := (1 : ℂ) + (u : ℂ) * Complex.I
    let z := 1 + s + w
    have hwre : w.re = 1 := by simp [w]
    have hzim : z.im = s.im + u := by simp [z, w]
    have hzre : z.re = 2 + s.re := by simp [z, w]; ring
    have hzre0 : 0 < z.re := by rw [hzre]; linarith
    have hzre2 : 2 ≤ z.re := by rw [hzre]; linarith
    have hzdist : 1 ≤ ‖z - 1‖ := by
      have h := Complex.re_le_norm (z - 1)
      rw [Complex.sub_re, Complex.one_re, hzre] at h
      linarith
    have hzne1 : z ≠ 1 := by
      intro h; have hre := congrArg Complex.re h; rw [hzre, Complex.one_re] at hre; linarith
    have hζ := norm_zeta_le_x9f3u hzre0 hzdist
    have hnormz : ‖z‖ ≤ 3 + (2 * T0 + |u|) := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [hzre, hzim, abs_of_nonneg (by linarith : 0 ≤ 2 + s.re)]
      linarith [abs_add_le s.im u, abs_nonneg u]
    have hζb : ‖riemannZeta z‖ ≤ (4 + T0) * (1 + |u|) := by
      have hdiv : ‖z‖ / z.re ≤ (3 + (2 * T0 + |u|)) / 2 :=
        div_le_div₀ (by positivity) hnormz (by norm_num) hzre2
      have hlin : 2 + (3 + (2 * T0 + |u|)) / 2 ≤ (4 + T0) * (1 + |u|) := by
        nlinarith [abs_nonneg u, hT0]
      linarith [hζ]
    have hprod : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ (q : ℝ) := by
      rw [norm_prod]
      calc
        _ ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp2
          have hpz : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
            rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
            rw [Complex.neg_re, hzre]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
        _ ≤ (q : ℝ) := prime_product_two_le_x9f3u q (Nat.pos_of_ne_zero (NeZero.ne q))
    have hLb : ‖DirichletCharacter.LFunctionTrivChar q z‖ ≤ D * (4 + T0) * (1 + |u|) := by
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hzne1, norm_mul]
      calc
        _ ≤ (q : ℝ) * ((4 + T0) * (1 + |u|)) := mul_le_mul hprod hζb (norm_nonneg _) hq0
        _ ≤ D * (4 + T0) * (1 + |u|) := by
          have : 0 ≤ (4 + T0) * (1 + |u|) := by positivity
          nlinarith [hqD, this]
    have hMb : ‖residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z‖ ≤ D ^ (1 / 25 : ℝ) := by
      apply residue_pair_multiplier_bound hD.le q q 1
      rw [hzre]; linarith
    have hEb : ‖Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))‖ ≤ Real.exp η + Real.exp ξ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp, Complex.norm_exp]
      have h1 : (w * (η : ℂ)).re ≤ η := by
        simp only [w, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im, mul_zero,
          add_zero, one_mul]
        nlinarith [abs_nonneg u]
      have h2 : (w * (ξ : ℂ)).re ≤ ξ := by
        simp only [w, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im, mul_zero,
          add_zero, one_mul]
        nlinarith [abs_nonneg u]
      exact add_le_add (Real.exp_le_exp.mpr h1) (Real.exp_le_exp.mpr h2)
    have hGb : ‖Complex.Gamma w‖ ≤ Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)) := by
      have h := detector_gamma_strip (z := w) (by rw [hwre]; norm_num) (by rw [hwre]; norm_num)
      have hwim : w.im = u := by simp [w]
      rw [hwim] at h
      calc ‖Complex.Gamma w‖ ≤
          (3 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)) := h
        _ ≤ Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Cγ]; gcongr; norm_num
    change ‖DirichletCharacter.LFunctionTrivChar q z *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ (D * (4 + T0) * (1 + |u|)) * D ^ (1 / 25 : ℝ) *
            ((Real.exp η + Real.exp ξ) * (Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)))) := by gcongr
      _ = (D * (4 + T0) * D ^ (1 / 25 : ℝ) * (Real.exp η + Real.exp ξ) * Cγ) *
            ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) := by ring
  have hRightInt : Integrable (fun u : ℝ => F ((1 : ℂ) + (u : ℂ) * Complex.I)) := by
    have hc : Continuous (fun u : ℝ => F ((1 : ℂ) + (u : ℂ) * Complex.I)) := hFcontLine 1 (by norm_num) (by linarith [hs]) (by norm_num)
    exact (detector_envelope_integrable.const_mul
      (D * (4 + T0) * D ^ (1 / 25 : ℝ) * (Real.exp η + Real.exp ξ) * Cγ)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall hboundRight)
  have hboundLeft (u : ℝ) :
      ‖F ((a : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (CL * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * (2 * Real.exp (a * ξ)) * (3 * Cγ)) *
          ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) := by
    let w := (a : ℂ) + (u : ℂ) * Complex.I
    let z := 1 + s + w
    have hwre : w.re = a := by simp [w]
    have hzim : z.im = s.im + u := by simp [z, w]
    have hzre : z.re = 1 / 100 + s.re := by simp [z, w, a]; ring
    have hσlo : 1 / 100 ≤ z.re := by rw [hzre]; linarith
    have hσhi : z.re ≤ 3 * (1 / 100) := by rw [hzre]; linarith
    have hqT0 : 0 ≤ (q : ℝ) * T0 := by positivity
    have hLb : ‖DirichletCharacter.LFunctionTrivChar q z‖ ≤ CL * D ^ (1 / 2 : ℝ) * (3 * (1 + |u|)) := by
      have h := hLshift q (1 : DirichletCharacter ℂ q) z.re s.im u T0 hσlo hσhi hT0 hsim
      have h1 : ((q : ℝ) * T0) ^ (1 / 2 : ℝ) ≤ D ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hqT0 hqT (by norm_num)
      have h2 : (|u| + 3) ^ (1 / 2 : ℝ) ≤ 3 * (1 + |u|) := by
        have hbase : |u| + 3 ≤ 9 * (1 + |u|) := by linarith [abs_nonneg u]
        calc
          (|u| + 3) ^ (1 / 2 : ℝ) ≤ (9 * (1 + |u|)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase (by norm_num)
          _ = (3 : ℝ) * (1 + |u|) ^ (1 / 2 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; norm_num
          _ ≤ 3 * (1 + |u|) := by
            have := Real.rpow_le_self_of_one_le (by linarith [abs_nonneg u] : (1 : ℝ) ≤ 1 + |u|)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)
            nlinarith
      have hz_eq : z = (z.re : ℂ) + ((s.im + u : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hzre, hzim]
      rw [hz_eq]
      calc
        _ ≤ CL * ((q : ℝ) * T0) ^ (1 / 2 : ℝ) * (|u| + 3) ^ (1 / 2 : ℝ) := h
        _ ≤ CL * D ^ (1 / 2 : ℝ) * (3 * (1 + |u|)) := by gcongr
    have hMb : ‖residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z‖ ≤ D ^ (1 / 25 : ℝ) := by
      apply residue_pair_multiplier_bound hD.le q q 1
      rw [hzre]; linarith
    have hEb : ‖Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))‖ ≤ 2 * Real.exp (a * ξ) := by
      have ha0 : a ≤ 0 := by dsimp [a]; norm_num
      refine (norm_sub_le _ _).trans ?_
      have hb (t : ℝ) (ht : ξ ≤ t) : ‖Complex.exp (w * (t : ℂ))‖ ≤ Real.exp (a * ξ) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hwre]
        exact mul_le_mul_of_nonpos_left ht ha0
      simpa only [two_mul] using add_le_add (hb η hξη) (hb ξ le_rfl)
    have hGb : ‖Complex.Gamma w‖ ≤ Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)) := by
      have h := detector_gamma_shift_bound (β := 199 / 200) (by norm_num) (by norm_num) u
      have hw : w = (((1 / 200 - (199 / 200 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp [w, hwre, a]; norm_num
        · simp [w]
      rw [hw]; exact h
    change ‖DirichletCharacter.LFunctionTrivChar q z *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ (CL * D ^ (1 / 2 : ℝ) * (3 * (1 + |u|))) * D ^ (1 / 25 : ℝ) *
            ((2 * Real.exp (a * ξ)) * (Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)))) := by gcongr
      _ = (CL * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * (2 * Real.exp (a * ξ)) * (3 * Cγ)) *
            ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) := by ring
  have hLeftInt : Integrable (fun u : ℝ => F ((a : ℂ) + (u : ℂ) * Complex.I)) := by
    have hc : Continuous (fun u : ℝ => F ((a : ℂ) + (u : ℂ) * Complex.I)) := hFcontLine a (by dsimp [a]; norm_num) (by dsimp [a]; linarith [hs, hs02]) (by dsimp [a]; norm_num)
    have hb := hboundLeft
    refine (detector_envelope_integrable.const_mul
      (CL * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * (2 * Real.exp (a * ξ)) * (3 * Cγ))).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with u
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hboundLeft u
  have hHorizPoint (y : ℝ) (hy : 1 + |s.im| ≤ |y|) (x : ℝ) (hx : x ∈ Set.Icc a 1) :
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (200 * ((D * (4 + T0) * D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|)) * Cγ)) *
          ((1 + |y|) ^ 2 * Real.exp (-(Real.pi / 2) * |y|)) := by
    let w := (x : ℂ) + (y : ℂ) * Complex.I
    let z := 1 + s + w
    have hxle1 : x ≤ 1 := hx.2
    have hxgt : -1 < x := lt_of_lt_of_le (by dsimp [a]; norm_num) hx.1
    have hwre : w.re = x := by simp [w]
    have hwim : w.im = y := by simp [w]
    have hzre : z.re = 1 + s.re + x := by simp [z, w]
    have hzim : z.im = s.im + y := by simp [z, w]
    have hzre0 : 0 < z.re := by rw [hzre]; linarith [hx.1, hs]
    have hdist : 1 ≤ ‖z - 1‖ := by
      have h := Complex.abs_im_le_norm (z - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero, hzim] at h
      have htri : |y| ≤ |s.im + y| + |s.im| := by
        have hh := abs_sub s.im (s.im + y)
        rw [show s.im - (s.im + y) = -y by ring, abs_neg] at hh
        simpa [add_comm] using hh
      linarith
    have hzne1 : z ≠ 1 := by
      intro h
      have hi := congrArg Complex.im h
      rw [Complex.one_im, hzim] at hi
      have hyneg : y = -s.im := by linarith
      rw [hyneg, abs_neg] at hy
      linarith
    have hζ := norm_zeta_le_x9f3u hzre0 hdist
    have hnormz : ‖z‖ ≤ (4 + 2 * T0) * |y| := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [hzre, hzim]
      have ha1 : |1 + s.re + x| ≤ 3 := by
        have hpos : 0 < 1 + s.re + x := by rw [← hzre]; exact hzre0
        rw [abs_of_pos hpos]; linarith [hs02, hxle1]
      have ha2 : |s.im + y| ≤ |y| + 2 * T0 := by linarith [abs_add_le s.im y, hsim]
      have hy1 : 1 ≤ |y| := by linarith [abs_nonneg s.im, hT0]
      have h1 : 3 + |y| ≤ 4 * |y| := by linarith [hy1]
      have h2 : 2 * T0 ≤ 2 * T0 * |y| := by nlinarith only [hT0, hy1]
      nlinarith only [ha1, ha2, h1, h2, hT0, abs_nonneg y]
    have hζb : ‖riemannZeta z‖ ≤ (2 + 100 * (4 + 2 * T0)) * |y| := by
      have hdiv : ‖z‖ / z.re ≤ ((4 + 2 * T0) * |y|) / (1 / 100) :=
        div_le_div₀ (by positivity) hnormz (by norm_num)
          (by
            rw [hzre]
            have hx' : -(99 / 100 : ℝ) ≤ x := by simpa [a] using hx.1
            linarith [hs, hx'])
      rw [show ((4 + 2 * T0) * |y|) / (1 / 100) = 100 * (4 + 2 * T0) * |y| by ring] at hdiv
      have hy1 : 1 ≤ |y| := by linarith [abs_nonneg s.im, hT0]
      linarith [hζ]
    have hprod : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ (q : ℝ) := by
      rw [norm_prod]
      calc
        _ ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp2
          have hpz : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
            rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
            rw [Complex.neg_re]
            have hx' : -(99 / 100 : ℝ) ≤ x := by simpa [a] using hx.1
            have hzre0' : 0 ≤ z.re := by rw [hzre]; linarith [hs, hx']
            exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
        _ ≤ (q : ℝ) := prime_product_two_le_x9f3u q (Nat.pos_of_ne_zero (NeZero.ne q))
    have hLb : ‖DirichletCharacter.LFunctionTrivChar q z‖ ≤ D * (2 + 100 * (4 + 2 * T0)) * |y| := by
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hzne1, norm_mul]
      calc
        _ ≤ (q : ℝ) * ((2 + 100 * (4 + 2 * T0)) * |y|) := mul_le_mul hprod hζb (norm_nonneg _) hq0
        _ ≤ D * (2 + 100 * (4 + 2 * T0)) * |y| := by
          have : 0 ≤ (2 + 100 * (4 + 2 * T0)) * |y| := by positivity
          nlinarith [hqD, this]
    have hMb : ‖residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z‖ ≤ D ^ (1 / 25 : ℝ) := by
      apply residue_pair_multiplier_bound hD.le q q 1
      rw [hzre]; linarith [hs, hx.1]
    have hEb : ‖Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))‖ ≤
        Real.exp |η| + Real.exp |ξ| := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp, Complex.norm_exp]
      have hb (t : ℝ) : (w * (t : ℂ)).re ≤ |t| := by
        simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hwre]
        have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hxgt], hxle1⟩
        calc x * t ≤ |x * t| := le_abs_self _
          _ = |x| * |t| := abs_mul x t
          _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hxabs (abs_nonneg t)
          _ = |t| := one_mul _
      exact add_le_add (Real.exp_le_exp.mpr (hb η)) (Real.exp_le_exp.mpr (hb ξ))
    have hGb : ‖Complex.Gamma w‖ ≤ Cγ * ((1 + |y|) * Real.exp (-(Real.pi / 2) * |y|)) := by
      have hy1 : 1 ≤ |y| := by linarith [abs_nonneg s.im, hT0]
      have h := detector_gamma_horizontal (z := w) (by rw [hwre]; exact hxgt)
        (by rw [hwre]; exact hxle1) (by rw [hwim]; exact hy1)
      rw [hwim] at h
      simpa only [Cγ] using h
    change ‖DirichletCharacter.LFunctionTrivChar q z *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    have hy1 : 1 ≤ |y| := by linarith [abs_nonneg s.im, hT0]
    calc
      _ ≤ (D * (2 + 100 * (4 + 2 * T0)) * |y|) * D ^ (1 / 25 : ℝ) *
            ((Real.exp |η| + Real.exp |ξ|) *
              (Cγ * ((1 + |y|) * Real.exp (-(Real.pi / 2) * |y|)))) := by gcongr
      _ ≤ (200 * ((D * (4 + T0) * D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|)) * Cγ)) *
            ((1 + |y|) ^ 2 * Real.exp (-(Real.pi / 2) * |y|)) := by
        have hcast : D * (2 + 100 * (4 + 2 * T0)) * |y| ≤
            200 * (D * (4 + T0)) * (1 + |y|) ^ 2 := by
          have hcoef : 2 + 100 * (4 + 2 * T0) ≤ 200 * (4 + T0) := by linarith [hT0]
          have hyy : |y| ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
          have h1 : (D * (2 + 100 * (4 + 2 * T0))) * |y| ≤
              (D * (200 * (4 + T0))) * |y| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg y)
            apply mul_le_mul_of_nonneg_left hcoef (by linarith)
          have h2 : (D * (200 * (4 + T0))) * |y| ≤
              (D * (200 * (4 + T0))) * (1 + |y|) ^ 2 := by
            apply mul_le_mul_of_nonneg_left hyy (by positivity)
          calc D * (2 + 100 * (4 + 2 * T0)) * |y|
              = (D * (2 + 100 * (4 + 2 * T0))) * |y| := by ring
            _ ≤ (D * (200 * (4 + T0))) * |y| := h1
            _ ≤ (D * (200 * (4 + T0))) * (1 + |y|) ^ 2 := h2
            _ = 200 * (D * (4 + T0)) * (1 + |y|) ^ 2 := by ring
        have hmult : 0 ≤ 200 * (D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|) *
            (Cγ * (1 + |y|) * Real.exp (-(Real.pi / 2) * |y|))) := by positivity
        calc
          (D * (2 + 100 * (4 + 2 * T0)) * |y|) * D ^ (1 / 25 : ℝ) *
              ((Real.exp |η| + Real.exp |ξ|) *
                (Cγ * ((1 + |y|) * Real.exp (-(Real.pi / 2) * |y|))))
              = (D * (2 + 100 * (4 + 2 * T0)) * |y|) *
                  (D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|) *
                    (Cγ * (1 + |y|) * Real.exp (-(Real.pi / 2) * |y|))) := by ring
          _ ≤ (200 * (D * (4 + T0) * (1 + |y|) ^ 2)) *
                  (D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|) *
                    (Cγ * Real.exp (-(Real.pi / 2) * |y|))) := by
            have hcast2 : D * (2 + 100 * (4 + 2 * T0)) * |y| * (1 + |y|) ≤
                200 * (D * (4 + T0) * (1 + |y|) ^ 2) := by
              have hcoef : 2 + 100 * (4 + 2 * T0) ≤ 200 * (4 + T0) := by linarith [hT0]
              have hyy : |y| * (1 + |y|) ≤ (1 + |y|) ^ 2 := by
                nlinarith [abs_nonneg y]
              have hD0 : 0 ≤ D * (200 * (4 + T0)) := by
                have : 0 ≤ 200 * (4 + T0) := by positivity
                positivity
              calc D * (2 + 100 * (4 + 2 * T0)) * |y| * (1 + |y|)
                  = (D * (2 + 100 * (4 + 2 * T0))) * (|y| * (1 + |y|)) := by ring
                _ ≤ (D * (200 * (4 + T0))) * (|y| * (1 + |y|)) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_left hcoef (by linarith)
                _ ≤ (D * (200 * (4 + T0))) * (1 + |y|) ^ 2 := by
                    apply mul_le_mul_of_nonneg_left hyy (by positivity)
                _ = 200 * (D * (4 + T0) * (1 + |y|) ^ 2) := by ring
            calc
              D * (2 + 100 * (4 + 2 * T0)) * |y| *
                  (D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|) *
                    (Cγ * (1 + |y|) * Real.exp (-(Real.pi / 2) * |y|)))
                  = (D * (2 + 100 * (4 + 2 * T0)) * |y| * (1 + |y|)) *
                      (D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|) *
                        (Cγ * Real.exp (-(Real.pi / 2) * |y|))) := by ring
              _ ≤ (200 * (D * (4 + T0) * (1 + |y|) ^ 2)) *
                      (D ^ (1 / 25 : ℝ) * (Real.exp |η| + Real.exp |ξ|) *
                        (Cγ * Real.exp (-(Real.pi / 2) * |y|))) :=
                mul_le_mul_of_nonneg_right hcast2 (by positivity)
          _ = _ := by ring
  have hHorizLower : Filter.Tendsto (fun H : ℝ => HIntegral F a 1 (-H)) Filter.atTop (𝓝 0) := by
    have hab1 : a ≤ 1 := by norm_num [a]
    have hH := leaf_horizontal_decay_x9f3u (f := F) (a := a) (b := 1) (B := Bhor) (ε := -1) hab1 ?_
    · simpa only [neg_one_mul] using hH
    filter_upwards [hBhor, eventually_ge_atTop (1 + |s.im|)] with H hHB hH
    intro x hx
    have hHp : 0 ≤ H := by linarith [abs_nonneg s.im]
    have hyabs : |(-1 : ℝ) * H| = H := by rw [abs_mul, abs_neg, abs_one, abs_of_nonneg hHp, one_mul]
    have hpt := hHorizPoint ((-1 : ℝ) * H) (by rw [hyabs]; exact hH) x hx
    rw [hyabs] at hpt
    exact le_trans hpt (by
      rw [← mul_assoc]
      simpa only [abs_of_nonneg hHp] using hHB)
  have hHorizUpper : Filter.Tendsto (fun H : ℝ => HIntegral F a 1 H) Filter.atTop (𝓝 0) := by
    have hab1 : a ≤ 1 := by norm_num [a]
    have hH := leaf_horizontal_decay_x9f3u (f := F) (a := a) (b := 1) (B := Bhor) (ε := 1) hab1 ?_
    · simpa only [one_mul] using hH
    filter_upwards [hBhor, eventually_ge_atTop (1 + |s.im|)] with H hHB hH
    intro x hx
    have hHp : 0 ≤ H := by linarith [abs_nonneg s.im]
    have hyabs : |(1 : ℝ) * H| = H := by rw [abs_mul, abs_one, abs_of_nonneg hHp, one_mul]
    have hpt := hHorizPoint ((1 : ℝ) * H) (by rw [hyabs]; exact hH) x hx
    rw [hyabs] at hpt
    exact le_trans hpt (by
      rw [← mul_assoc]
      simpa only [abs_of_nonneg hHp] using hHB)
  have hrect : ∀ᶠ H : ℝ in Filter.atTop,
      RectangleIntegral F ((a : ℂ) - I * H) ((1 : ℂ) + I * H) =
        (2 * (Real.pi : ℂ) * I) * residue F (-s) := by
    filter_upwards [eventually_gt_atTop |s.im|] with H hH
    have h := principal_rectangle_multiplier_x9f3u hD q s hs (by linarith) hsne ξ η a 1 H
      (by dsimp [a]; norm_num) (by dsimp [a]; linarith) (by norm_num) hH
    have hres := principal_residue_multiplier_value_x9f3u (D := D) q s hs (by linarith) hsne ξ η
    rw [← hres] at h
    have h' : (1 / (2 * (Real.pi : ℂ) * I)) * RectangleIntegral F ((a : ℂ) - I * H) ((1 : ℂ) + I * H) =
        residue F (-s) := by
      simpa only [F, RectangleIntegral', smul_eq_mul, Complex.ofReal_one, mul_comm, mul_left_comm, mul_assoc] using h
    have h2pi : 2 * (Real.pi : ℂ) * I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    calc
      RectangleIntegral F ((a : ℂ) - I * H) ((1 : ℂ) + I * H)
          = (2 * (Real.pi : ℂ) * I) * ((1 / (2 * (Real.pi : ℂ) * I)) *
                RectangleIntegral F ((a : ℂ) - I * H) ((1 : ℂ) + I * H)) := by field_simp
      _ = (2 * (Real.pi : ℂ) * I) * residue F (-s) := by rw [h']
  have hd : VerticalIntegral F 1 - VerticalIntegral F a = (2 * (Real.pi : ℂ) * I) * residue F (-s) :=
    leaf_vertical_difference_x9f3u hLeftInt hRightInt hHorizLower hHorizUpper hrect
  have hsub : VerticalIntegral' F 1 - VerticalIntegral' F a = residue F (-s) := by
    change (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F 1 -
      (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F a = residue F (-s)
    rw [← mul_sub, hd, ← mul_assoc, one_div_mul_cancel, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  change VerticalIntegral' F 1 - VerticalIntegral' F (-(99 / 100)) = residue F (-s) at hsub
  linear_combination hsub

theorem principal_right_line_term_integrable_x9f3u
    {D : ℝ} (hD : 1 < D) (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 ≤ s.re)
    (hs02 : s.re ≤ 1 / 50) (u T0 : ℝ)
    (hT0 : 1 ≤ T0) (hsim : |s.im| ≤ 2 * T0) (hqT : (q : ℝ) * T0 ≤ D) :
    let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
      (Complex.exp (w * (u : ℂ)) * Complex.Gamma w)
    Integrable (fun t : ℝ => F ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
  intro F
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqD : (q : ℝ) ≤ D := by nlinarith [hq0, hT0, hqT]
  let KR := D * (4 + T0) * D ^ (1 / 25 : ℝ) * Real.exp |u| * Cγ
  let wl (t : ℝ) := (1 : ℂ) + (t : ℂ) * Complex.I
  let zl (t : ℝ) := 1 + s + wl t
  have hcontL : Continuous (fun t : ℝ => DirichletCharacter.LFunctionTrivChar q (zl t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : zl t ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [zl, wl, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im] at hre
      linarith [hs]
    exact (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) (zl t)
      (Or.inl hne)).continuousAt.comp (by dsimp [zl, wl]; fun_prop)
  have hcontM : Continuous (fun t : ℝ =>
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (zl t)) :=
    (residue_pair_multiplier_differentiable D q q (1 : DirichletCharacter ℂ (q * q))).continuous.comp
      (by dsimp [zl, wl]; fun_prop)
  have hcontW : Continuous wl := by dsimp [wl]; fun_prop
  have hcontE : Continuous (fun t : ℝ => Complex.exp (wl t * (u : ℂ))) :=
    Complex.continuous_exp.comp (hcontW.mul continuous_const)
  have hcontG : Continuous (fun t : ℝ => Complex.Gamma (wl t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_Gamma (wl t) (by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [wl, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, Complex.ofReal_im, Complex.one_re,
        Complex.neg_re, Complex.natCast_re] at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)).comp hcontW.continuousAt
  have hc : Continuous (fun t : ℝ => F (wl t)) := by
    change Continuous (fun t => DirichletCharacter.LFunctionTrivChar q (zl t) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (zl t) *
      (Complex.exp (wl t * (u : ℂ)) * Complex.Gamma (wl t)))
    exact (hcontL.mul hcontM).mul (hcontE.mul hcontG)
  have hbound (t : ℝ) : ‖F (wl t)‖ ≤ KR * ((1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)) := by
    let w := wl t
    let z := zl t
    have hwre : w.re = 1 := by simp [w, wl]
    have hzim : z.im = s.im + t := by simp [z, zl, wl]
    have hzre : z.re = 2 + s.re := by simp [z, zl, wl]; ring
    have hzre0 : 0 < z.re := by rw [hzre]; linarith
    have hzre2 : 2 ≤ z.re := by rw [hzre]; linarith
    have hzdist : 1 ≤ ‖z - 1‖ := by
      have h := Complex.re_le_norm (z - 1)
      rw [Complex.sub_re, Complex.one_re, hzre] at h
      linarith
    have hzne1 : z ≠ 1 := by
      intro h; have hre := congrArg Complex.re h; rw [hzre, Complex.one_re] at hre; linarith
    have hζ := norm_zeta_le_x9f3u hzre0 hzdist
    have hnormz : ‖z‖ ≤ 3 + (2 * T0 + |t|) := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [hzre, hzim, abs_of_nonneg (by linarith : 0 ≤ 2 + s.re)]
      linarith [abs_add_le s.im t, abs_nonneg t]
    have hζb : ‖riemannZeta z‖ ≤ (4 + T0) * (1 + |t|) := by
      have hdiv : ‖z‖ / z.re ≤ (3 + (2 * T0 + |t|)) / 2 :=
        div_le_div₀ (by positivity) hnormz (by norm_num) hzre2
      have hlin : 2 + (3 + (2 * T0 + |t|)) / 2 ≤ (4 + T0) * (1 + |t|) := by
        nlinarith [abs_nonneg t, hT0]
      linarith [hζ]
    have hprod : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ (q : ℝ) := by
      rw [norm_prod]
      calc
        _ ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp2
          have hpz : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
            rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
            rw [Complex.neg_re, hzre]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one]; linarith
            _ = 2 := by norm_num
        _ ≤ (q : ℝ) := prime_product_two_le_x9f3u q (Nat.pos_of_ne_zero (NeZero.ne q))
    have hLb : ‖DirichletCharacter.LFunctionTrivChar q z‖ ≤ D * (4 + T0) * (1 + |t|) := by
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hzne1, norm_mul]
      calc
        _ ≤ (q : ℝ) * ((4 + T0) * (1 + |t|)) := mul_le_mul hprod hζb (norm_nonneg _) hq0
        _ ≤ D * (4 + T0) * (1 + |t|) := by
          have : 0 ≤ (4 + T0) * (1 + |t|) := by positivity
          nlinarith [hqD, this]
    have hMb : ‖residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z‖ ≤ D ^ (1 / 25 : ℝ) := by
      apply residue_pair_multiplier_bound hD.le q q 1
      rw [hzre]; linarith
    have hEb : ‖Complex.exp (w * (u : ℂ))‖ ≤ Real.exp |u| := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [w, wl, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im, mul_zero,
        add_zero, one_mul]
      simpa only [Complex.I_im, mul_one, sub_zero, one_mul, add_zero] using le_abs_self u
    have hGb : ‖Complex.Gamma w‖ ≤ Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
      have h := detector_gamma_strip (z := w) (by rw [hwre]; norm_num) (by rw [hwre]; norm_num)
      have hwim : w.im = t := by simp [w, wl]
      rw [hwim] at h
      calc ‖Complex.Gamma w‖ ≤
          (3 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)) * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := h
        _ ≤ Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Cγ]; gcongr; norm_num
    change ‖DirichletCharacter.LFunctionTrivChar q z *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z *
      (Complex.exp (w * (u : ℂ)) * Complex.Gamma w)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ (D * (4 + T0) * (1 + |t|)) * D ^ (1 / 25 : ℝ) *
            (Real.exp |u| * (Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|)))) := by gcongr
      _ = KR * ((1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)) := by dsimp [KR]; ring
  exact (detector_envelope_integrable.const_mul KR).mono' hc.aestronglyMeasurable
    (Eventually.of_forall hbound)

theorem principal_left_line_bound_x9f3u :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℝ} (hD : 1 < D) (q : ℕ) [NeZero q] (s : ℂ)
      (hs : 0 ≤ s.re) (hs02 : s.re ≤ 1 / 50) (ξ η T0 : ℝ)
      (hξ0 : 0 ≤ ξ) (hξη : ξ ≤ η) (hT0 : 1 ≤ T0)
      (hsim : |s.im| ≤ 2 * T0) (hqT : (q : ℝ) * T0 ≤ D),
      let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
        residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
        ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)
      Integrable (fun u : ℝ => F ((-(99 / 100) : ℝ) + (u : ℂ) * Complex.I)) ∧
        ‖∫ u : ℝ, F ((-(99 / 100) : ℝ) + (u : ℂ) * Complex.I)‖ ≤
          C * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ) := by
  obtain ⟨CL, hCL, hLshift⟩ := jutila_shifted_L_bound864 (1 / 100 : ℝ) (by norm_num) (by norm_num)
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let Ienv := ∫ u : ℝ, (1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)
  have hIenv0 : 0 ≤ Ienv := integral_nonneg fun u => by positivity
  refine ⟨(CL * 6 * Cγ * (Ienv + 1)), by positivity, ?_⟩
  intro D hD q _ s hs hs02 ξ η T0 hξ0 hξη hT0 hsim hqT
  let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
    residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
    ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)
  let a : ℝ := -(99 / 100)
  let wl (u : ℝ) := (a : ℂ) + (u : ℂ) * Complex.I
  let zl (u : ℝ) := 1 + s + wl u
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hcontL : Continuous (fun u : ℝ => DirichletCharacter.LFunctionTrivChar q (zl u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hne : zl u ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [zl, wl, Complex.add_re, Complex.one_re, Complex.ofReal_re, a,
        Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im] at hre
      linarith [hs, hs02]
    exact (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) (zl u)
      (Or.inl hne)).continuousAt.comp (by dsimp [zl, wl]; fun_prop)
  have hcontM : Continuous (fun u : ℝ =>
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (zl u)) :=
    (residue_pair_multiplier_differentiable D q q (1 : DirichletCharacter ℂ (q * q))).continuous.comp
      (by dsimp [zl, wl]; fun_prop)
  have hcontW : Continuous wl := by dsimp [wl]; fun_prop
  have hcontE : Continuous (fun u : ℝ =>
      Complex.exp (wl u * (η : ℂ)) - Complex.exp (wl u * (ξ : ℂ))) :=
    (Complex.continuous_exp.comp (hcontW.mul continuous_const)).sub
      (Complex.continuous_exp.comp (hcontW.mul continuous_const))
  have hcontG : Continuous (fun u : ℝ => Complex.Gamma (wl u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (Complex.continuousAt_Gamma (wl u) (by
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [wl, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, a, Complex.ofReal_im, Complex.neg_re,
        Complex.natCast_re] at hre
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0; norm_num at hre
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
        linarith)).comp hcontW.continuousAt
  have hc : Continuous (fun u : ℝ => F (wl u)) := by
    change Continuous (fun u => DirichletCharacter.LFunctionTrivChar q (zl u) *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (zl u) *
      ((Complex.exp (wl u * (η : ℂ)) - Complex.exp (wl u * (ξ : ℂ))) * Complex.Gamma (wl u)))
    exact (hcontL.mul hcontM).mul (hcontE.mul hcontG)
  let Kb := CL * 6 * Cγ * Real.exp (a * ξ) * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ)
  have hKb0 : 0 ≤ Kb := by dsimp [Kb]; positivity
  have hbound (u : ℝ) :
      ‖F (wl u)‖ ≤ Kb * ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) := by
    let w := wl u
    let z := zl u
    have hwre : w.re = a := by simp [w, wl]
    have hzim : z.im = s.im + u := by simp [z, zl, wl]
    have hzre : z.re = 1 / 100 + s.re := by simp [z, zl, wl, a]; ring
    have hσlo : 1 / 100 ≤ z.re := by rw [hzre]; linarith
    have hσhi : z.re ≤ 3 * (1 / 100) := by rw [hzre]; linarith
    have hqT0 : 0 ≤ (q : ℝ) * T0 := by positivity
    have hLb : ‖DirichletCharacter.LFunctionTrivChar q z‖ ≤ CL * D ^ (1 / 2 : ℝ) * (3 * (1 + |u|)) := by
      have h := hLshift q (1 : DirichletCharacter ℂ q) z.re s.im u T0 hσlo hσhi hT0 hsim
      have h1 : ((q : ℝ) * T0) ^ (1 / 2 : ℝ) ≤ D ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hqT0 hqT (by norm_num)
      have h2 : (|u| + 3) ^ (1 / 2 : ℝ) ≤ 3 * (1 + |u|) := by
        have hbase : |u| + 3 ≤ 9 * (1 + |u|) := by linarith [abs_nonneg u]
        calc
          (|u| + 3) ^ (1 / 2 : ℝ) ≤ (9 * (1 + |u|)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase (by norm_num)
          _ = (3 : ℝ) * (1 + |u|) ^ (1 / 2 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; norm_num
          _ ≤ 3 * (1 + |u|) := by
            have := Real.rpow_le_self_of_one_le (by linarith [abs_nonneg u] : (1 : ℝ) ≤ 1 + |u|)
              (by norm_num : (1 / 2 : ℝ) ≤ 1)
            nlinarith
      have hz_eq : z = (z.re : ℂ) + ((s.im + u : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hzre, hzim]
      rw [hz_eq]
      calc
        _ ≤ CL * ((q : ℝ) * T0) ^ (1 / 2 : ℝ) * (|u| + 3) ^ (1 / 2 : ℝ) := h
        _ ≤ CL * D ^ (1 / 2 : ℝ) * (3 * (1 + |u|)) := by gcongr
    have hMb : ‖residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z‖ ≤ D ^ (1 / 25 : ℝ) := by
      apply residue_pair_multiplier_bound hD.le q q 1
      rw [hzre]; linarith
    have hEb : ‖Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))‖ ≤ 2 * Real.exp (a * ξ) := by
      have ha0 : a ≤ 0 := by dsimp [a]; norm_num
      refine (norm_sub_le _ _).trans ?_
      have hb (t : ℝ) (ht : ξ ≤ t) : ‖Complex.exp (w * (t : ℂ))‖ ≤ Real.exp (a * ξ) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        simp only [w, wl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hwre]
        exact mul_le_mul_of_nonpos_left ht ha0
      simpa only [two_mul] using add_le_add (hb η hξη) (hb ξ le_rfl)
    have hGb : ‖Complex.Gamma w‖ ≤ Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)) := by
      have h := detector_gamma_shift_bound (β := 199 / 200) (by norm_num) (by norm_num) u
      have hw : w = (((1 / 200 - (199 / 200 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp [w, wl, hwre, a]; norm_num
        · simp [w, wl]
      rw [hw]; exact h
    change ‖DirichletCharacter.LFunctionTrivChar q z *
      residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) z *
      ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ (CL * D ^ (1 / 2 : ℝ) * (3 * (1 + |u|))) * D ^ (1 / 25 : ℝ) *
            ((2 * Real.exp (a * ξ)) * (Cγ * ((1 + |u|) * Real.exp (-(Real.pi / 2) * |u|)))) := by gcongr
      _ = Kb * ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) := by dsimp [Kb]; ring
  have hint : Integrable (fun u : ℝ => F (wl u)) :=
    (detector_envelope_integrable.const_mul Kb).mono' hc.aestronglyMeasurable (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  calc
    ‖∫ u : ℝ, F ((-(99 / 100) : ℝ) + (u : ℂ) * Complex.I)‖ = ‖∫ u : ℝ, F (wl u)‖ := rfl
    _ ≤ ∫ u : ℝ, Kb * ((1 + |u|) ^ 2 * Real.exp (-(Real.pi / 2) * |u|)) :=
        norm_integral_le_of_norm_le (detector_envelope_integrable.const_mul Kb) (Eventually.of_forall hbound)
    _ = Kb * Ienv := by rw [integral_const_mul]
    _ = (CL * 6 * Cγ * Ienv) * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ) := by
        dsimp [Kb, a]; ring
    _ ≤ (CL * 6 * Cγ * (Ienv + 1)) * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ) := by
        have hx0 : 0 ≤ D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ) := by positivity
        have hCγ0 : 0 ≤ Cγ := by dsimp [Cγ]; positivity
        have hle : CL * 6 * Cγ * Ienv ≤ CL * 6 * Cγ * (Ienv + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith : Ienv ≤ Ienv + 1)
          positivity
        have := mul_le_mul_of_nonneg_right hle hx0
        calc
          (CL * 6 * Cγ * Ienv) * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ)
              = (CL * 6 * Cγ * Ienv) * (D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ)) := by ring
          _ ≤ (CL * 6 * Cγ * (Ienv + 1)) * (D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ)) := this
          _ = _ := by ring

theorem principal_smoothed_series_bound_x9f3u :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] {D : ℝ} (hD : 1 < D) (s : ℂ) (hs : 0 ≤ s.re)
      (hs02 : s.re ≤ 1 / 50) (hsimne : s.im ≠ 0) (ξ η T0 : ℝ)
      (hξ0 : 0 ≤ ξ) (hξη : ξ ≤ η) (hT0 : 1 ≤ T0)
      (hsim : |s.im| ≤ 2 * T0) (hqT : (q : ℝ) * T0 ≤ D),
      let S : ℂ := ∑' n : ℕ,
        (Density637.pseudo D q n : ℂ) ^ 2 *
          (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
          (n : ℂ) ^ (-(1 + s)) *
          ((Real.exp (-(n : ℝ) / Real.exp η) - Real.exp (-(n : ℝ) / Real.exp ξ) : ℝ) : ℂ)
      let P : ℂ :=
        (∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
          (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
          (Complex.exp ((-s) * (η : ℂ)) - Complex.exp ((-s) * (ξ : ℂ))) * Complex.Gamma (-s)
      ‖S - P‖ ≤ C * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ) := by
  obtain ⟨CLB, hCLB, hLB⟩ := principal_left_line_bound_x9f3u
  refine ⟨CLB / (2 * Real.pi), by positivity, ?_⟩
  intro q _ D hD s hs hs02 hsimne ξ η T0 hξ0 hξη hT0 hsimT hqT
  dsimp only
  let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
    residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + w) *
    ((Complex.exp (w * (η : ℂ)) - Complex.exp (w * (ξ : ℂ))) * Complex.Gamma w)
  let wl (t : ℝ) := (1 : ℂ) + (t : ℂ) * Complex.I
  let ρ : ℂ := 1 + s
  have hρre : 0 < ρ.re := by simp [ρ, Complex.add_re, Complex.one_re]; linarith
  let R := D ^ (1 / 100 : ℝ)
  have hR : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  let A (n : ℕ) := (Density637.pseudo D q n : ℂ) ^ 2 *
    (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) * (n : ℂ) ^ (-ρ)
  have hA (n : ℕ) : ‖A n‖ ≤ R ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hρ0 : -ρ ≠ 0 := neg_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp [ρ] at this; linarith [hs])
      simp only [A, Nat.cast_zero, Complex.zero_cpow hρ0, mul_zero, norm_zero]; exact sq_nonneg _
    · rw [show A n = _ from rfl, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
      have hp := jutila_pseudo_abs837 (by linarith [hD] : 0 ≤ D) q n
      have hχ := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q))
      have hpow : (n : ℝ) ^ (-ρ.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Nat.succ_le_of_lt hn)) (by simp [ρ]; linarith [hs])
      have hp' : |Density637.pseudo D q n| ≤ R := by simpa [R] using hp
      have hsq : |Density637.pseudo D q n| ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hp' 2
      rw [pow_two]
      calc
        _ ≤ (R * R) * 1 * 1 := by gcongr
        _ = R ^ 2 := by ring
  have hsummable (u : ℝ) : Summable (fun n : ℕ => A n * (Real.exp (-(n : ℝ) / Real.exp u) : ℂ)) := by
    have hx : |Real.exp (-1 / Real.exp u)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
    refine ((summable_geometric_of_abs_lt_one hx).mul_left (R ^ 2)).of_norm_bounded fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul,
      show -(n : ℝ) / Real.exp u = n * (-1 / Real.exp u) by ring]
    exact mul_le_mul_of_nonneg_right (hA n) (Real.exp_nonneg _)
  have hp (u : ℝ) (z : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ z = Complex.exp (z * u) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
  have hline (u : ℝ) :
      (∑' n, A n * (Real.exp (-(n : ℝ) / Real.exp u) : ℂ)) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
          DirichletCharacter.LFunctionTrivChar q (1 + s + wl t) *
            residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + wl t) *
            Complex.Gamma (wl t) * Complex.exp (wl t * (u : ℂ)) := by
    have h := (residue_mellin_right_line (1 : DirichletCharacter ℂ (q * q)) hD.le
      (Real.exp_pos u) q q hρre).symm
    have hterm (t : ℝ) :
        (1 : DirichletCharacter ℂ (q * q)).LFunction (ρ + wl t) *
          residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (ρ + wl t) *
          Complex.Gamma (wl t) * ((Real.exp u : ℝ) : ℂ) ^ wl t =
        DirichletCharacter.LFunctionTrivChar q (1 + s + wl t) *
          residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (1 + s + wl t) *
          Complex.Gamma (wl t) * Complex.exp (wl t * (u : ℂ)) := by
      have harg : ρ + wl t ≠ 1 := by
        intro hh; have hre := congrArg Complex.re hh
        simp only [ρ, wl, Complex.add_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im] at hre
        linarith [hs]
      have hL : (1 : DirichletCharacter ℂ (q * q)).LFunction (ρ + wl t) =
          DirichletCharacter.LFunctionTrivChar q (1 + s + wl t) := by
        change DirichletCharacter.LFunctionTrivChar (q * q) (ρ + wl t) =
          DirichletCharacter.LFunctionTrivChar q (1 + s + wl t)
        rw [show ρ + wl t = 1 + s + wl t by dsimp [ρ],
          LFunctionTrivChar_mul_self_x9f3u q harg]
      rw [hL, hp u (wl t)]
    calc
      (∑' n, A n * (Real.exp (-(n : ℝ) / Real.exp u) : ℂ))
          = ∑' n, (Density637.pseudo D q n : ℂ) * (Density637.pseudo D q n : ℂ) *
              (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
              (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Real.exp u) : ℂ) := by
            apply tsum_congr; intro n
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · have hρ0 : -ρ ≠ 0 := neg_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp [ρ] at this; linarith [hs])
              simp [A, Complex.zero_cpow hρ0]
            · dsimp [A]; ring
      _ = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
            (1 : DirichletCharacter ℂ (q * q)).LFunction (ρ + wl t) *
            residuePairMultiplier D q q (1 : DirichletCharacter ℂ (q * q)) (ρ + wl t) *
            Complex.Gamma (wl t) * ((Real.exp u : ℝ) : ℂ) ^ wl t := h
      _ = _ := by rw [← integral_congr_ae (Filter.Eventually.of_forall fun t => hterm t)]
  have hS_eq : (∑' n : ℕ,
        (Density637.pseudo D q n : ℂ) ^ 2 *
          (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
          (n : ℂ) ^ (-(1 + s)) *
          ((Real.exp (-(n : ℝ) / Real.exp η) - Real.exp (-(n : ℝ) / Real.exp ξ) : ℝ) : ℂ)) =
      VerticalIntegral' F 1 := by
    have hident (n : ℕ) :
        (Density637.pseudo D q n : ℂ) ^ 2 *
          (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
          (n : ℂ) ^ (-(1 + s)) *
          ((Real.exp (-(n : ℝ) / Real.exp η) - Real.exp (-(n : ℝ) / Real.exp ξ) : ℝ) : ℂ) =
        A n * (Real.exp (-(n : ℝ) / Real.exp η) : ℂ) -
          A n * (Real.exp (-(n : ℝ) / Real.exp ξ) : ℂ) := by
      dsimp [A, ρ]; push_cast; ring
    rw [tsum_congr hident, (hsummable η).tsum_sub (hsummable ξ), hline η, hline ξ,
      ← mul_sub, ← integral_sub]
    · have hVert : VerticalIntegral' F 1 =
          (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, F (wl t) := by
        change (1 / (2 * (Real.pi : ℂ) * I)) • (I • ∫ t : ℝ, F ((1 : ℂ) + (t : ℂ) * Complex.I)) = _
        rw [smul_smul]
        have hcoef : (1 / (2 * (Real.pi : ℂ) * I)) * I = (1 / (2 * Real.pi : ℂ)) := by
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp [Complex.I_ne_zero]
        rw [hcoef]; simp only [smul_eq_mul, wl]
      rw [hVert]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      dsimp [F, wl]; ring
    · simpa only [wl, mul_comm, mul_left_comm, mul_assoc] using
        principal_right_line_term_integrable_x9f3u hD q s hs hs02 η T0 hT0 hsimT hqT
    · simpa only [wl, mul_comm, mul_left_comm, mul_assoc] using
        principal_right_line_term_integrable_x9f3u hD q s hs hs02 ξ T0 hT0 hsimT hqT
  have hsne : s ≠ 0 := by intro h; exact hsimne (by simp [h])
  have hshift := principal_vertical_shift_x9f3u hD q s hs hs02 hsne ξ η T0 hξ0 hξη hT0 hsimT hqT
  have hresval := principal_residue_multiplier_value_x9f3u (D := D) q s hs (by linarith) hsne ξ η
  have hVs : VerticalIntegral' F 1 -
      ((∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
        (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp ((-s) * (η : ℂ)) - Complex.exp ((-s) * (ξ : ℂ))) * Complex.Gamma (-s)) =
      VerticalIntegral' F (-(99 / 100)) := by
    rw [hshift, hresval]; ring
  rw [hS_eq, hVs]
  have hVertA : VerticalIntegral' F (-(99 / 100)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ u : ℝ, F ((-(99 / 100) : ℝ) + (u : ℂ) * Complex.I) := by
    change (1 / (2 * (Real.pi : ℂ) * I)) • (I • ∫ u : ℝ, F ((-(99 / 100) : ℝ) + (u : ℂ) * Complex.I)) = _
    rw [smul_smul]
    have hcoef : (1 / (2 * (Real.pi : ℂ) * I)) * I = (1 / (2 * Real.pi : ℂ)) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero]
    rw [hcoef]; simp only [smul_eq_mul]
  rw [hVertA]
  have hnormcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_div, norm_one, h2pi]
  rw [norm_mul, hnormcoef]
  have hb := hLB hD q s hs hs02 ξ η T0 hξ0 hξη hT0 hsimT hqT
  calc
    (1 / (2 * Real.pi)) * ‖∫ u : ℝ, F ((-(99 / 100) : ℝ) + (u : ℂ) * Complex.I)‖
        ≤ (1 / (2 * Real.pi)) * (CLB * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ)) :=
          mul_le_mul_of_nonneg_left hb.2 (by positivity)
    _ = (CLB / (2 * Real.pi)) * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξ) := by ring

theorem principal_series_continuousOn_x9f3u
    {D : ℝ} (hD : 1 < D) (q : ℕ) [NeZero q] (s : ℂ) (hs : 0 ≤ s.re)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun u : ℝ => ∑' n : ℕ,
      (Density637.pseudo D q n : ℂ) ^ 2 *
        (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
        (n : ℂ) ^ (-(1 + s)) *
        ((Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
          Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) : ℝ) : ℂ)) (Set.Icc 0 1) := by
  let R := D ^ (1 / 100 : ℝ)
  have hR0 : 0 ≤ R := Real.rpow_nonneg (by linarith) _
  have hb0 : 0 ≤ b := ha.trans hab
  let Btop := b + b / 100
  have hBt0 : 0 ≤ Btop := by dsimp [Btop]; positivity
  let d := Real.exp (-(1 / Real.exp Btop))
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact neg_lt_zero.mpr (one_div_pos.mpr (Real.exp_pos _))
  have hseries : Summable fun n : ℕ => R ^ 2 * d ^ n :=
    (summable_geometric_of_lt_one hd0.le hd1).mul_left (R ^ 2)
  let g (n : ℕ) (u : ℝ) : ℂ :=
    (Density637.pseudo D q n : ℂ) ^ 2 *
      (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
      (n : ℂ) ^ (-(1 + s)) *
      ((Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
        Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) : ℝ) : ℂ)
  have hηc : Continuous (fun u : ℝ => Real.exp (b + u * b / 100)) :=
    Real.continuous_exp.comp (by fun_prop)
  have hξc : Continuous (fun u : ℝ => Real.exp (a - u * a / 100)) :=
    Real.continuous_exp.comp (by fun_prop)
  have hcont (n : ℕ) : Continuous (g n) := by
    dsimp [g]
    apply Continuous.mul continuous_const
    apply Complex.continuous_ofReal.comp
    apply Continuous.sub
    · exact Real.continuous_exp.comp (Continuous.div continuous_const hηc fun u => (Real.exp_pos _).ne')
    · exact Real.continuous_exp.comp (Continuous.div continuous_const hξc fun u => (Real.exp_pos _).ne')
  have hdom (n : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖g n u‖ ≤ R ^ 2 * d ^ n := by
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hξη : a - u * a / 100 ≤ b + u * b / 100 := by
      have h1 : a - u * a / 100 ≤ a := by
        have : 0 ≤ u * a / 100 := div_nonneg (mul_nonneg hu0 ha) (by norm_num); linarith
      have h2 : a ≤ b + u * b / 100 := by
        have : 0 ≤ u * b / 100 := div_nonneg (mul_nonneg hu0 hb0) (by norm_num); linarith
      linarith
    have hηle : b + u * b / 100 ≤ Btop := by
      dsimp [Btop]
      have : u * b / 100 ≤ b / 100 := div_le_div_of_nonneg_right (by nlinarith [hu1, hb0]) (by norm_num)
      linarith
    have hdiff_nonneg :
        0 ≤ Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
          Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) := by
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos _)
        (Real.exp_le_exp.mpr hξη)
      simpa only [neg_div] using neg_le_neg hdiv
    have hwin : Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
          Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) ≤ d ^ n := by
      have hexp : Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) ≤ d ^ n := by
        dsimp [d]
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [show (n : ℝ) * (-(1 / Real.exp Btop)) = -(n : ℝ) / Real.exp Btop by ring]
        have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos _)
          (Real.exp_le_exp.mpr hηle)
        simpa only [neg_div] using neg_le_neg hdiv
      linarith [Real.exp_nonneg (-(n : ℝ) / Real.exp (a - u * a / 100))]
    have hnormwin : ‖((Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
          Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) : ℝ) : ℂ)‖ ≤ d ^ n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nonneg]; exact hwin
    rw [show g n u = _ from rfl, norm_mul, norm_mul, norm_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hs0 : -(1 + s) ≠ 0 := by
        intro h; have hre := congrArg Complex.re h
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        linarith [hs]
      simp [Complex.zero_cpow hs0]; positivity
    · have hχ := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q))
      have hpow : ‖(n : ℂ) ^ (-(1 + s))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
        apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Nat.succ_le_of_lt hn))
        simp; linarith [hs]
      have hp := jutila_pseudo_abs837 (by linarith [hD] : 0 ≤ D) q n
      have hp' : |Density637.pseudo D q n| ≤ R := by simpa [R] using hp
      have hsq : ‖(Density637.pseudo D q n : ℂ) ^ 2‖ ≤ R ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hp' 2
      calc
        ‖(Density637.pseudo D q n : ℂ) ^ 2‖ *
            ‖(1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q))‖ *
            ‖(n : ℂ) ^ (-(1 + s))‖ *
            ‖((Real.exp (-(n : ℝ) / Real.exp (b + u * b / 100)) -
              Real.exp (-(n : ℝ) / Real.exp (a - u * a / 100)) : ℝ) : ℂ)‖
          ≤ (R ^ 2 * 1) * 1 * d ^ n := by gcongr
        _ = R ^ 2 * d ^ n := by ring
  exact continuousOn_tsum (fun n => (hcont n).continuousOn) hseries hdom

theorem principal_residue_arithmetic_x9f3u
    (D R : ℝ) (hD : 4 ≤ D) (hR : R ≤ D)
    (q : ℕ) (hq : 1 ≤ q) (hqD : (q : ℝ) ≤ D) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r ≤ ⌊R⌋₊ ∧ Squarefree r ∧ Nat.Coprime r q) :
    ((q : ℝ) / Nat.totient q) ^ 2 * ((Nat.totient q : ℝ) / q) *
      (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) ≤ 2 * Real.exp 2 * Real.log D := by
  classical
  have hφpos : 0 < (Nat.totient q : ℝ) / q := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hPa : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    positivity
  have hqφpos : 0 < (q : ℝ) / Nat.totient q := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hPa : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    positivity
  have hA : ((q : ℝ) / Nat.totient q) * ((Nat.totient q : ℝ) / q) = 1 := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hφ0 : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
    field_simp
  have hsum : (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) ≤
      2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D := by
    have hsumS : (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) ≤ ∑ r ∈ S, 1 / (r : ℝ) := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hrR, hrsq, hcop⟩ := hS r hr
      have hrpos : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hrsq.ne_zero
      calc
        (r.totient : ℝ) / (r : ℝ) ^ 2 ≤ (r : ℝ) / (r : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le r) (sq_nonneg _)
        _ = 1 / (r : ℝ) := by field_simp
    have hsubset : (∑ r ∈ S, 1 / (r : ℝ)) ≤
        ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun n => Nat.Coprime n q), 1 / (r : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro r hr
      obtain ⟨hrR, hrsq, hcop⟩ := hS r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrsq.ne_zero, hrR⟩, hcop⟩
    exact hsumS.trans (hsubset.trans (coprime_harmonic_upper_x9f3u D R hD hR q hq hqD))
  calc
    ((q : ℝ) / Nat.totient q) ^ 2 * ((Nat.totient q : ℝ) / q) *
        (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2)
        = ((q : ℝ) / Nat.totient q) * (∑ r ∈ S, (r.totient : ℝ) / (r : ℝ) ^ 2) := by
          have hsq : ((q : ℝ) / Nat.totient q) ^ 2 * ((Nat.totient q : ℝ) / q) =
              (q : ℝ) / Nat.totient q := by
            rw [pow_two]
            calc
              ((q : ℝ) / Nat.totient q) * ((q : ℝ) / Nat.totient q) * ((Nat.totient q : ℝ) / q)
                  = ((q : ℝ) / Nat.totient q) *
                    (((q : ℝ) / Nat.totient q) * ((Nat.totient q : ℝ) / q)) := by ring
              _ = ((q : ℝ) / Nat.totient q) * 1 := by rw [hA]
              _ = _ := by ring
          rw [hsq]
    _ ≤ ((q : ℝ) / Nat.totient q) * (2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D) :=
        mul_le_mul_of_nonneg_left hsum hqφpos.le
    _ = 2 * Real.exp 2 * Real.log D := by
        calc
          ((q : ℝ) / Nat.totient q) * (2 * Real.exp 2 * ((Nat.totient q : ℝ) / q) * Real.log D)
              = (2 * Real.exp 2 * Real.log D) *
                (((q : ℝ) / Nat.totient q) * ((Nat.totient q : ℝ) / q)) := by ring
          _ = (2 * Real.exp 2 * Real.log D) * 1 := by rw [hA]
          _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- Jutila page 53 following display 3.6 and page 54.
For two separated zeros of one primitive character, the averaged principal
residue has inverse square decay. The shifted term has a uniform power saving. -/
theorem same_character_pair_residue :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
        ∀ z ∈ EZero X H T P, ∀ w ∈ EZero X H T P,
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im| →
          ‖averagedGramTerm X H (P ^ 2 * T) z w‖ ≤
            C / (z.2.2.im - w.2.2.im) ^ 2 +
              δ * Real.exp (-(15 / 4 : ℝ) * H) * Real.log (P ^ 2 * T) ^ 2 := by
  classical
  obtain ⟨Cs, hCs, hSeries⟩ := principal_smoothed_series_bound_x9f3u
  let Cφ := Real.exp 1 * (1 + 1 / Real.log 2)
  have hCφpos : 0 < Cφ := by
    dsimp [Cφ]
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let Γsum := Real.Gamma (1 / 2) + Real.Gamma (3 / 2)
  have hΓsum_pos : 0 < Γsum := by
    dsimp [Γsum]
    have h1 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  let Cprinc := (80000 / 57) * Real.exp 2 * Γsum
  have hCprinc_pos : 0 < Cprinc := by dsimp [Cprinc]; positivity
  refine ⟨Cprinc + 1, by positivity, ?_⟩
  intro δ hδ H T hH hT
  let ePow : ℝ := 558657 / 1000000
  have hcexp_pos : 0 < ePow := by dsimp [ePow]; norm_num
  let cr : ℝ := 18657 / 1000000
  have hcr_pos : 0 < cr := by dsimp [cr]; norm_num
  let Derr := (Cs * Cφ ^ 2 / (δ * Real.exp (-(15 / 4 : ℝ) * H))) ^ (1 / cr : ℝ)
  have hDerr_pos : 0 < Derr := by
    dsimp [Derr]
    have hden : 0 < δ * Real.exp (-(15 / 4 : ℝ) * H) := by positivity
    positivity
  refine ⟨Real.exp (100 * H), max (max (Real.exp 1) 4) (max Derr (Real.exp 1)), ?_⟩
  intro X P hX hP hTP hPX hD z hz w hw hsame hsep
  let D := P ^ 2 * T
  let L := Real.log D
  have hDe : Real.exp 1 ≤ D :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hD4 : 4 ≤ D :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hDerr : Derr ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hDpos : 0 < D := by linarith [show (0 : ℝ) < 4 by norm_num, hD4]
  have hD1 : 1 < D := by linarith [show (1 : ℝ) < 4 by norm_num, hD4]
  have hL : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDe
  have hLpos : 0 < L := by linarith
  have hlogX : 100 * H ≤ Real.log X := by
    have hXp : 0 < X := (Real.exp_pos _).trans_le hX
    rw [Real.le_log_iff_exp_le hXp]
    exact hX
  have hlogXpos : 0 < Real.log X := by linarith [hH]
  have hHlog : H / Real.log X ≤ 1 / 100 := by
    rw [div_le_iff₀ hlogXpos]
    linarith
  rcases z with ⟨q, χ, ρ⟩
  rcases w with ⟨q', χ', ρ'⟩
  simp only at hz hw hsame hsep
  cases hsame
  have hq : 1 ≤ q := hz.1
  have hqPle : (q : ℝ) ≤ P := hz.2.1
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  have hqTle : (q : ℝ) * T ≤ D := by
    have hqTle0 : (q : ℝ) * T ≤ P * T := mul_le_mul_of_nonneg_right hqPle (by linarith [hT])
    have hPT : P * T ≤ P ^ 2 * T := by
      have hPP : P ≤ P ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hPP (by linarith [hT])
    exact hqTle0.trans hPT
  have hqDle : (q : ℝ) ≤ D := by
    have hqT : (q : ℝ) ≤ (q : ℝ) * T := by
      nlinarith [Nat.cast_nonneg (α := ℝ) q, hT]
    exact hqT.trans hqTle
  let α : ℂ := 1 - H / Real.log X
  have hρre : 1 - H / Real.log X ≤ ρ.re := hz.2.2.2.2.1
  have hρ're : 1 - H / Real.log X ≤ ρ'.re := hw.2.2.2.2.1
  have hρlt : ρ.re < 1 := ZeroFamily373.primitive_zero_re_lt_one hq χ hz.2.2.1 hz.2.2.2.1
  have hρ'lt : ρ'.re < 1 := ZeroFamily373.primitive_zero_re_lt_one hq χ hw.2.2.1 hw.2.2.2.1
  let s : ℂ := (ρ - α) + star (ρ' - α)
  have hs_re : s.re = (ρ.re - (1 - H / Real.log X)) + (ρ'.re - (1 - H / Real.log X)) := by
    dsimp [s, α]
    simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hs0 : 0 ≤ s.re := by rw [hs_re]; linarith
  have hs02 : s.re ≤ 1 / 50 := by rw [hs_re]; nlinarith [hHlog, hρlt.le, hρ'lt.le]
  have hs_im : s.im = ρ.im - ρ'.im := by
    dsimp [s, α]
    simp only [Complex.add_im, Complex.sub_im, Complex.star_def, Complex.conj_im,
      ← Complex.ofReal_div, Complex.ofReal_im, sub_zero]
    ring
  have hsne_im : s.im ≠ 0 := by
    intro h
    have hAbs : |ρ.im - ρ'.im| = 0 := by rw [← hs_im, h, abs_zero]
    have hsep' : 1 / Real.log D ≤ |ρ.im - ρ'.im| := by simpa [D] using hsep
    have hpos : 0 < 1 / Real.log D := by rw [show Real.log D = L from rfl]; positivity
    rw [hAbs] at hsep'
    linarith
  have hsimT : |s.im| ≤ 2 * T := by
    rw [hs_im]
    calc
      |ρ.im - ρ'.im| ≤ |ρ.im| + |ρ'.im| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ρ.im (-ρ'.im)
      _ ≤ T + T := add_le_add hz.2.2.2.2.2 hw.2.2.2.2.2
      _ = 2 * T := by ring
  have hsne : s ≠ 0 := by intro h; exact hsne_im (by rw [h]; simp)
  let aLog : ℝ := Real.log (D ^ (57 / 100 : ℝ))
  let bLog : ℝ := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
  have haLog_eq : aLog = (57 / 100) * L := by dsimp [aLog, L]; rw [Real.log_rpow hDpos]
  have hbLog_eq : bLog = (28 / 25) * L + 2 * Real.log L := by
    dsimp [bLog, L]
    rw [Real.log_mul (by positivity) (by positivity : L ^ 2 ≠ 0), Real.log_rpow hDpos, Real.log_pow]; rfl
  have ha_pos : 0 < aLog := by rw [haLog_eq]; positivity
  have hb_pos : 0 < bLog := by
    rw [hbLog_eq]; have : 0 ≤ Real.log L := Real.log_nonneg hL; nlinarith
  have hablog : aLog ≤ bLog := by
    rw [haLog_eq, hbLog_eq]; have : 0 ≤ Real.log L := Real.log_nonneg hL; nlinarith
  let ξfun (u : ℝ) : ℝ := aLog - u * aLog / 100
  let ηfun (u : ℝ) : ℝ := bLog + u * bLog / 100
  have hξη {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : ξfun u ≤ ηfun u := by
    dsimp [ξfun, ηfun]; have hu0 : 0 ≤ u := hu.1; have hu1 : u ≤ 1 := hu.2
    have hpa : 0 ≤ u * aLog / 100 := div_nonneg (mul_nonneg hu0 ha_pos.le) (by norm_num)
    have hpb : 0 ≤ u * bLog / 100 := div_nonneg (mul_nonneg hu0 hb_pos.le) (by norm_num)
    linarith [hablog, hpa, hpb]
  have hξ_nonneg {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ξfun u := by
    dsimp [ξfun]; have hu0 : 0 ≤ u := hu.1; have hu1 : u ≤ 1 := hu.2
    have hm : u * aLog ≤ aLog := mul_le_of_le_one_left ha_pos.le hu1
    have hdiv : u * aLog / 100 ≤ aLog / 100 := div_le_div_of_nonneg_right hm (by norm_num)
    have h100 : aLog / 100 ≤ aLog := by nlinarith only [ha_pos]
    linarith
  have hcl : DirichletCharacter.changeLevel (Nat.dvd_mul_right q q) χ =
      DirichletCharacter.changeLevel (Nat.dvd_mul_left q q) χ := by
    congr 1
  have hχψ : DirichletCharacter.changeLevel (Nat.dvd_mul_right q q) χ *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q q) χ)⁻¹ =
        (1 : DirichletCharacter ℂ (q * q)) := by rw [hcl, mul_inv_cancel]
  have hGram_raw := averaged_gram_pair_smoothing_integral χ χ ρ ρ' X H D hDe hρre hρ're
  let Sfun (u : ℝ) : ℂ := ∑' n : ℕ,
    (Density637.pseudo D q n : ℂ) ^ 2 *
      (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) *
      (n : ℂ) ^ (-(1 + s)) *
      ((Real.exp (-(n : ℝ) / Real.exp (ηfun u)) -
        Real.exp (-(n : ℝ) / Real.exp (ξfun u)) : ℝ) : ℂ)
  let Aconst : ℂ := (∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
    (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2)
  let Pfun (u : ℝ) : ℂ := Aconst *
    (Complex.exp ((-s) * (ηfun u : ℂ)) - Complex.exp ((-s) * (ξfun u : ℂ))) * Complex.Gamma (-s)
  have hGram_eq : averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q, χ, ρ'⟩ =
      (((q : ℝ) / q.totient : ℝ) : ℂ) ^ 2 * ∫ u in (0 : ℝ)..1, Sfun u := by
    dsimp only at hGram_raw
    rw [hGram_raw]
    congr 1
    · push_cast; ring
    · apply intervalIntegral.integral_congr
      intro u hu
      dsimp [Sfun, s, α, ηfun, ξfun, aLog, bLog]
      apply tsum_congr
      intro n
      have hval : ((DirichletCharacter.changeLevel (Nat.dvd_mul_right q q) χ)
            (n : ZMod (q * q))) *
          ((DirichletCharacter.changeLevel (Nat.dvd_mul_left q q) χ)⁻¹
            (n : ZMod (q * q))) =
          (1 : DirichletCharacter ℂ (q * q)) (n : ZMod (q * q)) := by
        have hcong := congrArg (fun f : DirichletCharacter ℂ (q * q) =>
          f (n : ZMod (q * q))) hχψ
        exact hcong
      have hexp_eq : -(((ρ - (1 - H / Real.log X : ℂ)) +
          (starRingEnd ℂ) (ρ' - (1 - H / Real.log X : ℂ))) + 1) =
          -(1 + ((ρ - (1 - H / Real.log X : ℂ)) + (starRingEnd ℂ) (ρ' - (1 - H / Real.log X : ℂ)))) := by ring
      rw [hval, hexp_eq]
      ring
  have hSeries_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖Sfun u - Pfun u‖ ≤ Cs * D ^ (27 / 50 : ℝ) * Real.exp (-(99 / 100) * ξfun u) := by
    have h := hSeries q hD1 s hs0 hs02 hsne_im (ξfun u) (ηfun u) T
      (hξ_nonneg hu) (hξη hu) hT hsimT hqTle
    have hP : ((∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)) *
        (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) *
        (Complex.exp ((-s) * (ηfun u : ℂ)) - Complex.exp ((-s) * (ξfun u : ℂ))) *
        Complex.Gamma (-s)) = Pfun u := by dsimp [Pfun, Aconst]; try ring
    rw [hP] at h
    refine h.trans ?_
    have hpow : D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) = D ^ (27 / 50 : ℝ) := by
      rw [← Real.rpow_add hDpos]; congr 1; norm_num
    rw [show Cs * D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ) * Real.exp (-(99 / 100) * ξfun u)
      = Cs * (D ^ (1 / 2 : ℝ) * D ^ (1 / 25 : ℝ)) * Real.exp (-(99 / 100) * ξfun u) by ring, hpow]
  have hξ_geo {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      Real.exp (-(99 / 100) * ξfun u) ≤ D ^ (-ePow : ℝ) := by
    have hξlow : (5643 / 10000) * L ≤ ξfun u := by
      dsimp [ξfun]
      rw [haLog_eq]
      have hu0 : 0 ≤ u := hu.1; have hu1 : u ≤ 1 := hu.2
      have hA0 : 0 ≤ (57 / 100 : ℝ) * L := by positivity
      have hm : u * ((57 / 100 : ℝ) * L) ≤ (57 / 100 : ℝ) * L := mul_le_of_le_one_left hA0 hu1
      have hdiv := div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 100)
      linarith
    have hmul : -(99 / 100) * ξfun u ≤ -(99 / 100) * ((5643 / 10000) * L) :=
      mul_le_mul_of_nonpos_left hξlow (by norm_num)
    have hcoef : -(99 / 100) * ((5643 / 10000) * L) = -(ePow) * L := by dsimp [ePow]; ring
    rw [Real.rpow_def_of_pos hDpos]
    apply Real.exp_le_exp.mpr
    rw [show Real.log D * (-ePow) = -(ePow) * L by dsimp [L]; ring]
    rw [← hcoef]; exact hmul
  let Cerr : ℝ := Cs * D ^ (-cr : ℝ)
  have hE_bound (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖Sfun u - Pfun u‖ ≤ Cerr := by
    refine (hSeries_u u hu).trans ?_
    have hpowD : D ^ (27 / 50 : ℝ) * Real.exp (-(99 / 100) * ξfun u) ≤ D ^ (-cr : ℝ) := by
      refine (mul_le_mul_of_nonneg_left (hξ_geo hu) (by positivity : 0 ≤ D ^ (27 / 50 : ℝ))).trans ?_
      rw [← Real.rpow_add hDpos]
      apply Real.rpow_le_rpow_of_exponent_le hD1.le
      dsimp [cr, ePow]; norm_num
    simpa only [Cerr, mul_assoc] using mul_le_mul_of_nonneg_left hpowD (by positivity : 0 ≤ Cs)
  have hScont : ContinuousOn Sfun (Set.Icc (0 : ℝ) 1) := by
    have h := principal_series_continuousOn_x9f3u hD1 q s hs0 aLog bLog (le_of_lt ha_pos) hablog
    simpa only [ηfun, ξfun] using h
  have hSint : IntervalIntegrable Sfun volume (0 : ℝ) 1 :=
    (hScont.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1))
  have hPcont : Continuous Pfun := by
    dsimp [Pfun]
    apply Continuous.mul
    · apply Continuous.mul continuous_const
      apply Continuous.sub
      · apply Complex.continuous_exp.comp
        apply Continuous.mul continuous_const
        apply Complex.continuous_ofReal.comp
        dsimp [ηfun]; fun_prop
      · apply Complex.continuous_exp.comp
        apply Continuous.mul continuous_const
        apply Complex.continuous_ofReal.comp
        dsimp [ξfun]; fun_prop
    · exact continuous_const
  have hPint : IntervalIntegrable Pfun volume (0 : ℝ) 1 := hPcont.intervalIntegrable 0 1
  have hEint : IntervalIntegrable (fun u => Sfun u - Pfun u) volume (0 : ℝ) 1 := hSint.sub hPint
  have hSplit : (∫ u in (0 : ℝ)..1, Sfun u) =
      (∫ u in (0 : ℝ)..1, Pfun u) + ∫ u in (0 : ℝ)..1, (Sfun u - Pfun u) := by
    rw [← intervalIntegral.integral_add hPint hEint]
    apply intervalIntegral.integral_congr
    intro u _; ring
  have hEint_bound : ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖ ≤ Cerr := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Cerr) (f := fun u => Sfun u - Pfun u) (by
        intro u hu
        have hunion : u ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
          exact ⟨hu.1.le, hu.2⟩
        exact hE_bound u hunion)
    simpa using h
  let fb (t : ℝ) : ℂ := Complex.exp ((-s) * (t : ℂ))
  let Jb : ℂ := (∫ t in bLog..(bLog + bLog / 100), fb t) / ((bLog / 100 : ℝ) : ℂ)
  let Ja : ℂ := (∫ t in (aLog - aLog / 100)..aLog, fb t) / ((aLog / 100 : ℝ) : ℂ)
  have hηint : (∫ u in (0 : ℝ)..1, Complex.exp ((-s) * ((ηfun u : ℝ) : ℂ))) = Jb := by
    have hc : bLog / 100 ≠ 0 := by positivity
    have h1 : (∫ u in (0 : ℝ)..1, Complex.exp ((-s) * ((ηfun u : ℝ) : ℂ))) =
        ∫ u in (0 : ℝ)..1, fb (bLog + (bLog / 100) * u) := by
      apply intervalIntegral.integral_congr; intro u _; dsimp [fb, ηfun]
      congr 1; congr 1; push_cast; ring
    rw [h1]
    have h2 := intervalIntegral.integral_comp_add_mul (f := fb) (a := (0 : ℝ)) (b := 1)
      (c := bLog / 100) (d := bLog) hc
    rw [h2]; dsimp [Jb]
    simp only [mul_zero, add_zero, mul_one]
    rw [div_eq_mul_inv, Complex.ofReal_inv]
    ring
  have hξint : (∫ u in (0 : ℝ)..1, Complex.exp ((-s) * ((ξfun u : ℝ) : ℂ))) = Ja := by
    have hc : -aLog / 100 ≠ 0 := by
      have hpos : aLog / 100 ≠ 0 := by positivity
      intro h
      apply hpos
      linarith
    have h1 : (∫ u in (0 : ℝ)..1, Complex.exp ((-s) * ((ξfun u : ℝ) : ℂ))) =
        ∫ u in (0 : ℝ)..1, fb (aLog + (-aLog / 100) * u) := by
      apply intervalIntegral.integral_congr; intro u _; dsimp [fb, ξfun]
      congr 1; congr 1; push_cast; ring
    rw [h1]
    have h2 := intervalIntegral.integral_comp_add_mul (f := fb) (a := (0 : ℝ)) (b := 1)
      (c := -aLog / 100) (d := aLog) hc
    rw [h2]; dsimp [Ja]
    simp only [mul_zero, add_zero, mul_one]
    have hdena : ((aLog / 100 : ℝ) : ℂ) ≠ 0 := by
      have hpos : aLog / 100 ≠ 0 := by positivity
      exact_mod_cast hpos
    have hcC : ((-aLog / 100 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    rw [intervalIntegral.integral_symm (a := aLog + (-aLog / 100)) (b := aLog)]
    have hend : aLog + (-aLog / 100) = aLog - aLog / 100 := by ring
    rw [hend, div_eq_mul_inv, Complex.ofReal_inv]
    have hcoef : (((-aLog * 100⁻¹ : ℝ) : ℂ))⁻¹ = -(((aLog / 100 : ℝ) : ℂ))⁻¹ := by
      rw [show (-aLog * 100⁻¹ : ℝ) = -(aLog / 100) by ring, Complex.ofReal_neg, inv_neg]
    rw [hcoef]
    ring
  have hPint_val : (∫ u in (0 : ℝ)..1, Pfun u) =
      Aconst * Complex.Gamma (-s) * (Jb - Ja) := by
    have hcontη : Continuous fun u : ℝ => Complex.exp ((-s) * ((ηfun u : ℝ) : ℂ)) := by
      apply Complex.continuous_exp.comp
      apply Continuous.mul continuous_const
      apply Complex.continuous_ofReal.comp
      dsimp [ηfun]; fun_prop
    have hcontξ : Continuous fun u : ℝ => Complex.exp ((-s) * ((ξfun u : ℝ) : ℂ)) := by
      apply Complex.continuous_exp.comp
      apply Continuous.mul continuous_const
      apply Complex.continuous_ofReal.comp
      dsimp [ξfun]; fun_prop
    have hiη : IntervalIntegrable (fun u : ℝ => Complex.exp ((-s) * ((ηfun u : ℝ) : ℂ)))
        volume (0 : ℝ) 1 := hcontη.intervalIntegrable (a := (0 : ℝ)) (b := 1)
    have hiξ : IntervalIntegrable (fun u : ℝ => Complex.exp ((-s) * ((ξfun u : ℝ) : ℂ)))
        volume (0 : ℝ) 1 := hcontξ.intervalIntegrable (a := (0 : ℝ)) (b := 1)
    have hfun : (fun u : ℝ => Pfun u) = fun u =>
        (Aconst * Complex.Gamma (-s)) * Complex.exp ((-s) * ((ηfun u : ℝ) : ℂ)) -
        (Aconst * Complex.Gamma (-s)) * Complex.exp ((-s) * ((ξfun u : ℝ) : ℂ)) := by
      funext u; dsimp [Pfun]; ring
    rw [hfun]
    rw [intervalIntegral.integral_sub (hiη.const_mul _) (hiξ.const_mul _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hηint, hξint]; ring
  have hJb_bound : ‖Complex.Gamma (-s) * Jb‖ ≤ 2 * Γsum / (‖s‖ ^ 2 * (bLog / 100)) := by
    have h := principal_residue_inverse_square (a := bLog) (b := bLog + bLog / 100)
      (by positivity) (by nlinarith [hb_pos]) hsne hs0 (by linarith [hs02])
    have hbsub : bLog + bLog / 100 - bLog = bLog / 100 := by ring
    simpa only [Jb, fb, Γsum, hbsub] using h
  have hJa_bound : ‖Complex.Gamma (-s) * Ja‖ ≤ 2 * Γsum / (‖s‖ ^ 2 * (aLog / 100)) := by
    have h := principal_residue_inverse_square (a := aLog - aLog / 100) (b := aLog)
      (by
        have hle : aLog / 100 ≤ aLog := by nlinarith [ha_pos]
        linarith)
      (by nlinarith [ha_pos]) hsne hs0 (by linarith [hs02])
    have hasub : aLog - (aLog - aLog / 100) = aLog / 100 := by ring
    simpa only [Ja, fb, Γsum, hasub] using h
  have hsnorm_pos : 0 < ‖s‖ ^ 2 := by have : 0 < ‖s‖ := norm_pos_iff.mpr hsne; positivity
  have hJsum : ‖Complex.Gamma (-s) * (Jb - Ja)‖ ≤ 40000 * Γsum / (57 * L * ‖s‖ ^ 2) := by
    have htri : ‖Complex.Gamma (-s) * (Jb - Ja)‖ ≤
        ‖Complex.Gamma (-s) * Jb‖ + ‖Complex.Gamma (-s) * Ja‖ := by
      rw [mul_sub]; exact norm_sub_le _ _
    refine htri.trans ?_
    have hbL : bLog ≥ (57 / 100) * L := by
      rw [hbLog_eq]; have : 0 ≤ Real.log L := Real.log_nonneg hL; nlinarith
    have haL : aLog = (57 / 100) * L := haLog_eq
    have hbden : ‖s‖ ^ 2 * (bLog / 100) ≥ ‖s‖ ^ 2 * ((57 / 100) * L / 100) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hsnorm_pos)
      exact div_le_div_of_nonneg_right hbL (by norm_num)
    have haden : ‖s‖ ^ 2 * (aLog / 100) = ‖s‖ ^ 2 * ((57 / 100) * L / 100) := by rw [haL]
    have hbterm : 2 * Γsum / (‖s‖ ^ 2 * (bLog / 100)) ≤ (20000 * Γsum) / (57 * L * ‖s‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_left hbden (by positivity : (0 : ℝ) ≤ 57 * L * ‖s‖ ^ 2)
      nlinarith [hΓsum_pos, hsnorm_pos, hLpos]
    have hadterm : 2 * Γsum / (‖s‖ ^ 2 * (aLog / 100)) ≤ (20000 * Γsum) / (57 * L * ‖s‖ ^ 2) := by
      rw [haden, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hΓsum_pos, hsnorm_pos, hLpos]
    calc
      ‖Complex.Gamma (-s) * Jb‖ + ‖Complex.Gamma (-s) * Ja‖
          ≤ (20000 * Γsum) / (57 * L * ‖s‖ ^ 2) + (20000 * Γsum) / (57 * L * ‖s‖ ^ 2) :=
            add_le_add (hJb_bound.trans hbterm) (hJa_bound.trans hadterm)
      _ = 40000 * Γsum / (57 * L * ‖s‖ ^ 2) := by ring
  have hEFnorm : ‖∏ r ∈ q.primeFactors, (1 - (r : ℂ)⁻¹)‖ =
      ∏ r ∈ q.primeFactors, (1 - (r : ℝ)⁻¹) := by
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro r hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
    have hc_eq : (r : ℂ) = ((r : ℝ) : ℂ) := (Complex.ofReal_natCast r).symm
    rw [hc_eq, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg]
    have h1 : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hEF_eq_phi : (∏ r ∈ q.primeFactors, (1 - (r : ℝ)⁻¹)) = (Nat.totient q : ℝ) / q := by
    rw [totient_prod_x9f3u q hq]
  have hAconst_norm : ‖Aconst‖ =
      (∏ r ∈ q.primeFactors, (1 - (r : ℝ)⁻¹)) *
        ∑ r ∈ residueAuxiliaries D q, (r.totient : ℝ) / (r : ℝ) ^ 2 := by
    dsimp [Aconst]
    rw [norm_mul, hEFnorm]
    congr 1
    have hreal : (∑ r ∈ residueAuxiliaries D q, (r.totient : ℂ) / (r : ℂ) ^ 2) =
        ((∑ r ∈ residueAuxiliaries D q, (r.totient : ℝ) / (r : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  have hArith := principal_residue_arithmetic_x9f3u D (D ^ (1 / 100 : ℝ))
    (by linarith [show (4 : ℝ) ≤ D from hD4])
    (by
      have hDge1 : 1 ≤ D := hD1.le
      calc D ^ (1 / 100 : ℝ) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hDge1 (by norm_num)
        _ = D := Real.rpow_one D)
    q hq hqDle (residueAuxiliaries D q) (by
      intro r hr
      dsimp [residueAuxiliaries] at hr
      obtain ⟨hI, hrsq, hcop⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
      exact ⟨h2, hrsq, hcop⟩)
  have hArith' : ((q : ℝ) / Nat.totient q) ^ 2 * ‖Aconst‖ ≤ 2 * Real.exp 2 * L := by
    rw [hAconst_norm, hEF_eq_phi]
    have hco : 2 * Real.exp 2 * L = 2 * Real.exp 2 * Real.log D := by rfl
    rw [hco]
    convert hArith using 1
    ring
  have hPrinc_bound : (((q : ℝ) / q.totient : ℝ) ^ 2) *
      ‖∫ u in (0 : ℝ)..1, Pfun u‖ ≤ Cprinc / ‖s‖ ^ 2 := by
    rw [hPint_val]
    have hnormA : ‖Aconst * Complex.Gamma (-s) * (Jb - Ja)‖ =
        ‖Aconst‖ * ‖Complex.Gamma (-s) * (Jb - Ja)‖ := by
      rw [show Aconst * Complex.Gamma (-s) * (Jb - Ja) =
        Aconst * (Complex.Gamma (-s) * (Jb - Ja)) by ring, norm_mul]
    rw [hnormA]
    calc
      ((q : ℝ) / Nat.totient q) ^ 2 * (‖Aconst‖ * ‖Complex.Gamma (-s) * (Jb - Ja)‖)
          = (((q : ℝ) / Nat.totient q) ^ 2 * ‖Aconst‖) * ‖Complex.Gamma (-s) * (Jb - Ja)‖ := by ring
      _ ≤ (2 * Real.exp 2 * L) * (40000 * Γsum / (57 * L * ‖s‖ ^ 2)) := by gcongr
      _ = ((80000 / 57) * Real.exp 2 * Γsum) / ‖s‖ ^ 2 := by field_simp; ring
      _ = Cprinc / ‖s‖ ^ 2 := by dsimp [Cprinc]
  have hφ_bound : (q : ℝ) / q.totient ≤ Cφ * L := by
    have h := residue_totient_over_log hDe hq hqDle
    simpa only [Cφ, L] using h
  have hφ_bound_pos : 0 ≤ (q : ℝ) / q.totient := by positivity
  let UB := Cs * Cφ ^ 2 / (δ * Real.exp (-(15 / 4 : ℝ) * H))
  have hUB_pos : 0 < UB := by dsimp [UB]; positivity
  have hDerr_pow : UB ≤ D ^ cr := by
    have hpow : Derr ^ cr = UB := by
      dsimp [Derr, UB]
      have hA0 : 0 ≤ Cs * Cφ ^ 2 / (δ * Real.exp (-(15 / 4 : ℝ) * H)) := by positivity
      rw [show (1 / cr : ℝ) = cr⁻¹ by ring]
      exact Real.rpow_inv_rpow hA0 (ne_of_gt hcr_pos)
    rw [← hpow]
    exact Real.rpow_le_rpow (le_of_lt hDerr_pos) hDerr hcr_pos.le
  have herr_inv : Cs * Cφ ^ 2 * D ^ (-cr : ℝ) ≤ δ * Real.exp (-(15 / 4 : ℝ) * H) := by
    have hdenpos : 0 < δ * Real.exp (-(15 / 4 : ℝ) * H) := by positivity
    have hinv_le : (D ^ cr)⁻¹ ≤ UB⁻¹ := inv_anti₀ hUB_pos hDerr_pow
    have hneg : D ^ (-cr : ℝ) = (D ^ cr)⁻¹ := by rw [Real.rpow_neg hDpos.le]
    rw [hneg]
    have hkey : UB * (D ^ cr)⁻¹ ≤ 1 := by
      calc
        _ ≤ UB * UB⁻¹ := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hUB_pos)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hUB_pos)
    have hEq : Cs * Cφ ^ 2 * (D ^ cr)⁻¹ =
        (δ * Real.exp (-(15 / 4 : ℝ) * H)) * (UB * (D ^ cr)⁻¹) := by
      dsimp [UB]; field_simp
    rw [hEq]
    calc
      (δ * Real.exp (-(15 / 4 : ℝ) * H)) * (UB * (D ^ cr)⁻¹)
          ≤ (δ * Real.exp (-(15 / 4 : ℝ) * H)) * 1 := mul_le_mul_of_nonneg_left hkey (le_of_lt hdenpos)
      _ = δ * Real.exp (-(15 / 4 : ℝ) * H) := by ring
  have herr_bound : (((q : ℝ) / q.totient : ℝ) ^ 2) *
        ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖ ≤
      δ * Real.exp (-(15 / 4 : ℝ) * H) * L ^ 2 := by
    have hmul : ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖ ≤ Cerr := hEint_bound
    have hφsq : ((q : ℝ) / q.totient) ^ 2 ≤ (Cφ * L) ^ 2 :=
      pow_le_pow_left₀ hφ_bound_pos hφ_bound 2
    calc
      (((q : ℝ) / q.totient : ℝ) ^ 2) * ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖
          ≤ (((q : ℝ) / q.totient : ℝ) ^ 2) * Cerr :=
            mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
      _ ≤ (Cφ * L) ^ 2 * Cerr :=
            mul_le_mul_of_nonneg_right hφsq (by dsimp [Cerr]; positivity)
      _ = (Cs * Cφ ^ 2 * D ^ (-cr : ℝ)) * L ^ 2 := by dsimp [Cerr]; ring
      _ ≤ δ * Real.exp (-(15 / 4 : ℝ) * H) * L ^ 2 := by
            have := mul_le_mul_of_nonneg_right herr_inv (sq_nonneg L)
            linarith
  have hS_bound : ‖∫ u in (0 : ℝ)..1, Sfun u‖ ≤
      ‖∫ u in (0 : ℝ)..1, Pfun u‖ + ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖ := by
    rw [hSplit]; exact norm_add_le _ _
  have hG_eq_norm : ‖averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q, χ, ρ'⟩‖ =
      (((q : ℝ) / q.totient : ℝ) ^ 2) * ‖∫ u in (0 : ℝ)..1, Sfun u‖ := by
    rw [hGram_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hnorm_s_ge : (ρ.im - ρ'.im) ^ 2 ≤ ‖s‖ ^ 2 := by
    have h := Complex.abs_im_le_norm s
    rw [hs_im] at h
    have hsq := pow_le_pow_left₀ (abs_nonneg (ρ.im - ρ'.im)) h 2
    simpa only [sq_abs] using hsq
  have hdelta_sq_pos : 0 < (ρ.im - ρ'.im) ^ 2 := by
    have hne : ρ.im - ρ'.im ≠ 0 := by simpa [← hs_im] using hsne_im
    positivity
  have hprinc_show : (((q : ℝ) / q.totient : ℝ) ^ 2) *
        ‖∫ u in (0 : ℝ)..1, Pfun u‖ ≤ (Cprinc + 1) / (ρ.im - ρ'.im) ^ 2 := by
    have h1 : Cprinc / ‖s‖ ^ 2 ≤ Cprinc / (ρ.im - ρ'.im) ^ 2 := by
      have hpos_s : 0 < ‖s‖ ^ 2 := by have : 0 < ‖s‖ := norm_pos_iff.mpr hsne; positivity
      exact div_le_div_of_nonneg_left hCprinc_pos.le hdelta_sq_pos hnorm_s_ge
    have h2 : Cprinc / (ρ.im - ρ'.im) ^ 2 ≤ (Cprinc + 1) / (ρ.im - ρ'.im) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hdelta_sq_pos)
    exact (hPrinc_bound.trans h1).trans h2
  calc
    ‖averagedGramTerm X H D ⟨q, χ, ρ⟩ ⟨q, χ, ρ'⟩‖
        = (((q : ℝ) / q.totient : ℝ) ^ 2) * ‖∫ u in (0 : ℝ)..1, Sfun u‖ := hG_eq_norm
    _ ≤ (((q : ℝ) / q.totient : ℝ) ^ 2) *
          (‖∫ u in (0 : ℝ)..1, Pfun u‖ + ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖) := by gcongr
    _ = (((q : ℝ) / q.totient : ℝ) ^ 2) * ‖∫ u in (0 : ℝ)..1, Pfun u‖ +
          (((q : ℝ) / q.totient : ℝ) ^ 2) *
            ‖∫ u in (0 : ℝ)..1, (Sfun u - Pfun u)‖ := by ring
    _ ≤ (Cprinc + 1) / (ρ.im - ρ'.im) ^ 2 +
          δ * Real.exp (-(15 / 4 : ℝ) * H) * L ^ 2 := add_le_add hprinc_show herr_bound
    _ = (Cprinc + 1) / (ρ.im - ρ'.im) ^ 2 +
          δ * Real.exp (-(15 / 4 : ℝ) * H) * Real.log (P ^ 2 * T) ^ 2 := by rfl

/-- Jutila page 53 following display 3.6. The same-character residue
contributes a linear size term after summing over separated ordinates. -/
theorem same_character_off_diagonal_residue :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
        ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) →
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        ∀ ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
          (∀ z, ‖ν z‖ = 1) →
            (∑ z ∈ s, ∑ w ∈ (s.erase z).filter (fun w =>
              (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩),
              ν z * star (ν w) * averagedGramTerm X H (P ^ 2 * T) z w).re ≤
              C * Real.log (P ^ 2 * T) ^ 2 * s.card +
                δ * Real.exp (-(15 / 4 : ℝ) * H) * Real.log (P ^ 2 * T) ^ 2 * (s.card : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, h⟩ := same_character_pair_residue
  refine ⟨4 * C, by positivity, ?_⟩
  intro δ hδ H T hH hT
  obtain ⟨X0, D0, h0⟩ := h δ hδ H T hH hT
  refine ⟨X0, D0, ?_⟩
  intro X P hX hP hTP hPX hD s hs hsep ν hν
  let D := P ^ 2 * T
  let L := Real.log D
  let E := Real.exp (-(15 / 4 : ℝ) * H)
  let J : ℝ := s.card
  let B := δ * E * L ^ 2
  have hB : 0 ≤ B := by dsimp [B, E]; positivity
  have hD1 : 1 < D := by
    dsimp [D]
    exact (show 1 < P ^ 2 by nlinarith).trans_le (le_mul_of_one_le_right (sq_nonneg _) hT)
  have hL : 0 < L := Real.log_pos hD1
  let char (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) : Σ r : ℕ, DirichletCharacter ℂ r := ⟨z.1, z.2.1⟩
  let F (z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) := ν z * star (ν w) * averagedGramTerm X H D z w
  let S (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) := s.filter (fun w => char z = char w)
  have hset (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :
      (s.erase z).filter (fun w => char z = char w) = (S z).erase z := by
    ext w
    simp only [S, mem_erase, mem_filter]
    tauto
  have hrow (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hz : z ∈ s) :
      (∑ w ∈ (S z).erase z, F z w).re ≤ 4 * C * L ^ 2 + B * J := by
    have hsep' (u : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hu : u ∈ S z)
        (v : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hv : v ∈ S z) (hne : u ≠ v) :
        1 / L ≤ |u.2.2.im - v.2.2.im| := by
      obtain ⟨hu', hzu⟩ := mem_filter.mp hu
      obtain ⟨hv', hzv⟩ := mem_filter.mp hv
      exact hsep u hu' v hv' hne (hzu.symm.trans hzv)
    have hz' : z ∈ S z := mem_filter.mpr ⟨hz, rfl⟩
    have hspace := separated_inverse_square (div_pos zero_lt_one hL) (S z) (fun w => w.2.2.im) hz' hsep'
    have hsum : (∑ w ∈ (S z).erase z, (1 : ℝ) / (z.2.2.im - w.2.2.im) ^ 2) ≤ 4 * L ^ 2 := by
      have hconv (w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :
          (1 : ℝ) / (z.2.2.im - w.2.2.im) ^ 2 = 1 / (w.2.2.im - z.2.2.im) ^ 2 := by ring
      simp_rw [hconv]
      refine hspace.trans_eq ?_
      field_simp
    simp only [Complex.re_sum]
    calc
      _ ≤ ∑ w ∈ (S z).erase z, (C / (z.2.2.im - w.2.2.im) ^ 2 + B) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨hw', hzw⟩ := mem_filter.mp (mem_of_mem_erase hw)
        have hne : z ≠ w := (ne_of_mem_erase hw).symm
        refine (Complex.re_le_norm _).trans ?_
        simp only [F, norm_mul, norm_star, hν, one_mul]
        exact h0 X P hX hP hTP hPX hD z (hs z hz) w (hs w hw') hzw (hsep z hz w hw' hne hzw)
      _ = C * (∑ w ∈ (S z).erase z, 1 / (z.2.2.im - w.2.2.im) ^ 2) +
          (∑ _w ∈ (S z).erase z, B) := by simp only [sum_add_distrib, Finset.mul_sum, mul_one_div]
      _ ≤ C * (4 * L ^ 2) + (∑ _w ∈ s, B) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hsum hC.le)
        apply sum_le_sum_of_subset_of_nonneg
        · exact (erase_subset _ _).trans (filter_subset _ _)
        · intro w _ _
          exact hB
      _ = _ := by simp only [sum_const, nsmul_eq_mul, J]; ring
  change (∑ z ∈ s, ∑ w ∈ (s.erase z).filter (fun w => char z = char w), F z w).re ≤ _
  simp_rw [hset, Complex.re_sum]
  calc
    _ ≤ ∑ _z ∈ s, (4 * C * L ^ 2 + B * J) := sum_le_sum fun z hz => by simpa only [Complex.re_sum] using hrow z hz
    _ = _ := by simp only [sum_const, nsmul_eq_mul, B, E, L, J, D]; ring
/-- Jutila pages 53 and 54, display 3.7.
The distinct-character part follows from the nonprincipal contour bound.
The same-character part uses the pointwise principal residue estimate. -/
theorem off_diagonal_residue :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
        ∀ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) →
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        ∀ ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ,
          (∀ z, ‖ν z‖ = 1) →
            (∑ z ∈ s, ∑ w ∈ s.erase z, ν z * star (ν w) *
              averagedGramTerm X H (P ^ 2 * T) z w).re ≤
              C * Real.log (P ^ 2 * T) ^ 2 * s.card +
                δ * Real.exp (-(15 / 4 : ℝ) * H) * Real.log (P ^ 2 * T) ^ 2 * (s.card : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, hsame⟩ := same_character_off_diagonal_residue
  refine ⟨C, hC, ?_⟩
  intro δ hδ H T hH hT
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨X₁, D₁, h₁⟩ := hsame (δ / 2) hhalf H T hH hT
  obtain ⟨X₂, D₂, h₂⟩ := norm_averaged_gram_distinct_small (δ / 2) hhalf H T hH hT
  refine ⟨max X₁ X₂, max D₁ D₂, ?_⟩
  intro X P hX hP hTP hPX hD s hs hsep ν hν
  let D := P ^ 2 * T
  let L := Real.log D
  let E := Real.exp (-(15 / 4 : ℝ) * H)
  let J : ℝ := s.card
  let B := (δ / 2) * E * L ^ 2
  have hB : 0 ≤ B := by dsimp [B, E]; positivity
  let char (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) : Σ r : ℕ, DirichletCharacter ℂ r :=
    ⟨z.1, z.2.1⟩
  let F (z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :=
    ν z * star (ν w) * averagedGramTerm X H D z w
  have hmain : (∑ z ∈ s, ∑ w ∈ (s.erase z).filter (fun w => char z = char w), F z w).re ≤
      C * L ^ 2 * J + B * J ^ 2 :=
    h₁ X P ((le_max_left _ _).trans hX) hP hTP hPX ((le_max_left _ _).trans hD) s hs hsep ν hν
  have hcross : (∑ z ∈ s, ∑ w ∈ (s.erase z).filter (fun w => char z ≠ char w), F z w).re ≤ B * J ^ 2 := by
    simp only [Complex.re_sum]
    calc
      _ ≤ ∑ z ∈ s, ∑ _w ∈ (s.erase z).filter (fun w => char z ≠ char w), B := by
        apply sum_le_sum
        intro z hz
        apply sum_le_sum
        intro w hw
        rcases mem_filter.mp hw with ⟨hwerase, hdiff⟩
        refine (Complex.re_le_norm _).trans ?_
        simp only [F, norm_mul, norm_star, hν, one_mul]
        exact h₂ X P ((le_max_right _ _).trans hX) hP hTP hPX ((le_max_right _ _).trans hD)
          z (hs z hz) w (hs w (mem_of_mem_erase hwerase)) hdiff
      _ ≤ ∑ z ∈ s, ∑ _w ∈ s, B := by
        apply sum_le_sum
        intro z hz
        apply sum_le_sum_of_subset_of_nonneg
        · exact (filter_subset _ _).trans (erase_subset _ _)
        · intro w hw hnot
          exact hB
      _ = _ := by simp only [sum_const, nsmul_eq_mul, J]; ring
  have heq : (∑ z ∈ s, ∑ w ∈ s.erase z, F z w) =
      (∑ z ∈ s, ∑ w ∈ (s.erase z).filter (fun w => char z = char w), F z w) +
        (∑ z ∈ s, ∑ w ∈ (s.erase z).filter (fun w => char z ≠ char w), F z w) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => (sum_filter_add_sum_filter_not (s.erase z) (fun w => char z = char w) (F z)).symm
  change (∑ z ∈ s, ∑ w ∈ s.erase z, F z w).re ≤ _
  rw [heq, Complex.add_re]
  exact (add_le_add hmain hcross).trans_eq (by dsimp [B, E, L, J, D]; ring)

/-- Jutila pages 52 and 53, displays 3.4 to 3.7.
The inner endpoint window is dominated by the logarithmically averaged
window. The full Gram sum with that averaged window bounds the finite form. -/
theorem gram_le_averaged {X H D : ℝ} (hD : Real.exp 1 ≤ D)
    (s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
    (hs : ∀ z ∈ s, 1 - H / Real.log X ≤ z.2.2.re)
    (ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ) :
    let a := Real.log (D ^ (57 / 100 : ℝ))
    let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
    let G := (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
      (∑ n ∈ Density637.support D, (Density637.window a b n : ℂ) *
        Density637.vector X H D z n * star (Density637.vector X H D w n))).re
    0 ≤ G ∧ G ≤ (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) *
      averagedGramTerm X H D z w).re := by
  dsimp only
  let a := Real.log (D ^ (57 / 100 : ℝ))
  let b := Real.log (D ^ (28 / 25 : ℝ) * Real.log D ^ 2)
  have hDp := (Real.exp_pos _).trans_le hD
  have hL : 1 ≤ Real.log D := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hD
  have ha : 0 ≤ a := by
    rw [show a = Real.log (D ^ (57 / 100 : ℝ)) from rfl, Real.log_rpow hDp]
    positivity
  have hab : a < b := by
    dsimp [a, b]
    apply Real.log_lt_log (by positivity)
    calc
      _ < D ^ (28 / 25 : ℝ) := by
        apply Real.rpow_lt_rpow_of_exponent_lt _ (by norm_num)
        exact (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith)
  let v z n := ν z * Density637.vector X H D z n
  have hf (z w) (n : ℕ) (k : ℝ) :
      ν z * star (ν w) * ((k : ℂ) * Density637.vector X H D z n *
        star (Density637.vector X H D w n)) = (k : ℂ) * v z n * star (v w n) := by
    simp only [v, star_mul]
    ring
  have heq :
      (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) * (∑ n ∈ Density637.support D,
        (Density637.window a b n : ℂ) * Density637.vector X H D z n *
          star (Density637.vector X H D w n))).re =
      (∑ z ∈ s, ∑ w ∈ s, ∑ n ∈ Density637.support D,
        (Density637.window a b n : ℂ) * v z n * star (v w n)).re := by
    simp_rw [mul_sum, hf]
  have hfull :
      (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) * averagedGramTerm X H D z w).re =
        (∑ z ∈ s, ∑ w ∈ s, ∑' n,
          (meanExpWindow a b n : ℂ) * v z n * star (v w n)).re := by
    simp_rw [averagedGramTerm, ← tsum_mul_left, hf]
    rfl
  change 0 ≤ _ ∧ _ ≤ _
  rw [heq, hfull]
  constructor
  · rw [finite_gram_eq]
    exact sum_nonneg fun n hn => mul_nonneg (Density637.window_pos hab
      (Density637.support_pos hn)).le (sq_nonneg _)
  · apply finite_gram_le_weighted_tsum
    · intro n _
      exact (meanExpWindow_bounds ha hab.le n).1
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [meanExpWindow]
      · exact (Density637.window_pos hab hn).le.trans (meanExpWindow_bounds ha hab.le n).1
    · intro z hz w hw
      simpa only [hf] using
        (averaged_gram_summable ha hab.le hDp.le z w (hs z hz) (hs w hw)).mul_left
          (ν z * star (ν w))

/-- Jutila page 54. Unit phases preserve the diagonal. Splitting the
sum into equal and distinct pairs isolates the off diagonal estimate. -/
theorem averaged_gram_split {X H D : ℝ}
    (s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
    (ν : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ) (hν : ∀ z, ‖ν z‖ = 1) :
    (∑ z ∈ s, ∑ w ∈ s, ν z * star (ν w) * averagedGramTerm X H D z w).re =
      (∑ z ∈ s, (averagedGramTerm X H D z z).re) +
      (∑ z ∈ s, ∑ w ∈ s.erase z, ν z * star (ν w) * averagedGramTerm X H D z w).re := by
  classical
  have hself (z) : ν z * star (ν z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]
    norm_num
  rw [← Complex.re_sum, ← Complex.add_re, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [← sum_erase_add _ _ hz, add_comm, hself, one_mul]

/-- Jutila page 48 displays 2.1 and 2.2 and page 50
display 2.11. Move the Mellin integral from the region of absolute
convergence to the line where the L argument has real part one over 200.
The L zero cancels the Gamma pole crossed by this shift. -/
theorem detector_mellin_shift (X H : ℝ) {D : ℝ} (hD : 1 < D) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : χ.LFunction ρ = 0) (hβ : 199 / 200 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) :
    let z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ := ⟨q, χ, ρ⟩
    let Y := D ^ (28 / 25 : ℝ)
    let u := fun t : ℝ => ((1 / 200 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
    (∑' n, Density637.coefficient X H D n * Density637.vector X H D z n) =
      (((q : ℝ) / q.totient / Real.log D : ℝ) : ℂ) *
        (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, χ.LFunction (ρ + u t) * detectorMultiplier D χ (ρ + u t) *
          Complex.Gamma (u t) * (Y : ℂ) ^ u t := by
  dsimp only
  let Y := D ^ (28 / 25 : ℝ)
  let A := ((q : ℝ) / q.totient / Real.log D : ℝ)
  let l (t : ℝ) : ℂ := ((1 / 200 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let r (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  let a := detectorRaw D χ
  have hY : 1 ≤ Y := (Real.one_lt_rpow hD (by norm_num)).le
  have hDiff : Differentiable ℂ (detectorMultiplier D χ) := by
    unfold detectorMultiplier
    apply Differentiable.fun_sum
    intro j hj
    apply Differentiable.div_const
    apply Differentiable.fun_sum
    intro d hd
    apply Differentiable.const_mul
    apply Differentiable.fun_sum
    intro u hu
    have hm := Nat.lcm_pos (mem_Icc.mp hd).1 (detector_subset_prod_pos hu)
    exact (differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast hm.ne'))).const_mul _
  have hshift := detector_integrals_equal hχ hρ hβ hβ1 hDiff
    (B := D ^ (3 / 5 : ℝ)) (by positivity)
    (fun _ hs => detector_multiplier_bound hD χ hs) hY
  have ha0 : a 0 = 0 := by simp [a, detectorRaw, Detector407.sieveCoefficient]
  have ha : Summable (fun n : ℕ => ‖a n * (n : ℂ) ^ (-(ρ + 1))‖) := by
    let C := D ^ (29 / 50 : ℝ) * D ^ (1 / 100 : ℝ)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (((Real.summable_nat_rpow).mpr (by linarith : -(ρ.re + 1) < -1)).mul_left C)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ha0, zero_mul, norm_zero]
      positivity
    · have ha' : ‖a n‖ ≤ C := by
        dsimp [a, detectorRaw, C]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc
          _ ≤ D ^ (29 / 50 : ℝ) * D ^ (1 / 100 : ℝ) * 1 := by
            gcongr
            · exact jutila_sieve_abs837 (by positivity)
                (Real.rpow_lt_rpow_of_exponent_lt hD (by norm_num)) n
            · exact jutila_pseudo_abs837 (by positivity) q n
            · exact DirichletCharacter.norm_le_one χ _
          _ = _ := by ring
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re,
        Complex.add_re, Complex.one_re]
      apply mul_le_mul_of_nonneg_right ha' (by positivity)
  have hre (t : ℝ) : 1 < (ρ + r t).re := by
    change 1 < (ρ + (1 + (t : ℂ) * Complex.I)).re
    simp
    linarith
  have hre' (t : ℝ) :
      (∑' n, a n * (n : ℂ) ^ (-(ρ + r t))) =
        χ.LFunction (ρ + r t) * detectorMultiplier D χ (ρ + r t) :=
    detector_dirichlet_factor hD χ (hre t)
  have hright := detector_mellin_right_line ha0 ρ (by linarith) ha
  dsimp only at hright hshift
  change (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ, (∑' n, a n * (n : ℂ) ^ (-(ρ + r t))) * Complex.Gamma (r t) *
      (Y : ℂ) ^ r t) = ∑' n, a n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) at hright
  simp_rw [hre'] at hright
  change (∫ t : ℝ, χ.LFunction (ρ + l t) * detectorMultiplier D χ (ρ + l t) *
        Complex.Gamma (l t) * (Y : ℂ) ^ l t) =
      ∫ t : ℝ, χ.LFunction (ρ + r t) * detectorMultiplier D χ (ρ + r t) *
        Complex.Gamma (r t) * (Y : ℂ) ^ r t at hshift
  change (∑' n, Density637.coefficient X H D n * Density637.vector X H D ⟨q, χ, ρ⟩ n) =
    (A : ℂ) * (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, χ.LFunction (ρ + l t) * detectorMultiplier D χ (ρ + l t) *
        Complex.Gamma (l t) * (Y : ℂ) ^ l t
  rw [hshift, mul_assoc, hright, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha0, Density637.coefficient, Detector407.sieveCoefficient]
  · rw [jutila_detector_term837 X H D ⟨q, χ, ρ⟩ hn]
    dsimp [A, a, detectorRaw, Y]
    push_cast
    ring

/-- Jutila page 50 display 2.11 and page 52 display 3.2.
After the shift the bound decreases by a fixed power of the family scale.
The proof uses a positive abscissa and the elementary period bound for L. -/
theorem detector_smooth_small :
    ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 D0 : ℝ, ∀ X P : ℝ,
      X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X → D0 ≤ P ^ 2 * T →
      ∀ z ∈ EZero X H T P,
        ‖∑' n, Density637.coefficient X H (P ^ 2 * T) n *
          Density637.vector X H (P ^ 2 * T) z n‖ ≤ Real.exp (-1) / 800 := by
  intro H T hH hT
  let F : ℝ → ℝ := fun t => (1 + |t|) ^ 2 * Real.exp (-(Real.pi / 2) * |t|)
  let Cγ := 1200 * Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  let Cφ := Real.exp 1 * (1 + 1 / Real.log 2)
  let C := Cφ * (1 / (2 * Real.pi)) * (200 * (T + 1) * Cγ * ∫ t, F t)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneglim : Tendsto (fun D : ℝ => C * D ^ (-(11 / 1250) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 1250)).const_mul C
  obtain ⟨D0, hD0⟩ := eventually_atTop.mp <|
    hneglim.eventually (gt_mem_nhds (show 0 < Real.exp (-1) / 800 by positivity))
  obtain ⟨X1, hX1⟩ := bounded_moduli_empty837 H T 1
  refine ⟨max X1 (Real.exp (200 * H)), max (Real.exp 1) D0, ?_⟩
  intro X P hX hP hTP hPX hD z hz
  let D := P ^ 2 * T
  have hDe : Real.exp 1 ≤ D := (le_max_left _ _).trans hD
  have hD1 : 1 < D := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hDe
  have hDp : 0 < D := by linarith
  have hlogD : 1 ≤ Real.log D := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDe
  have hXexp := (le_max_right X1 (Real.exp (200 * H))).trans hX
  have hXp := (Real.exp_pos _).trans_le hXexp
  have hlogX := (Real.le_log_iff_exp_le hXp).mpr hXexp
  have hlogXp : 0 < Real.log X := by linarith
  have hsmallH : H / Real.log X ≤ 1 / 200 := by
    rw [div_le_iff₀ hlogXp]
    linarith
  rcases z with ⟨q, χ, ρ⟩
  have hq : 1 ≤ q := hz.1
  have hqP : (q : ℝ) ≤ P := hz.2.1
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  have hχ : χ ≠ 1 := by
    intro hh
    have hq1 : q = 1 := by
      have hp := hz.2.2.1
      rwa [DirichletCharacter.isPrimitive_def, hh, DirichletCharacter.conductor_one, eq_comm] at hp
    have hzin : (⟨q, χ, ρ⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) ∈ EZero X H T 1 :=
      ⟨hq, by simp [hq1], hz.2.2⟩
    rw [hX1 X 1 ((le_max_left _ _).trans hX) le_rfl] at hzin
    exact hzin.elim
  have hρ0 : χ.LFunction ρ = 0 := by simpa [Lfun, hq0] using hz.2.2.2.1
  have hβ : 199 / 200 ≤ ρ.re := by linarith [hz.2.2.2.2.1]
  have hβ1 : ρ.re ≤ 1 :=
    (ZeroFamily373.primitive_zero_re_lt_one hq χ hz.2.2.1 hz.2.2.2.1).le
  have hτ : |ρ.im| ≤ T := hz.2.2.2.2.2
  have hPD : P ≤ D := by
    dsimp [D]
    linarith [le_mul_of_one_le_right (sq_nonneg P) hT, le_self_pow₀ (by linarith : 1 ≤ P) (by decide : 2 ≠ 0)]
  have hφ : (q : ℝ) / q.totient / Real.log D ≤ Cφ := by
    have hcard := HeathBrown1985.card_primeFactors_mul_log_two_le q hq
    have hlogq : Real.log q ≤ Real.log D :=
      Real.log_le_log (by exact_mod_cast hq) (hqP.trans hPD)
    have hcard' : (q.primeFactors.card : ℝ) ≤ Real.log D / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    unfold Cφ
    rw [div_le_iff₀ (by linarith : 0 < Real.log D)]
    calc
      _ ≤ Real.exp 1 * (1 + (q.primeFactors.card : ℝ)) :=
        HeathBrown1985.div_totient_le q hq
      _ ≤ Real.exp 1 * (Real.log D + Real.log D / Real.log 2) := by gcongr
      _ = _ := by ring
  let u := fun t : ℝ => ((1 / 200 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let Y := D ^ (28 / 25 : ℝ)
  let K := 200 * (T + 1) * Cγ
  have hK : 0 ≤ K := by dsimp [K, Cγ]; positivity
  have hf (t : ℝ) :
      ‖χ.LFunction (ρ + u t) * detectorMultiplier D χ (ρ + u t) *
          Complex.Gamma (u t) * (Y : ℂ) ^ u t‖ ≤
        (K * D ^ (-(11 / 1250) : ℝ)) * F t := by
    have hre : (ρ + u t).re = 1 / 200 := by simp [u]
    have him : (ρ + u t).im = ρ.im + t := by simp [u]
    have hnorm : ‖ρ + u t‖ ≤ (T + 1) * (1 + |t|) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]
      nlinarith [abs_add_le ρ.im t, mul_nonneg (by linarith : 0 ≤ T) (abs_nonneg t)]
    have hL := LeanLab.PNTPort.DirichletZF.norm_LFunction_le hχ
      (s := ρ + u t) (by rw [hre]; norm_num)
    have hL' : ‖χ.LFunction (ρ + u t)‖ ≤ 200 * (q : ℝ) * ((T + 1) * (1 + |t|)) := by
      rw [hre] at hL
      refine hL.trans ?_
      rw [div_eq_mul_inv, show ((1 / 200 : ℝ)⁻¹) = 200 by norm_num]
      convert mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 200 * (q : ℝ)) using 1 <;> ring
    have hY : ‖(Y : ℂ) ^ u t‖ ≤ D ^ (-(28 / 25) * (99 / 100) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by dsimp [Y]; positivity)]
      dsimp [Y, u]
      rw [← Real.rpow_mul hDp.le]
      apply Real.rpow_le_rpow_of_exponent_le hD1.le
      simp
      linarith
    have hM := detector_multiplier_bound hD1 χ (s := ρ + u t) (by rw [hre]; norm_num)
    have hG := detector_gamma_shift_bound hβ hβ1 t
    simp only [norm_mul]
    calc
      _ ≤ (200 * (q : ℝ) * ((T + 1) * (1 + |t|))) * D ^ (3 / 5 : ℝ) *
          (Cγ * ((1 + |t|) * Real.exp (-(Real.pi / 2) * |t|))) *
          D ^ (-(28 / 25) * (99 / 100) : ℝ) := by
        gcongr
      _ = K * ((q : ℝ) * D ^ (3 / 5 : ℝ) *
          D ^ (-(28 / 25) * (99 / 100) : ℝ)) * F t := by dsimp [K, F]; ring
      _ ≤ _ := by
        gcongr
        exact detector_scale_saving (by linarith) hT (Nat.cast_nonneg _) hqP
  have hi : Integrable F := detector_envelope_integrable
  have he : ‖∫ t : ℝ, χ.LFunction (ρ + u t) * detectorMultiplier D χ (ρ + u t) *
          Complex.Gamma (u t) * (Y : ℂ) ^ u t‖ ≤
        (K * D ^ (-(11 / 1250) : ℝ)) * ∫ t, F t := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall hf)
  have hF0 : 0 ≤ ∫ t, F t := integral_nonneg (fun t => by dsimp [F]; positivity)
  have hpoint := detector_mellin_shift X H hD1 hχ hρ0 hβ hβ1
  dsimp only at hpoint
  change ‖∑' n, Density637.coefficient X H D n *
    Density637.vector X H D ⟨q, χ, ρ⟩ n‖ ≤ _
  rw [hpoint, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_div, norm_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Cφ * (1 / (2 * Real.pi)) *
        ((K * D ^ (-(11 / 1250) : ℝ)) * ∫ t, F t) := by gcongr
    _ = C * D ^ (-(11 / 1250) : ℝ) := by dsimp only [C, K]; ring
    _ ≤ _ := (hD0 D ((le_max_right _ _).trans hD)).le

end LeanLab.LPZ2007.SplitDensity837
