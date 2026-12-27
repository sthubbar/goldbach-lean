module

public import Mathlib
public import LeanLab.BHP1997.Route512TotientMean
public import LeanLab.ExceptionalSet.BG2026MinorCont
public import LeanLab.ExceptionalSet.PrimePowers385
public import LeanLab.HardyLittlewood1923.Cover448
public import LeanLab.LanguascoPerelli1996.Arithmetic597
public import LeanLab.LanguascoPerelli1996.Helpers597a_k7q2
public import LeanLab.Tchudakov1938.Positive113

/-!
P0071 Theorem 2, pages 353 and 354.
KPP1993 displays 14 through 16 on page 280 and the corrected major and minor arc estimates.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LanguascoPerelli1996.Decomp597a
open Real Filter Topology ArithmeticFunction MeasureTheory Finset

/-- P0071 page 353, P equals Q times log to minus ten of X. -/
noncomputable def cutoff (X Q : ℝ) : ℝ := Q / Real.log X ^ 10

/-- P0071 page 353, the even integers in the short interval. -/
noncomputable def evenInterval (X H : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈X⌉₊ ⌊X + H⌋₊).filter Even

/-- KPP1993 page 277, translated reduced Farey fractions of bounded denominator. -/
noncomputable def fareyPoints (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc (-(q : ℤ)) (2 * q)).filter fun a => a.natAbs.Coprime q).image
      fun a : ℤ => (a : ℚ) / q

/-- KPP1993 page 277, predecessor in the translated Farey sequence. -/
noncomputable def fareyPrev (N : ℕ) (r : ℚ) : ℚ :=
  let s := (fareyPoints N).filter fun t => t < r
  if h : s.Nonempty then s.max' h else r - 1

/-- KPP1993 page 277, successor in the translated Farey sequence. -/
noncomputable def fareyNext (N : ℕ) (r : ℚ) : ℚ :=
  let s := (fareyPoints N).filter fun t => r < t
  if h : s.Nonempty then s.min' h else r + 1

/-- KPP1993 page 277, the mediant endpoint between adjacent reduced fractions. -/
def mediant (r s : ℚ) : ℚ :=
  (r.num + s.num : ℤ) / ((r.den + s.den : ℕ) : ℚ)

/-- P0071 page 353, one actual Farey arc coefficient of the stopped S squared. -/
noncomputable def arcCoefficient (X Q : ℝ) (m : ℕ) (r : ℚ) : ℂ :=
  ∫ α in (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)..(mediant r (fareyNext ⌊Q⌋₊ r) : ℝ),
    S X α ^ 2 * e (-(m : ℝ) * α)

/-- P0071 page 353, the major arc coefficient over reduced centers from zero inclusive to one exclusive. -/
noncomputable def majorCoefficient (X Q : ℝ) (m : ℕ) : ℂ :=
  ∑ r ∈ (fareyPoints ⌊Q⌋₊).filter (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ cutoff X Q),
    arcCoefficient X Q m r

/-- P0071 page 353, the full Fourier coefficient of the actual stopped S squared. -/
noncomputable def fullCoefficient (X : ℝ) (m : ℕ) : ℂ :=
  ∫ α in (0 : ℝ)..1, S X α ^ 2 * e (-(m : ℝ) * α)

/-- P0071 page 353, complementary minor arc coefficient after one period is dissected. -/
noncomputable def minorCoefficient (X Q : ℝ) (m : ℕ) : ℂ :=
  fullCoefficient X m - majorCoefficient X Q m

/-- P0071 page 353, the actual stopped integer representation count I of m. -/
noncomputable def representationCount (X : ℝ) (m : ℕ) : ℕ :=
  (((Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊) ×ˢ (Finset.Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊)).filter
    fun p => p.1 + p.2 = m).card

/-- KPP1993 page 277 display 3, Ramanujan sum at minus m. -/
noncomputable def ramanujan (q m : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), e (-(m : ℝ) * a / q)

/-- KPP1993 page 279 display 11, actual Ramanujan singular series tail. -/
noncomputable def tail (P : ℝ) (m : ℕ) : ℂ :=
  ∑' q : ℕ, if P < (q : ℝ) then (muPhi q : ℂ) ^ 2 * ramanujan q m else 0

/-- P0071 page 353, the stopped representation count times the full Ramanujan series. -/
noncomputable def mainTerm (X : ℝ) (m : ℕ) : ℂ :=
  (representationCount X m : ℂ) * ∑' q : ℕ, (muPhi q : ℂ) ^ 2 * ramanujan q m

/-- KPP1993 page 279 display 11 and P0071 page 353 display 8, the exact major arc error. -/
noncomputable def majorError (X Q : ℝ) (m : ℕ) : ℂ :=
  mainTerm X m - (representationCount X m : ℂ) * tail (cutoff X Q) m - majorCoefficient X Q m

/-- KPP1993 page 280 display 14, the large divisor envelope. -/
noncomputable def largeDivisor (P : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors.filter (fun d : ℕ => Squarefree d ∧ P < (d : ℝ)), 1 / (Nat.totient d : ℝ)

/-- KPP1993 page 280 display 14, the small divisor envelope including its inverse P factor. -/
noncomputable def smallDivisor (P : ℝ) (m : ℕ) : ℝ :=
  (1 / P) * ∑ d ∈ m.divisors.filter (fun d : ℕ => Squarefree d ∧ (d : ℝ) ≤ P), (d : ℝ) / Nat.totient d

/-- LEAF KPP1993 page 280 display 15. Class EASY.
The inclusive even interval has no more multiples than the corresponding inclusive integer window. -/
theorem leaf_evenInterval_divisor_moment (X H : ℝ) (hH : 0 ≤ H)
    (d : Finset ℕ) (f : ℕ → ℝ) (hd : ∀ k ∈ d, 0 < k) (hf : ∀ k ∈ d, 0 ≤ f k) :
    ∑ m ∈ evenInterval X H, (∑ k ∈ d with k ∣ m, f k) ^ 2 ≤
      ∑ k ∈ d, ∑ l ∈ d, f k * f l * (H / Nat.lcm k l + 2) := by
  have hsub : evenInterval X H ⊆ Icc ⌈X⌉₊ (⌈X⌉₊ + ⌊H⌋₊) := by
    intro m hm
    obtain ⟨hmin, hmax⟩ := mem_Icc.mp (mem_filter.mp hm).1
    refine mem_Icc.mpr ⟨hmin, ?_⟩
    by_cases hXH : 0 ≤ X + H
    · have htop : (m : ℝ) ≤ X + H := (Nat.cast_le.mpr hmax).trans (Nat.floor_le hXH)
      have hdiff : m - ⌈X⌉₊ ≤ ⌊H⌋₊ := by
        apply Nat.le_floor
        rw [Nat.cast_sub hmin]
        linarith [Nat.le_ceil X]
      omega
    · have hz : ⌊X + H⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hz] at hmax
      omega
  calc
    _ ≤ ∑ m ∈ Icc ⌈X⌉₊ (⌈X⌉₊ + ⌊H⌋₊), (∑ k ∈ d with k ∣ m, f k) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ k ∈ d, ∑ l ∈ d, f k * f l * ((⌊H⌋₊ : ℝ) / Nat.lcm k l + 2) :=
      Arithmetic597.divisor_moment_lcm_bound ⌈X⌉₊ ⌊H⌋₊ d f hd hf
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro l hl
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hf k hk) (hf l hl))
      exact add_le_add (div_le_div_of_nonneg_right (Nat.floor_le hH)
        (Nat.cast_nonneg (Nat.lcm k l))) le_rfl

/-- LEAF KPP1993 page 280 displays 14 through 16. Class EASY.
Reindex a sum restricted to multiples of a positive divisor by its natural quotient. -/
theorem leaf_sum_divisible_le (s t : Finset ℕ) (d : ℕ)
    (f g : ℕ → ℝ) (hg : ∀ n ∈ t, 0 ≤ g n)
    (hmap : ∀ n ∈ s, d ∣ n → n / d ∈ t)
    (hterm : ∀ n ∈ s, d ∣ n → f n ≤ g (n / d)) :
    ∑ n ∈ s with d ∣ n, f n ≤ ∑ k ∈ t, g k := by
  let u := s.filter (fun n => d ∣ n)
  have hinj : Set.InjOn (fun n : ℕ => n / d) u := by
    intro n hn m hm heq
    exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
      ((congrArg (fun k => k * d) heq).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  calc
    _ ≤ ∑ n ∈ u, g (n / d) :=
      sum_le_sum (fun n hn => hterm n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    _ = ∑ k ∈ u.image (· / d), g k := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun k hk => by
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
        exact hmap n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
      (fun k hk _ => hg k hk)

/-- LEAF KPP1993 page 280 displays 15 and 16. Class EASY.
A common divisor sum bounds the gcd kernel and then factors into squares. -/
theorem leaf_gcd_kernel_le (s : Finset ℕ) (N : ℕ) (f : ℕ → ℝ)
    (hs : s ⊆ Icc 1 N) (hf : ∀ d ∈ s, 0 ≤ f d) :
    ∑ d ∈ s, ∑ e ∈ s, (d.gcd e : ℝ) * f d * f e ≤
      ∑ r ∈ Icc 1 N, (r : ℝ) * (∑ d ∈ s with r ∣ d, f d) ^ 2 := by
  classical
  let T := Icc 1 N
  have hgc (d e : ℕ) (hd : d ∈ s) (he : e ∈ s) :
      (d.gcd e : ℝ) * f d * f e ≤
        ∑ r ∈ T, if r ∣ d ∧ r ∣ e then (r : ℝ) * f d * f e else 0 := by
    have hd' := mem_Icc.mp (hs hd)
    have hgpos := Nat.gcd_pos_of_pos_left e hd'.1
    have hmem : d.gcd e ∈ T :=
      mem_Icc.mpr ⟨hgpos, (Nat.le_of_dvd hd'.1 (Nat.gcd_dvd_left d e)).trans hd'.2⟩
    have hg : d.gcd e ∣ d ∧ d.gcd e ∣ e := ⟨Nat.gcd_dvd_left d e, Nat.gcd_dvd_right d e⟩
    simpa only [ite_eq_left hg] using
      (single_le_sum (s := T) (f := fun r =>
        if r ∣ d ∧ r ∣ e then (r : ℝ) * f d * f e else 0)
        (fun r _ => by split_ifs <;> positivity [hf d hd, hf e he]) hmem)
  calc
    _ ≤ ∑ d ∈ s, ∑ e ∈ s, ∑ r ∈ T,
        if r ∣ d ∧ r ∣ e then (r : ℝ) * f d * f e else 0 :=
      sum_le_sum (fun d hd => sum_le_sum (fun e he => hgc d e hd he))
    _ = _ := by
      calc
        _ = ∑ r ∈ T, ∑ d ∈ s, ∑ e ∈ s,
            if r ∣ d ∧ r ∣ e then (r : ℝ) * f d * f e else 0 := by
          rw [show (∑ d ∈ s, ∑ e ∈ s, ∑ r ∈ T,
              if r ∣ d ∧ r ∣ e then (r : ℝ) * f d * f e else 0) =
              ∑ d ∈ s, ∑ r ∈ T, ∑ e ∈ s,
                if r ∣ d ∧ r ∣ e then (r : ℝ) * f d * f e else 0 by
            exact sum_congr rfl fun d _ => sum_comm]
          exact sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro r hr
          rw [sq, sum_mul_sum, mul_sum]
          simp only [sum_filter]
          apply sum_congr rfl
          intro d hd
          by_cases hrd : r ∣ d
          · simp only [hrd, true_and, ite_true]
            rw [mul_sum]
            apply sum_congr rfl
            intro e he
            by_cases hre : r ∣ e <;> simp [hre, mul_assoc]
          · simp [hrd]

/-- LEAF KPP1993 page 280 displays 15 and 16. Class EASY.
The reciprocal squared totient moment with numerator r has a logarithmic bound. -/
theorem leaf_totient_sq_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ r ∈ Icc 1 N, (r : ℝ) / (r.totient : ℝ) ^ 2 ≤ C * (1 + Real.log N) := by
  let C := ∑' d : ℕ, LeanLab.Perelli1996.InverseTotient320.correction d / d
  have hC : 0 ≤ C := tsum_nonneg (fun d => div_nonneg (LeanLab.Perelli1996.InverseTotient320.correction_nonneg d) (by positivity))
  refine ⟨C, hC, fun N => ?_⟩
  have hH : ∑ j ∈ Icc 1 N, (1 : ℝ) / j ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  have heq (n : ℕ) (hn : n ∈ Icc 1 N) :
      (n : ℝ) / (n.totient : ℝ) ^ 2 =
        ∑ d ∈ n.divisors, (LeanLab.Perelli1996.InverseTotient320.correction d / (d : ℝ)) * (1 / ((n / d : ℕ) : ℝ)) := by
    have hn0 : 0 < n := (mem_Icc.mp hn).1
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn0).ne'
    have hterm (d : ℕ) (hd : d ∈ n.divisors) :
        (LeanLab.Perelli1996.InverseTotient320.correction d / (d : ℝ)) * (1 / ((n / d : ℕ) : ℝ)) = LeanLab.Perelli1996.InverseTotient320.correction d / (n : ℝ) := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hdR]
      field_simp
    rw [sum_congr rfl hterm, ← sum_div, LeanLab.Perelli1996.InverseTotient320.sum_correction n hn0]
    field_simp
  rw [sum_congr rfl heq]
  calc
    _ ≤ (∑ d ∈ Icc 1 N, LeanLab.Perelli1996.InverseTotient320.correction d / (d : ℝ)) *
        ∑ j ∈ Icc 1 N, (1 : ℝ) / j :=
      LeanLab.PNTPort.BV.sum_divisors_le_mul N _ _
        (fun d => div_nonneg (LeanLab.Perelli1996.InverseTotient320.correction_nonneg d) (by positivity)) (fun _ => by positivity)
    _ ≤ C * (1 + Real.log N) :=
      mul_le_mul (LeanLab.Perelli1996.InverseTotient320.summable_correction_div.sum_le_tsum _ (fun d _ =>
        div_nonneg (LeanLab.Perelli1996.InverseTotient320.correction_nonneg d) (by positivity))) hH
        (sum_nonneg (fun _ _ => by positivity)) hC

/-- LEAF KPP1993 page 280 display 16. Class MEDIUM.
The reciprocal totient gcd sum through N is bounded by a constant times one
plus log N cubed. -/
theorem leaf_small_gcd_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ∑ d ∈ Icc 1 N, ∑ l ∈ Icc 1 N,
        (d.gcd l : ℝ) * (1 / (d.totient : ℝ)) * (1 / (l.totient : ℝ)) ≤
          C * (1 + Real.log N) ^ 3 := by
  obtain ⟨A, hA, hlog⟩ := leaf_totient_sq_log
  obtain ⟨B, hB, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨A * B ^ 2, by positivity, fun N => ?_⟩
  let D := Icc 1 N
  let L := 1 + Real.log (N : ℝ)
  have hL : 0 ≤ L := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [L]
    · have h := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
      dsimp [L]
      linarith
  have hfiber (r : ℕ) (hr : r ∈ D) :
      ∑ d ∈ D with r ∣ d, 1 / (d.totient : ℝ) ≤ (1 / (r.totient : ℝ)) * (B * L) := by
    have hrpos := (mem_Icc.mp hr).1
    calc
      _ ≤ ∑ k ∈ D, (1 / (r.totient : ℝ)) * (1 / (k.totient : ℝ)) := by
        apply leaf_sum_divisible_le D D r _ _ (fun _ _ => by positivity)
        · intro d hd hrd
          have hd' := mem_Icc.mp hd
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd'.1 hrd) hrpos,
            (Nat.div_le_self d r).trans hd'.2⟩
        · intro d hd hrd
          have hd' := mem_Icc.mp hd
          have hk := Nat.div_pos (Nat.le_of_dvd hd'.1 hrd) hrpos
          have hφ : (r.totient : ℝ) * (d / r).totient ≤ d.totient := by
            exact_mod_cast (Nat.totient_super_multiplicative r (d / r)).trans_eq
              (congrArg Nat.totient (Nat.mul_div_cancel' hrd))
          have hrφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hrpos
          have hkφ : (0 : ℝ) < (d / r).totient := by exact_mod_cast Nat.totient_pos.mpr hk
          simpa only [one_div, mul_inv_rev, mul_comm] using
            one_div_le_one_div_of_le (mul_pos hrφ hkφ) hφ
      _ = (1 / (r.totient : ℝ)) * ∑ k ∈ D, 1 / (k.totient : ℝ) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum N) (by positivity)
  calc
    _ ≤ ∑ r ∈ D, (r : ℝ) * (∑ d ∈ D with r ∣ d, 1 / (d.totient : ℝ)) ^ 2 :=
      leaf_gcd_kernel_le D N _ (by rfl) (fun _ _ => by positivity)
    _ ≤ ∑ r ∈ D, (B * L) ^ 2 * ((r : ℝ) / (r.totient : ℝ) ^ 2) := by
      apply sum_le_sum
      intro r hr
      have h := pow_le_pow_left₀ (sum_nonneg (fun _ _ => div_nonneg zero_le_one
        (Nat.cast_nonneg _))) (hfiber r hr) 2
      calc
        _ ≤ (r : ℝ) * ((1 / (r.totient : ℝ)) * (B * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    _ = (B * L) ^ 2 * ∑ r ∈ D, (r : ℝ) / (r.totient : ℝ) ^ 2 := (mul_sum ..).symm
    _ ≤ (B * L) ^ 2 * (A * L) := mul_le_mul_of_nonneg_left (hlog N) (sq_nonneg _)
    _ = _ := by dsimp [L]; ring

/-- LEAF KPP1993 page 280 display 16. Class EASY.
The lcm factor turns the two small totient ratios into the reciprocal totient
gcd kernel. -/
theorem leaf_small_lcm_kernel (d l : ℕ) (hd : 0 < d) (hl : 0 < l) :
    (d : ℝ) / d.totient * ((l : ℝ) / l.totient) / (Nat.lcm d l : ℝ) =
      (d.gcd l : ℝ) * (1 / (d.totient : ℝ)) * (1 / (l.totient : ℝ)) := by
  have hneq : (Nat.lcm d l : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd hl).ne'
  have hg : (d.gcd l : ℝ) * (d.lcm l : ℝ) = (d : ℝ) * (l : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d l
  field_simp
  linear_combination -hg

/-- LEAF KPP1993 page 280 display 15. Class MEDIUM.
A reciprocal totient factor from a large divisor splits off the common gcd.
The remaining cofactor sum is bounded by the reciprocal squared totient tail. -/
theorem leaf_large_cofactor_bound (P K : ℝ) (hP : 0 < P) (hK : 0 ≤ K)
    (hrecip : ∀ x : ℝ, 0 < x → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ x < (n : ℝ)) →
      ∑ n ∈ s, 1 / (n.totient : ℝ) ^ 2 ≤ K / x)
    (s : Finset ℕ) (hs : ∀ d ∈ s, P < (d : ℝ)) {r : ℕ} (hr : 0 < r) :
    ∑ d ∈ s with r ∣ d, 1 / ((d : ℝ) * d.totient) ≤
      if P < (r : ℝ) then 2 * K / ((r : ℝ) * r.totient)
      else K / (P * r.totient) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let u := s.filter (fun d => r ∣ d)
  let t := u.image (· / r)
  let x : ℝ := max (1 / 2) (P / r)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hterm (d : ℕ) (hd : d ∈ s) (hrd : r ∣ d) :
      1 / ((d : ℝ) * d.totient) ≤
        (1 / ((r : ℝ) * r.totient)) * (1 / ((d / r).totient : ℝ) ^ 2) := by
    have hdp : 0 < d := by exact_mod_cast hP.trans (hs d hd)
    have hk := Nat.div_pos (Nat.le_of_dvd hdp hrd) hr
    have hφ : (r.totient : ℝ) * (d / r).totient ≤ d.totient := by
      exact_mod_cast (Nat.totient_super_multiplicative r (d / r)).trans_eq
        (congrArg Nat.totient (Nat.mul_div_cancel' hrd))
    have hrφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
    have hkφ : (0 : ℝ) < (d / r).totient := by exact_mod_cast Nat.totient_pos.mpr hk
    have hmul : (r : ℝ) * ((d / r : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hrd
    have hkφle : ((d / r).totient : ℝ) ≤ (d / r : ℕ) := by exact_mod_cast Nat.totient_le _
    have hle : (r : ℝ) * r.totient * ((d / r).totient : ℝ) ^ 2 ≤ (d : ℝ) * d.totient := by
      calc
        _ = ((r : ℝ) * (d / r).totient) * ((r.totient : ℝ) * (d / r).totient) := by ring
        _ ≤ ((r : ℝ) * (d / r : ℕ)) * d.totient :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkφle hrR.le) hφ (by positivity) (by positivity)
        _ = _ := by rw [hmul]
    calc
      _ ≤ 1 / ((r : ℝ) * r.totient * ((d / r).totient : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hle
      _ = _ := by rw [one_div_mul_one_div]
  have ht (k : ℕ) (hk : k ∈ t) : 0 < k ∧ x < (k : ℝ) := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
    obtain ⟨hds, hrdiv⟩ := mem_filter.mp hd
    have hdp : 0 < d := by exact_mod_cast hP.trans (hs d hds)
    have hq := Nat.div_pos (Nat.le_of_dvd hdp hrdiv) hr
    have hmul : (((d / r : ℕ) : ℝ) * r) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel hrdiv
    exact ⟨hq, max_lt (by
      have : (1 : ℝ) ≤ (d / r : ℕ) := by exact_mod_cast hq
      linarith) ((div_lt_iff₀ hrR).2 (by rw [hmul]; exact hs d hds))⟩
  calc
    _ ≤ ∑ k ∈ t, (1 / ((r : ℝ) * r.totient)) * (1 / (k.totient : ℝ) ^ 2) :=
      leaf_sum_divisible_le s t r _ _ (fun _ _ => by positivity)
        (fun d hd hrd => mem_image_of_mem _ (mem_filter.mpr ⟨hd, hrd⟩)) hterm
    _ = (1 / ((r : ℝ) * r.totient)) * ∑ k ∈ t, 1 / (k.totient : ℝ) ^ 2 := (mul_sum ..).symm
    _ ≤ (1 / ((r : ℝ) * r.totient)) * (K / x) :=
      mul_le_mul_of_nonneg_left (hrecip x hx t ht) (by positivity)
    _ ≤ _ := by
      split_ifs
      · have h := div_le_div_of_nonneg_left hK (by norm_num : (0 : ℝ) < 1 / 2)
          (le_max_left (1 / 2 : ℝ) (P / r))
        calc
          _ ≤ (1 / ((r : ℝ) * r.totient)) * (K / (1 / 2)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring
      · have h := div_le_div_of_nonneg_left hK (div_pos hP hrR)
          (le_max_right (1 / 2 : ℝ) (P / r))
        calc
          _ ≤ (1 / ((r : ℝ) * r.totient)) * (K / (P / r)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by field_simp [hrR.ne', hP.ne']

/-- LEAF KPP1993 page 280 display 15. Class MEDIUM.
The large divisor lcm sum is at most a constant times log P over P squared. -/
theorem leaf_large_gcd_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : ℝ) (N : ℕ), Real.exp 1 ≤ P →
      ∑ d ∈ (Icc 1 N).filter (fun d : ℕ => P < (d : ℝ)),
        ∑ l ∈ (Icc 1 N).filter (fun l : ℕ => P < (l : ℝ)),
          (d.gcd l : ℝ) * (1 / ((d : ℝ) * d.totient)) * (1 / ((l : ℝ) * l.totient)) ≤
            C * Real.log P / P ^ 2 := by
  obtain ⟨K, hK, hrecip⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  obtain ⟨A, hA, hlog⟩ := leaf_totient_sq_log
  refine ⟨K ^ 2 * (2 * A + 4 * K), by positivity, fun P N hP => ?_⟩
  let T := Icc 1 N
  let D := T.filter (fun d : ℕ => P < (d : ℝ))
  let f : ℕ → ℝ := fun d => 1 / ((d : ℝ) * d.totient)
  have hPpos := (Real.exp_pos 1).trans_le hP
  have hL : 1 ≤ Real.log P := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hP
  let E := T.filter (fun r : ℕ => (r : ℝ) ≤ P)
  have hD (r : ℕ) (hr : r ∈ D) : 0 < r ∧ P < (r : ℝ) :=
    ⟨(mem_Icc.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩
  have hEsum : ∑ r ∈ E, (r : ℝ) / (r.totient : ℝ) ^ 2 ≤ 2 * A * Real.log P := by
    have hN : 0 < ⌊P⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ P by push_cast; linarith [Real.exp_one_gt_two])
    calc
      _ ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, (r : ℝ) / (r.totient : ℝ) ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro r hr
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hr).1).1, Nat.le_floor (mem_filter.mp hr).2⟩
      _ ≤ A * (1 + Real.log (⌊P⌋₊ : ℝ)) := hlog _
      _ ≤ _ := by
        have h := Real.log_le_log (show (0 : ℝ) < ⌊P⌋₊ by exact_mod_cast hN)
          (Nat.floor_le hPpos.le)
        nlinarith [mul_nonneg hA (sub_nonneg.mpr h)]
  have hDsum : ∑ r ∈ D, 1 / ((r : ℝ) * (r.totient : ℝ) ^ 2) ≤ K / P ^ 2 := by
    calc
      _ ≤ ∑ r ∈ D, (1 / P) * (1 / (r.totient : ℝ) ^ 2) := by
        apply sum_le_sum
        intro r hr
        have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (hD r hr).1
        calc
          _ ≤ 1 / (P * (r.totient : ℝ) ^ 2) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right (hD r hr).2.le (sq_nonneg _))
          _ = _ := by rw [one_div_mul_one_div]
      _ = (1 / P) * ∑ r ∈ D, 1 / (r.totient : ℝ) ^ 2 := (mul_sum ..).symm
      _ ≤ (1 / P) * (K / P) :=
        mul_le_mul_of_nonneg_left (hrecip P hPpos D hD) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ r ∈ T, (r : ℝ) * (∑ d ∈ D with r ∣ d, f d) ^ 2 :=
      leaf_gcd_kernel_le D N f (filter_subset _ _) (fun _ _ => by positivity)
    _ ≤ ∑ r ∈ T, if P < (r : ℝ) then
        4 * K ^ 2 * (1 / ((r : ℝ) * (r.totient : ℝ) ^ 2))
        else (K / P) ^ 2 * ((r : ℝ) / (r.totient : ℝ) ^ 2) := by
      apply sum_le_sum
      intro r hr
      have h := leaf_large_cofactor_bound P K hPpos hK.le hrecip D (fun d hd => (hD d hd).2)
        (mem_Icc.mp hr).1
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) h 2) (Nat.cast_nonneg r)
      apply hh.trans_eq
      have hpos : 0 < r := (mem_Icc.mp hr).1
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      split_ifs <;> (field_simp [hrR, hPpos.ne'] <;> ring)
    _ = 4 * K ^ 2 * (∑ r ∈ D, 1 / ((r : ℝ) * (r.totient : ℝ) ^ 2)) +
        (K / P) ^ 2 * (∑ r ∈ E, (r : ℝ) / (r.totient : ℝ) ^ 2) := by
      rw [sum_ite, mul_sum, mul_sum]
      simp only [D, E, not_lt]
    _ ≤ 4 * K ^ 2 * (K / P ^ 2) + (K / P) ^ 2 * (2 * A * Real.log P) :=
      add_le_add (mul_le_mul_of_nonneg_left hDsum (by positivity))
        (mul_le_mul_of_nonneg_left hEsum (by positivity))
    _ ≤ 4 * K ^ 2 * (K / P ^ 2) * Real.log P + (K / P) ^ 2 * (2 * A * Real.log P) := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hL) le_rfl
    _ = _ := by ring

/-- LEAF KPP1993 page 280 display 15. Class EASY.
The lcm factor becomes the gcd divided by the product of the two denominators. -/
theorem leaf_large_lcm_kernel (d l : ℕ) (hd : 0 < d) (hl : 0 < l) :
    (1 / (d.totient : ℝ)) * (1 / (l.totient : ℝ)) / (Nat.lcm d l : ℝ) =
      (d.gcd l : ℝ) * (1 / ((d : ℝ) * d.totient)) * (1 / ((l : ℝ) * l.totient)) := by
  have hneq : (Nat.lcm d l : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd hl).ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hg : (d.gcd l : ℝ) * (d.lcm l : ℝ) = (d : ℝ) * (l : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d l
  field_simp
  linear_combination -hg

/-- LEAF KPP1993 page 280 display 14. Class EASY.
The absolute value of a weighted coefficient is bounded by the reciprocal of
the totient of the gcd times the reciprocal squared totient of the cofactor. -/
theorem leaf_ramanujan_gcd_bound (q m : ℕ) (hq : 0 < q) :
    ‖(muPhi q : ℂ) ^ 2 * ramanujan q m‖ ≤
      1 / ((q.gcd m).totient : ℝ) * (1 / ((q / q.gcd m).totient : ℝ) ^ 2) := by
  have heq : ramanujan q m = LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q (-((m : ℕ) : ℤ)) := by
    unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
    apply sum_congr rfl
    intro a ha
    unfold e LeanLab.Perelli1996.Kernel.e
    push_cast
    congr 1
    ring
  rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs _ _ hq, Int.natAbs_neg, Int.natAbs_natCast]
  unfold muPhi
  push_cast
  rw [div_pow]
  apply (LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q m hq).trans
  let d := q.gcd m
  let r := q / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hq
  have hdiv : d ∣ q := Nat.gcd_dvd_left q m
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hq hdiv) hd
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hφ : (d.totient : ℝ) * r.totient ≤ q.totient := by
    exact_mod_cast (Nat.totient_super_multiplicative d r).trans_eq
      (congrArg Nat.totient (Nat.mul_div_cancel' hdiv))
  change 1 / ((q.totient : ℝ) * r.totient) ≤
    1 / (d.totient : ℝ) * (1 / (r.totient : ℝ) ^ 2)
  calc
    _ ≤ 1 / (((d.totient : ℝ) * r.totient) * r.totient) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hφ hφr.le)
    _ = _ := by ring

/-- LEAF KPP1993 page 280 display 14. Class MEDIUM.
Group the finite absolute tail by its squarefree gcd. For each gcd use the
reciprocal squared totient estimate on the admissible cofactors. -/
theorem leaf_finite_ramanujan_envelope (P : ℝ) (hP : 0 < P) (m : ℕ) (hm : 0 < m)
    (K : ℝ) (hK : 0 ≤ K)
    (hrecip : ∀ x : ℝ, 0 < x → ∀ s : Finset ℕ,
      (∀ n ∈ s, 0 < n ∧ x < (n : ℝ)) →
      ∑ n ∈ s, 1 / (n.totient : ℝ) ^ 2 ≤ K / x) (s : Finset ℕ) :
    ∑ q ∈ s, ‖if P < (q : ℝ) then (muPhi q : ℂ) ^ 2 * ramanujan q m else 0‖ ≤
      K * (2 * largeDivisor P m + smallDivisor P m) := by
  classical
  let D := m.divisors.filter Squarefree
  let cut : Finset ℕ := s.filter (fun q : ℕ => P < (q : ℝ) ∧ Squarefree q)
  let f : ℕ → ℝ := fun q => ‖(muPhi q : ℂ) ^ 2 * ramanujan q m‖
  have hsupport :
      (∑ q ∈ s, ‖if P < (q : ℝ) then (muPhi q : ℂ) ^ 2 * ramanujan q m else 0‖) =
        ∑ q ∈ cut, f q := by
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    by_cases hp : P < (q : ℝ)
    · by_cases hs : Squarefree q
      · simp [f, hp, hs]
      · simp [f, hp, hs, muPhi, moebius_eq_zero_of_not_squarefree hs]
    · simp [f, hp]
  rw [hsupport, ← sum_fiberwise_of_maps_to
    (g := fun q => q.gcd m) (t := D) (fun q hq => by
      have hsq := (mem_filter.mp hq).2.2
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q m, hm.ne'⟩,
        Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left q m) hsq⟩) f]
  have hfiber (d : ℕ) (hd : d ∈ D) :
      ∑ q ∈ cut with q.gcd m = d, f q ≤
        if P < (d : ℝ) then 2 * K * (1 / (d.totient : ℝ))
        else K / P * ((d : ℝ) / d.totient) := by
    have hdpos := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    let u := cut.filter (fun q => q.gcd m = d)
    let t := u.image (· / d)
    let x : ℝ := max (1 / 2) (P / d)
    have hx : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hqt (q : ℕ) (hq : q ∈ u) : 0 < q / d ∧ x < ((q / d : ℕ) : ℝ) := by
      obtain ⟨hqS, hgd⟩ := mem_filter.mp hq
      obtain ⟨hPq, hsq⟩ := (mem_filter.mp hqS).2
      have hdvd : d ∣ q := hgd ▸ Nat.gcd_dvd_left q m
      have hpos := Nat.div_pos (Nat.le_of_dvd hsq.ne_zero.bot_lt hdvd) hdpos
      refine ⟨hpos, max_lt (by
        have : (1 : ℝ) ≤ (q / d : ℕ) := by exact_mod_cast hpos
        linarith) ?_⟩
      have hmul : ((q / d : ℕ) : ℝ) * d = q := by exact_mod_cast Nat.div_mul_cancel hdvd
      exact (div_lt_iff₀ hdR).2 (by rw [hmul]; exact hPq)
    have hle : (∑ q ∈ u, f q) ≤ (1 / (d.totient : ℝ)) * (K / x) := by
      calc
        _ ≤ ∑ k ∈ t, (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ) ^ 2) := by
          have hfilter : u.filter (fun q => d ∣ q) = u := by
            apply filter_eq_self.mpr
            intro q hq
            exact (mem_filter.mp hq).2 ▸ Nat.gcd_dvd_left q m
          rw [← hfilter] at ⊢
          apply leaf_sum_divisible_le u t d f _ (fun k _ => by positivity)
            (fun q hq _ => mem_image_of_mem _ hq)
          intro q hq _
          have hg := (mem_filter.mp hq).2
          have hqpos := (mem_filter.mp (mem_filter.mp hq).1).2.2.ne_zero.bot_lt
          simpa only [f, hg] using leaf_ramanujan_gcd_bound q m hqpos
        _ = (1 / (d.totient : ℝ)) * ∑ k ∈ t, 1 / (k.totient : ℝ) ^ 2 :=
          (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hrecip x hx t (fun k hk => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
          exact hqt q hq)) (by positivity)
    refine hle.trans ?_
    split_ifs with hdP
    · have h := div_le_div_of_nonneg_left hK (by norm_num : (0 : ℝ) < 1 / 2)
        (le_max_left (1 / 2 : ℝ) (P / d))
      calc
        _ ≤ (1 / (d.totient : ℝ)) * (K / (1 / 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    · have h := div_le_div_of_nonneg_left hK (div_pos hP hdR)
        (le_max_right (1 / 2 : ℝ) (P / d))
      calc
        _ ≤ (1 / (d.totient : ℝ)) * (K / (P / d)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by field_simp [hdR.ne', hP.ne']
  refine (sum_le_sum hfiber).trans_eq ?_
  rw [sum_ite]
  unfold largeDivisor smallDivisor
  simp only [D, filter_filter, not_lt, ← mul_sum]
  ring

/-- LEAF P0071 page 353 before display 7. Class EASY.
Orthogonality on one full period extracts the convolution of a finite
sequence at the given integer index. -/
theorem leaf_finite_fourier_coefficient (W : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :
    (∫ α in (0 : ℝ)..1, (∑ n ∈ W, (w n : ℂ) * e ((n : ℝ) * α)) ^ 2 *
      e (-(m : ℝ) * α)) =
      ∑ p ∈ ((W ×ˢ W).filter fun p : ℕ × ℕ => p.1 + p.2 = m), (w p.1 : ℂ) * w p.2 := by
  have hexpand (α : ℝ) : (∑ n ∈ W, (w n : ℂ) * e ((n : ℝ) * α)) ^ 2 * e (-(m : ℝ) * α) =
      ∑ n ∈ W, ∑ k ∈ W, ((w n : ℂ) * w k) *
        LeanLab.ExceptionalSet.BG2026.eC ((((n : ℤ) + k - m : ℤ) : ℝ) * α) := by
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl (fun n _ => ?_)
    rw [sum_mul]
    refine sum_congr rfl (fun k _ => ?_)
    have hphase : e ((n : ℝ) * α) * e ((k : ℝ) * α) * e (-(m : ℝ) * α) =
        LeanLab.ExceptionalSet.BG2026.eC ((((n : ℤ) + k - m : ℤ) : ℝ) * α) := by
      unfold e LeanLab.ExceptionalSet.BG2026.eC
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hphase]
    ring
  simp_rw [hexpand]
  rw [LeanLab.ExceptionalSet.BG2026.integral_double_sum, Finset.sum_filter, Finset.sum_product]
  refine sum_congr rfl (fun n _ => sum_congr rfl (fun k _ => ?_))
  by_cases h : n + k = m
  · have hi : (n : ℤ) + k - m = 0 := by omega
    simp [h, hi]
  · have hi : (n : ℤ) + k - m ≠ 0 := by omega
    simp [h, hi]

/-- LEAF P0071 page 353 before display 7. Class EASY.
Extract the stopped Lambda convolution by orthogonality on one full period. -/
theorem leaf_fullCoefficient_eq (X : ℝ) (m : ℕ) :
    fullCoefficient X m =
      ∑ p ∈ ((Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊ ×ˢ Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊).filter
        fun p : ℕ × ℕ => p.1 + p.2 = m), (Λ p.1 : ℂ) * Λ p.2 :=
  leaf_finite_fourier_coefficient _ (fun n => Λ n) m

/-- LEAF P0071 page 354 after display 10. Class EASY.
Dropping the stopping interval can only increase the nonnegative Lambda sum. -/
theorem leaf_fullCoefficient_le_r2 (X : ℝ) (m : ℕ) :
    ‖fullCoefficient X m‖ ≤ LeanLab.ExceptionalSet.BG2026.r2 m := by
  rw [leaf_fullCoefficient_eq]
  let W := Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊
  let s := (W ×ˢ W).filter (fun p : ℕ × ℕ => p.1 + p.2 = m)
  change ‖∑ p ∈ s, (Λ p.1 : ℂ) * Λ p.2‖ ≤ _
  have hsum :
      (∑ p ∈ s, Λ p.1 * Λ p.2) = ∑ n ∈ s.image Prod.fst, Λ n * Λ (m - n) := by
    have hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hpm := (mem_filter.mp hp).2
      have hqm := (mem_filter.mp hq).2
      apply Prod.ext heq
      change p.1 = q.1 at heq
      omega
    rw [sum_image hinj]
    apply sum_congr rfl
    intro p hp
    have hm := (mem_filter.mp hp).2
    rw [show m - p.1 = p.2 by omega]
  have hsub : s.image Prod.fst ⊆ range (m + 1) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have hm := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  have hnonneg : 0 ≤ ∑ p ∈ s, Λ p.1 * Λ p.2 := by
    exact sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hsum, LeanLab.ExceptionalSet.BG2026.r2]
  exact sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

/-- LEAF P0071 page 354 after display 10. Class EASY.
For sufficiently large indices the proper prime power contribution is smaller
than any fixed positive multiple of the index. -/
theorem leaf_exceptional_r2_eventually_small (η : ℝ) (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ¬ IsGoldbachSum m → LeanLab.ExceptionalSet.BG2026.r2 m ≤ η * m := by
  have hlo := isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 2 (by norm_num)
  have hb := hlo.bound (show 0 < η / 4 by positivity)
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hnat
  refine ⟨max m₀ 1, fun m hm hbad => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hb := hm₀ m ((le_max_left _ _).trans hm)
  rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * Real.sqrt (m : ℝ) by positivity)
  have heq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := Real.mul_self_sqrt hmpos.le
  calc
    _ ≤ 4 * √(m : ℝ) * Real.log (m : ℝ) ^ 2 := LeanLab.ExceptionalSet.BG2026.Supply385.r2_le_sqrt_log_sq hm1 hbad
    _ ≤ (4 * √(m : ℝ)) * (η / 4 * √(m : ℝ)) := hmul
    _ = _ := by linear_combination η * heq

/-- LEAF KPP1993 page 277 display 3. Class EASY.
The natural reduced representatives give the standard additive character sum over units. -/
theorem leaf_ramanujan_eq_residueSum (q : ℕ+) (m : ℕ) :
    ramanujan q m = LeanLab.Tchudakov1938.Decomp113.residueSum m q := by
  classical
  haveI : NeZero (q : ℕ) := ⟨q.property.ne'⟩
  unfold ramanujan LeanLab.Tchudakov1938.Decomp113.residueSum
  refine sum_bij (fun a ha => ZMod.unitOfCoprime a (mem_filter.mp ha).2)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have hv := congrArg (fun u : (ZMod (q : ℕ))ˣ => (u : ZMod (q : ℕ)).val) hab
    simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt
      (mem_range.mp (mem_filter.mp ha).1), ZMod.val_natCast_of_lt
      (mem_range.mp (mem_filter.mp hb).1)] using hv
  · intro u hu
    refine ⟨(u : ZMod (q : ℕ)).val, mem_filter.mpr
      ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩, ?_⟩
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro a ha
    rw [ZMod.coe_unitOfCoprime]
    have hz : -(m : ZMod (q : ℕ)) * (a : ZMod (q : ℕ)) =
        (((-(m : ℤ) * (a : ℤ)) : ℤ) : ZMod (q : ℕ)) := by push_cast; rfl
    rw [hz, ZMod.stdAddChar_coe]
    unfold e
    congr 1
    push_cast
    ring

/-- LEAF KPP1993 page 279 display 11. Class EASY.
The signed Ramanujan term with its Mobius and totient weight agrees with the Euler coefficient. -/
theorem leaf_ramanujan_weight_eq (q m : ℕ) :
    (muPhi q : ℂ) ^ 2 * ramanujan q m = LeanLab.Tchudakov1938.Euler113.coefficientNat m q := by
  by_cases hq : q = 0
  · subst q
    simp [muPhi, LeanLab.Tchudakov1938.Euler113.coefficientNat]
  · have hr := leaf_ramanujan_eq_residueSum ⟨q, Nat.pos_of_ne_zero hq⟩ m
    change ramanujan q m = LeanLab.Tchudakov1938.Decomp113.residueSum m ⟨q, Nat.pos_of_ne_zero hq⟩ at hr
    rw [hr, LeanLab.Tchudakov1938.Euler113.coefficientNat, dif_neg hq]
    unfold LeanLab.Tchudakov1938.Decomp113.coefficient muPhi
    push_cast
    rw [div_pow]
    rfl

/-- LEAF P0071 page 353 before display 7. Class EASY.
The full Ramanujan series for each positive even argument has real part at least one half. -/
theorem leaf_positive_even_series (m : ℕ) (hm : 0 < m) (he : Even m) :
    (1 / 2 : ℝ) ≤ (∑' q : ℕ, (muPhi q : ℂ) ^ 2 * ramanujan q m).re := by
  simp_rw [leaf_ramanujan_weight_eq]
  rw [← LeanLab.Tchudakov1938.Euler113.tsum_positive_eq_nat m hm]
  exact LeanLab.Tchudakov1938.Positive113.singular_series_lower m hm he

/-- LEAF P0071 page 353 immediately before display 9. Class EASY.
The elementary polynomial is a consecutive interval kernel with natural start and length. -/
theorem leaf_Tsum_eq_kernel (X α : ℝ) :
    Tsum X α = LeanLab.Perelli1996.Kernel.T ⌈X / 4⌉₊ (⌊2 * X⌋₊ + 1 - ⌈X / 4⌉₊) α := by
  let a := ⌈X / 4⌉₊
  let b := ⌊2 * X⌋₊
  let M := b + 1 - a
  have hset : Icc a b = (range M).image (fun n => a + n) := by
    ext n
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨hna, hnb⟩
      exact ⟨n - a, by dsimp [M]; omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      dsimp [M] at hj
      omega
  unfold Tsum LeanLab.Perelli1996.Kernel.T
  change (∑ n ∈ Icc a b, e ((n : ℝ) * α)) =
    ∑ n ∈ range M, LeanLab.Perelli1996.Kernel.e (((a + n : ℕ) : ℝ) * α)
  rw [hset, sum_image (fun n _ k _ h => Nat.add_left_cancel h)]
  apply sum_congr rfl
  intro n hn
  unfold e LeanLab.Perelli1996.Kernel.e
  congr 1
  push_cast
  ring

/-- LEAF P0071 page 353 immediately before display 9. Class EASY.
The elementary polynomial has squared mass at most five X on a symmetric
interval of radius at most one half. -/
theorem leaf_Tsum_local_mass (X t : ℝ) (hX : 16 ≤ X) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ η in (-t)..t, ‖Tsum X η‖ ^ 2) ≤ 5 * X := by
  have hcont : Continuous (fun η : ℝ => ‖Tsum X η‖ ^ 2) := by unfold Tsum e; fun_prop
  have hM : ((⌊2 * X⌋₊ + 1 - ⌈X / 4⌉₊ : ℕ) : ℝ) ≤ 2 * X + 1 := by
    have h : ((⌊2 * X⌋₊ + 1 - ⌈X / 4⌉₊ : ℕ) : ℝ) ≤
        (↑(⌊2 * X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    push_cast at h
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * X)]
  calc
    _ ≤ ∫ η in (-(1 / 2) : ℝ)..(1 / 2), ‖Tsum X η‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) ht'
        (Eventually.of_forall (fun _ => sq_nonneg _)) (hcont.intervalIntegrable _ _)
    _ ≤ 2 * (⌊2 * X⌋₊ + 1 - ⌈X / 4⌉₊ : ℕ) := by
      simp_rw [leaf_Tsum_eq_kernel]
      simpa only [neg_div] using LeanLab.Perelli1996.Kernel.integral_norm_T_sq_le_two_mul
        ⌈X / 4⌉₊ (⌊2 * X⌋₊ + 1 - ⌈X / 4⌉₊)
    _ ≤ _ := by linarith

/-- LEAF P0071 page 353 before display 9. Class EASY.
The squared local mass of S is controlled by the squared remainder plus the
elementary polynomial contribution. -/
theorem leaf_local_S_mass_le (X Q : ℝ) (q a : ℕ) (hqQ : 2 ≤ (q : ℝ) * Q)
    (hX : 16 ≤ X) :
    (∫ η in (-(1 / (q * Q)))..(1 / (q * Q)), ‖S X ((a : ℝ) / q + η)‖ ^ 2) ≤
      2 * Ival X Q q a + 10 * X * (muPhi q) ^ 2 := by
  let t := 1 / ((q : ℝ) * Q)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqQ
  have hR : Continuous (fun η : ℝ => ‖R X η q a‖ ^ 2) := by unfold R S Tsum e; fun_prop
  have hT : Continuous (fun η : ℝ => ‖Tsum X η‖ ^ 2) := by unfold Tsum e; fun_prop
  have hS : Continuous (fun η : ℝ => ‖S X ((a : ℝ) / q + η)‖ ^ 2) := by unfold S e; fun_prop
  have hnorm (η : ℝ) : ‖S X ((a : ℝ) / q + η)‖ ^ 2 ≤
      2 * ‖R X η q a‖ ^ 2 + (2 * (muPhi q) ^ 2) * ‖Tsum X η‖ ^ 2 := by
    have heq : S X ((a : ℝ) / q + η) = R X η q a + (muPhi q : ℂ) * Tsum X η := by
      unfold R
      ring
    have h := norm_add_le (R X η q a) ((muPhi q : ℂ) * Tsum X η)
    rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have habs : (|muPhi q| * ‖Tsum X η‖) ^ 2 = (muPhi q) ^ 2 * ‖Tsum X η‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖R X η q a‖ - |muPhi q| * ‖Tsum X η‖)]
  calc
    _ ≤ ∫ η in (-t)..t, 2 * ‖R X η q a‖ ^ 2 + (2 * (muPhi q) ^ 2) * ‖Tsum X η‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hS.intervalIntegrable _ _)
        (((continuous_const.mul hR).add (continuous_const.mul hT)).intervalIntegrable _ _)
      exact fun η _ => hnorm η
    _ = 2 * Ival X Q q a + (2 * (muPhi q) ^ 2) * ∫ η in (-t)..t, ‖Tsum X η‖ ^ 2 := by
      have hRi : IntervalIntegrable (fun η => 2 * ‖R X η q a‖ ^ 2) volume (-t) t :=
        (continuous_const.mul hR).intervalIntegrable _ _
      have hTi : IntervalIntegrable (fun η => (2 * muPhi q ^ 2) * ‖Tsum X η‖ ^ 2) volume (-t) t :=
        (continuous_const.mul hT).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hRi hTi]
      simp only [intervalIntegral.integral_const_mul, Ival, t]
    _ ≤ 2 * Ival X Q q a + (2 * (muPhi q) ^ 2) * (5 * X) := by
      gcongr
      exact leaf_Tsum_local_mass X t hX ht ht'
    _ = _ := by ring

/-- LEAF P0071 page 353 before display 9. Class EASY.
Above the minor cutoff the squared Mobius over totient factor is at most a
constant times log squared X over the cutoff squared. -/
theorem leaf_minor_totient_weight (X P : ℝ) (q : ℕ) (hP : Real.exp 1 ≤ P)
    (hq : P < (q : ℝ)) (hqX : (q : ℝ) ≤ X) :
    (muPhi q) ^ 2 ≤ (2 / Real.log 2) ^ 2 * Real.log X ^ 2 / P ^ 2 := by
  have hPpos := (Real.exp_pos 1).trans_le hP
  have hq2 : 2 ≤ q := by
    have h : (2 : ℝ) ≤ q := by linarith [Real.exp_one_gt_two]
    exact_mod_cast h
  have hqR : (0 : ℝ) < q := by linarith
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith [Real.exp_one_gt_two])
  have hf := LeanLab.Tchudakov1938.Decomp113b.totient_log_lower q hq2
  have hlog := Real.log_le_log hqR hqX
  have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hpoint : |muPhi q| ≤ (2 / Real.log 2) * Real.log X / P := by
    calc
      _ ≤ 1 / (q.totient : ℝ) := by
        rw [muPhi, abs_div, abs_of_nonneg hφ.le]
        exact div_le_div_of_nonneg_right hμ hφ.le
      _ ≤ (2 / Real.log 2) * Real.log X / P := by
        have hfirst : (Real.log 2 / 2) * P ≤ (q.totient : ℝ) * Real.log X :=
          (mul_le_mul_of_nonneg_left hq.le (by positivity)).trans
            (hf.trans (mul_le_mul_of_nonneg_left hlog hφ.le))
        apply (div_le_div_iff₀ hφ hPpos).mpr
        rw [one_mul]
        have hh := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2 / Real.log 2 by positivity)
        field_simp [hlog2.ne'] at hh ⊢
        nlinarith
  calc
    _ = |muPhi q| ^ 2 := (sq_abs _).symm
    _ ≤ ((2 / Real.log 2) * Real.log X / P) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hpoint 2
    _ = _ := by ring

/-- LEAF KPP1993 page 277 display 2. Class EASY.
A translated cell coefficient is the sum of its elementary model,
squared remainder and mixed term. -/
theorem leaf_major_cell_expansion (X u v : ℝ) (m q a : ℕ) :
    (∫ η in u..v, S X ((a : ℝ) / q + η) ^ 2 * e (-(m : ℝ) * ((a : ℝ) / q + η))) =
      (∫ η in u..v, ((muPhi q : ℂ) * Tsum X η) ^ 2 * e (-(m : ℝ) * ((a : ℝ) / q + η))) +
      (∫ η in u..v, R X η q a ^ 2 * e (-(m : ℝ) * ((a : ℝ) / q + η))) +
      (∫ η in u..v, 2 * (muPhi q : ℂ) * Tsum X η * R X η q a *
        e (-(m : ℝ) * ((a : ℝ) / q + η))) := by
  let P : ℝ → ℂ := fun η => e (-(m : ℝ) * ((a : ℝ) / q + η))
  let g : ℝ → ℂ := fun η => ((muPhi q : ℂ) * Tsum X η) ^ 2 * P η
  let j : ℝ → ℂ := fun η => R X η q a ^ 2 * P η
  let k : ℝ → ℂ := fun η => 2 * (muPhi q : ℂ) * Tsum X η * R X η q a * P η
  have hg : Continuous g := by unfold g P Tsum e; fun_prop
  have hj : Continuous j := by unfold j P R S Tsum e; fun_prop
  have hk : Continuous k := by unfold k P R S Tsum e; fun_prop
  change (∫ η in u..v, S X ((a : ℝ) / q + η) ^ 2 * P η) =
    (∫ η in u..v, g η) + (∫ η in u..v, j η) + (∫ η in u..v, k η)
  have hgj : IntervalIntegrable (fun η => g η + j η) volume u v :=
    (hg.add hj).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    ← intervalIntegral.integral_add hgj (hk.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro η _
  dsimp only [g, j, k, R]
  ring

/-- P0071 page 353 display 8 and KPP1993 page 277 display 2.
Integrate the squared elementary model over the actual major Farey cells. -/
noncomputable def majorModelCoefficient (X Q : ℝ) (m : ℕ) : ℂ :=
  ∑ r ∈ (fareyPoints ⌊Q⌋₊).filter
      (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ cutoff X Q),
    ∫ α in (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)..(mediant r (fareyNext ⌊Q⌋₊ r) : ℝ),
      ((muPhi r.den : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α)

/-- LEAF KPP1993 page 277 displays 2 and 3. Class EASY.
The exact stopped unweighted coefficient on the centered period is the
ordered representation count. -/
theorem leaf_centered_Tsum_coefficient (X : ℝ) (m : ℕ) :
    (∫ η in (-(1 / 2) : ℝ)..(1 / 2), Tsum X η ^ 2 * e (-(m : ℝ) * η)) =
      (representationCount X m : ℂ) := by
  have he (z : ℤ) (η : ℝ) : e ((z : ℝ) * (η + 1)) = e ((z : ℝ) * η) := by
    unfold e
    have hh : 2 * (π : ℂ) * Complex.I * (↑((z : ℝ) * (η + 1)) : ℂ) =
        2 * (π : ℂ) * Complex.I * (↑((z : ℝ) * η) : ℂ) + (z : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [hh, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper : Function.Periodic (fun η : ℝ => Tsum X η ^ 2 * e (-(m : ℝ) * η)) 1 := by
    intro η
    dsimp only
    have hT : Tsum X (η + 1) = Tsum X η := by
      unfold Tsum
      apply sum_congr rfl
      intro n hn
      rw [show e ((n : ℝ) * (η + 1)) = e ((n : ℝ) * η) by exact_mod_cast he (n : ℤ) η]
    have hE : e (-(m : ℝ) * (η + 1)) = e (-(m : ℝ) * η) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using he (-(m : ℤ)) η
    rw [hT, hE]
  have hi := hper.intervalIntegral_add_eq (-(1 / 2) : ℝ) 0
  norm_num only [show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num, zero_add] at hi
  rw [hi]
  have h := leaf_finite_fourier_coefficient (Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊) (fun _ => 1) m
  simpa [Tsum, representationCount, sum_const, nsmul_eq_mul] using h

/-- LEAF KPP1993 page 277 displays 2 and 3. Class EASY.
Completing a possibly asymmetric elementary arc with both radii at least
delta to the centered period costs at most one over twice delta. -/
theorem leaf_Tsum_tail_completion (X : ℝ) (m : ℕ) (δ l u : ℝ) (hδ : 0 < δ)
    (hl : δ ≤ l) (hu : δ ≤ u) (hl' : l ≤ 1 / 2) (hu' : u ≤ 1 / 2) :
    ‖(∫ η in (-l)..u, Tsum X η ^ 2 * e (-(m : ℝ) * η)) - (representationCount X m : ℂ)‖ ≤
      1 / (2 * δ) := by
  let f : ℝ → ℂ := fun η => Tsum X η ^ 2 * e (-(m : ℝ) * η)
  have hf : Continuous f := by unfold f Tsum e; fun_prop
  have hnorm (η : ℝ) : ‖f η‖ = ‖Tsum X η‖ ^ 2 := by
    rw [show f η = Tsum X η ^ 2 * LeanLab.ExceptionalSet.BG2026.eC (-(m : ℝ) * η) by rfl,
      norm_mul, norm_pow, LeanLab.ExceptionalSet.BG2026.norm_eC, mul_one]
  have hh : (∫ η in (-(1 / 2) : ℝ)..(-l), f η) + (∫ η in (-l)..u, f η) +
      (∫ η in u..(1 / 2), f η) = (representationCount X m : ℂ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    exact leaf_centered_Tsum_coefficient X m
  change ‖(∫ η in (-l)..u, f η) - (representationCount X m : ℂ)‖ ≤ _
  have he : (∫ η in (-l)..u, f η) - (representationCount X m : ℂ) =
      -((∫ η in (-(1 / 2) : ℝ)..(-l), f η) + ∫ η in u..(1 / 2), f η) := by
    linear_combination hh
  have hcont : Continuous (fun η : ℝ => ‖Tsum X η‖ ^ 2) := by unfold Tsum e; fun_prop
  have ha := intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume)
    (by linarith : -(1 / 2 : ℝ) ≤ -l)
  have hb := intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hu'
  simp only [hnorm] at ha hb
  have ha' : (∫ η in (-(1 / 2) : ℝ)..(-l), ‖Tsum X η‖ ^ 2) ≤
      ∫ η in (-(1 / 2) : ℝ)..(-δ), ‖Tsum X η‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Eventually.of_forall (fun _ => sq_nonneg _)) (hcont.intervalIntegrable _ _)
  have hb' : (∫ η in u..(1 / 2 : ℝ), ‖Tsum X η‖ ^ 2) ≤
      ∫ η in δ..(1 / 2 : ℝ), ‖Tsum X η‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hu hu' le_rfl
      (Eventually.of_forall (fun _ => sq_nonneg _)) (hcont.intervalIntegrable _ _)
  have hk :
      (∫ η in (-(1 / 2) : ℝ)..(-δ), ‖Tsum X η‖ ^ 2) +
      (∫ η in δ..(1 / 2 : ℝ), ‖Tsum X η‖ ^ 2) ≤ 1 / (2 * δ) := by
    simp_rw [leaf_Tsum_eq_kernel]
    simpa only [neg_div] using LeanLab.Perelli1996.Kernel.integral_norm_T_sq_two_tails
      ⌈X / 4⌉₊ (⌊2 * X⌋₊ + 1 - ⌈X / 4⌉₊) hδ (hl.trans hl')
  rw [he, norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add (ha.trans ha') (hb.trans hb')).trans hk)

/-- LEAF KPP1993 page 277 displays 2 and 3. Class EASY.
The two relative cell radii are at least one over twice q Q
and at most half a period. -/
theorem leaf_farey_relative_widths (Q : ℝ) (hQ : 2 ≤ Q) (p q : ℕ)
    (hq : 1 ≤ q) (hqQ : q ≤ ⌊Q⌋₊) (hp : p < q) (hc : p.Coprime q) :
    let r : ℚ := (p : ℚ) / q
    let l : ℝ := (r : ℝ) - (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)
    let u : ℝ := (mediant r (fareyNext ⌊Q⌋₊ r) : ℝ) - (r : ℝ)
    1 / (2 * (q : ℝ) * Q) ≤ l ∧ l ≤ 1 / 2 ∧
      1 / (2 * (q : ℝ) * Q) ≤ u ∧ u ≤ 1 / 2 := by
  let N := ⌊Q⌋₊
  let r : ℚ := (p : ℚ) / q
  have hN2 : 2 ≤ N := Nat.le_floor (by exact hQ)
  have hN1 : 1 ≤ N := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNQ : (N : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (show 0 < q from hq)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hp.le)
  have hreduced : r.den = q := LeanLab.HardyLittlewood1923.Geometry448.center_den hq hc
  obtain ⟨hpL, hpR, hpLN, hpRN⟩ :=
    LeanLab.HardyLittlewood1923.Decomp296Farey.farey_neighbors (r := r) hN1 hr0 hr1
  have hgapL := (LeanLab.HardyLittlewood1923.Decomp296Farey.mediant_gaps hpL).2
  have hgapR := (LeanLab.HardyLittlewood1923.Decomp296Farey.mediant_gaps hpR).1
  have hdenL : ((LeanLab.HardyLittlewood1923.Decomp276a.fareyPrev N r).den : ℝ) ≤ Q :=
    (Nat.cast_le.mpr hpLN).trans hNQ
  have hdenR : ((LeanLab.HardyLittlewood1923.Decomp276a.fareyNext N r).den : ℝ) ≤ Q :=
    (Nat.cast_le.mpr hpRN).trans hNQ
  have hqQR : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hqQ).trans hNQ
  have hL : 1 / (2 * (q : ℝ) * Q) ≤ (r : ℝ) - (mediant (fareyPrev N r) r : ℝ) := by
    change 1 / (2 * (q : ℝ) * Q) ≤ (r : ℝ) -
      (LeanLab.HardyLittlewood1923.Decomp276a.mediant
        (LeanLab.HardyLittlewood1923.Decomp276a.fareyPrev N r) r : ℝ)
    rw [hreduced, Nat.cast_add] at hgapL
    apply (one_div_le_one_div_of_le (by positivity) ?_).trans hgapL
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hdenL hqQR) (by positivity : 0 ≤ (q : ℝ))]
  have hR : 1 / (2 * (q : ℝ) * Q) ≤ (mediant r (fareyNext N r) : ℝ) - (r : ℝ) := by
    change 1 / (2 * (q : ℝ) * Q) ≤
      (LeanLab.HardyLittlewood1923.Decomp276a.mediant r
        (LeanLab.HardyLittlewood1923.Decomp276a.fareyNext N r) : ℝ) - (r : ℝ)
    rw [hreduced, Nat.cast_add] at hgapR
    apply (one_div_le_one_div_of_le (by positivity) ?_).trans hgapR
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hqQR hdenR) (by positivity : 0 ≤ (q : ℝ))]
  obtain ⟨huL, huR⟩ := LeanLab.HardyLittlewood1923.Decomp354h.arc_upper_widths hN1 hq hqQ hp hc
  have hL' : -(LeanLab.HardyLittlewood1923.Decomp276a.arcLeft N p q) =
      (2 * π) * ((r : ℝ) - (mediant (fareyPrev N r) r : ℝ)) := by
    change -(2 * π * (↑(mediant (fareyPrev N r) r - r) : ℝ)) = _
    push_cast
    ring
  have hR' : LeanLab.HardyLittlewood1923.Decomp276a.arcRight N p q =
      (2 * π) * ((mediant r (fareyNext N r) : ℝ) - (r : ℝ)) := by
    change 2 * π * (↑(mediant r (fareyNext N r) - r) : ℝ) = _
    push_cast
    rfl
  have hhalf : 1 / ((q : ℝ) * N) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (hNR.trans (le_mul_of_one_le_left (by positivity) hqR))
  have hπ : 0 < 2 * π := by positivity
  rw [hL', div_eq_mul_one_div] at huL
  rw [hR', div_eq_mul_one_div] at huR
  exact ⟨hL, ((mul_le_mul_iff_right₀ hπ).mp huL).trans hhalf,
    hR, ((mul_le_mul_iff_right₀ hπ).mp huR).trans hhalf⟩

/-- LEAF KPP1993 page 277 displays 2 and 3. Class EASY.
The completed elementary coefficient at a reduced center differs from
the cell coefficient by at most q Q times the squared Mobius over totient weight. -/
theorem leaf_major_model_cell (X Q : ℝ) (m p q : ℕ) (hQ : 2 ≤ Q)
    (hq : 1 ≤ q) (hqQ : q ≤ ⌊Q⌋₊) (hp : p < q) (hc : p.Coprime q) :
    let r : ℚ := (p : ℚ) / q
    ‖(representationCount X m : ℂ) * ((muPhi q : ℂ) ^ 2 * e (-(m : ℝ) * r)) -
      (∫ α in (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)..(mediant r (fareyNext ⌊Q⌋₊ r) : ℝ),
        ((muPhi q : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α))‖ ≤
      (muPhi q) ^ 2 * (q * Q) := by
  let r : ℚ := (p : ℚ) / q
  let a : ℝ := mediant (fareyPrev ⌊Q⌋₊ r) r
  let b : ℝ := mediant r (fareyNext ⌊Q⌋₊ r)
  let l : ℝ := (r : ℝ) - a
  let u : ℝ := b - r
  let δ : ℝ := 1 / (2 * (q : ℝ) * Q)
  let c := (muPhi q : ℂ) ^ 2 * e (-(m : ℝ) * r)
  let f : ℝ → ℂ := fun η => Tsum X η ^ 2 * e (-(m : ℝ) * η)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hQpos : 0 < Q := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨hl, hl', hu, hu'⟩ := leaf_farey_relative_widths Q hQ p q hq hqQ hp hc
  have hmodel : (∫ α in a..b, ((muPhi q : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α)) =
      c * (∫ η in (-l)..u, f η) := by
    have hshift := intervalIntegral.integral_comp_sub_right (a := a) (b := b)
      (f := fun η => c * f η) (r : ℝ)
    have hleft : a - (r : ℝ) = -l := by dsimp [l]; ring
    rw [hleft] at hshift
    change _ = c * (∫ η in (-l)..(b - (r : ℝ)), f η)
    rw [← intervalIntegral.integral_const_mul, ← hshift]
    apply intervalIntegral.integral_congr
    intro α _
    have he : e (-(m : ℝ) * α) = e (-(m : ℝ) * r) * e (-(m : ℝ) * (α - r)) := by
      unfold e
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only
    rw [he]
    dsimp [c, f]
    ring
  change ‖(representationCount X m : ℂ) * c - _‖ ≤ _
  rw [hmodel, mul_comm (representationCount X m : ℂ) c, ← mul_sub, norm_mul, norm_sub_rev]
  have hc' : ‖c‖ = (muPhi q) ^ 2 := by
    dsimp [c]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [show e (-(m : ℝ) * r) = LeanLab.ExceptionalSet.BG2026.eC (-(m : ℝ) * r) by rfl,
      LeanLab.ExceptionalSet.BG2026.norm_eC, mul_one]
  rw [hc']
  have htail := leaf_Tsum_tail_completion X m δ l u hδ hl hu hl' hu'
  have hδeq : 1 / (2 * δ) = (q : ℝ) * Q := by
    dsimp [δ]
    field_simp
  rw [hδeq] at htail
  exact mul_le_mul_of_nonneg_left htail (sq_nonneg _)

/-- LEAF KPP1993 page 277 displays 2 and 3. Class EASY.
Each rational center through a denominator cutoff has one reduced residue representation. -/
theorem leaf_farey_centers_reindex {N M : ℕ} (hMN : M ≤ N) {A : Type*}
    [AddCommMonoid A] (f : ℚ → A) :
    ∑ r ∈ (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ r.den ≤ M), f r =
      ∑ q ∈ Icc 1 M, ∑ p ∈ (range q).filter (fun p => p.Coprime q), f ((p : ℚ) / q) := by
  classical
  rw [← sum_sigma (Icc 1 M) (fun q => (range q).filter (fun p => p.Coprime q))
    (fun i : Σ _ : ℕ, ℕ => f ((i.2 : ℚ) / i.1))]
  symm
  refine sum_bij (fun i _ => (i.2 : ℚ) / i.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hqi, hpi⟩ := mem_sigma.mp hi
    obtain ⟨hq, hqM⟩ := mem_Icc.mp hqi
    obtain ⟨hp, hc⟩ := mem_filter.mp hpi
    have hpr := mem_range.mp hp
    have hqpos : (0 : ℚ) < i.1 := by exact_mod_cast (show 0 < i.1 from hq)
    exact mem_filter.mpr ⟨LeanLab.HardyLittlewood1923.Geometry448.center_mem
      hq (hqM.trans hMN) hpr hc, by positivity,
      (div_lt_one hqpos).mpr (by exact_mod_cast hpr),
      (LeanLab.HardyLittlewood1923.Geometry448.center_den hq hc).le.trans hqM⟩
  · rintro ⟨q, p⟩ hi ⟨s, t⟩ hj he
    have hqi := (mem_Icc.mp (mem_sigma.mp hi).1).1
    have hsj := (mem_Icc.mp (mem_sigma.mp hj).1).1
    have hci := (mem_filter.mp (mem_sigma.mp hi).2).2
    have hcj := (mem_filter.mp (mem_sigma.mp hj).2).2
    obtain ⟨hpt, hqs⟩ := LeanLab.HardyLittlewood1923.Geometry448.center_injective hqi hsj hci hcj he
    change q = s at hqs
    change p = t at hpt
    subst s
    subst t
    rfl
  · intro r hr
    obtain ⟨hrF, hr₀, hr₁, hrM⟩ := mem_filter.mp hr
    obtain ⟨p, q, hq, hqN, hp, hc, heq⟩ :=
      LeanLab.HardyLittlewood1923.Cover448.point_representation hrF hr₀ hr₁
    refine ⟨⟨q, p⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq, ?_⟩,
      mem_filter.mpr ⟨mem_range.mpr hp, hc⟩⟩, heq⟩
    rw [← LeanLab.HardyLittlewood1923.Geometry448.center_den hq hc, heq]
    exact hrM

/-- LEAF KPP1993 page 277 displays 2 and 3. Class MEDIUM.
Completing the elementary cell integrals to a full period costs at most
a constant times the cutoff times the Farey order. -/
theorem leaf_major_model_completion :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Q : ℝ, 16 ≤ X →
      Real.exp 1 ≤ cutoff X Q → Q ≤ X ^ (1 / 2 : ℝ) / 2 →
      ∀ m ∈ evenInterval X (4 * Q ^ 2),
        ‖(representationCount X m : ℂ) *
            (∑ q ∈ range (⌊cutoff X Q⌋₊ + 1), (muPhi q : ℂ) ^ 2 * ramanujan q m) -
          majorModelCoefficient X Q m‖ ≤ B * cutoff X Q * Q := by
  obtain ⟨B, hB, htot⟩ := LeanLab.BHP1997.Section2MS.totient_ratio_sq_mean512
  refine ⟨B, hB, ?_⟩
  intro X Q hX hP hQ m hm
  let P := cutoff X Q
  let N := ⌊Q⌋₊
  let M := ⌊P⌋₊
  have hPpos : 0 < P := (Real.exp_pos 1).trans_le hP
  have hlog : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show (3 : ℝ) ≤ X by linarith))
  have hQpos : 0 < Q := (div_pos_iff_of_pos_right (by positivity : 0 < Real.log X ^ 10)).mp hPpos
  have hPQ : P ≤ Q := div_le_self hQpos.le (one_le_pow₀ hlog)
  have hQ2 : 2 ≤ Q := Real.exp_one_gt_two.le.trans (hP.trans hPQ)
  have hMN : M ≤ N := Nat.floor_mono hPQ
  let F := (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ r.den ≤ M)
  let g : ℚ → ℂ := fun r =>
    (representationCount X m : ℂ) * ((muPhi r.den : ℂ) ^ 2 * e (-(m : ℝ) * r))
  let model : ℚ → ℂ := fun r =>
    ∫ α in (mediant (fareyPrev N r) r : ℝ)..(mediant r (fareyNext N r) : ℝ),
      ((muPhi r.den : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α)
  have hf : (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ P) = F := by
    ext r
    simp only [F, M, mem_filter, Nat.le_floor_iff hPpos.le]
  have hmain : (representationCount X m : ℂ) *
      (∑ q ∈ range (M + 1), (muPhi q : ℂ) ^ 2 * ramanujan q m) = ∑ r ∈ F, g r := by
    have hrange : range (M + 1) = insert 0 (Icc 1 M) := by
      ext q
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hrange, sum_insert (by simp), leaf_farey_centers_reindex hMN g]
    have hzero : (muPhi 0 : ℂ) ^ 2 * ramanujan 0 m = 0 := by simp [ramanujan]
    rw [hzero, zero_add]
    simp only [mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [ramanujan, mul_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hden := LeanLab.HardyLittlewood1923.Geometry448.center_den (mem_Icc.mp hq).1
      (mem_filter.mp hp).2
    simp only [g, hden, Rat.cast_div, Rat.cast_natCast]
    congr 3
    ring
  have hg (r : ℚ) (hr : r ∈ F) : ‖g r - model r‖ ≤ (muPhi r.den) ^ 2 * (r.den * Q) := by
    obtain ⟨hrF, hr0, hr1, _⟩ := mem_filter.mp hr
    obtain ⟨p, q, hq, hqN, hp, hcop, heq⟩ :=
      LeanLab.HardyLittlewood1923.Cover448.point_representation hrF hr0 hr1
    rw [← heq]
    have hden := LeanLab.HardyLittlewood1923.Geometry448.center_den hq hcop
    simpa only [g, model, hden] using leaf_major_model_cell X Q m p q hQ2 hq hqN hp hcop
  have hmass : ∑ r ∈ F, (muPhi r.den) ^ 2 * (r.den * Q) ≤ B * P * Q := by
    rw [leaf_farey_centers_reindex hMN (fun r => (muPhi r.den) ^ 2 * (r.den * Q))]
    calc
      _ ≤ ∑ q ∈ Icc 1 M, Q * ((q : ℝ) / q.totient) ^ 2 := by
        apply sum_le_sum
        intro q hq
        have hq₁ := (mem_Icc.mp hq).1
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq₁
        have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
        have hratio : 1 ≤ (q : ℝ) / q.totient := (one_le_div hφ).mpr hφq
        have hmu : muPhi q ^ 2 ≤ 1 / (q.totient : ℝ) ^ 2 := by
          have h : |((moebius q : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast abs_moebius_le_one (n := q)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs, one_pow] at hsq
          rw [muPhi, div_pow]
          exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
        have hcard : ((range q).filter (fun p => p.Coprime q)).card = q.totient := by
          simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
        have heq :
            (∑ p ∈ (range q).filter (fun p => p.Coprime q),
              (muPhi (((p : ℚ) / q).den)) ^ 2 * ((((p : ℚ) / q).den : ℕ) * Q)) =
                (q.totient : ℝ) * (muPhi q ^ 2 * (q * Q)) := by
          rw [show (∑ p ∈ (range q).filter (fun p => p.Coprime q),
              (muPhi (((p : ℚ) / q).den)) ^ 2 * ((((p : ℚ) / q).den : ℕ) * Q)) =
                ∑ _p ∈ (range q).filter (fun p => p.Coprime q), muPhi q ^ 2 * (q * Q) by
            apply sum_congr rfl
            intro p hp
            rw [LeanLab.HardyLittlewood1923.Geometry448.center_den hq₁ (mem_filter.mp hp).2]]
          simp only [sum_const, hcard, nsmul_eq_mul]
        rw [heq]
        calc
          _ ≤ (q.totient : ℝ) * ((1 / (q.totient : ℝ) ^ 2) * (q * Q)) := by gcongr
          _ = Q * ((q : ℝ) / q.totient) := by field_simp [hφ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hQpos.le
      _ = Q * ∑ q ∈ Icc 1 M, ((q : ℝ) / q.totient) ^ 2 := (mul_sum ..).symm
      _ ≤ Q * (B * M) := mul_le_mul_of_nonneg_left (htot M) hQpos.le
      _ ≤ Q * (B * P) := by gcongr; exact Nat.floor_le hPpos.le
      _ = _ := by ring
  change ‖(representationCount X m : ℂ) *
    (∑ q ∈ range (M + 1), (muPhi q : ℂ) ^ 2 * ramanujan q m) - majorModelCoefficient X Q m‖ ≤ B * P * Q
  rw [hmain, majorModelCoefficient]
  change ‖(∑ r ∈ F, g r) - ∑ r ∈ (fareyPoints N).filter
    (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ P), model r‖ ≤ _
  rw [hf, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum hg).trans hmass)

/-- LEAF KPP1993 page 279 display 11. Class EASY.
Absolute convergence identifies the whole singular series minus its tail
with the finite sum through the cutoff. -/
theorem leaf_truncated_singular_series (P : ℝ) (hP : 0 ≤ P) (m : ℕ) (hm : 0 < m) :
    (∑' q : ℕ, (muPhi q : ℂ) ^ 2 * ramanujan q m) - tail P m =
      ∑ q ∈ range (⌊P⌋₊ + 1), (muPhi q : ℂ) ^ 2 * ramanujan q m := by
  let a : ℕ → ℂ := fun q => (muPhi q : ℂ) ^ 2 * ramanujan q m
  have hsum : Summable a := by
    simp only [a, leaf_ramanujan_weight_eq]
    exact (LeanLab.Tchudakov1938.Euler113.summable_norm_coefficientNat m hm).of_norm
  have h := hsum.sum_add_tsum_compl (s := range (⌊P⌋₊ + 1))
  unfold tail
  change (∑' q, a q) - (∑' q : ℕ, if P < (q : ℝ) then a q else 0) = _
  have heq : (∑' q : ℕ, if P < (q : ℝ) then a q else 0) =
      ∑' q : ℕ, (↑(range (⌊P⌋₊ + 1)) : Set ℕ)ᶜ.indicator a q := by
    apply tsum_congr
    intro q
    have hmem : q ∈ range (⌊P⌋₊ + 1) ↔ (q : ℝ) ≤ P := by
      rw [mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hP]
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, hmem, not_le]
  rw [_root_.tsum_subtype] at h
  rw [heq, ← h, add_sub_cancel_right]


/-- KPP1995 corrigendum pages 215 and 216 display 18.
The minor cells in the translated Farey period beginning at the left endpoint of the zero cell. -/
noncomputable def minorRegion (X Q : ℝ) : Set ℝ :=
  ⋃ r ∈ (fareyPoints ⌊Q⌋₊).filter (fun r => 0 ≤ r ∧ r < 1 ∧ cutoff X Q < (r.den : ℝ)),
    Set.Ioc (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ) (mediant r (fareyNext ⌊Q⌋₊ r) : ℝ)

/-- LEAF KPP1995 corrigendum page 215 display 18. Class MEDIUM.
The complementary minor coefficient is the integral over the actual minor cells. -/
theorem leaf_minorCoefficient_integral (X Q : ℝ) (m : ℕ) (hQ : 1 ≤ Q) :
    minorCoefficient X Q m = ∫ α in minorRegion X Q, S X α ^ 2 * e (-(m : ℝ) * α) := by
  classical
  let N := ⌊Q⌋₊
  let F := (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1)
  let c (r : ℚ) : ℝ := mediant (fareyPrev N r) r
  let d (r : ℚ) : ℝ := mediant r (fareyNext N r)
  let A (r : ℚ) : Set ℝ := Set.Ioc (c r) (d r)
  let f : ℝ → ℂ := fun α => S X α ^ 2 * e (-(m : ℝ) * α)
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ)
  have hf : Continuous f := by unfold f S e; fun_prop
  have hneigh (r : ℚ) (hr : r ∈ F) : c r ≤ d r := by
    obtain ⟨_, hr0, hr1⟩ := mem_filter.mp hr
    obtain ⟨hl, hu, _, _⟩ :=
      LeanLab.HardyLittlewood1923.Decomp296Farey.farey_neighbors hN hr0 hr1.le
    have hL := (LeanLab.HardyLittlewood1923.Geometry448.mediant_strict hl).2
    have hR := (LeanLab.HardyLittlewood1923.Geometry448.mediant_strict hu).1
    dsimp [c, d]
    exact_mod_cast (hL.trans hR).le
  have hdj : (F : Set ℚ).PairwiseDisjoint A := by
    intro r hr s hs hne
    have hr0 := (mem_filter.mp hr).2.1
    have hs0 := (mem_filter.mp hs).2.1
    have hr1 := (mem_filter.mp hr).2.2.le
    have hs1 := (mem_filter.mp hs).2.2.le
    rcases lt_or_gt_of_ne hne with hrs | hsr
    · have h := LeanLab.HardyLittlewood1923.Geometry448.mediant_order hN
        (mem_filter.mp hr).1 (mem_filter.mp hs).1 hr0 hs1 hrs
      exact Set.Ioc_disjoint_Ioc_of_le (show d r ≤ c s by dsimp [c, d]; exact_mod_cast h)
    · have h := LeanLab.HardyLittlewood1923.Geometry448.mediant_order hN
        (mem_filter.mp hs).1 (mem_filter.mp hr).1 hs0 hr1 hsr
      exact (Set.Ioc_disjoint_Ioc_of_le (show d s ≤ c r by dsimp [c, d]; exact_mod_cast h)).symm
  have hmeas (r : ℚ) : MeasurableSet (A r) := measurableSet_Ioc
  have hint (r : ℚ) : IntegrableOn f (A r) :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpartition : (⋃ r ∈ F, A r) = Set.Ioc (c 0) (c 0 + 1) :=
    LeanLab.HardyLittlewood1923.Cover448.rational_cover hN
  have he (z : ℤ) (α : ℝ) : e ((z : ℝ) * (α + 1)) = e ((z : ℝ) * α) := by
    unfold e
    have hz : 2 * (π : ℂ) * Complex.I * (↑((z : ℝ) * (α + 1)) : ℂ) =
        2 * (π : ℂ) * Complex.I * (↑((z : ℝ) * α) : ℂ) + (z : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [hz, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper : Function.Periodic f 1 := by
    intro α
    dsimp only [f]
    have hS : S X (α + 1) = S X α := by
      unfold S
      apply sum_congr rfl
      intro n _
      rw [show e ((n : ℝ) * (α + 1)) = e ((n : ℝ) * α) by exact_mod_cast he (n : ℤ) α]
    have hm : e (-(m : ℝ) * (α + 1)) = e (-(m : ℝ) * α) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using he (-(m : ℤ)) α
    rw [hS, hm]
  have hfull : (∑ r ∈ F, ∫ α in A r, f α) = fullCoefficient X m := by
    rw [← integral_biUnion_finset F (fun r _ => hmeas r) hdj (fun r _ => hint r),
      hpartition, ← intervalIntegral.integral_of_le (by linarith : c 0 ≤ c 0 + 1)]
    simpa only [fullCoefficient, f, zero_add] using hper.intervalIntegral_add_eq (c 0) 0
  let M := F.filter (fun r => (r.den : ℝ) ≤ cutoff X Q)
  let U := F.filter (fun r => ¬ (r.den : ℝ) ≤ cutoff X Q)
  have hmaj : majorCoefficient X Q m = ∑ r ∈ M, ∫ α in A r, f α := by
    unfold majorCoefficient
    apply sum_congr
    · ext r
      simp only [F, M, N, mem_filter, and_assoc]
    · intro r hr
      exact intervalIntegral.integral_of_le (hneigh r (mem_filter.mp hr).1)
  have hmin : (∫ α in minorRegion X Q, f α) = ∑ r ∈ U, ∫ α in A r, f α := by
    have hset : minorRegion X Q = ⋃ r ∈ U, A r := by
      unfold minorRegion
      simp only [U, F, filter_filter, not_le, and_assoc, A, c, d, N]
    rw [hset]
    apply integral_biUnion_finset U (fun r _ => hmeas r) ?_ (fun r _ => hint r)
    intro r hr s hs hrs
    exact hdj (mem_filter.mp hr).1 (mem_filter.mp hs).1 hrs
  change minorCoefficient X Q m = ∫ α in minorRegion X Q, f α
  rw [minorCoefficient, ← hfull, hmaj, hmin]
  rw [← sum_filter_add_sum_filter_not F (fun r : ℚ => (r.den : ℝ) ≤ cutoff X Q)]
  change ((∑ r ∈ M, ∫ α in A r, f α) + ∑ r ∈ U, ∫ α in A r, f α) -
    (∑ r ∈ M, ∫ α in A r, f α) = _
  abel

/-- LEAF KPP1995 corrigendum page 215 before display 18. Class EASY.
The one period squared mass of the stopped prime polynomial is at most
a constant times X log X. -/
theorem leaf_S_squared_mass (X : ℝ) (hX : 16 ≤ X) :
    (∫ η in (0 : ℝ)..1, ‖S X η‖ ^ 2) ≤ 24 * X * Real.log X := by
  let W := Icc ⌈X / 4⌉₊ ⌊2 * X⌋₊
  have hXpos : 0 < X := by linarith
  have hS (η : ℝ) : S X η =
      ∑ n ∈ W, (Λ n : ℂ) * LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η) := by
    unfold S W
    apply sum_congr rfl
    intro n _
    congr 1
    unfold e LeanLab.Perelli1996.Kernel.e
    push_cast
    ring
  have hparseval : (∫ η in (0 : ℝ)..1, ‖S X η‖ ^ 2) = ∑ n ∈ W, Λ n ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    simp_rw [hS]
    exact LeanLab.Perelli1996.Parseval103.integral_norm_sum_sq W (fun n => Λ n)
  have hlow : 0 < ⌈X / 4⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hW (n : ℕ) (hn : n ∈ W) : n ∈ Ioc 0 ⌊2 * X⌋₊ :=
    mem_Ioc.mpr ⟨hlow.trans_le (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
  have hbound (n : ℕ) (hn : n ∈ W) : Λ n ≤ Real.log (2 * X) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp (hW n hn)).1
    have hnX : (n : ℝ) ≤ 2 * X :=
      (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    exact vonMangoldt_le_log.trans (Real.log_le_log hnR hnX)
  have hlog : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ X)]
  rw [hparseval]
  calc
    _ ≤ ∑ n ∈ W, Real.log (2 * X) * Λ n := by
      apply sum_le_sum
      intro n hn
      simpa only [sq] using mul_le_mul_of_nonneg_right (hbound n hn) vonMangoldt_nonneg
    _ = Real.log (2 * X) * ∑ n ∈ W, Λ n := (mul_sum ..).symm
    _ ≤ Real.log (2 * X) * Chebyshev.psi (2 * X) := by
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by linarith))
      exact sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ 2 * Real.log X * (12 * X) := by
      have hlogpos : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      apply mul_le_mul hlog _ (Chebyshev.psi_nonneg _) (by positivity)
      have hlog2 : Real.log 2 ≤ 1 := by
        simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          Real.exp_one_gt_two.le
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith
      exact (Chebyshev.psi_le_const_mul_self (x := 2 * X) (by positivity)).trans (by nlinarith)
    _ = _ := by ring

/-- LEAF KPP1995 corrigendum page 216 display 18. Class MEDIUM.
The two widths of a mediant between adjacent fractions are bounded using
one more than the Farey order in the denominator. -/
theorem leaf_mediant_upper_succ {N : ℕ} (hN : 0 < N) {r s : ℚ}
    (hr : r.den ≤ N) (hs : s.den ≤ N)
    (hno : ∀ t : ℚ, t.den ≤ N → r < t → t < s → False) :
    (mediant r s : ℝ) - r ≤ 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) ∧
      (s : ℝ) - mediant r s ≤ 1 / ((s.den : ℝ) * ((N : ℝ) + 1)) := by
  let x : ℝ := mediant r s
  let D : ℝ := (N : ℝ) + 1
  have hD : 0 < D := by positivity
  have hpos (t : ℚ) : (0 : ℝ) < t.den := by exact_mod_cast t.pos
  have hclose (u t : ℚ) (hu : u.den ≤ N)
      (ht : |x - (t : ℝ)| ≤ 1 / ((t.den : ℝ) * D))
      (hx : 1 / ((u.den : ℝ) * D) < x - (u : ℝ)) : u < t := by
    by_contra! hn
    rcases hn.lt_or_eq with hlt | rfl
    · have hden : (u.den : ℝ) ≤ D := by
        have : (u.den : ℝ) ≤ N := by exact_mod_cast hu
        dsimp [D]
        linarith
      have h := LeanLab.HardyLittlewood1923.Decomp354h.rational_gap hlt
      have hinv := one_div_le_one_div_of_le (mul_pos (hpos t) (hpos u))
        (mul_le_mul_of_nonneg_left hden (hpos t).le)
      have habs := le_abs_self (x - (t : ℝ))
      have hx0 : (u : ℝ) < x := sub_pos.mp
        ((one_div_pos.mpr (mul_pos (hpos u) hD)).trans hx)
      have hgap : 1 / ((t.den : ℝ) * D) < x - (t : ℝ) :=
        (hinv.trans h).trans_lt (by linarith only [hx0])
      exact (not_lt_of_ge (habs.trans ht)) hgap
    · linarith only [hx, ht, le_abs_self (x - (t : ℝ))]
  have hbal := LeanLab.HardyLittlewood1923.Decomp354h.mediant_balance r s
  change (r.den : ℝ) * (x - r) = (s.den : ℝ) * (s - x) at hbal
  have hLr : 0 < (r.den : ℝ) * D := mul_pos (hpos r) hD
  have hRr : 0 < (s.den : ℝ) * D := mul_pos (hpos s) hD
  have heq : (x - r) * ((r.den : ℝ) * D) = (s - x) * ((s.den : ℝ) * D) := by
    calc
      _ = ((r.den : ℝ) * (x - r)) * D := by ring
      _ = ((s.den : ℝ) * (s - x)) * D := by rw [hbal]
      _ = _ := by ring
  have himp : (1 / ((r.den : ℝ) * D) < x - r) ↔
      (1 / ((s.den : ℝ) * D) < (s : ℝ) - x) := by
    rw [div_lt_iff₀ hLr, div_lt_iff₀ hRr, heq]
  have contradiction_of_both (hl : 1 / ((r.den : ℝ) * D) < x - r)
      (hu : 1 / ((s.den : ℝ) * D) < (s : ℝ) - x) : False := by
    obtain ⟨t, ht, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
    have ht' : |x - (t : ℝ)| ≤ 1 / ((t.den : ℝ) * D) := by
      simpa only [D, mul_comm] using ht
    have hrt := hclose r t hr ht' hl
    have hts : t < s := by
      by_contra! hn
      rcases hn.lt_or_eq with hlt | rfl
      · have hden : (s.den : ℝ) ≤ D := by
          have : (s.den : ℝ) ≤ N := by exact_mod_cast hs
          dsimp [D]
          linarith
        have h := LeanLab.HardyLittlewood1923.Decomp354h.rational_gap hlt
        have hinv := one_div_le_one_div_of_le (mul_pos (hpos t) (hpos s))
          (mul_le_mul_of_nonneg_left hden (hpos t).le)
        have habs := neg_le_abs (x - (t : ℝ))
        have hx0 : x < (s : ℝ) := sub_pos.mp
          ((one_div_pos.mpr (mul_pos (hpos s) hD)).trans hu)
        have hsep : 1 / ((t.den : ℝ) * s.den) ≤ (t : ℝ) - s := by
          simpa only [mul_comm] using h
        have hgap : 1 / ((t.den : ℝ) * D) < -(x - (t : ℝ)) :=
          (hinv.trans hsep).trans_lt (by linarith only [hx0])
        exact (not_lt_of_ge (habs.trans ht')) hgap
      · linarith only [hu, neg_le_abs (x - (s : ℝ)), ht']
    exact hno t hd hrt hts
  constructor
  · exact le_of_not_gt (fun h => contradiction_of_both h (himp.mp h))
  · exact le_of_not_gt (fun h => contradiction_of_both (himp.mpr h) h)

/-- LEAF KPP1995 corrigendum page 216 display 18. Class EASY.
Every Farey cell lies inside the centered interval of radius one over q Q. -/
theorem leaf_farey_cell_subset_band {Q : ℝ} (hQ : 1 ≤ Q) {r : ℚ}
    (hr : r ∈ fareyPoints ⌊Q⌋₊) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Set.Ioc (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ) (mediant r (fareyNext ⌊Q⌋₊ r) : ℝ) ⊆
      Set.Ioc ((r : ℝ) - 1 / ((r.den : ℝ) * Q)) ((r : ℝ) + 1 / ((r.den : ℝ) * Q)) := by
  let N := ⌊Q⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ)
  have hp : 0 < N := by omega
  have hNr : Q ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one Q).le
  have hbound := LeanLab.HardyLittlewood1923.Decomp296Farey.fareyPoints_den_le hr
  obtain ⟨_, _, hdp, hds⟩ := LeanLab.HardyLittlewood1923.Decomp296Farey.farey_neighbors hN hr0 hr1.le
  obtain ⟨hnop, hnos⟩ := LeanLab.HardyLittlewood1923.Decomp354h.farey_no_between hN hr0 hr1.le
  have hL := (leaf_mediant_upper_succ hp hdp hbound hnop).2
  have hR := (leaf_mediant_upper_succ hp hbound hds hnos).1
  have hinv : 1 / ((r.den : ℝ) * ((N : ℝ) + 1)) ≤ 1 / ((r.den : ℝ) * Q) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hNr (by positivity))
  change Set.Ioc (mediant (fareyPrev N r) r : ℝ) (mediant r (fareyNext N r) : ℝ) ⊆ _
  exact Set.Ioc_subset_Ioc
    (sub_le_comm.mp (hL.trans hinv))
    (by
      calc
        _ ≤ 1 / ((r.den : ℝ) * Q) + (r : ℝ) := sub_le_iff_le_add.mp (hR.trans hinv)
        _ = _ := add_comm _ _)

/-- LEAF KPP1995 corrigendum page 216 display 18. Class EASY.
A window shorter than every cell in a finite ordered family meets at most two cells. -/
theorem leaf_short_window_card {ι : Type*} [LinearOrder ι] (F : Finset ι)
    (a b : ι → ℝ) (l u : ℝ)
    (horder : ∀ r ∈ F, ∀ s ∈ F, r < s → b r ≤ a s)
    (hwide : ∀ r ∈ F, u - l < b r - a r) :
    (F.filter fun r => max l (a r) < min u (b r)).card ≤ 2 := by
  classical
  let W := F.filter fun r => max l (a r) < min u (b r)
  by_cases hne : W.Nonempty
  · let r := W.min' hne
    let t := W.max' hne
    have hr := W.min'_mem hne
    have ht := W.max'_mem hne
    have htwo : W ⊆ {r, t} := by
      intro s hs
      have hrs := W.min'_le s hs
      have hst := W.le_max' s hs
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      obtain ⟨hrF, hrw⟩ := mem_filter.mp hr
      obtain ⟨htF, htw⟩ := mem_filter.mp ht
      have hx := (le_max_left l (a r)).trans_lt (hrw.trans_le (min_le_right u (b r)))
      have hy := (le_max_right l (a t)).trans_lt (htw.trans_le (min_le_left u (b t)))
      have hsF := (mem_filter.mp hs).1
      have h1 := horder r hrF s hsF (lt_of_le_of_ne hrs (Ne.symm h.1))
      have h2 := horder s hsF t htF (lt_of_le_of_ne hst h.2)
      linarith only [hwide s hsF, hx, hy, h1, h2]
    exact (card_le_card htwo).trans card_le_two
  · change W.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp

/-- LEAF KPP1995 corrigendum page 216 display 18. Class MEDIUM.
A window of length at most one over twice Q squared has minor mass at most
twice the common centered cell mass envelope. -/
theorem leaf_minor_window_mass (X Q U l u : ℝ) (hQ : 2 ≤ Q) (hU : 0 ≤ U)
    (hwindow : u - l ≤ 1 / (2 * Q ^ 2))
    (hmass : ∀ q : ℕ, cutoff X Q < (q : ℝ) → (q : ℝ) ≤ Q →
      ∀ a : ℕ, a.Coprime q →
        (∫ η in (-(1 / (q * Q)))..(1 / (q * Q)),
          ‖S X ((a : ℝ) / q + η)‖ ^ 2) ≤ U) :
    (∫ α in Set.Ioc l u ∩ minorRegion X Q, ‖S X α‖ ^ 2) ≤ 2 * U := by
  classical
  let N := ⌊Q⌋₊
  let F := (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ cutoff X Q < (r.den : ℝ))
  let a (r : ℚ) : ℝ := mediant (fareyPrev N r) r
  let b (r : ℚ) : ℝ := mediant r (fareyNext N r)
  let A (r : ℚ) := Set.Ioc (a r) (b r)
  let B (r : ℚ) := Set.Ioc l u ∩ A r
  let W := F.filter fun r => max l (a r) < min u (b r)
  let f (α : ℝ) : ℝ := ‖S X α‖ ^ 2
  have hf : Continuous f := by unfold f S e; fun_prop
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ Q by linarith))
  have hNQ : (N : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have horder : ∀ r ∈ F, ∀ s ∈ F, r < s → b r ≤ a s := by
    intro r hr s hs hrs
    obtain ⟨hrF, hr0, _, _⟩ := mem_filter.mp hr
    obtain ⟨hsF, _, hs1, _⟩ := mem_filter.mp hs
    change (mediant r (fareyNext N r) : ℝ) ≤ (mediant (fareyPrev N s) s : ℝ)
    exact_mod_cast LeanLab.HardyLittlewood1923.Geometry448.mediant_order hN hrF hsF hr0 hs1.le hrs
  have hwide : ∀ r ∈ F, u - l < b r - a r := by
    intro r hr
    obtain ⟨hrF, hr0, hr1, _⟩ := mem_filter.mp hr
    obtain ⟨p, q, hq, hqN, hp, hc, he⟩ :=
      LeanLab.HardyLittlewood1923.Cover448.point_representation hrF hr0 hr1
    have hqR : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hqN).trans hNQ
    obtain ⟨hL, _, hR, _⟩ := leaf_farey_relative_widths Q hQ p q hq hqN hp hc
    rw [he] at hL hR
    have hsmall : 0 < 1 / (2 * Q ^ 2) := by positivity
    have hbound : 1 / (2 * Q ^ 2) ≤ 1 / (2 * (q : ℝ) * Q) :=
      one_div_le_one_div_of_le (by positivity) (by
        simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hqR (by positivity : 0 ≤ Q)) (by norm_num : (0 : ℝ) ≤ 2))
    change u - l < (mediant r (fareyNext N r) : ℝ) - (mediant (fareyPrev N r) r : ℝ)
    change 1 / (2 * (q : ℝ) * Q) ≤ (r : ℝ) - (mediant (fareyPrev N r) r : ℝ) at hL
    change 1 / (2 * (q : ℝ) * Q) ≤ (mediant r (fareyNext N r) : ℝ) - (r : ℝ) at hR
    linarith only [hwindow, hsmall, hbound, hL, hR]
  have hcard : W.card ≤ 2 := leaf_short_window_card F a b l u horder hwide
  have hset : Set.Ioc l u ∩ minorRegion X Q = ⋃ r ∈ W, B r := by
    rw [show minorRegion X Q = ⋃ r ∈ F, A r from rfl, Set.inter_iUnion₂]
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, B]
    constructor
    · rintro ⟨r, hr, hl, hx⟩
      exact ⟨r, mem_filter.mpr ⟨hr, lt_of_lt_of_le (max_lt_iff.mpr ⟨hl.1, hx.1⟩)
        (le_min hl.2 hx.2)⟩, hl, hx⟩
    · rintro ⟨r, hr, hl, hx⟩
      exact ⟨r, (mem_filter.mp hr).1, hl, hx⟩
  have hmeas (r : ℚ) : MeasurableSet (B r) := measurableSet_Ioc.inter measurableSet_Ioc
  have hint (r : ℚ) : IntegrableOn f (B r) :=
    hf.integrableOn_Icc.mono_set (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self)
  have hdj : (W : Set ℚ).PairwiseDisjoint B := by
    intro r hr s hs hrs
    have hrF : r ∈ F := (mem_filter.mp hr).1
    have hsF : s ∈ F := (mem_filter.mp hs).1
    have h : Disjoint (A r) (A s) := by
      rcases lt_or_gt_of_ne hrs with h | h
      · exact Set.Ioc_disjoint_Ioc_of_le (horder r hrF s hsF h)
      · exact (Set.Ioc_disjoint_Ioc_of_le (horder s hsF r hrF h)).symm
    exact h.mono Set.inter_subset_right Set.inter_subset_right
  have hcell (r : ℚ) (hr : r ∈ W) : (∫ α in B r, f α) ≤ U := by
    obtain ⟨hrF, hr0, hr1, hcut⟩ := mem_filter.mp (mem_filter.mp hr).1
    obtain ⟨p, q, hq, hqN, hp, hc, he⟩ :=
      LeanLab.HardyLittlewood1923.Cover448.point_representation hrF hr0 hr1
    have hden : r.den = q := by
      rw [← he]
      exact LeanLab.HardyLittlewood1923.Geometry448.center_den hq hc
    have hqR : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hqN).trans hNQ
    rw [hden] at hcut
    have hle := hmass q hcut hqR p hc
    let δ : ℝ := 1 / ((q : ℝ) * Q)
    have hδ : 0 ≤ δ := by positivity
    have hset := leaf_farey_cell_subset_band (show 1 ≤ Q by linarith) hrF hr0 hr1
    rw [hden] at hset
    let J := Set.Ioc ((r : ℝ) - δ) ((r : ℝ) + δ)
    have hsub : B r ⊆ J := Set.inter_subset_right.trans hset
    have hintJ : IntegrableOn f J := hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono := setIntegral_mono_set hintJ (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)
    apply hmono.trans
    have hb : (∫ α in J, f α) = ∫ η in (-δ)..δ, f ((r : ℝ) + η) := by
      change (∫ α in Set.Ioc ((r : ℝ) - δ) ((r : ℝ) + δ), f α) = _
      rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
        intervalIntegral.integral_of_le (show (r : ℝ) - δ ≤ (r : ℝ) + δ by linarith)]
    rw [hb]
    rw [← he, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact hle
  change (∫ α in Set.Ioc l u ∩ minorRegion X Q, f α) ≤ 2 * U
  rw [hset, integral_biUnion_finset W (fun r _ => hmeas r) hdj (fun r _ => hint r)]
  calc
    (∑ r ∈ W, ∫ α in B r, f α) ≤ ∑ _r ∈ W, U := sum_le_sum hcell
    _ = (W.card : ℝ) * U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * U := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hU

/-- LEAF KPP1995 corrigendum page 215. Class EASY.
The stopped polynomial and the quadratic Fourier identity use the same phase. -/
theorem leaf_e_eq_kernel (x : ℝ) : e x = LeanLab.Perelli1996.Kernel.e x := by
  unfold e LeanLab.Perelli1996.Kernel.e
  congr 1
  push_cast
  ring

/-- LEAF KPP1995 corrigendum page 215. Class EASY.
Each additive character has norm one. -/
theorem leaf_norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [leaf_e_eq_kernel]
  change ‖LeanLab.PNTPort.LargeSieve.e x‖ = 1
  exact LeanLab.PNTPort.LargeSieve.norm_e x

/-- LEAF KPP1995 corrigendum page 215. Class EASY.
Translation transports the quadratic Fourier estimate to any period of length one. -/
theorem leaf_translated_quadratic_le (c : ℝ) (E : Set ℝ)
    (hE : E ⊆ Set.Icc c (c + 1)) (hmeas : MeasurableSet E)
    (f : ℝ → ℂ) (hf : Continuous f) (v : Finset ℕ) (m : ℕ → ℝ)
    (U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ ξ ∈ E, (∫ α in E, ‖f α‖ *
      ‖∑ n ∈ v, e (m n * (α - ξ))‖) ≤ U) :
    ∑ n ∈ v, ‖∫ α in E, f α * e (-m n * α)‖ ^ 2 ≤
      (∫ ξ in E, ‖f ξ‖) * U := by
  let E₀ := (fun x : ℝ => x + c) ⁻¹' E
  let f₀ (x : ℝ) := f (x + c)
  have hφ : MeasurableEmbedding (fun x : ℝ => x + c) :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have hmp := measurePreserving_add_right (volume : Measure ℝ) c
  have shift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℝ → V) :
      (∫ x in E₀, g (x + c)) = ∫ α in E, g α :=
    hmp.setIntegral_preimage_emb hφ g E
  have hE₀ : E₀ ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hx' := hE hx
    exact ⟨by linarith only [hx'.1], by linarith only [hx'.2]⟩
  have hb₀ (ξ : ℝ) (hξ : ξ ∈ E₀) :
      (∫ α in E₀, ‖f₀ α‖ * ‖∑ n ∈ v, e (m n * (α - ξ))‖) ≤ U := by
    have heq : (fun α : ℝ => ‖f₀ α‖ * ‖∑ n ∈ v, e (m n * (α - ξ))‖) =
        (fun α : ℝ => ‖f (α + c)‖ * ‖∑ n ∈ v, e (m n * ((α + c) - (ξ + c)))‖) := by
      simp only [f₀, add_sub_add_right_eq_sub]
    rw [heq, shift (V := ℝ) (fun α => ‖f α‖ * ‖∑ n ∈ v, e (m n * (α - (ξ + c)))‖)]
    exact hbound (ξ + c) hξ
  have hout := LeanLab.Perelli1996.Parseval103.quadratic_le E₀ hE₀ (hφ.measurable hmeas)
    f₀ (hf.comp (continuous_id.add continuous_const)) v m U hU (by simpa only [← leaf_e_eq_kernel] using hb₀)
  simp only [← leaf_e_eq_kernel] at hout
  have hcoef (n : ℕ) : ‖∫ α in E₀, f₀ α * e (-m n * α)‖ =
      ‖∫ α in E, f α * e (-m n * α)‖ := by
    rw [← shift (V := ℂ) (fun α => f α * e (-m n * α))]
    have hphase (α : ℝ) : f (α + c) * e (-m n * (α + c)) =
        (f₀ α * e (-m n * α)) * e (-m n * c) := by
      rw [mul_add]
      simp only [leaf_e_eq_kernel, LeanLab.Perelli1996.Parseval103.e_add, f₀, mul_assoc]
    simp_rw [hphase, integral_mul_const, norm_mul, leaf_norm_e, mul_one]
  simp_rw [hcoef] at hout
  exact hout.trans_eq (congrArg (fun y : ℝ => y * U) (shift (V := ℝ) fun α => ‖f α‖))

/-- LEAF KPP1995 corrigendum page 215. Class MEDIUM.
The Fejer square dominates the Fourier energy in a band of L integer frequencies.
The finite square contains at least L copies of each frequency in the band. -/
theorem leaf_fejer_quadratic (c : ℝ) (E : Set ℝ)
    (hE : E ⊆ Set.Icc c (c + 1)) (hmeas : MeasurableSet E)
    (f : ℝ → ℂ) (hf : Continuous f) (v : Finset ℕ) (M L : ℕ)
    (hv : ∀ m ∈ v, M ≤ m ∧ m < M + L)
    (U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ ξ ∈ E, (∫ α in E, ‖f α‖ *
      ‖∑ j ∈ range (2 * L), e ((j : ℝ) * (α - ξ))‖ ^ 2) ≤ U) :
    (L : ℝ) * (∑ n ∈ v, ‖∫ α in E, f α * e (-(n : ℝ) * α)‖ ^ 2) ≤
      (∫ ξ in E, ‖f ξ‖) * U := by
  classical
  let R := range (2 * L)
  let P := R ×ˢ R
  let encode (p : ℕ × ℕ) := Nat.pair p.1 p.2
  let t := P.image encode
  let m (n : ℕ) : ℝ := (M : ℝ) + (Nat.unpair n).1 - (Nat.unpair n).2
  let b (y : ℝ) := ‖∫ α in E, f α * e (-y * α)‖ ^ 2
  have hinj : Set.InjOn encode (P : Set (ℕ × ℕ)) := by
    intro p _ q _ h
    have h' := congrArg Nat.unpair h
    simpa only [encode, Nat.unpair_pair, Prod.mk.eta] using h'
  have hencode (i j : ℕ) : m (encode (i, j)) = (M : ℝ) + i - j := by
    simp [m, encode, Nat.unpair_pair]
  have hphase (d : ℝ) : ‖∑ n ∈ t, e (m n * d)‖ =
      ‖∑ j ∈ range (2 * L), e ((j : ℝ) * d)‖ ^ 2 := by
    let z := ∑ j ∈ R, e ((j : ℝ) * d)
    have hterm (i j : ℕ) :
        e (m (encode (i, j)) * d) =
          (e ((M : ℝ) * d) * e ((i : ℝ) * d)) * star (e ((j : ℝ) * d)) := by
      rw [hencode]
      have he : ((M : ℝ) + i - j) * d = (M : ℝ) * d + (i : ℝ) * d + (-((j : ℝ) * d)) := by ring
      rw [he]
      simp only [leaf_e_eq_kernel, LeanLab.Perelli1996.Parseval103.e_add,
        ← LeanLab.Perelli1996.Parseval103.conj_e]
      rfl
    rw [show t = P.image encode from rfl, sum_image hinj, show P = R ×ˢ R from rfl,
      Finset.sum_product]
    simp_rw [hterm, ← Finset.mul_sum]
    have hz : (∑ j ∈ R, star (e ((j : ℝ) * d))) = star z :=
      (map_sum (starRingEnd ℂ) (fun j : ℕ => e ((j : ℝ) * d)) R).symm
    rw [hz, ← Finset.sum_mul, ← Finset.mul_sum]
    change ‖(e ((M : ℝ) * d) * z) * star z‖ = ‖z‖ ^ 2
    rw [norm_mul, norm_mul, leaf_norm_e, one_mul, norm_star, pow_two]
  have hK (ξ : ℝ) (hξ : ξ ∈ E) : (∫ α in E, ‖f α‖ *
      ‖∑ n ∈ t, e (m n * (α - ξ))‖) ≤ U := by
    simpa only [hphase] using hbound ξ hξ
  have hbound' : (∑ n ∈ t, b (m n)) ≤ (∫ ξ in E, ‖f ξ‖) * U :=
    leaf_translated_quadratic_le c E hE hmeas f hf t m U hU hK
  have hpartial (j : ℕ) (hj : j ∈ range L) :
      (∑ n ∈ v, b n) ≤ ∑ i ∈ R, b ((M : ℝ) + i - j) := by
    have hj' := mem_range.mp hj
    apply sum_le_sum_of_injOn (fun n => n - M + j)
    · intro p hp q hq he
      have h1 := (hv p hp).1
      have h2 := (hv q hq).1
      change p - M + j = q - M + j at he
      omega
    · intro i hi
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
      have hn' := (hv n hn).2
      exact mem_range.mpr (by omega)
    · intro n hn
      rw [Nat.cast_add, Nat.cast_sub (hv n hn).1]
      apply le_of_eq
      congr 1
      ring
    · intro i _ _
      exact sq_nonneg _
  calc
    (L : ℝ) * (∑ n ∈ v, b n) = ∑ _j ∈ range L, ∑ n ∈ v, b n := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range L, ∑ i ∈ R, b ((M : ℝ) + i - j) := sum_le_sum hpartial
    _ ≤ ∑ j ∈ R, ∑ i ∈ R, b ((M : ℝ) + i - j) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      exact fun j _ _ => sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ n ∈ t, b (m n) := by
      rw [show t = P.image encode from rfl, sum_image hinj, show P = R ×ˢ R from rfl,
        Finset.sum_product, sum_comm]
      simp_rw [hencode]
    _ ≤ _ := hbound'

/-- LEAF KPP1995 corrigendum pages 215 and 216. Class MEDIUM.
Each phase in one period belongs to a window of width one over L.
The Fejer square there is bounded by four L squared times an inverse square weight. -/
theorem leaf_fejer_grid (L : ℕ) (hL : 0 < L) (d : ℝ) (hd : |d| ≤ 1) :
    ∃ j ∈ Icc (-2 : ℤ) 2, ∃ k ∈ Icc (-(L : ℤ) - 2) ((L : ℤ) + 2),
      d ∈ Set.Ioc ((j : ℝ) + k / (L : ℝ)) ((j : ℝ) + ((k : ℝ) + 1) / L) ∧
      ‖∑ n ∈ range (2 * L), e ((n : ℝ) * d)‖ ^ 2 ≤
        4 * (L : ℝ) ^ 2 * (1 / |(k : ℝ) + 1 / 2| ^ 2) := by
  let j : ℤ := round d
  let t : ℝ := (L : ℝ) * (d - j)
  let k : ℤ := ⌈t⌉ - 1
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hnear : |d - (j : ℝ)| ≤ 1 / 2 := abs_sub_round d
  have ht : |t| ≤ (L : ℝ) / 2 := by
    change |(L : ℝ) * (d - (j : ℝ))| ≤ _
    rw [abs_mul, abs_of_pos hLR, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hnear hLR.le
  have hj : j ∈ Icc (-2 : ℤ) 2 := by
    have hd' := abs_le.mp hd
    have hnear' := abs_le.mp hnear
    have h₁ : (-2 : ℝ) ≤ j := by linarith only [hd'.1, hnear'.2]
    have h₂ : (j : ℝ) ≤ 2 := by linarith only [hd'.2, hnear'.1]
    exact mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have htk : (k : ℝ) < t := by
    change ((⌈t⌉ - 1 : ℤ) : ℝ) < t
    exact Int.lt_ceil.mp (show ⌈t⌉ - 1 < ⌈t⌉ by omega)
  have hkt : t ≤ (k : ℝ) + 1 := by
    have h := Int.le_ceil t
    change t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1
    push_cast
    linarith only [h]
  have hk : k ∈ Icc (-(L : ℤ) - 2) ((L : ℤ) + 2) := by
    have h₁ : -(L : ℝ) - 2 ≤ k := by linarith only [(abs_le.mp ht).1, hkt, hLR]
    have h₂ : (k : ℝ) ≤ L + 2 := by linarith only [(abs_le.mp ht).2, htk, hLR]
    exact mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  refine ⟨j, hj, k, hk, ⟨?_, ?_⟩, ?_⟩
  · have h := (div_lt_iff₀ hLR).mpr (by simpa only [t, mul_comm] using htk :
        (k : ℝ) < (d - (j : ℝ)) * L)
    linarith only [h]
  · have h := (le_div_iff₀ hLR).mpr (by simpa only [t, mul_comm] using hkt :
        (d - (j : ℝ)) * L ≤ (k : ℝ) + 1)
    linarith only [h]
  let g := ‖∑ n ∈ range (2 * L), e ((n : ℝ) * d)‖
  let w : ℝ := |(k : ℝ) + 1 / 2|
  have hw : 0 < w := by
    apply abs_pos.mpr
    intro h
    have he : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith only [h]
    have he' : 2 * k + 1 = 0 := by exact_mod_cast he
    omega
  have hwt : w ≤ (L : ℝ) * |d - (j : ℝ)| + 1 / 2 := by
    have habs : |(k : ℝ) + 1 / 2 - t| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [hkt], by linarith only [htk]⟩
    have ht' : |t| = (L : ℝ) * |d - (j : ℝ)| := by
      change |(L : ℝ) * (d - (j : ℝ))| = _
      rw [abs_mul, abs_of_pos hLR]
    calc
      w = |t + ((k : ℝ) + 1 / 2 - t)| := by
        change |(k : ℝ) + 1 / 2| = _
        congr 1
        ring
      _ ≤ |t| + |(k : ℝ) + 1 / 2 - t| := abs_add_le _ _
      _ ≤ _ := add_le_add ht'.le habs
  have hgn : 0 ≤ g := norm_nonneg _
  have htriv : g ≤ 2 * (L : ℝ) := by
    calc
      g ≤ ∑ n ∈ range (2 * L), ‖e ((n : ℝ) * d)‖ := norm_sum_le _ _
      _ = _ := by simp [leaf_norm_e]
  have hgeom (h : 0 < |d - (j : ℝ)|) : g ≤ 1 / (2 * |d - (j : ℝ)|) := by
    have he (x : ℝ) : e x = LeanLab.PNTPort.LargeSieve.e x := by
      rw [leaf_e_eq_kernel]
      rfl
    simp only [g, he]
    exact LeanLab.PNTPort.LargeSieve.norm_geom_le (2 * L) h
  have hprod : g * w ≤ 2 * (L : ℝ) := by
    by_cases hc : (L : ℝ) * |d - (j : ℝ)| ≤ 1 / 2
    · have hw1 : w ≤ 1 := by linarith only [hwt, hc]
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hw1 hgn).trans
        (show g * 1 ≤ 2 * (L : ℝ) by simpa using htriv)
    · have hac : 0 < |d - (j : ℝ)| := by
        refine lt_of_le_of_ne (abs_nonneg _) ?_
        intro he
        apply hc
        rw [← he, mul_zero]
        norm_num
      have hw2 : w ≤ (2 * (L : ℝ)) * |d - (j : ℝ)| := by
        linarith only [hwt, lt_of_not_ge hc]
      have hden : (0 : ℝ) < 2 * |d - (j : ℝ)| := by positivity
      calc
        g * w ≤ (1 / (2 * |d - (j : ℝ)|)) * ((2 * (L : ℝ)) * |d - (j : ℝ)|) :=
          mul_le_mul (hgeom hac) hw2 hw.le (by positivity)
        _ = (L : ℝ) := by field_simp
        _ ≤ 2 * (L : ℝ) := by linarith only [hLR]
  have hsq := pow_le_pow_left₀ hgn ((le_div_iff₀ hw).mpr hprod) 2
  change g ^ 2 ≤ 4 * (L : ℝ) ^ 2 * (1 / w ^ 2)
  convert hsq using 1
  rw [div_pow]
  ring

/-- LEAF KPP1995 corrigendum page 216 display 18. Class MEDIUM.
Summable inverse square weights bound the shifted Fejer convolution
using a uniform mass bound on windows of length one over L. -/
theorem leaf_fejer_weighted_windows :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (c : ℝ) (E : Set ℝ) (f : ℝ → ℝ) (U : ℝ),
      0 < L → E ⊆ Set.Icc c (c + 1) → MeasurableSet E →
      Continuous f → (∀ α, 0 ≤ f α) → 0 ≤ U →
      (∀ x : ℝ, (∫ α in Set.Ioc x (x + 1 / (L : ℝ)) ∩ E, f α) ≤ U) →
      ∀ ξ ∈ E, (∫ α in E, f α *
        ‖∑ j ∈ range (2 * L), e ((j : ℝ) * (α - ξ))‖ ^ 2) ≤ C * (L : ℝ) ^ 2 * U := by
  classical
  let w (k : ℤ) : ℝ := 1 / |(k : ℝ) + 1 / 2| ^ 2
  have hws : Summable w := by
    simpa only [w, Real.rpow_two] using
      (Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num)
  have hw0 (k : ℤ) : 0 ≤ w k := by unfold w; positivity
  let W := ∑' k : ℤ, w k
  have hW : 0 ≤ W := tsum_nonneg hw0
  refine ⟨20 * W, by positivity, ?_⟩
  intro L c E f U hL hE hmeas hf hf0 hU hwindow ξ hξ
  let J := Icc (-2 : ℤ) 2
  let K := Icc (-(L : ℤ) - 2) ((L : ℤ) + 2)
  let a (j k : ℤ) : ℝ := ξ + j + k / (L : ℝ)
  let B (j k : ℤ) := Set.Ioc (a j k) (a j k + 1 / (L : ℝ))
  let C₀ (k : ℤ) : ℝ := 4 * (L : ℝ) ^ 2 * w k
  let g (α : ℝ) : ℝ := f α * ‖∑ j ∈ range (2 * L), e ((j : ℝ) * (α - ξ))‖ ^ 2
  let G (p : ℤ × ℤ) (α : ℝ) := (B p.1 p.2).indicator (fun y => f y * C₀ p.2) α
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hC (k : ℤ) : 0 ≤ C₀ k := mul_nonneg (by positivity) (hw0 k)
  have hg : IntegrableOn g E := by
    apply Continuous.integrableOn_Icc _ |>.mono_set hE
    unfold g e
    fun_prop
  have hG (p : ℤ × ℤ) : IntegrableOn (G p) E := by
    apply Integrable.indicator _ measurableSet_Ioc
    exact (hf.mul continuous_const).integrableOn_Icc.mono_set hE
  have hbound : ∀ᵐ α ∂volume.restrict E, g α ≤ ∑ p ∈ J ×ˢ K, G p α := by
    filter_upwards [ae_restrict_mem hmeas] with α hα
    have hphase : |α - ξ| ≤ 1 := by
      have hx := hE hα
      have hy := hE hξ
      exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
    obtain ⟨j, hj, k, hk, hmem, hb⟩ := leaf_fejer_grid L hL (α - ξ) hphase
    have hmem' : α ∈ B j k := by
      change a j k < α ∧ α ≤ a j k + 1 / (L : ℝ)
      have he : ((j : ℝ) + ((k : ℝ) + 1) / (L : ℝ)) =
          (j : ℝ) + (k : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by rw [add_div]; ring
      rw [he] at hmem
      exact ⟨by dsimp [a]; linarith only [hmem.1], by dsimp [a]; linarith only [hmem.2]⟩
    calc
      g α ≤ f α * C₀ k := mul_le_mul_of_nonneg_left hb (hf0 α)
      _ = G (j,k) α := by
        change f α * C₀ k = (B j k).indicator (fun y => f y * C₀ k) α
        exact (Set.indicator_of_mem hmem' (fun y => f y * C₀ k)).symm
      _ ≤ _ := single_le_sum (s := J ×ˢ K) (f := fun p => G p α)
        (fun p _ => Set.indicator_nonneg (fun y _ => mul_nonneg (hf0 y) (hC p.2)) _)
        (mem_product.mpr ⟨hj, hk⟩)
  have hterm (j k : ℤ) : (∫ α in E, G (j,k) α) ≤ U * C₀ k := by
    change (∫ α in E, (B j k).indicator (fun y => f y * C₀ k) α) ≤ _
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hwindow (a j k)) (hC k)
  have hsum : (∑ k ∈ K, w k) ≤ W := hws.sum_le_tsum K (fun k _ => hw0 k)
  have hcard : J.card = 5 := by norm_num [J, Int.card_Icc]
  change (∫ α in E, g α) ≤ _
  calc
    _ ≤ ∫ α in E, ∑ p ∈ J ×ˢ K, G p α :=
      integral_mono_ae hg (integrable_finsetSum _ fun p _ => hG p) hbound
    _ = ∑ j ∈ J, ∑ k ∈ K, ∫ α in E, G (j,k) α := by
      rw [integral_finsetSum _ (fun p _ => hG p), Finset.sum_product]
    _ ≤ ∑ j ∈ J, ∑ k ∈ K, U * C₀ k := sum_le_sum (fun j _ => sum_le_sum (fun k _ => hterm j k))
    _ ≤ ∑ _j ∈ J, (U * (4 * (L : ℝ) ^ 2)) * W := by
      apply sum_le_sum
      intro j _
      simp only [C₀, ← mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- LEAF KPP1995 corrigendum pages 215 and 216 display 18. Class MEDIUM.
The corrected Fejer and Farey localization bound the regional energy using
the one period squared mass of S and a common local mass envelope. -/
theorem leaf_corrected_minor_region_mass :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ X Q U : ℝ, 16 ≤ X → Real.exp 1 ≤ cutoff X Q →
      Q ≤ X ^ (1 / 2 : ℝ) / 2 → 0 ≤ U →
      (∀ q : ℕ, cutoff X Q < (q : ℝ) → (q : ℝ) ≤ Q →
        ∀ a : ℕ, a.Coprime q →
          (∫ η in (-(1 / (q * Q)))..(1 / (q * Q)),
            ‖S X ((a : ℝ) / q + η)‖ ^ 2) ≤ U) →
      ∑ m ∈ evenInterval X (4 * Q ^ 2),
        ‖∫ α in minorRegion X Q, S X α ^ 2 * e (-(m : ℝ) * α)‖ ^ 2 ≤
          A * (4 * Q ^ 2 * (∫ η in (0 : ℝ)..1, ‖S X η‖ ^ 2) * U) := by
  obtain ⟨C, hC, hwin⟩ := leaf_fejer_weighted_windows
  refine ⟨4 * C, by positivity, ?_⟩
  intro X Q U hX hP _ hU hmass
  let H := 4 * Q ^ 2
  let L := ⌊H⌋₊ + 1
  let M := ⌈X⌉₊
  let E := minorRegion X Q
  let f (α : ℝ) := S X α ^ 2
  let g (α : ℝ) := ‖S X α‖ ^ 2
  have hf : Continuous f := by unfold f S e; fun_prop
  have hg : Continuous g := by unfold g S e; fun_prop
  have hlog : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show (3 : ℝ) ≤ X by linarith only [hX]))
  have hQpos : 0 < Q := (div_pos_iff_of_pos_right (by positivity : 0 < Real.log X ^ 10)).mp
    ((Real.exp_pos 1).trans_le hP)
  have hQ : 2 ≤ Q := (Real.exp_one_gt_two.le.trans hP).trans
    (div_le_self hQpos.le (one_le_pow₀ hlog))
  have hN : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ Q by linarith only [hQ]))
  have hH : 1 ≤ H := by
    dsimp [H]
    nlinarith only [hQ, sq_nonneg (Q - 2)]
  have hL : 0 < L := Nat.succ_pos _
  have hHL : H < (L : ℝ) := by
    change H < ((⌊H⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one H
  have hLH : (L : ℝ) ≤ 2 * H := by
    change ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * H
    push_cast
    linarith only [Nat.floor_le (show 0 ≤ H by linarith only [hH]), hH]
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hv (m : ℕ) (hm : m ∈ evenInterval X H) : M ≤ m ∧ m < M + L := by
    obtain ⟨hmlo, hmhi⟩ := mem_Icc.mp (mem_filter.mp hm).1
    refine ⟨hmlo, ?_⟩
    have hmR : (m : ℝ) ≤ X + H := (Nat.cast_le.mpr hmhi).trans
      (Nat.floor_le (by linarith only [hX, hH]))
    exact_mod_cast (show (m : ℝ) < (M : ℝ) + (L : ℝ) by
      linarith only [hmR, hHL, Nat.le_ceil X])
  let c : ℝ := mediant (fareyPrev ⌊Q⌋₊ (0 : ℚ)) 0
  have hcell : E ⊆ Set.Ioc c (c + 1) := by
    have hcover : (⋃ r ∈ (fareyPoints ⌊Q⌋₊).filter (fun r => 0 ≤ r ∧ r < 1),
        Set.Ioc (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ) (mediant r (fareyNext ⌊Q⌋₊ r) : ℝ)) =
        Set.Ioc c (c + 1) := LeanLab.HardyLittlewood1923.Cover448.rational_cover hN
    rw [← hcover]
    intro α hα
    obtain ⟨r, h⟩ := Set.mem_iUnion.mp hα
    obtain ⟨hr, hmem⟩ := Set.mem_iUnion.mp h
    obtain ⟨hF, hr0, hr1, _⟩ := mem_filter.mp hr
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
      ⟨mem_filter.mpr ⟨hF, hr0, hr1⟩, hmem⟩⟩
  have hmeas : MeasurableSet E := by
    unfold E minorRegion
    exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ioc)
  have hsmall (x : ℝ) : (∫ α in Set.Ioc x (x + 1 / (L : ℝ)) ∩ E, g α) ≤ 2 * U := by
    apply leaf_minor_window_mass X Q U x _ hQ hU _ hmass
    have hden : 0 < 2 * Q ^ 2 := by positivity
    have hden' : 2 * Q ^ 2 ≤ (L : ℝ) := (show 2 * Q ^ 2 ≤ H by dsimp [H]; nlinarith only [sq_nonneg Q]).trans hHL.le
    rw [add_sub_cancel_left]
    exact one_div_le_one_div_of_le hden hden'
  let A : ℝ := ∫ α in (0 : ℝ)..1, g α
  have hAg : (∫ α in E, g α) ≤ A := by
    have hgper : Function.Periodic g 1 := by
      intro α
      have hS : S X (α + 1) = S X α := by
        unfold S
        apply sum_congr rfl
        intro n _
        congr 1
        rw [mul_add, mul_one, leaf_e_eq_kernel, LeanLab.Perelli1996.Parseval103.e_add,
          ← leaf_e_eq_kernel]
        have he : LeanLab.Perelli1996.Kernel.e (n : ℝ) = 1 := by
          change LeanLab.PNTPort.LargeSieve.e (n : ℝ) = 1
          exact_mod_cast LeanLab.PNTPort.LargeSieve.e_int (n : ℤ)
        rw [he, mul_one]
      simp only [g, hS]
    calc
      _ ≤ ∫ α in Set.Ioc c (c + 1), g α := setIntegral_mono_set
        (hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hcell)
      _ = A := by
        rw [← intervalIntegral.integral_of_le (show c ≤ c + 1 by linarith)]
        simpa only [A, zero_add] using hgper.intervalIntegral_add_eq c 0
  have hconv := hwin L c E g (2 * U) hL (hcell.trans Set.Ioc_subset_Icc_self)
    hmeas hg (fun _ => sq_nonneg _) (by positivity) hsmall
  have henergy := leaf_fejer_quadratic c E (hcell.trans Set.Ioc_subset_Icc_self) hmeas f hf
    (evenInterval X H) M L hv (C * (L : ℝ) ^ 2 * (2 * U)) (by positivity)
    (by simpa only [f, g, norm_pow] using hconv)
  simp only [f, norm_pow] at henergy
  let Y := ∑ m ∈ evenInterval X H, ‖∫ α in E, f α * e (-(m : ℝ) * α)‖ ^ 2
  change (L : ℝ) * Y ≤ (∫ α in E, g α) * (C * (L : ℝ) ^ 2 * (2 * U)) at henergy
  have h1 : Y ≤ A * (C * (L : ℝ) * (2 * U)) := by
    apply (mul_le_mul_iff_right₀ hLpos).mp
    calc
      (L : ℝ) * Y ≤ A * (C * (L : ℝ) ^ 2 * (2 * U)) :=
        henergy.trans (mul_le_mul_of_nonneg_right hAg (by positivity))
      _ = (L : ℝ) * (A * (C * (L : ℝ) * (2 * U))) := by ring
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  change Y ≤ 4 * C * (H * A * U)
  calc
    _ ≤ A * (C * (L : ℝ) * (2 * U)) := h1
    _ ≤ A * (C * (2 * H) * (2 * U)) := by gcongr
    _ = _ := by ring

/-- LEAF KPP1993 page 279 displays 8 and 9. Class MEDIUM.
The sum of reciprocal square roots of totients through N is at most
a fixed constant times the square root of N. -/
theorem leaf_totient_sqrt_mean :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
      ∑ q ∈ Icc 1 N, 1 / Real.sqrt (q.totient : ℝ) ≤ D * Real.sqrt (N : ℝ) := by
  obtain ⟨C, hC, hmean⟩ := LeanLab.BHP1997.Section2MS.totient_ratio_sq_mean512
  refine ⟨2 * C, by positivity, fun N => ?_⟩
  have hmap (n : ℕ) (f : ℕ → ℝ) :
      (∑ i ∈ range n, f (i + 1)) = ∑ i ∈ Icc 1 n, f i := by
    let emb : ℕ ↪ ℕ := ⟨fun i => i + 1, fun _ _ h => Nat.add_right_cancel h⟩
    have he : (range n).map emb = Icc 1 n := by
      ext i
      rw [Finset.mem_map, mem_Icc]
      change (∃ j : ℕ, j ∈ range n ∧ j + 1 = i) ↔ 1 ≤ i ∧ i ≤ n
      simp only [mem_range]
      constructor
      · rintro ⟨j, hj, he⟩
        omega
      · intro hi
        exact ⟨i - 1, by omega, by omega⟩
    rw [← he, sum_map]
    rfl
  let f (q : ℕ) := (((q + 1 : ℕ) : ℝ) / ((q + 1).totient : ℝ)) ^ 2
  let g (q : ℕ) := 1 / Real.sqrt (((q + 1 : ℕ) : ℝ))
  have hf (k : ℕ) (_ : k ≤ N) : (∑ q ∈ range k, f q) ≤ ∑ _q ∈ range k, C := by
    change (∑ q ∈ range k, ((↑(q + 1 : ℕ) : ℝ) / ((q + 1).totient : ℝ)) ^ 2) ≤ _
    rw [hmap k (fun r => ((r : ℝ) / (r.totient : ℝ)) ^ 2), sum_const, card_range, nsmul_eq_mul, mul_comm]
    exact hmean k
  have hg0 : 0 ≤ g := fun q => by dsimp [g]; positivity
  have hg : AntitoneOn g (Set.Iio N) := by
    intro a _ b _ hab
    apply one_div_le_one_div_of_le (by change 0 < √(((a + 1 : ℕ) : ℝ)); positivity)
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Nat.succ_le_succ hab)
  have hs := Finset.sum_mul_le_sum_mul_of_sum_range_le hf hg0 hg
  have hweight (i : ℕ) :
      1 / Real.sqrt (((i + 1 : ℕ) : ℝ)) ≤
        2 * (Real.sqrt (((i + 1 : ℕ) : ℝ)) - Real.sqrt (i : ℝ)) := by
    let x := Real.sqrt (((i + 1 : ℕ) : ℝ))
    let y := Real.sqrt (i : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hx2 : x ^ 2 = (i : ℝ) + 1 := by
      change Real.sqrt (((i + 1 : ℕ) : ℝ)) ^ 2 = _
      rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
    have hy2 : y ^ 2 = (i : ℝ) := Real.sq_sqrt (by positivity)
    apply (div_le_iff₀ hx).mpr
    change 1 ≤ 2 * (x - y) * x
    nlinarith only [sq_nonneg (x - y), hx2, hy2]
  have hsum (K : ℕ) : ∑ i ∈ range K, g i ≤ 2 * Real.sqrt (K : ℝ) := by
    induction K with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hi := hweight n
      change g n ≤ 2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) at hi
      linarith only [ih, hi]
  have hq (q : ℕ) (hq : 0 < q) : 1 / Real.sqrt (q.totient : ℝ) ≤
      ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (1 / Real.sqrt (q : ℝ)) := by
    let x := Real.sqrt (q : ℝ)
    let y := Real.sqrt (q.totient : ℝ)
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < y := by dsimp [y]; positivity
    have hx2 : x ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
    have hy2 : y ^ 2 = (q.totient : ℝ) := Real.sq_sqrt (by positivity)
    have hyx : y ≤ x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
    have h₁ : x / y ≤ (q : ℝ) / (q.totient : ℝ) := by
      rw [div_le_div_iff₀ hy hφ, ← hx2, ← hy2]
      nlinarith only [mul_le_mul_of_nonneg_left hyx (mul_nonneg hx.le hy.le)]
    have h₂ : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
      (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le q)
    change 1 / y ≤ ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (1 / x)
    calc
      _ = (x / y) * (1 / x) := by field_simp
      _ ≤ ((q : ℝ) / (q.totient : ℝ)) * (1 / x) :=
        mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ h₂ (by omega)) (by positivity)
  rw [← hmap N (fun q => 1 / Real.sqrt (q.totient : ℝ))]
  calc
    _ ≤ ∑ i ∈ range N, f i * g i := sum_le_sum (fun i _ => hq (i+1) (by omega))
    _ ≤ ∑ i ∈ range N, C * g i := hs
    _ = C * ∑ i ∈ range N, g i := (mul_sum ..).symm
    _ ≤ C * (2 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left (hsum N) hC
    _ = _ := by ring

/-- LEAF KPP1993 pages 277 and 278 displays 2, 4 and 5. Class MEDIUM.
On each actual arc, the two remainder terms are bounded by its squared mass
and the elementary mass with an arbitrary positive Cauchy parameter. -/
theorem leaf_major_cell_remainder_bound (X Q u v t : ℝ) (m q a : ℕ)
    (hX : 16 ≤ X) (hQ : 2 ≤ Q) (hq : 0 < q) (ht : 0 < t)
    (hu : -(1 / ((q : ℝ) * Q)) ≤ u) (hv : v ≤ 1 / ((q : ℝ) * Q)) (huv : u ≤ v) :
    ‖(∫ η in u..v, S X ((a : ℝ) / q + η) ^ 2 * e (-(m : ℝ) * ((a : ℝ) / q + η))) -
      (∫ η in u..v, ((muPhi q : ℂ) * Tsum X η) ^ 2 *
        e (-(m : ℝ) * ((a : ℝ) / q + η)))‖ ≤
      (1 + t) * Ival X Q q a + ((muPhi q) ^ 2 / t) * (5 * X) := by
  let P (η : ℝ) := e (-(m : ℝ) * ((a : ℝ) / q + η))
  let G (η : ℝ) := R X η q a ^ 2 * P η
  let J (η : ℝ) := 2 * (muPhi q : ℂ) * Tsum X η * R X η q a * P η
  let A (η : ℝ) : ℝ := ‖R X η q a‖ ^ 2
  let B (η : ℝ) : ℝ := ‖Tsum X η‖ ^ 2
  have hG : Continuous G := by unfold G P R S Tsum e; fun_prop
  have hJ : Continuous J := by unfold J P R S Tsum e; fun_prop
  have hA : Continuous A := by unfold A R S Tsum e; fun_prop
  have hB : Continuous B := by unfold B Tsum e; fun_prop
  have hphase (η : ℝ) : ‖P η‖ = 1 := leaf_norm_e _
  have hpt (η : ℝ) : ‖G η + J η‖ ≤ (1 + t) * A η + ((muPhi q) ^ 2 / t) * B η := by
    let x : ℝ := ‖R X η q a‖
    let y : ℝ := |muPhi q| * ‖Tsum X η‖
    have hy2 : y ^ 2 = (muPhi q) ^ 2 * B η := by
      change (|muPhi q| * ‖Tsum X η‖) ^ 2 = _
      rw [mul_pow, sq_abs]
    have hyoung : 2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
      have he : (t * x ^ 2 + y ^ 2 / t) * t = (t * x) ^ 2 + y ^ 2 := by
        field_simp
      apply (mul_le_mul_iff_left₀ ht).mp
      rw [he]
      nlinarith only [sq_nonneg (t * x - y)]
    have hGnorm : ‖G η‖ = x ^ 2 := by simp [G, x, norm_pow, hphase]
    have hJnorm : ‖J η‖ = 2 * x * y := by
      simp only [J, y, x, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num
      ring
    calc
      _ ≤ ‖G η‖ + ‖J η‖ := norm_add_le _ _
      _ = x ^ 2 + 2 * x * y := by rw [hGnorm, hJnorm]
      _ ≤ x ^ 2 + (t * x ^ 2 + y ^ 2 / t) := add_le_add (le_refl _) hyoung
      _ = _ := by rw [hy2]; change _ = (1 + t) * x ^ 2 + (muPhi q ^ 2 / t) * B η; ring
  let δ := 1 / ((q : ℝ) * Q)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 / 2 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (by norm_num)
      (hQ.trans (le_mul_of_one_le_left (by linarith only [hQ]) hq1))
  have hAm : (∫ η in u..v, A η) ≤ Ival X Q q a :=
    intervalIntegral.integral_mono_interval hu huv hv (ae_of_all _ fun _ => sq_nonneg _)
      (hA.intervalIntegrable _ _)
  have hBm : (∫ η in u..v, B η) ≤ 5 * X :=
    (intervalIntegral.integral_mono_interval hu huv hv (ae_of_all _ fun _ => sq_nonneg _)
      (hB.intervalIntegrable _ _)).trans (leaf_Tsum_local_mass X δ hX hδ hδ')
  rw [leaf_major_cell_expansion]
  change ‖(∫ η in u..v, ((muPhi q : ℂ) * Tsum X η) ^ 2 * P η) +
    (∫ η in u..v, G η) + (∫ η in u..v, J η) -
      (∫ η in u..v, ((muPhi q : ℂ) * Tsum X η) ^ 2 * P η)‖ ≤ _
  have hcancel (g j z : ℂ) : g + j + z - g = j + z := by ring
  rw [hcancel, ← intervalIntegral.integral_add (hG.intervalIntegrable _ _) (hJ.intervalIntegrable _ _)]
  calc
    _ ≤ ∫ η in u..v, ‖G η + J η‖ := intervalIntegral.norm_integral_le_integral_norm huv
    _ ≤ ∫ η in u..v, ((1 + t) * A η + ((muPhi q) ^ 2 / t) * B η) := by
      apply intervalIntegral.integral_mono_on huv
        ((hG.add hJ).norm.intervalIntegrable _ _)
        (((continuous_const.mul hA).add (continuous_const.mul hB)).intervalIntegrable _ _)
      exact fun η _ => hpt η
    _ = (1 + t) * (∫ η in u..v, A η) + (muPhi q ^ 2 / t) * (∫ η in u..v, B η) := by
      have hIntA : IntervalIntegrable (fun η => (1 + t) * A η) volume u v :=
        (continuous_const.mul hA).intervalIntegrable _ _
      have hIntB : IntervalIntegrable (fun η => (muPhi q ^ 2 / t) * B η) volume u v :=
        (continuous_const.mul hB).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hIntA hIntB, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hAm (by positivity))
      (mul_le_mul_of_nonneg_left hBm (by positivity))

/-- LEAF KPP1993 page 278 displays 4 and 5. Class EASY.
The local remainder bound applies on each actual Farey cell after translation. -/
theorem leaf_major_actual_cell_bound (X Q t : ℝ) (m a q : ℕ)
    (hX : 16 ≤ X) (hQ : 2 ≤ Q) (hq : 0 < q) (hqN : q ≤ ⌊Q⌋₊)
    (ha : a < q) (hc : a.Coprime q) (ht : 0 < t) :
    let r : ℚ := (a : ℚ) / q
    ‖arcCoefficient X Q m r -
      (∫ α in (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)..(mediant r (fareyNext ⌊Q⌋₊ r) : ℝ),
        ((muPhi q : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α))‖ ≤
      (1 + t) * Ival X Q q a + (muPhi q ^ 2 / t) * (5 * X) := by
  let N := ⌊Q⌋₊
  let r : ℚ := (a : ℚ) / q
  let c : ℝ := r
  let l : ℝ := mediant (fareyPrev N r) r
  let u : ℝ := mediant r (fareyNext N r)
  have hqRat : (0 : ℚ) < q := by exact_mod_cast hq
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hqRat).mpr (by exact_mod_cast ha)
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ Q by linarith))
  have hrF : r ∈ fareyPoints N :=
    LeanLab.HardyLittlewood1923.Geometry448.center_mem hq hqN ha hc
  obtain ⟨hlo, hhi, _, _⟩ := LeanLab.HardyLittlewood1923.Decomp296Farey.farey_neighbors hN hr0 hr1.le
  have hL : l < c := by
    change (mediant (fareyPrev N r) r : ℝ) < (r : ℝ)
    exact_mod_cast (LeanLab.HardyLittlewood1923.Geometry448.mediant_strict hlo).2
  have hU : c < u := by
    change (r : ℝ) < (mediant r (fareyNext N r) : ℝ)
    exact_mod_cast (LeanLab.HardyLittlewood1923.Geometry448.mediant_strict hhi).1
  let δ := 1 / ((q : ℝ) * Q)
  have hden : r.den = q := LeanLab.HardyLittlewood1923.Geometry448.center_den hq hc
  have hcont := leaf_farey_cell_subset_band (show 1 ≤ Q by linarith) hrF hr0 hr1
  rw [hden] at hcont
  have hh : Set.Ioc l u ⊆ Set.Ioc (c - δ) (c + δ) := hcont
  obtain ⟨hu, hl⟩ := (Set.Ioc_subset_Ioc_iff (hL.trans hU)).mp hh
  have hcR : c = (a : ℝ) / q := by simp [c, r, Rat.cast_div]
  have hbound := leaf_major_cell_remainder_bound X Q (l - c) (u - c) t m q a hX hQ hq ht
    (by change -δ ≤ l-c; linarith only [hl]) (by change u-c ≤ δ; linarith only [hu])
    (sub_le_sub_right (hL.trans hU).le _)
  let f (α : ℝ) := S X α ^ 2 * e (-(m : ℝ) * α)
  let g (α : ℝ) := ((muPhi q : ℂ) * Tsum X (α - c)) ^ 2 * e (-(m : ℝ) * α)
  have hfshift : (∫ η in (l-c)..(u-c), f (c + η)) = ∫ α in l..u, f α := by
    rw [intervalIntegral.integral_comp_add_left, add_sub_cancel, add_sub_cancel]
  have hgshift : (∫ η in (l-c)..(u-c), g (c + η)) = ∫ α in l..u, g α := by
    rw [intervalIntegral.integral_comp_add_left, add_sub_cancel, add_sub_cancel]
  rw [← hcR] at hbound
  have hterm : (fun η : ℝ => ((muPhi q : ℂ) * Tsum X η) ^ 2 * e (-(m : ℝ) * (c + η))) =
      fun η => g (c+η) := by simp only [g, add_sub_cancel_left]
  rw [hterm] at hbound
  change ‖(∫ η in (l-c)..(u-c), f (c+η)) - (∫ η in (l-c)..(u-c), g (c+η))‖ ≤ _ at hbound
  rw [hfshift, hgshift] at hbound
  exact hbound

/-- LEAF KPP1993 page 278 displays 4 and 5. Class EASY.
For one denominator, the total remainder is bounded by the residue mass
and the elementary amplitude averaged over the reduced residues. -/
theorem leaf_major_denominator_bound (X Q t U : ℝ) (m q : ℕ)
    (hX : 16 ≤ X) (hQ : 2 ≤ Q) (hq : 0 < q) (hqN : q ≤ ⌊Q⌋₊) (ht : 0 < t)
    (hU : ∑ a ∈ (range q).filter (fun a => a.Coprime q), Ival X Q q a ≤ U) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      let r : ℚ := (a : ℚ) / q
      ‖arcCoefficient X Q m r -
        (∫ α in (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)..(mediant r (fareyNext ⌊Q⌋₊ r) : ℝ),
          ((muPhi q : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α))‖) ≤
      (1 + t) * U + (5 * X / t) / (q.totient : ℝ) := by
  let F := (range q).filter (fun a => a.Coprime q)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : F.card = q.totient := by
    unfold F
    rw [Nat.totient_eq_card_coprime]
    simp only [Nat.coprime_comm]
  have hcoeff : (q.totient : ℝ) * muPhi q ^ 2 ≤ 1 / (q.totient : ℝ) := by
    have hmu : |(moebius q : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one : |moebius q| ≤ 1)
    have hs : (moebius q : ℝ) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) hmu 2
    calc
      _ = (moebius q : ℝ) ^ 2 / (q.totient : ℝ) := by
        unfold muPhi
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hs hφ.le
  calc
    _ ≤ ∑ a ∈ F, ((1 + t) * Ival X Q q a + (muPhi q ^ 2 / t) * (5 * X)) := by
      apply sum_le_sum
      intro a ha
      exact leaf_major_actual_cell_bound X Q t m a q hX hQ hq hqN
        (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2 ht
    _ = (1 + t) * (∑ a ∈ F, Ival X Q q a) +
        (5 * X / t) * ((q.totient : ℝ) * muPhi q ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [show (5 * X / t) / (q.totient : ℝ) =
        (5 * X / t) * (1 / (q.totient : ℝ)) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
        (mul_le_mul_of_nonneg_left hcoeff (by positivity))

/-- LEAF P0071 page 359 and KPP1993 page 278 display 7. Class EASY.
The rate obtained by inserting a pointwise square root error into the
stopped window integral is larger than every fixed multiple of the required
rate along admissible parameters, already at modulus one. -/
theorem leaf_pointwise_major_rate_loss (C : ℝ) :
    ∃ X Q : ℝ, 16 ≤ X ∧ Real.exp 1 ≤ cutoff X Q ∧ Q ≤ X ^ (1 / 2 : ℝ) / 2 ∧
      C * (X * Real.log X ^ 4 / Q) < X ^ 2 * Real.log X ^ 4 / Q ^ 2 := by
  obtain ⟨X0, h0⟩ := eventually_atTop.mp
    (Arithmetic597.eventually_log_pow_le_rpow 10 (show (0 : ℝ) < 1 / 8 by norm_num))
  let T := max 3 (max (Real.exp 1) (max (|C| + 1) (|X0| + 1)))
  let X := T ^ 8
  let Q := T ^ 2
  have hT3 : 3 ≤ T := le_max_left _ _
  have hTe : Real.exp 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTC : |C| + 1 ≤ T := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hT0 : |X0| + 1 ≤ T := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hT1 : 1 ≤ T := by linarith only [hT3]
  have hTpos : 0 < T := by linarith only [hT3]
  have hTX : T ≤ X := le_self_pow₀ hT1 (by norm_num)
  have hX : 16 ≤ X := by
    calc
      (16 : ℝ) ≤ (3 : ℝ) ^ 8 := by norm_num
      _ ≤ X := pow_le_pow_left₀ (by norm_num) hT3 8
  have hlog : 0 < Real.log X := Real.log_pos (by linarith only [hX])
  have hX0 : X0 ≤ X := by linarith only [le_abs_self X0, hT0, hTX]
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hpow (r : ℝ) : X ^ r = T ^ (8 * r) := by
    change (T ^ (8 : ℕ)) ^ r = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
    norm_num
  have hP : Real.exp 1 ≤ cutoff X Q := by
    have hsmall := h0 X hX0
    rw [hpow] at hsmall
    norm_num at hsmall
    apply hTe.trans
    change T ≤ Q / Real.log X ^ 10
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [Q, pow_two] using mul_le_mul_of_nonneg_left hsmall hTpos.le
  have hQ : Q ≤ X ^ (1 / 2 : ℝ) / 2 := by
    rw [hpow]
    norm_num
    have hQ2 : 2 ≤ Q := by
      change (2 : ℝ) ≤ T ^ 2
      nlinarith only [hT3, sq_nonneg (T - 3)]
    change Q ≤ T ^ (2 * 2 : ℕ) / 2
    rw [pow_mul]
    change Q ≤ Q ^ 2 / 2
    nlinarith only [mul_le_mul_of_nonneg_right hQ2 hQpos.le]
  refine ⟨X, Q, hX, hP, hQ, ?_⟩
  have hQloss : C < X / Q := by
    have hratio : X / Q = T ^ 6 := by unfold X Q; field_simp
    rw [hratio]
    exact (show C < T by linarith only [le_abs_self C, hTC]).trans_le
      (le_self_pow₀ hT1 (by norm_num))
  calc
    _ < (X / Q) * (X * Real.log X ^ 4 / Q) :=
      mul_lt_mul_of_pos_right hQloss (by positivity)
    _ = _ := by ring

/-- LEAF P0071 page 350 before Theorem 2 and page 359. Class EASY.
The prime and elementary sums with the quarter cutoff are the differences
of their two inclusive initial sums. -/
theorem leaf_stopped_initial_remainder_diff (X η : ℝ) (q a : ℕ) (hX : 16 ≤ X) :
    R X η q a = LeanLab.Perelli1996.Decomp88.characterRemainder ⌊2 * X⌋₊ q (a : ℤ) η -
      LeanLab.Perelli1996.Decomp88.characterRemainder (⌈X / 4⌉₊ - 1) q (a : ℤ) η := by
  let A := ⌈X / 4⌉₊
  let B := ⌊2 * X⌋₊
  have hA : 1 ≤ A := by
    exact_mod_cast ((show (1 : ℝ) ≤ X / 4 by linarith only [hX]).trans (Nat.le_ceil (X / 4)))
  have hAB : A ≤ B + 1 := Nat.ceil_le.mpr (by
    push_cast
    linarith only [Nat.lt_floor_add_one (2 * X), hX])
  have hsum (f : ℕ → ℂ) : (∑ n ∈ Icc A B, f n) =
      (∑ n ∈ range (B + 1), f n) - ∑ n ∈ range (A - 1 + 1), f n := by
    have he : Icc A B = Ico A (B + 1) := by
      ext n
      simp only [mem_Icc, mem_Ico]
      omega
    rw [he, show A - 1 + 1 = A by omega]
    exact eq_sub_of_add_eq (by
      simpa only [add_comm] using (Finset.sum_range_add_sum_Ico f hAB))
  simp only [R, S, Tsum, LeanLab.Perelli1996.Decomp88.characterRemainder,
    LeanLab.Perelli1996.Decomp88.primeSum, LeanLab.Perelli1996.Kernel.T, Nat.zero_add,
    Int.cast_natCast, ← leaf_e_eq_kernel]
  change (∑ n ∈ Icc A B, (Λ n : ℂ) * e ((n : ℝ) * ((a : ℝ) / q + η))) -
    (muPhi q : ℂ) * (∑ n ∈ Icc A B, e ((n : ℝ) * η)) = _
  rw [hsum (fun n => (Λ n : ℂ) * e ((n : ℝ) * ((a : ℝ) / q + η))),
    hsum (fun n => e ((n : ℝ) * η))]
  push_cast [muPhi]
  ring

/-- LEAF KPP1993 page 278 displayed equations 6 through 8 and P0071 page 350.
Class MEDIUM. The stopped residue energy is bounded by the two initial character
energies and the noncoprime prime weights. -/
theorem leaf_stopped_residue_transfer (X Q : ℝ) (q : ℕ) [NeZero q]
    (hX : 16 ≤ X) (hQ : 0 < Q) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), Ival X Q q a) ≤
      4 * (LeanLab.Perelli1996.Decomp582a.characterEnergy ⌊2 * X⌋₊ q Q +
        LeanLab.Perelli1996.Decomp582a.characterEnergy (⌈X / 4⌉₊ - 1) q Q) +
      8 * ((LeanLab.PNTPort.BV.psiBad (⌊2 * X⌋₊ : ℝ) q) ^ 2 +
        (LeanLab.PNTPort.BV.psiBad ((⌈X / 4⌉₊ - 1 : ℕ) : ℝ) q) ^ 2) / Q := by
  classical
  let A := ⌈X / 4⌉₊ - 1
  let B := ⌊2 * X⌋₊
  let P := LeanLab.Perelli1996.Decomp88.characterRemainder
  let E := LeanLab.Perelli1996.Decomp582a.characterEnergy
  let Ebad := LeanLab.PNTPort.BV.psiBad
  let δ := 1 / ((q : ℝ) * Q)
  let J := Set.Icc (-δ) δ
  let F := (range q).filter (fun a => a.Coprime q)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hends : -δ ≤ δ := by linarith
  have hpcont (M a : ℕ) : Continuous (fun η => ‖P M q (a : ℤ) η‖ ^ 2) := by
    unfold P LeanLab.Perelli1996.Decomp88.characterRemainder
      LeanLab.Perelli1996.Decomp88.primeSum LeanLab.Perelli1996.Kernel.T LeanLab.Perelli1996.Kernel.e
    fun_prop
  have hinit (M : ℕ) :
      (∑ a ∈ F, ∫ η in J, ‖P M q (a : ℤ) η‖ ^ 2) ≤
        2 * E M q Q + 4 * (Ebad M q) ^ 2 / Q := by
    calc
      _ = ∫ η in J, ∑ a ∈ F, ‖P M q (a : ℤ) η‖ ^ 2 := by
        symm
        exact integral_finsetSum _ (fun a _ => (hpcont M a).integrableOn_Icc)
      _ = ∫ η in J, ∑ a : ZMod q, if IsUnit a then ‖P M q (a.val : ℤ) η‖ ^ 2 else 0 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro η _
        change (∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖P M q (a : ℤ) η‖ ^ 2) =
          ∑ a : ZMod q, if IsUnit a then ‖P M q (a.val : ℤ) η‖ ^ 2 else 0
        rw [LeanLab.PNTPort.LargeSieve.sum_zmod_eq_sum_range, sum_filter]
        apply sum_congr rfl
        intro a ha
        simp only [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.isUnit_iff_coprime]
      _ ≤ _ := LeanLab.Perelli1996.Decomp582a.integrated_arc_comparison M q Q hQ
  have hlocal (a : ℕ) : Ival X Q q a ≤
      2 * (∫ η in J, ‖P B q (a : ℤ) η‖ ^ 2) + 2 * (∫ η in J, ‖P A q (a : ℤ) η‖ ^ 2) := by
    change (∫ η in (-δ)..δ, ‖R X η q a‖ ^ 2) ≤ _
    rw [intervalIntegral.integral_of_le hends, ← integral_Icc_eq_integral_Ioc]
    have hleft : Continuous (fun η => ‖R X η q a‖ ^ 2) := by unfold R S Tsum e; fun_prop
    have hright : Continuous (fun η => 2 * ‖P B q (a : ℤ) η‖ ^ 2 + 2 * ‖P A q (a : ℤ) η‖ ^ 2) :=
      ((hpcont B a).const_mul 2).add ((hpcont A a).const_mul 2)
    calc
      _ ≤ ∫ η in J, (2 * ‖P B q (a : ℤ) η‖ ^ 2 + 2 * ‖P A q (a : ℤ) η‖ ^ 2) := by
        apply setIntegral_mono_on hleft.integrableOn_Icc hright.integrableOn_Icc measurableSet_Icc
        intro η _
        rw [leaf_stopped_initial_remainder_diff X η q a hX]
        change ‖P B q (a : ℤ) η - P A q (a : ℤ) η‖ ^ 2 ≤ _
        have hn := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (P B q (a : ℤ) η) (P A q (a : ℤ) η)) 2
        nlinarith only [hn, sq_nonneg (‖P B q (a : ℤ) η‖ - ‖P A q (a : ℤ) η‖)]
      _ = _ := by
        rw [integral_add ((hpcont B a).const_mul 2).integrableOn_Icc
          ((hpcont A a).const_mul 2).integrableOn_Icc, integral_const_mul, integral_const_mul]
  calc
    _ ≤ ∑ a ∈ F, (2 * (∫ η in J, ‖P B q (a : ℤ) η‖ ^ 2) +
        2 * (∫ η in J, ‖P A q (a : ℤ) η‖ ^ 2)) := sum_le_sum (fun a _ => hlocal a)
    _ = 2 * (∑ a ∈ F, ∫ η in J, ‖P B q (a : ℤ) η‖ ^ 2) +
        2 * (∑ a ∈ F, ∫ η in J, ‖P A q (a : ℤ) η‖ ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (2 * E B q Q + 4 * (Ebad B q) ^ 2 / Q) +
        2 * (2 * E A q Q + 4 * (Ebad A q) ^ 2 / Q) := by
      gcongr
      · exact hinit B
      · exact hinit A
    _ = _ := by
      change _ = 4 * (E B q Q + E A q Q) + 8 * ((Ebad B q) ^ 2 + (Ebad A q) ^ 2) / Q
      ring

/-- LEAF KPP1993 page 278 Lemma 1 and equation 6. Class EASY.
The inclusive zero term changes the normalized character energy by
an elementary contribution at most four over Q after the square inequality. -/
theorem leaf_initial_character_energy (M q : ℕ) [NeZero q] (Q U : ℝ) (hQ : 0 < Q)
    (hU : ∀ χ : DirichletCharacter ℂ q,
      (∫ η in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
        ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η +
          (if χ = 1 then 1 else 0)‖ ^ 2) ≤ U) :
    LeanLab.Perelli1996.Decomp582a.characterEnergy M q Q ≤ 2 * (q : ℝ) * U + 4 / Q := by
  classical
  let δ := 1 / ((q : ℝ) * Q)
  let J := Set.Icc (-δ) δ
  let P (χ : DirichletCharacter ℂ q) := LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hterm (χ : DirichletCharacter ℂ q) :
      (∫ η in J, ‖P χ η‖ ^ 2) ≤ 2 * U + 4 * δ := by
    let b : ℂ := if χ = 1 then 1 else 0
    have hb : ‖b‖ ^ 2 ≤ 1 := by unfold b; split_ifs <;> norm_num
    have hcont := LeanLab.Perelli1996.Decomp582a.continuous_twistedRemainder M χ
    have hcont' : Continuous (fun η : ℝ => ‖P χ η + b‖ ^ 2) :=
      (hcont.add continuous_const).norm.pow 2
    calc
      _ ≤ ∫ η in J, (2 * ‖P χ η + b‖ ^ 2 + 2) := by
        apply setIntegral_mono_on (hcont.norm.pow 2).integrableOn_Icc
          ((hcont'.const_mul 2).add continuous_const).integrableOn_Icc measurableSet_Icc
        intro η _
        change ‖P χ η‖ ^ 2 ≤ 2 * ‖P χ η + b‖ ^ 2 + 2
        have hn := pow_le_pow_left₀ (norm_nonneg (P χ η))
          (show ‖P χ η‖ ≤ ‖P χ η + b‖ + ‖b‖ by simpa only [add_sub_cancel_right] using
            (norm_sub_le (P χ η + b) b)) 2
        nlinarith only [hn, hb, sq_nonneg (‖P χ η + b‖ - ‖b‖)]
      _ = 2 * (∫ η in J, ‖P χ η + b‖ ^ 2) + 4 * δ := by
        rw [integral_add (hcont'.const_mul 2).integrableOn_Icc continuous_const.integrableOn_Icc,
          integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -δ ≤ δ),
          smul_eq_mul]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hU χ) (by norm_num)) (le_refl _)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  change (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q, (∫ η in J, ‖P χ η‖ ^ 2) ≤ _
  calc
    _ ≤ (q : ℝ) / q.totient * ∑ _χ : DirichletCharacter ℂ q, (2 * U + 4 * δ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun χ _ => hterm χ)) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, hcard, nsmul_eq_mul]
      unfold δ
      field_simp

/-- LEAF KPP1993 page 278 Lemma 1 with the P0071 page 359 correction. Class MEDIUM.
Under GRH the initial character polynomial after the principal subtraction
has the corrected fourth logarithmic power in the short arc mean square. -/
theorem leaf_corrected_initial_character_mean :
    GRH → ∃ C M0 : ℝ, 0 ≤ C ∧ ∀ (M q : ℕ) [NeZero q] (Q : ℝ),
      M0 ≤ (M : ℝ) → 1 ≤ M → (q : ℝ) ≤ Q → Q ≤ (M : ℝ) / 2 →
      ∀ χ : DirichletCharacter ℂ q,
        (∫ η in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)),
          ‖LeanLab.Perelli1996.Decomp582a.twistedRemainder M χ η +
            (if χ = 1 then 1 else 0)‖ ^ 2) ≤
        C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q)) := by
  exact corrected_initial_character_mean_k7q2

/-- LEAF KPP1993 pages 278 and 279 displays 6 through 8 with P0071 page 359. Class MEDIUM.
Under GRH, the sum over reduced residues of the stopped remainder mean squares
at a fixed major denominator is bounded using the corrected fourth logarithmic power. -/
theorem leaf_major_residue_remainder_mass :
    GRH → ∃ D X0 : ℝ, 0 ≤ D ∧ ∀ X Q : ℝ, X0 ≤ X → 16 ≤ X →
      Real.exp 1 ≤ cutoff X Q → Q ≤ X ^ (1 / 2 : ℝ) / 2 →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ cutoff X Q →
        ∑ a ∈ (range q).filter (fun a => a.Coprime q), Ival X Q q a ≤
          D * (X * Real.log X ^ 4 / Q) := by
  intro hGRH
  obtain ⟨C, M0, hC, hmean⟩ := leaf_corrected_initial_character_mean hGRH
  let X0 := max 64 (8 * max 1 M0)
  let D := (4 / Real.log 2) ^ 2
  refine ⟨8 * (64 * C + 4) + 16 * D, X0, by positivity, ?_⟩
  intro X Q hX0 hX hP hQ q hq hqP
  let _ : NeZero q := ⟨hq.ne'⟩
  have h64 : 64 ≤ X := (le_max_left _ _).trans hX0
  have hL : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show (3 : ℝ) ≤ X by linarith only [hX]))
  have hL0 : 0 < Real.log X := by linarith only [hL]
  have hQ0 : 0 < Q := (div_pos_iff_of_pos_right (by positivity : 0 < Real.log X ^ 10)).mp
    ((Real.exp_pos 1).trans_le hP)
  have hqQ : (q : ℝ) ≤ Q := hqP.trans (div_le_self hQ0.le (one_le_pow₀ hL))
  have hsqrt : Real.sqrt X ≤ X / 8 := by
    have h : (8 : ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith only [h64])
    nlinarith only [Real.sq_sqrt (show 0 ≤ X by linarith only [hX]),
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg X)]
  have hQ16 : Q ≤ X / 16 := by
    rw [← Real.sqrt_eq_rpow] at hQ
    linarith only [hQ, hsqrt]
  have hXM0 : M0 ≤ X / 8 := by
    have h := (le_max_right (64 : ℝ) (8 * max 1 M0)).trans hX0
    linarith only [h, le_max_right (1 : ℝ) M0]
  let A := ⌈X / 4⌉₊ - 1
  let B := ⌊2 * X⌋₊
  have hAlo : X / 8 ≤ (A : ℝ) := by
    have hA : 1 ≤ ⌈X / 4⌉₊ := by
      exact_mod_cast ((show (1 : ℝ) ≤ X / 4 by linarith only [hX]).trans
        (Nat.le_ceil (X / 4)))
    unfold A
    rw [Nat.cast_sub hA, Nat.cast_one]
    linarith only [Nat.le_ceil (X / 4), h64]
  have hAhi : (A : ℝ) ≤ 2 * X := by
    have hA : 1 ≤ ⌈X / 4⌉₊ := by
      exact_mod_cast ((show (1 : ℝ) ≤ X / 4 by linarith only [hX]).trans
        (Nat.le_ceil (X / 4)))
    unfold A
    rw [Nat.cast_sub hA, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ X / 4 by linarith only [hX]), hX]
  have hBlo : X / 8 ≤ (B : ℝ) := by
    change X/8 ≤ (⌊2 * X⌋₊ : ℝ)
    linarith only [Nat.lt_floor_add_one (2 * X), h64]
  have hBhi : (B : ℝ) ≤ 2 * X := Nat.floor_le (by linarith only [hX])
  let L := Real.log X
  let Z := X * L ^ 4 / Q
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hscale (M : ℕ) (hMlo : X / 8 ≤ (M : ℝ)) (hMhi : (M : ℝ) ≤ 2 * X) :
      LeanLab.Perelli1996.Decomp582a.characterEnergy M q Q ≤ (64 * C + 4) * Z ∧
        (LeanLab.PNTPort.BV.psiBad (M : ℝ) q) ^ 2 / Q ≤ D * Z := by
    have hM1 : 1 ≤ M := by
      exact_mod_cast (show (1 : ℝ) ≤ M by linarith only [h64, hMlo])
    have hMq : Q ≤ (M : ℝ) / 2 := by linarith only [hQ16, hMlo]
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMr
    have hlogB : Real.log (M : ℝ) ≤ 2 * L := by
      have hMM : (M : ℝ) ≤ X ^ 2 := hMhi.trans
        (by nlinarith only [hX, sq_nonneg (X - 2)])
      have h := Real.log_le_log (show (0 : ℝ) < M by linarith only [hMr]) hMM
      rw [Real.log_pow] at h
      simpa only [Nat.cast_ofNat, L] using h
    have hCnorm := leaf_initial_character_energy M q Q
      (C * ((M : ℝ) * Real.log (M : ℝ) ^ 4 / ((q : ℝ) * Q))) hQ0
      (hmean M q Q (hXM0.trans hMlo) hM1 hqQ hMq)
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hCnorm' : LeanLab.Perelli1996.Decomp582a.characterEnergy M q Q ≤
        (2 * C * ((M : ℝ) * Real.log (M : ℝ) ^ 4) + 4) / Q := by
      refine hCnorm.trans_eq ?_
      field_simp
    have hM4 : (M : ℝ) * Real.log (M : ℝ) ^ 4 ≤ 32 * X * L ^ 4 := by
      have hh := mul_le_mul hMhi (pow_le_pow_left₀ hlogM hlogB 4) (by positivity)
        (show (0 : ℝ) ≤ 2 * X by linarith only [hX])
      exact hh.trans_eq (by ring)
    have hXlog : (1 : ℝ) ≤ X * L ^ 4 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hX]) (one_le_pow₀ hL)
    constructor
    · refine hCnorm'.trans ?_
      unfold Z
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hQ0.le
      have hh := mul_le_mul_of_nonneg_left hM4 (show 0 ≤ 2 * C by positivity)
      have hz := mul_le_mul_of_nonneg_left hXlog (show (0 : ℝ) ≤ 4 by norm_num)
      nlinarith only [hh, hz]
    · have hqM : (q : ℝ) ≤ M := by linarith only [hqQ, hMq, hMr]
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      have hlogqb := (Real.log_le_log hqR hqM).trans hlogB
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hbad := LeanLab.PNTPort.BV.psiBad_le hMr hq
      have hh : LeanLab.PNTPort.BV.psiBad (M : ℝ) q ≤ (4 / Real.log 2) * L ^ 2 := by
        refine hbad.trans ?_
        calc
          _ ≤ (2 * L / Real.log 2) * (2 * L) :=
            mul_le_mul (div_le_div_of_nonneg_right hlogqb hlog2.le) hlogB hlogM (by positivity)
          _ = _ := by ring
      have hbad2 := pow_le_pow_left₀ (LeanLab.PNTPort.BV.psiBad_nonneg _ _) hh 2
      have hfinal : ((4 / Real.log 2) * L ^ 2) ^ 2 / Q ≤ D * Z := by
        unfold Z
        calc
          _ = D * (L ^ 4 / Q) := by unfold D; ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
            exact div_le_div_of_nonneg_right
              (le_mul_of_one_le_left (by positivity) (by linarith only [hX])) hQ0.le
      exact (div_le_div_of_nonneg_right hbad2 hQ0.le).trans hfinal
  have hA := hscale A hAlo hAhi
  have hB := hscale B hBlo hBhi
  have ht := leaf_stopped_residue_transfer X Q q hX hQ0
  change _ ≤ (8 * (64 * C + 4) + 16 * D) * Z
  refine ht.trans ?_
  change 4 * (LeanLab.Perelli1996.Decomp582a.characterEnergy B q Q +
    LeanLab.Perelli1996.Decomp582a.characterEnergy A q Q) +
    8 * ((LeanLab.PNTPort.BV.psiBad (B : ℝ) q) ^ 2 +
      (LeanLab.PNTPort.BV.psiBad (A : ℝ) q) ^ 2) / Q ≤ _
  rw [mul_div_assoc, add_div]
  linarith only [hA.1, hA.2, hB.1, hB.2]

/-- LEAF KPP1993 pages 278 and 279 displays 4 through 10. Class MEDIUM.
The squared remainder and mixed term bound the difference between the
actual major coefficient and its cellwise elementary model.
The uniform stopped character mean square uses P0071 page 359. -/
theorem leaf_major_model_remainder :
    GRH → ∃ A X0 : ℝ, 0 ≤ A ∧ ∀ X Q : ℝ, X0 ≤ X → 16 ≤ X →
      Real.exp 1 ≤ cutoff X Q → Q ≤ X ^ (1 / 2 : ℝ) / 2 →
      ∀ m ∈ evenInterval X (4 * Q ^ 2),
        ‖majorCoefficient X Q m - majorModelCoefficient X Q m‖ ≤
          A * Real.sqrt (cutoff X Q / Q * Real.log X ^ 4) * X := by
  intro hGRH
  obtain ⟨D, X0, hD, hmass⟩ := leaf_major_residue_remainder_mass hGRH
  obtain ⟨K, hK, hmean⟩ := leaf_totient_sqrt_mean
  refine ⟨D + (D + 5) * K, X0, by positivity, ?_⟩
  intro X Q h0 hX hP hQ m _
  let P := cutoff X Q
  let L := Real.log X
  let N := ⌊Q⌋₊
  let M := ⌊P⌋₊
  let V := P / Q * L ^ 4
  let Z := X * L ^ 4 / Q
  let Y := X * L ^ 2 / Real.sqrt Q
  have hL : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (show (3 : ℝ) ≤ X by linarith only [hX]))
  have hL0 : 0 < L := by linarith only [hL]
  have hP0 : 0 < P := (Real.exp_pos 1).trans_le hP
  have hQ0 : 0 < Q := (div_pos_iff_of_pos_right (by positivity : 0 < L ^ 10)).mp hP0
  have hPQ : P ≤ Q := div_le_self hQ0.le (one_le_pow₀ hL)
  have hQ2 : 2 ≤ Q := Real.exp_one_gt_two.le.trans (hP.trans hPQ)
  have hMN : M ≤ N := Nat.floor_mono hPQ
  have hM : (M : ℝ) ≤ P := Nat.floor_le hP0.le
  have hX0 : 0 < X := by linarith only [hX]
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hV1 : V ≤ 1 := by
    have h : V = 1 / L ^ 6 := by
      change (Q / L ^ 10) / Q * L ^ 4 = _
      field_simp
    rw [h]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ hL)
  have hV : V ≤ Real.sqrt V := by
    have hs := Real.sqrt_le_one.mpr hV1
    nlinarith only [Real.sq_sqrt hV0, mul_nonneg (Real.sqrt_nonneg V) (sub_nonneg.mpr hs)]
  have hYeq : Y * Real.sqrt P = X * Real.sqrt V := by
    have hLsq : 0 ≤ L ^ 2 := sq_nonneg _
    have hL4 : Real.sqrt (L ^ 4) = L ^ 2 := by
      rw [show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq hLsq]
    unfold Y V
    rw [Real.sqrt_mul (div_nonneg hP0.le hQ0.le), Real.sqrt_div hP0.le, hL4]
    ring
  let g (r : ℚ) := ∫ α in (mediant (fareyPrev N r) r : ℝ)..(mediant r (fareyNext N r) : ℝ),
    ((muPhi r.den : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α)
  let f (r : ℚ) := ‖arcCoefficient X Q m r - g r‖
  let F := (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ r.den ≤ M)
  have hF : (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ P) = F := by
    ext r
    simp only [F, M, mem_filter, Nat.le_floor_iff hP0.le]
  have hterm (q : ℕ) (hqM : q ∈ Icc 1 M) :
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), f ((a : ℚ) / q) ≤
        D * Z + (D + 5) * Y * (1 / Real.sqrt (q.totient : ℝ)) := by
    have hq := (mem_Icc.mp hqM).1
    have hqN := (mem_Icc.mp hqM).2.trans hMN
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr (mem_Icc.mp hqM).2).trans hM
    let w := Real.sqrt Q
    let φ := (q.totient : ℝ)
    let s := Real.sqrt φ
    let t := w / (L ^ 2 * s)
    have hφ : 0 < φ := by
      change (0 : ℝ) < q.totient
      exact_mod_cast Nat.totient_pos.mpr hq
    have hw : 0 < w := Real.sqrt_pos_of_pos hQ0
    have hs : 0 < s := Real.sqrt_pos_of_pos hφ
    have ht : 0 < t := by dsimp [t]; positivity
    have hw2 : w ^ 2 = Q := Real.sq_sqrt hQ0.le
    have hs2 : s ^ 2 = φ := Real.sq_sqrt hφ.le
    have hmod := leaf_major_denominator_bound X Q t (D * Z) m q
      hX hQ2 hq hqN ht (hmass X Q h0 hX hP hQ q hq hqP)
    have heq : (1 + t) * (D * Z) + (5 * X / t) / φ =
        D * Z + (D + 5) * Y * (1 / s) := by
      change (1 + w / (L ^ 2 * s)) * (D * (X * L ^ 4 / Q)) +
        (5 * X / (w / (L ^ 2 * s))) / φ =
          D * (X * L ^ 4 / Q) + (D + 5) * (X * L ^ 2 / w) * (1 / s)
      rw [← hw2, ← hs2]
      field_simp
      ring
    have hid : ∑ a ∈ (range q).filter (fun a => a.Coprime q), f ((a : ℚ) / q) =
        ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          let r : ℚ := (a : ℚ) / q
          ‖arcCoefficient X Q m r -
            (∫ α in (mediant (fareyPrev ⌊Q⌋₊ r) r : ℝ)..(mediant r (fareyNext ⌊Q⌋₊ r) : ℝ),
              ((muPhi q : ℂ) * Tsum X (α - r)) ^ 2 * e (-(m : ℝ) * α))‖ := by
      apply sum_congr rfl
      intro a ha
      rw [show f ((a : ℚ) / q) = ‖arcCoefficient X Q m ((a : ℚ) / q) - g ((a : ℚ) / q)‖ from rfl]
      simp only [g, N, LeanLab.HardyLittlewood1923.Geometry448.center_den hq (mem_filter.mp ha).2]
    rw [hid, ← heq]
    exact hmod
  change ‖(∑ r ∈ (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ P),
      arcCoefficient X Q m r) -
      (∑ r ∈ (fareyPoints N).filter (fun r => 0 ≤ r ∧ r < 1 ∧ (r.den : ℝ) ≤ P), g r)‖ ≤ _
  rw [hF, ← sum_sub_distrib]
  have hsums : (∑ r ∈ F, f r) ≤ D * Z * (M : ℝ) +
      (D + 5) * Y * (K * Real.sqrt (M : ℝ)) := by
    have hcard : (Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
    calc
      _ = ∑ q ∈ Icc 1 M, ∑ a ∈ (range q).filter (fun a => a.Coprime q), f ((a : ℚ) / q) :=
        leaf_farey_centers_reindex hMN f
      _ ≤ ∑ q ∈ Icc 1 M, (D * Z + (D + 5) * Y * (1 / Real.sqrt (q.totient : ℝ))) :=
        sum_le_sum hterm
      _ = D * Z * (M : ℝ) + (D + 5) * Y * (∑ q ∈ Icc 1 M, 1 / Real.sqrt (q.totient : ℝ)) := by
        rw [sum_add_distrib, sum_const, hcard, nsmul_eq_mul, ← mul_sum]
        ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hmean M)
        (show 0 ≤ (D + 5) * Y by positivity))
  calc
    _ ≤ ∑ r ∈ F, f r := norm_sum_le _ _
    _ ≤ _ := hsums
    _ ≤ D * Z * P + (D + 5) * Y * (K * Real.sqrt P) := by
      gcongr
    _ = D * X * V + (D + 5) * K * X * Real.sqrt V := by
      have hz : Z * P = X * V := by unfold Z V; ring
      calc
        _ = D * (Z * P) + ((D + 5) * K) * (Y * Real.sqrt P) := by ring
        _ = _ := by rw [hz, hYeq]; ring
    _ ≤ D * X * Real.sqrt V + (D + 5) * K * X * Real.sqrt V :=
      add_le_add (mul_le_mul_of_nonneg_left hV (show 0 ≤ D * X by positivity)) (le_refl _)
    _ = _ := by change _ = (D + (D + 5) * K) * Real.sqrt V * X; ring

end LeanLab.LanguascoPerelli1996.Decomp597a
