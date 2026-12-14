module

public import LeanLab.BHP1997.Route512TotientMean
public import LeanLab.Halupczok2012.Circle398
public import LeanLab.Perelli1996.Series320

/-!
Elementary steps for the major arcs of Perelli and Pintz 1993.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Split398aMajorLeaves

open Finset
open LeanLab.Halupczok2012.Decomp398a
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- LEAF PP1993 page 43, Ramanujan sum definition. The two complete reduced residue
systems yield the same character sum. Class EASY. -/
theorem reduced_residue_sum_eq (q : ℕ) (hq : 0 < q) (m : ℤ) :
    (∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q), phase ((a : ℝ) * (m : ℝ) / q)) =
      LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
  rcases eq_or_lt_of_le (show 1 ≤ q by omega) with he | hgt
  · subst q
    have hleft : (Icc 1 1).filter (fun a : ℕ => a.Coprime 1) = {1} := by decide
    have hright : (range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    rw [LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt, hleft, hright, sum_singleton,
      sum_singleton]
    simp only [Nat.cast_one, one_mul, div_one, Nat.cast_zero, mul_zero]
    change LeanLab.PNTPort.LargeSieve.e (m : ℝ) = LeanLab.PNTPort.LargeSieve.e 0
    rw [LeanLab.PNTPort.LargeSieve.e_int, LeanLab.PNTPort.LargeSieve.e_zero]
  · have hres : (Icc 1 q).filter (fun a => a.Coprime q) =
        (range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨⟨ha, haq⟩, hc⟩
        have hne : a ≠ q := by
          intro heq
          subst a
          have : q = 1 := (Nat.coprime_self q).mp hc
          omega
        exact ⟨lt_of_le_of_ne haq hne, hc⟩
      · rintro ⟨haq, hc⟩
        have ha : a ≠ 0 := by
          rintro rfl
          have : q = 1 := (Nat.coprime_zero_left q).mp hc
          omega
        exact ⟨⟨by omega, haq.le⟩, hc⟩
    rw [hres, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt]
    apply sum_congr rfl
    intro a _
    change LeanLab.PNTPort.LargeSieve.e ((a : ℝ) * (m : ℝ) / q) =
      LeanLab.PNTPort.LargeSieve.e ((m : ℝ) * (a : ℝ) / q)
    rw [mul_comm (a : ℝ)]

/-- LEAF PP1993 page 41, binary singular series, used on page 45 after display 7.
The lab's two definitions of the same binary singular series agree at positive frequencies.
Class EASY. -/
theorem singular_series_eq (m : ℕ) (hm : 0 < m) :
    S m = LeanLab.Perelli1996.Sing m := by
  have hlocal (p : Nat.Primes) : locS m p = LeanLab.Perelli1996.singF m p := by
    unfold locS cPZ LeanLab.Perelli1996.singF
    have hp : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp' : (p.1 : ℝ) - 1 ≠ 0 := by linarith
    have hdvd : ((p.1 : ℤ) ∣ (m : ℤ)) ↔ p.1 ∣ m := Int.natCast_dvd_natCast
    by_cases hd : p.1 ∣ m
    · rw [if_pos (hdvd.mpr hd), if_pos hd]
      field_simp
    · rw [if_neg (mt hdvd.mp hd), if_neg hd]
      ring
  have hs := hasProd_primes_tendsto (locS m) (summable_pert (locS m) hm (by
    intro p hp
    unfold locS cPZ
    have hdvd : ((p : ℤ) ∣ (m : ℤ)) ↔ p ∣ m := Int.natCast_dvd_natCast
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    by_cases hd : p ∣ m
    · rw [if_pos (hdvd.mpr hd), if_pos hd, add_sub_cancel_left,
        show ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = 1 / ((p : ℝ) - 1) by
          field_simp]
      rw [abs_of_nonneg (by positivity)]
      have h := (div_le_one hp1).mpr (show (1 : ℝ) ≤ p - 1 by linarith)
      linarith [show 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]
    · rw [if_neg (mt hdvd.mp hd), if_neg hd, add_sub_cancel_left]
      rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg ((p : ℝ) - 1)), add_zero]))
  rw [LeanLab.Perelli1996.sing_eq]
  exact (tendsto_nhds_unique (S_tendsto hm.ne') hs).trans (tprod_congr hlocal)

/-- LEAF PP1993 page 45 after display 7. The full singular series is its finite sum up to
the cutoff plus the convergent complementary sum. Class EASY. -/
theorem coefficient_cut (m : ℕ) (hm : 0 < m) (X : ℝ) (hX : 0 ≤ X) :
    (S m : ℂ) =
      (∑ q ∈ Icc 1 ⌊X⌋₊, LeanLab.Perelli1996.Series320.coefficient m q) +
      ∑' q : ℕ, if X < (q : ℝ) then LeanLab.Perelli1996.Series320.coefficient m q else 0 := by
  let f := LeanLab.Perelli1996.Series320.coefficient m
  have hf : Summable f := (LeanLab.Perelli1996.Series320.summable_norm_coefficient m hm).of_norm
  rw [singular_series_eq m hm, ← LeanLab.Perelli1996.Series320.tsum_coefficient m hm]
  change (∑' q, f q) = (∑ q ∈ Icc 1 ⌊X⌋₊, f q) +
    ∑' q : ℕ, if X < (q : ℝ) then f q else 0
  rw [← hf.sum_add_tsum_subtype_compl (Icc 1 ⌊X⌋₊)]
  rw [show (∑' q : {q : ℕ // q ∉ Icc 1 ⌊X⌋₊}, f q) =
      (∑' q : ℕ, ({q : ℕ | q ∉ Icc 1 ⌊X⌋₊} : Set ℕ).indicator f q) from
    tsum_subtype _ f]
  congr 1
  apply tsum_congr
  intro q
  by_cases hq : q = 0
  · simp [hq, f, LeanLab.Perelli1996.Series320.coefficient_zero]
  · have hmem : q ∉ Icc 1 ⌊X⌋₊ ↔ X < (q : ℝ) := by
      rw [mem_Icc, and_iff_right (show 1 ≤ q by omega), Nat.le_floor_iff hX, not_le]
    by_cases hlt : X < (q : ℝ)
    · rw [Set.indicator_of_mem (hmem.mpr hlt), if_pos hlt]
    · rw [Set.indicator_of_notMem (mt hmem.mp hlt), if_neg hlt]

/-- LEAF PP1993 page 45 after display 7. The first moment of the totient ratio
is bounded by its second moment from Vaughan chapter 3, page 34. Class EASY. -/
theorem sum_totient_ratio_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ,
    ∑ q ∈ Icc 1 X, (q : ℝ) / q.totient ≤ K * X := by
  obtain ⟨K, hK, hsum⟩ := LeanLab.BHP1997.Section2MS.totient_ratio_sq_mean512
  refine ⟨K, hK, fun X => le_trans (sum_le_sum fun q hq => ?_) (hsum X)⟩
  have hq0 : 0 < q := by have := (mem_Icc.mp hq).1; omega
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hratio : 1 ≤ (q : ℝ) / q.totient :=
    (one_le_div hφ).2 (by exact_mod_cast Nat.totient_le q)
  rw [pow_two]
  exact (mul_one ((q : ℝ) / q.totient)).symm.trans_le
    (mul_le_mul_of_nonneg_left hratio (by positivity))

/-- LEAF PP1993 page 43, definition of the unweighted convolution.
Each pair is counted by its second coordinate, so its count is at most the window length.
Class EASY. -/
theorem ppM_le_window (m : ℕ) (N Y : ℝ) (hY : 0 ≤ Y) : ppM m N Y ≤ Y := by
  let s := (Ioo 0 m).filter (ppCond m N Y)
  have hcard : s.card ≤ (Icc 1 ⌊Y⌋₊).card := by
    apply card_le_card_of_injOn (fun h => m - h)
    · intro h hh
      have hmem := mem_filter.mp (show h ∈ s from hh)
      simp only [mem_coe, mem_Icc, Nat.le_floor_iff hY]
      exact ⟨by have := (mem_Ioo.mp hmem.1).2; omega, hmem.2.2.2⟩
    · intro h hh k hk he
      have hh' := (mem_Ioo.mp (mem_filter.mp (show h ∈ s from hh)).1).2
      have hk' := (mem_Ioo.mp (mem_filter.mp (show k ∈ s from hk)).1).2
      change m - h = m - k at he
      omega
  have hfloor : (Icc 1 ⌊Y⌋₊).card = ⌊Y⌋₊ := by simp
  change (s.card : ℝ) ≤ Y
  rw [hfloor] at hcard
  exact (by exact_mod_cast hcard : (s.card : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY)


/-- LEAF PP1993 page 43, window conventions. A positive real window has the
same integer points as the corresponding right closed floor interval. Class EASY. -/
theorem kRange_eq_floor_Ioc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    kRange x y = Ioc ⌊x⌋₊ ⌊x + y⌋₊ := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  ext n
  simp only [kRange, mem_filter, mem_Icc, zero_le, true_and, mem_Ioc,
    Nat.floor_lt hx, Nat.le_floor_iff hxy]
  exact ⟨And.right, fun h => ⟨by exact_mod_cast h.2.trans (Nat.le_ceil (x + y)), h⟩⟩

/-- LEAF PP1993 page 46 before display 12. The character estimates at zero frequency
bound the additive exponential sum over any subset of the interval.
The error from nonunits is bounded by the exceptional prime power mass. Class MEDIUM. -/
theorem additive_error_of_characters {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    {s : Finset ℕ} {T E : ℝ} (hs : s ⊆ Icc 1 ⌊T⌋₊)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ s, ((Λ n : ℂ) * χ (n : ZMod q) - (@ite ℂ (χ = 1) (Classical.propDecidable _) 1 0))‖ ≤ E) :
    ‖∑ n ∈ s, ((Λ n : ℂ) * phase ((a : ℝ) * n / q) - (μ q : ℂ) / q.totient)‖ ≤
      (q : ℝ) * E + LeanLab.PNTPort.BV.psiBad T q := by
  classical
  let R := (range q).filter (fun r => r.Coprime q)
  let w : ℕ → ℂ := fun n => phase ((a : ℝ) * n / q)
  let P : DirichletCharacter ℂ q → ℂ :=
    fun χ => ∑ r ∈ R, w r * χ (r : ZMod q)⁻¹
  let F : DirichletCharacter ℂ q → ℂ :=
    fun χ => ∑ n ∈ s, ((Λ n : ℂ) * χ (n : ZMod q) - (@ite ℂ (χ = 1) (Classical.propDecidable _) 1 0))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hR (r : ℕ) (hr : r ∈ R) : IsUnit (r : ZMod q) :=
    (ZMod.isUnit_iff_coprime r q).mpr (mem_filter.mp hr).2
  have hcard : R.card = q.totient := by
    unfold R Nat.totient
    simp only [Nat.coprime_comm]
  have hperiod (n : ℕ) : w (n % q) = w n := by
    have hphase (k : ℕ) : w k = ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) := by
      have hz := ZMod.stdAddChar_coe (N := q) ((a : ℤ) * (k : ℤ))
      push_cast at hz
      rw [hz]
      unfold w phase LeanLab.PNTPort.LargeSieve.e
      congr 1
      push_cast
      ring
    rw [hphase, hphase, ZMod.natCast_mod]
  have hP1 : P 1 = (μ q : ℂ) := by
    calc
      _ = ∑ r ∈ R, w r := by
        apply sum_congr rfl
        intro r hr
        have hu := hR r hr
        rw [← hu.unit_spec, ZMod.inv_coe_unit, MulChar.one_apply (hu.unit⁻¹).isUnit, mul_one]
      _ = _ := LeanLab.Perelli1996.Ramanujan103.ramanujanSum_coprime q a (NeZero.pos q) ha.symm
  have hP_bound (χ : DirichletCharacter ℂ q) : ‖P χ‖ ≤ q.totient := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ R, (1 : ℝ) := sum_le_sum fun r _ => by
        rw [norm_mul, show ‖w r‖ = 1 from LeanLab.PNTPort.LargeSieve.norm_e _, one_mul]
        exact χ.norm_le_one _
      _ = _ := by simp [hcard]
  have horth (n : ℕ) :
      (∑ χ : DirichletCharacter ℂ q, P χ * χ (n : ZMod q)) =
        if n.Coprime q then (q.totient : ℂ) * w n else 0 := by
    have hf (χ : DirichletCharacter ℂ q) : P χ * χ (n : ZMod q) =
        ∑ r ∈ R, w r * (χ (r : ZMod q)⁻¹ * χ (n : ZMod q)) := by
      rw [show P χ = ∑ r ∈ R, w r * χ (r : ZMod q)⁻¹ from rfl, sum_mul]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    simp_rw [hf]
    rw [sum_comm]
    have hinner (r : ℕ) (hr : r ∈ R) :
        (∑ χ : DirichletCharacter ℂ q, w r * (χ (r : ZMod q)⁻¹ * χ (n : ZMod q))) =
          if r = n % q then (q.totient : ℂ) * w r else 0 := by
      rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hR r hr)]
      have he : (r : ZMod q) = (n : ZMod q) ↔ r = n % q := by
        constructor
        · intro hrn
          have he := congrArg ZMod.val hrn
          simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hr).1),
            ZMod.val_natCast] using he
        · rintro rfl
          exact ZMod.natCast_mod n q
      by_cases heq : r = n % q
      · rw [if_pos (he.mpr heq), if_pos heq, mul_comm]
      · rw [if_neg (mt he.mp heq), if_neg heq, mul_zero]
    rw [sum_congr rfl hinner]
    have hcop : (n % q).Coprime q ↔ n.Coprime q := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm n q, Nat.gcd_rec q n]
    by_cases hn : n.Coprime q
    · have hnr : n % q ∈ R := mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt n (NeZero.pos q)), hcop.mpr hn⟩
      rw [if_pos hn, sum_eq_single_of_mem (n % q) hnr (fun r _ hr => if_neg hr),
        if_pos rfl, hperiod]
    · rw [if_neg hn]
      apply sum_eq_zero
      intro r hr
      rw [if_neg]
      rintro rfl
      exact hn (hcop.mp (mem_filter.mp hr).2)
  have hformula :
      (∑ n ∈ s, ((Λ n : ℂ) * w n - (μ q : ℂ) / q.totient)) =
        (1 / (q.totient : ℂ)) * (∑ χ : DirichletCharacter ℂ q, P χ * F χ) +
        ∑ n ∈ s.filter (fun n => ¬ n.Coprime q), (Λ n : ℂ) * w n := by
    have hterm (χ : DirichletCharacter ℂ q) :
        P χ * F χ = ∑ n ∈ s, ((Λ n : ℂ) * (P χ * χ (n : ZMod q)) -
          if χ = 1 then P χ else 0) := by
      simp only [F, mul_sum]
      apply sum_congr rfl
      intro n _
      split_ifs <;> ring
    simp_rw [hterm]
    rw [sum_comm, mul_sum, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [sum_sub_distrib, ← mul_sum, horth, sum_ite_eq' univ (1 : DirichletCharacter ℂ q)]
    simp only [mem_univ, if_true, hP1]
    by_cases hn : n.Coprime q
    · rw [if_pos hn, if_neg (not_not_intro hn), add_zero]
      field_simp
    · rw [if_neg hn, if_pos hn, mul_zero]
      ring
  have hE : 0 ≤ E := (norm_nonneg _).trans (hχ 1)
  have hchars : ‖(1 / (q.totient : ℂ)) * (∑ χ : DirichletCharacter ℂ q, P χ * F χ)‖ ≤
      (q : ℝ) * E := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum : ‖∑ χ : DirichletCharacter ℂ q, P χ * F χ‖ ≤ (q.totient : ℝ) * (q.totient * E) := by
      calc
        _ ≤ ∑ _χ : DirichletCharacter ℂ q, (q.totient : ℝ) * E := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
          rw [norm_mul]
          exact mul_le_mul (hP_bound χ) (hχ χ) (norm_nonneg _) hφ.le
        _ = _ := by
          rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, nsmul_eq_mul]
    calc
      _ ≤ (1 / (q.totient : ℝ)) * ((q.totient : ℝ) * (q.totient * E)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (q.totient : ℝ) * E := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) hE
  have hbad : ‖∑ n ∈ s.filter (fun n => ¬ n.Coprime q), (Λ n : ℂ) * w n‖ ≤
      LeanLab.PNTPort.BV.psiBad T q := by
    refine (norm_sum_le _ _).trans ?_
    have hnorm (n : ℕ) : ‖(Λ n : ℂ) * w n‖ = Λ n := by
      rw [norm_mul, show ‖w n‖ = 1 from LeanLab.PNTPort.LargeSieve.norm_e _, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp_rw [hnorm]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [hformula]
  exact (norm_add_le _ _).trans (add_le_add hchars hbad)

/-- LEAF PP1993 page 46 display 12. Abel summation on an integer window
costs the total variation of the unit exponential and one endpoint. Class EASY. -/
theorem abel_phase_Ioc (f : ℕ → ℂ) (a b : ℕ) (η : ℝ) {E : ℝ}
    (hE : ∀ t ≤ b, ‖∑ n ∈ Ioc a t, f n‖ ≤ E) :
    ‖∑ n ∈ Ioc a b, f n * phase ((n : ℝ) * η)‖ ≤
      E * (1 + 2 * Real.pi * |η| * ((b - a : ℕ) : ℝ)) := by
  have hE0 := (norm_nonneg _).trans (hE 0 (Nat.zero_le b))
  rcases le_or_gt b a with hba | hab
  · rw [Ioc_eq_empty (not_lt.mpr hba), sum_empty, norm_zero]
    positivity
  let g : ℕ → ℂ := fun n => if a < n then f n else 0
  let w : ℕ → ℂ := fun n => phase ((n : ℝ) * η)
  have hmask (t : ℕ) : (∑ n ∈ range (t + 1), g n) = ∑ n ∈ Ioc a t, f n := by
    simp only [g, ← sum_filter]
    apply sum_congr _ fun _ _ => rfl
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have hA := sum_Ioc_by_parts w g hab
  simp only [smul_eq_mul, hmask, sum_empty, mul_zero, sub_zero, Ioc_eq_empty (lt_irrefl a)] at hA
  have hfg : (∑ n ∈ Ioc a b, w n * g n) = ∑ n ∈ Ioc a b, f n * w n := by
    exact sum_congr rfl fun n hn => by rw [show g n = f n from if_pos (mem_Ioc.mp hn).1, mul_comm]
  rw [hfg] at hA
  change ‖∑ n ∈ Ioc a b, f n * w n‖ ≤ _
  rw [hA]
  have hw (n : ℕ) : ‖w n‖ = 1 := LeanLab.PNTPort.LargeSieve.norm_e _
  have hd (n : ℕ) : ‖w (n + 1) - w n‖ ≤ 2 * Real.pi * |η| := by
    have he : w (n + 1) = w n * phase η := by
      dsimp [w, phase]
      rw [← LeanLab.PNTPort.LargeSieve.e_add]
      congr 1
      push_cast
      ring
    rw [he, ← mul_sub_one, norm_mul, hw, one_mul]
    unfold phase LeanLab.PNTPort.LargeSieve.e
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * η)).trans_eq ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hfirst : ‖w b * ∑ n ∈ Ioc a b, f n‖ ≤ E := by
    rw [norm_mul, hw, one_mul]
    exact hE b le_rfl
  have hsecond : ‖∑ n ∈ Ioc a (b - 1), (w (n + 1) - w n) * ∑ j ∈ Ioc a n, f j‖ ≤
      (2 * Real.pi * |η| * E) * ((b - a : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc a (b - 1), 2 * Real.pi * |η| * E := by
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        exact mul_le_mul (hd n) (hE n ((mem_Ioc.mp hn).2.trans (Nat.sub_le _ _)))
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        have hcast : ((b - 1 - a : ℕ) : ℝ) ≤ (↑(b - a : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le_sub_right (Nat.sub_le b 1) a)
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hcast (show 0 ≤ 2 * Real.pi * |η| * E by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

/-- LEAF PP1993 page 46 display 12. On a major arc the variation factor in
Abel summation costs at most a constant times the square of the denominator cutoff.
Class EASY. -/
theorem phase_log_budget {L B Y η M : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B) (hY : 0 < Y)
    (hM : 0 ≤ M) (hMY : M ≤ 2 * Y) (hη : |η| ≤ L ^ (2 * B) / Y) :
    1 + 2 * Real.pi * |η| * M ≤ (1 + 4 * Real.pi) * L ^ (2 * B) := by
  have hpow : 1 ≤ L ^ (2 * B) := Real.one_le_rpow hL (by positivity)
  have hm := mul_le_mul hη hMY hM (by positivity)
  have hm' : |η| * M ≤ 2 * L ^ (2 * B) := by
    convert hm using 1
    field_simp
  have hg := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * Real.pi by positivity)
  nlinarith


/-- LEAF PP1993 page 45, the series tail before display 8. At a squarefree modulus
the Ramanujan coefficient equals the product of its prime factors in U1462.
Class EASY. -/
theorem coefficient_eq_gS (m q : ℕ) (hq : Squarefree q) :
    LeanLab.Perelli1996.Series320.coefficient m q = (gS m q 0 : ℂ) := by
  let f : ArithmeticFunction ℂ :=
    ⟨LeanLab.Perelli1996.Series320.coefficient m, LeanLab.Perelli1996.Series320.coefficient_zero m⟩
  have hf : f.IsMultiplicative :=
    ⟨LeanLab.Perelli1996.Series320.coefficient_one m, fun {_ _} h =>
      LeanLab.Perelli1996.Series320.coefficient_mul m _ _ h⟩
  change f q = _
  rw [← hf.prod_primeFactors hq, gS, gW, Complex.ofReal_prod]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hval := LeanLab.Perelli1996.Series320.coefficient_prime m p hp'
  rw [show f p = LeanLab.Perelli1996.Series320.coefficient m p from rfl]
  unfold LeanLab.Perelli1996.singF at hval
  simp only [Nat.cast_zero, sub_zero, cPZ, Int.natCast_dvd_natCast]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have hp1 : ((p : ℝ) - 1) ≠ 0 := by linarith
  by_cases hd : p ∣ m
  · rw [if_pos hd] at hval ⊢
    rw [show ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = 1 / ((p : ℝ) - 1) by field_simp]
    exact add_left_cancel (hval.trans (by push_cast; rfl))
  · rw [if_neg hd] at hval ⊢
    apply add_left_cancel (a := (1 : ℂ))
    rw [hval]
    push_cast
    ring

end LeanLab.Halupczok2012.Split398aMajorLeaves
