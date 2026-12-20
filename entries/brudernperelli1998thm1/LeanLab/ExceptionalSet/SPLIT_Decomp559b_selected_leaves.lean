module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559bBase
public import LeanLab.Tchudakov1938.Decomp362f
public import LeanLab.VanDerCorput1939.Totient
public import LeanLab.ExceptionalSet.BhowmikGrimmelt2026
public import LeanLab.ExceptionalSet.U1432MVNoExc
public import LeanLab.ChenExplicit.TwinCNumeric
public import LeanLab.Perelli1996.Definitions88

/-!
Brüdern and Perelli 1998, pages 362 and 363, cases i, ii a and ii b.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Filter Finset Real
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.Tchudakov1938.Decomp362f (nonprincipal_zero_gap)

/-- LEAF. Class EASY. P0082 page 363, case ii a after display 20.
The inverse totient factor is bounded by a constant times the zero gap
when the gap has an inverse square root lower bound. -/
theorem leaf_coprime_totient_of_gap (r : ℕ) (hr : 0 < r) (b t : ℝ) (hb : 0 < b)
    (hgap : b * (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ t) :
    (r : ℝ) / (r.totient : ℝ) ^ 2 ≤ (4 / b) * t := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hφ := LeanLab.VanDerCorput1939.totient_ge r hr
  have hsquare : ((1 / 2 : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ (r.totient : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hφ 2
  calc
    _ ≤ (r : ℝ) / ((1 / 2 : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left hrR.le (by positivity) hsquare
    _ = 4 * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (3 / 4 : ℝ)),
        ← Real.rpow_mul hrR.le]
      norm_num
      calc
        _ = 4 * ((r : ℝ) ^ (1 : ℝ) / (r : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by rw [← Real.rpow_sub hrR]; norm_num
    _ = (4 / b) * (b * (r : ℝ) ^ (-(1 / 2 : ℝ))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

/-- LEAF. Class EASY. P0082 page 363, case ii a after display 20.
The selected exceptional conductor has inverse totient factor at most a
constant times the width of the real zero interval. The constant comes
from the lab's ineffective Siegel bound. -/
theorem leaf_coprime_selected_totient_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (a P : ℝ) (r : ℕ),
      0 < a → 1 < P → SelectedRealZero a P r →
      r = 1 ∨ (r : ℝ) / (r.totient : ℝ) ^ 2 ≤ C * a / Real.log P := by
  obtain ⟨b, hb, hgap⟩ := nonprincipal_zero_gap (1 / 2) (by norm_num)
  refine ⟨4 / b, by positivity, fun a P r _ _ hs => ?_⟩
  rcases hs with ⟨hr, _⟩ | ⟨hr, χ, β, _, hsq, hχ, _, hlo, hhi, hz, _⟩
  · exact Or.inl hr
  · have hφ := leaf_coprime_totient_of_gap r (Nat.pos_of_ne_zero hr.ne) b (1 - β) hb
      (@hgap r hr χ hχ hsq β hhi.le hz)
    refine Or.inr (hφ.trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlo]) (by positivity)

/-- LEAF. Class EASY. P0082 page 363, case ii a after display 20.
For a sufficiently large cutoff the selected conductor has an arbitrarily
small inverse totient factor. CONDITIONAL ON the selected zero premise. -/
theorem leaf_coprime_totient_small_of_cutoff (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ (P : ℝ), P₀ ≤ P → ∀ r : ℕ, SelectedRealZero a P r →
      r = 1 ∨ (r : ℝ) / (r.totient : ℝ) ^ 2 ≤ ε := by
  obtain ⟨C, _, hratio⟩ := leaf_coprime_selected_totient_log
  refine ⟨max 2 (Real.exp (C * a / ε)), le_max_left _ _, ?_⟩
  intro P hP r hselected
  have hP' : 1 < P := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hP)
  have hlog := (Real.le_log_iff_exp_le (by positivity : 0 < P)).mpr
    ((le_max_right _ _).trans hP)
  have hsmall : C * a / Real.log P ≤ ε := by
    rw [div_le_iff₀ (Real.log_pos hP')]
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hlog
  exact (hratio a P r ha hP' hselected).imp id (fun h => h.trans hsmall)

/-- LEAF. Class MEDIUM. P0082 page 358 display 11.
For positive even frequencies the full singular series over all
primes equals the even Euler form with the finite correction product. -/
theorem leaf_absent_singular_even_euler (m : ℕ) (hm : 0 < m) (he : Even m) :
    LeanLab.Perelli1996.Sing m = LeanLab.ExceptionalSet.BG2026.Sing m := by
  classical
  let oddPrimes : Set ℕ := {p | p.Prime ∧ 2 < p}
  let base (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1) ^ 2
  let correctionPrimes := m.primeFactors.filter (fun p => 2 < p)
  let correction (p : ℕ) : ℝ := if p ∈ correctionPrimes then 1 + 1 / ((p : ℝ) - 2) else 1
  let atTwo (p : ℕ) : ℝ := if p = 2 then 2 else 1
  let allPrimes : Set ℕ := {p | p.Prime}
  let factor (p : ℕ) : ℝ :=
    if p ∣ m then 1 + 1 / ((p : ℝ) - 1) else base p
  have hbase : Multipliable (oddPrimes.mulIndicator base) :=
    multipliable_subtype_iff_mulIndicator.mp LeanLab.ChenExplicit.twinC_multipliable
  have hcorrection (p : ℕ) (hp : p ∉ correctionPrimes) : correction p = 1 := ite_eq_right hp
  have hcorr : Multipliable correction := multipliable_of_ne_finset_one hcorrection
  have htwo (p : ℕ) (hp : p ∉ ({2} : Finset ℕ)) : atTwo p = 1 :=
    ite_eq_right (by simpa using hp)
  have ht : Multipliable atTwo := multipliable_of_ne_finset_one htwo
  have hsplit (p : ℕ) : allPrimes.mulIndicator factor p =
      atTwo p * (oddPrimes.mulIndicator base p * correction p) := by
    by_cases hp : p.Prime
    · have hpAll : p ∈ allPrimes := hp
      rw [Set.mulIndicator_of_mem hpAll]
      by_cases hp2 : p = 2
      · subst p
        have hnod : 2 ∉ oddPrimes := by simp [oddPrimes]
        have hdiv := even_iff_two_dvd.mp he
        rw [Set.mulIndicator_of_notMem hnod]
        norm_num [factor, atTwo, correction, correctionPrimes, hdiv]
      · have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (fun h => hp2 h.symm)
        have hpOdd : p ∈ oddPrimes := ⟨hp, hpgt⟩
        have hpmem : p ∈ correctionPrimes ↔ p ∣ m := by
          simp [correctionPrimes, Nat.mem_primeFactors, hp, hpgt, hm.ne']
        rw [Set.mulIndicator_of_mem hpOdd]
        by_cases hd : p ∣ m
        · have hq : (2 : ℝ) < p := by exact_mod_cast hpgt
          have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
          simp only [factor, ite_eq_left hd, atTwo, ite_eq_right hp2, one_mul, correction, ite_eq_left (hpmem.mpr hd), base]
          field_simp
          ring
        · simp [factor, hd, atTwo, hp2, correction, hpmem]
    · have hpAll : p ∉ allPrimes := hp
      have hpOdd : p ∉ oddPrimes := fun h => hp h.1
      have hp2 : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
      have hpmem : p ∉ correctionPrimes :=
        fun h => hp ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1)
      rw [Set.mulIndicator_of_notMem hpAll, Set.mulIndicator_of_notMem hpOdd]
      simp [atTwo, hp2, correction, hpmem]
  calc
    _ = ∏' p : allPrimes, factor p := rfl
    _ = ∏' p, allPrimes.mulIndicator factor p := _root_.tprod_subtype _ _
    _ = ∏' p, atTwo p * (oddPrimes.mulIndicator base p * correction p) :=
      tprod_congr hsplit
    _ = (∏' p, atTwo p) * ((∏' p, oddPrimes.mulIndicator base p) * ∏' p, correction p) := by
      rw [ht.tprod_mul (hbase.mul hcorr), hbase.tprod_mul hcorr]
    _ = _ := by
      rw [tprod_eq_prod htwo, Finset.prod_singleton, ← _root_.tprod_subtype oddPrimes base, tprod_eq_prod hcorrection]
      have hcprod : ∏ p ∈ correctionPrimes, correction p =
          ∏ p ∈ correctionPrimes, (1 + 1 / ((p : ℝ) - 2)) :=
        Finset.prod_congr rfl (fun _ hp => ite_eq_left hp)
      rw [hcprod, LeanLab.ExceptionalSet.BG2026.Sing]
      change 2 * (LeanLab.ChenExplicit.twinC * _) = 2 * LeanLab.ChenExplicit.twinC * _
      ring

/-- LEAF. Class EASY. P0082 page 358 display 11 and page 362 case i.
For positive even m the ordinary singular series in its even Euler form
is at least thirteen twentieths of the totient ratio. -/
theorem leaf_absent_singular_lower (m : ℕ) (hm : 0 < m) (he : Even m) :
    (13 / 20 : ℝ) * ((m : ℝ) / (m.totient : ℝ)) ≤ LeanLab.ExceptionalSet.BG2026.Sing m := by
  have hset : m.primeFactors.erase 2 = m.primeFactors.filter (fun p => 2 < p) := by
    ext p
    rw [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le hne.symm⟩
    · rintro ⟨hp, hlt⟩
      exact ⟨ne_of_gt hlt, hp⟩
  have hprod : LeanLab.ExceptionalSet.MV75U1432.singProd m =
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
    rw [LeanLab.ExceptionalSet.MV75U1432.singProd, hset]
    apply Finset.prod_congr rfl
    intro p hp
    have hpR : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hC : (13 / 20 : ℝ) ≤ LeanLab.ExceptionalSet.BG2026.C0 := by
    change (13 / 20 : ℝ) ≤ LeanLab.ChenExplicit.twinC
    calc
      (13 / 20 : ℝ) = 65 / 100 := by norm_num
      _ ≤ _ := LeanLab.ChenExplicit.twinC_ge_065
  have hs := LeanLab.ExceptionalSet.MV75U1432.div_totient_le_singProd hm.ne' he
  calc
    _ ≤ LeanLab.ExceptionalSet.BG2026.C0 * ((m : ℝ) / (m.totient : ℝ)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ LeanLab.ExceptionalSet.BG2026.C0 * (2 * LeanLab.ExceptionalSet.MV75U1432.singProd m) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    _ = _ := by rw [hprod, LeanLab.ExceptionalSet.BG2026.Sing]; ring

/-- LEAF. Class MEDIUM. P0082 page 358 Lemma 2 and page 362 case i.
The cited ordinary major arc formula gives a uniform lower bound
on even frequencies in the upper half. CONDITIONAL ON
`majorFormula`, the small delta form of Lemma 2. -/
theorem leaf_absent_upper_half_of_major_formula (a : ℝ)
    (majorFormula : ∃ b K δ₁ : ℝ, 0 < b ∧ 0 < K ∧ 0 < δ₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        let P := X ^ (6 * δ)
        SelectedRealZero a P 1 →
        ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X →
          ‖R1 P X (m : ℤ) - (((m : ℝ) * LeanLab.Perelli1996.Sing m : ℝ) : ℂ)‖ ≤
            K * ((m : ℝ) / (m.totient : ℝ)) * X * Real.exp (-(b * Real.log X / Real.log P))) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 < X →
        let P := X ^ (6 * δ)
        SelectedRealZero a P 1 →
        ∀ m : ℕ, Even m → X / 2 < (m : ℝ) → (m : ℝ) ≤ X →
          (13 / 80 : ℝ) * ((m : ℝ) / (m.totient : ℝ)) * X ≤ (R1 P X (m : ℤ)).re := by
  obtain ⟨b, K, δ₁, hb, hK, hδ₁, hformula⟩ := majorFormula
  refine ⟨min δ₁ (13 * b / (480 * K)), lt_min hδ₁ (by positivity),
    fun δ hδ hδ₀ => ?_⟩
  obtain ⟨X₀, hformula⟩ := hformula δ hδ (hδ₀.trans_le (min_le_left _ _))
  refine ⟨X₀, ?_⟩
  intro X hX hx P hs m hev hmhalf hmX
  have hXpos : 0 < X := by linarith
  have hm1 : 1 ≤ m := by
    have hm0 : (0 : ℝ) < m := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hm0.ne')
  have hnorm := hformula X hX hs m hm1 hmX
  have hratio : b * Real.log X / Real.log P = b / (6 * δ) := by
    dsimp only [P]
    rw [Real.log_rpow hXpos]
    field_simp [(Real.log_pos hx).ne']
  rw [hratio] at hnorm
  have hdecay : K * Real.exp (-(b / (6 * δ))) ≤ 13 / 80 := by
    have hz : 0 < b / (6 * δ) := by positivity
    have hexp : Real.exp (-(b / (6 * δ))) ≤ 1 / (b / (6 * δ)) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hz (by linarith [Real.add_one_le_exp (b / (6 * δ))])
    calc
      _ ≤ K * (1 / (b / (6 * δ))) := mul_le_mul_of_nonneg_left hexp hK.le
      _ = K * (6 * δ) / b := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ hb]
        have hsmall := (lt_div_iff₀ (by positivity : 0 < 480 * K)).mp
          (hδ₀.trans_le (min_le_right δ₁ _))
        linarith
  set M : ℝ := (m : ℝ) / (m.totient : ℝ)
  have hM : 0 ≤ M := by positivity
  have hsing : (13 / 20 : ℝ) * M ≤ LeanLab.Perelli1996.Sing m := by
    rw [leaf_absent_singular_even_euler m hm1 hev]
    exact leaf_absent_singular_lower m hm1 hev
  have hmain : (13 / 40 : ℝ) * M * X ≤ (m : ℝ) * LeanLab.Perelli1996.Sing m := by
    calc
      _ = (X / 2) * ((13 / 20 : ℝ) * M) := by ring
      _ ≤ (m : ℝ) * ((13 / 20 : ℝ) * M) :=
        mul_le_mul_of_nonneg_right hmhalf.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsing (by positivity)
  have he : ‖R1 P X (m : ℤ) - (((m : ℝ) * LeanLab.Perelli1996.Sing m : ℝ) : ℂ)‖ ≤
      (13 / 80 : ℝ) * M * X := by
    refine hnorm.trans ?_
    calc
      _ = (K * Real.exp (-(b / (6 * δ)))) * (M * X) := by ring
      _ ≤ (13 / 80 : ℝ) * (M * X) := mul_le_mul_of_nonneg_right hdecay (by positivity)
      _ = _ := by ring
  have hre := Complex.abs_re_le_norm
    (R1 P X (m : ℤ) - (((m : ℝ) * LeanLab.Perelli1996.Sing m : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  linarith only [hmain, (abs_le.mp (hre.trans he)).1]

/-- LEAF. Class EASY. P0082 pages 362 and 363, cases i, ii a and ii b.
A signed lower bound on the upper half of the scale transfers to
either even adjacent floor value in the sparse window. CONDITIONAL ON
`upperHalfBound`, the chosen case estimate on integer frequencies. -/
theorem leaf_selected_lower_of_upper_half
    (γ a : ℝ) (hγ : 0 < γ) (caseCondition : ℕ → ℤ → Prop)
    (upperHalfBound : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ c A X₀ : ℝ, 0 < c ∧ 0 < A ∧ ∀ X : ℝ, X₀ ≤ X → 1 < X →
        let P := X ^ (6 * δ)
        ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
          ∀ m : ℤ, X / 2 < (m : ℝ) → (m : ℝ) ≤ X → Even m → caseCondition r m →
            c * X ≤ (R1 P X m).re + A * X * divisorError r P m) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ X → caseCondition r (nu γ n + j) →
                c * X ≤ (R1 P X (nu γ n + j)).re + A * X * divisorError r P (nu γ n + j) := by
  obtain ⟨δ₀, hδ₀, hbound⟩ := upperHalfBound
  refine ⟨δ₀, hδ₀, fun δ hδ hδs => ?_⟩
  obtain ⟨c, A, X₀, hc, hA, hbound⟩ := hbound δ hδ hδs
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hγ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨1, one_pos, fun _ _ _ => ⟨c, A, hc, hA, N₀, ?_⟩⟩
  intro N hN X P r hr hrP hs j hj n hn heven hupper hcase
  obtain ⟨hthreshold, htwo⟩ := max_le_iff.mp (hN₀ N hN)
  have hfloor := (Finset.mem_filter.mp hn).2.1
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := by rcases hj with rfl | rfl <;> norm_num
  have hlower : X / 2 < ((nu γ n + j : ℤ) : ℝ) := by
    change F γ N / 2 < ((nu γ n + j : ℤ) : ℝ)
    push_cast
    linarith
  exact hbound X hthreshold (by change 2 ≤ X at htwo; linarith) r hr hrP hs _
    hlower hupper heven hcase

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
