module

public import LeanLab.ExceptionalSet.PrincipalZeroFree1129
public import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129
public import LeanLab.Linnik.ExplicitFormula.Page
public import LeanLab.Linnik.Decomp1532b2
public import LeanLab.Linnik.ExplicitFormula.ZeroSum
public import LeanLab.Linnik.ExplicitFormula.Residues
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import LeanLab.ExceptionalSet.KnapowskiNearZeros

/-!
Knapowski 1962, page 171 display 2.5 and page 175 display 6.1.
The two character factors contribute their analytic orders separately.
Small squares use the local density estimates.
Unit height intervals cover the wider squares.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSquareCount

open Complex Finset Set Filter
open scoped Topology
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open LeanLab.PNTPort.DirichletZF

/-- Knapowski 1962, page 171 display 2.5. A removed Euler factor contributes
at most one plus the logarithm of its prime to a unit height interval. -/
private theorem euler_factor_order_unit (L : ℝ) (hL : 0 < L) (a : ℂ)
    (t : ℝ) (S : Finset ℂ) (hS : ∀ z ∈ S, |z.im - t| ≤ 1 / 2) :
    ∑ z ∈ S, (analyticOrderNatAt (fun w : ℂ => 1 - a * Complex.exp (-(L : ℂ) * w)) z : ℝ) ≤
      1 + L := by
  classical
  let E : ℂ → ℂ := fun w => 1 - a * Complex.exp (-(L : ℂ) * w)
  let F := S.filter fun z => E z = 0
  let u := fun z : ℂ => L * (z.im - t + 1 / 2)
  let g := fun z : ℂ => ⌊u z⌋₊
  have hu (z : ℂ) (hz : z ∈ S) : 0 ≤ u z ∧ u z ≤ L := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hS z hz)
    dsimp [u]
    constructor
    · exact mul_nonneg hL.le (by linarith)
    · simpa using mul_le_mul_of_nonneg_left (show z.im - t + 1 / 2 ≤ 1 by linarith) hL.le
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hinj : Set.InjOn g F := by
    intro z hz w hw heq
    obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
    have h₁ : a * Complex.exp (-(L : ℂ) * z) = 1 := (sub_eq_zero.mp hz0).symm
    have h₂ : a * Complex.exp (-(L : ℂ) * w) = 1 := (sub_eq_zero.mp hw0).symm
    have ha : a ≠ 0 := by
      intro he
      simp [he] at h₁
    have hex : Complex.exp (-(L : ℂ) * z) = Complex.exp (-(L : ℂ) * w) :=
      mul_left_cancel₀ ha (h₁.trans h₂.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hex
    have hku : u w - u z = (k : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hk
      norm_num [Complex.mul_re, Complex.mul_im] at h
      dsimp [u]
      linear_combination h
    have hzlo := Nat.floor_le (hu z hzS).1
    have hzhi := Nat.lt_floor_add_one (u z)
    have hwlo := Nat.floor_le (hu w hwS).1
    have hwhi := Nat.lt_floor_add_one (u w)
    change ⌊u z⌋₊ = ⌊u w⌋₊ at heq
    rw [heq] at hzlo hzhi
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hn | hp
      · have hn' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hm := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 2 * Real.pi by positivity)
        linarith [Real.pi_gt_three]
      · have hp' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hm := mul_le_mul_of_nonneg_right hp' (show 0 ≤ 2 * Real.pi by positivity)
        linarith [Real.pi_gt_three]
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    exact mul_left_cancel₀ (neg_ne_zero.mpr hLne) hk
  have hmaps : F.image g ⊆ Finset.range (⌊L⌋₊ + 1) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hu z (Finset.filter_subset _ _ hz)).2))
  have hcard : (F.card : ℝ) ≤ 1 + L := by
    have h := Finset.card_le_card hmaps
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h
    have h' : (F.card : ℝ) ≤ (⌊L⌋₊ : ℝ) + 1 := by exact_mod_cast h
    linarith [Nat.floor_le hL.le]
  refine le_trans (le_of_eq ?_) hcard
  change (∑ z ∈ S, (analyticOrderNatAt E z : ℝ)) = F.card
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, F, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hz
  · have hA : AnalyticAt ℂ E z := by dsimp [E]; fun_prop
    have hderiv : HasDerivAt E (-(a * (Complex.exp (-(L : ℂ) * z) * -(L : ℂ)))) z := by
      have h := (Complex.hasDerivAt_exp (-(L : ℂ) * z)).comp z
        ((hasDerivAt_id z).const_mul (-(L : ℂ)))
      simpa [E] using (h.const_mul a).const_sub 1
    have he : a * Complex.exp (-(L : ℂ) * z) = 1 := (sub_eq_zero.mp hz).symm
    have hD : deriv E z ≠ 0 := by
      rw [hderiv.deriv, ← mul_assoc, he]
      simpa using hLne
    rw [analyticOrderNatAt, hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hD]
    simp
  · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz)]
    simp


/-- Knapowski 1962, page 171 display 2.5. The order of an induced character
L-function away from one is the primitive order plus the removed Euler orders. -/
private theorem induced_character_order_sum {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (z : ℂ) (hz : z ≠ 1) :
    let ψ := χ.primitiveCharacter
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    analyticOrderNatAt χ.LFunction z = analyticOrderNatAt ψ.LFunction z +
      ∑ p ∈ m.primeFactors,
        analyticOrderNatAt (fun s : ℂ => 1 - ψ p * (p : ℂ) ^ (-s)) z := by
  intro ψ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let E : ℕ → ℂ → ℂ := fun p s => 1 - ψ p * (p : ℂ) ^ (-s)
  let P : ℂ → ℂ := fun s => ∏ p ∈ m.primeFactors, E p s
  have hE (p : ℕ) (hp : Nat.Prime p) (s : ℂ) : AnalyticAt ℂ (E p) s :=
    analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.cpow analyticAt_id.neg
      (Complex.natCast_mem_slitPlane.mpr hp.ne_zero)))
  have hEone (p : ℕ) (hp : Nat.Prime p) : E p 1 ≠ 0 := by
    intro he
    have hh : ψ p * (p : ℂ) ^ (-(1 : ℂ)) = 1 := (sub_eq_zero.mp he).symm
    have hnorm := congrArg norm hh
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hb : ‖(p : ℂ) ^ (-(1 : ℂ))‖ < 1 := by
      rw [cpow_neg_one, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ hp'
    rw [norm_mul, norm_one] at hnorm
    have ht := mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one ψ (p : ZMod χ.conductor))
      (norm_nonneg ((p : ℂ) ^ (-(1 : ℂ))))
    rw [hnorm, one_mul] at ht
    linarith
  have hEin (p : ℕ) (hp : Nat.Prime p) : analyticOrderAt (E p) z ≠ ⊤ := by
    have hA : AnalyticOnNhd ℂ (E p) univ := fun s _ => hE p hp s
    exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (1 : ℂ)) (mem_univ z) (by rw [analyticOrderAt_eq_zero.mpr (Or.inr (hEone p hp))]; simp)
  have hPo (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
      analyticOrderAt (fun s : ℂ => ∏ p ∈ S, E p s) z = ∑ p ∈ S, analyticOrderAt (E p) z := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [analyticOrderAt_eq_zero]
    | insert p S hp ih =>
        have hS' : ∀ a ∈ S, Nat.Prime a := fun a ha => hS a (Finset.mem_insert_of_mem ha)
        simp only [Finset.prod_insert hp, Finset.sum_insert hp]
        rw [show (fun s : ℂ => E p s * ∏ a ∈ S, E a s) = E p *
          (fun s : ℂ => ∏ a ∈ S, E a s) from rfl]
        rw [analyticOrderAt_mul (hE p (hS p (Finset.mem_insert_self _ _)) z)
          (Finset.analyticAt_fun_prod _ fun a ha => hE a (hS' a ha) z), ih hS']
  have hPa : AnalyticAt ℂ P z := Finset.analyticAt_fun_prod _ fun p hp =>
    hE p (Nat.prime_of_mem_primeFactors hp) z
  have hP := hPo m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hPfin : analyticOrderAt P z ≠ ⊤ := by
    change analyticOrderAt (fun s : ℂ => ∏ p ∈ m.primeFactors, E p s) z ≠ ⊤
    rw [hP, ENat.sum_ne_top]
    exact fun p hp => hEin p (Nat.prime_of_mem_primeFactors hp)
  have heq : χ.LFunction =ᶠ[𝓝 z] ψ.LFunction * P := by
    filter_upwards [eventually_ne_nhds hz] with s hs
    have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr hs)
    rw [show DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ from χ.changeLevel_primitiveCharacter] at h
    exact h
  rw [show analyticOrderNatAt χ.LFunction z = analyticOrderNatAt (ψ.LFunction * P) z from
      congrArg ENat.toNat (analyticOrderAt_congr heq),
    analyticOrderNatAt_mul (analyticAt_LFunction ψ (Or.inl hz)) hPa
      (analyticOrderAt_LFunction_ne_top ψ hz) hPfin]
  congr 1
  change (analyticOrderAt (fun s : ℂ => ∏ p ∈ m.primeFactors, E p s) z).toNat = _
  rw [hP, ENat.toNat_sum (fun p hp => hEin p (Nat.prime_of_mem_primeFactors hp))]
  rfl

/-- LEAF. Class MEDIUM. Knapowski 1962, page 171 display 2.5. In a unit
height interval the weighted count is bounded by a logarithm of the
original modulus and the height, including the induced Euler factors. -/
theorem character_unit_height_order_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, z ≠ 1 ∧ -1 / 2 ≤ z.re ∧ |z.im - t| ≤ 1 / 2) →
      (∑ z ∈ S, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
        C * Real.log ((m : ℝ) * (|t| + 2)) := by
  classical
  obtain ⟨C, hC, hCnt⟩ := zero_mult_unit_window
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + (1 + 1 / Real.log 2), by positivity, ?_⟩
  intro m _ χ t S hS
  let ψ := χ.primitiveCharacter
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hc0 : (0 : ℝ) < χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
  let F := S.filter fun z => ψ.LFunction z = 0
  let u := max 0 (|t| - 1 / 2)
  have hF (z : ℂ) (hz : z ∈ F) : z ∈ Zall ψ ∧ u ≤ |z.im| ∧ |z.im| ≤ u + 1 := by
    obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, hre, him⟩ := hS z hzS
    refine ⟨⟨hz0, by linarith, h1⟩, ?_, ?_⟩
    · apply max_le (abs_nonneg _)
      have h := abs_add_le z.im (t - z.im)
      rw [show z.im + (t - z.im) = t by ring, abs_sub_comm] at h
      linarith
    · have h := abs_add_le t (z.im - t)
      rw [show t + (z.im - t) = z.im by ring] at h
      have hu' : |t| - 1 / 2 ≤ u := le_max_right _ _
      linarith
  have hψ := hCnt χ.conductor ψ χ.primitiveCharacter_isPrimitive u (le_max_left _ _) F hF
  have hsum : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) = ∑ z ∈ F, (mult ψ z : ℝ) := by
    simp only [F, Finset.sum_filter, mult]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs with hz
    · rfl
    · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz)]
      simp
  have hlog : Real.log ((χ.conductor : ℝ) * (u + 2)) ≤ Real.log ((m : ℝ) * (|t| + 2)) := by
    have hu0 : 0 ≤ u := le_max_left _ _
    apply Real.log_le_log (mul_pos hc0 (by linarith))
    apply mul_le_mul
    · exact_mod_cast Nat.le_of_dvd (NeZero.pos m) χ.conductor_dvd_level
    · have hu' : u ≤ |t| := max_le (abs_nonneg _) (by linarith)
      linarith
    · have hu' : 0 ≤ u := le_max_left _ _
      positivity
    · positivity
  have hχ : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤
      C * Real.log ((m : ℝ) * (|t| + 2)) := by
    rw [hsum]
    exact hψ.trans (mul_le_mul_of_nonneg_left hlog hC)
  have hE (p : ℕ) (hp : p ∈ m.primeFactors) :
      ∑ z ∈ S, (analyticOrderNatAt (fun s : ℂ => 1 - ψ p * (p : ℂ) ^ (-s)) z : ℝ) ≤
          1 + Real.log p := by
    have hpl : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hpEq (s : ℂ) : (p : ℂ) ^ (-s) = Complex.exp (-(Real.log p : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le]
      ring_nf
    simp_rw [hpEq]
    exact euler_factor_order_unit (Real.log p) (Real.log_pos hpl) (ψ p) t S (fun z hz => (hS z hz).2.2)
  have hsmall : ∑ p ∈ m.primeFactors, (1 + Real.log (p : ℝ)) ≤
      (1 + 1 / Real.log 2) * Real.log m := by
    have hp (p : ℕ) (hh : p ∈ m.primeFactors) : 0 < (p : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_primeFactors hh
    have hlogprod : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ Real.log m := by
      rw [← Real.log_prod (fun p hp' => (hp p hp').ne'), ← Nat.cast_prod]
      apply Real.log_le_log
      · exact_mod_cast Finset.prod_pos (fun p hp' => Nat.pos_of_mem_primeFactors hp')
      · exact_mod_cast Nat.le_of_dvd (NeZero.pos m) (Nat.prod_primeFactors_dvd m)
    calc
      _ ≤ ∑ p ∈ m.primeFactors, (1 + 1 / Real.log 2) * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp'
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').two_le
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2
        have hd : 1 ≤ Real.log p / Real.log 2 := (le_div_iff₀ hl2).mpr (by simpa using h)
        calc 1 + Real.log p ≤ Real.log p / Real.log 2 + Real.log p := add_le_add_left hd _
          _ = _ := by ring
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have hlogm : Real.log m ≤ Real.log ((m : ℝ) * (|t| + 2)) :=
    Real.log_le_log hm0 (le_mul_of_one_le_right hm0.le (by linarith [abs_nonneg t]))
  calc
    _ = (∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ)) +
          ∑ p ∈ m.primeFactors,
            ∑ z ∈ S, (analyticOrderNatAt (fun s : ℂ => 1 - ψ p * (p : ℂ) ^ (-s)) z : ℝ) := by
        rw [Finset.sum_comm (s := m.primeFactors), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        exact_mod_cast induced_character_order_sum χ z (hS z hz).1
    _ ≤ C * Real.log ((m : ℝ) * (|t| + 2)) + ∑ p ∈ m.primeFactors, (1 + Real.log (p : ℝ)) :=
        add_le_add hχ (Finset.sum_le_sum hE)
    _ ≤ _ := by
        have h := hsmall.trans (mul_le_mul_of_nonneg_left hlogm (by positivity : 0 ≤ 1 + 1 / Real.log 2))
        rw [add_mul]
        exact add_le_add_right h _


/-- Knapowski 1962, page 171 display 2.5. A principal character has the same
zero multiplicity as zeta to the right of the imaginary axis, away from one. -/
private theorem principal_order_eq_zeta {m : ℕ} [NeZero m] {z : ℂ} (hz : z ≠ 1)
    (hre : 0 < z.re) : analyticOrderNatAt (DirichletCharacter.LFunctionTrivChar m) z =
      analyticOrderNatAt riemannZeta z := by
  let E : ℂ → ℂ := fun s => ∏ p ∈ m.primeFactors, (1 - (p : ℂ) ^ (-s))
  have hA : AnalyticAt ℂ E z := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    exact analyticAt_const.sub (analyticAt_const.cpow analyticAt_id.neg
      (Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
  have hne : E z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp he
    have hpp : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have h := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < p), neg_re] at h
    exact (Real.rpow_lt_one_of_one_lt_of_neg hpp (by linarith)).ne h.symm
  have heq : DirichletCharacter.LFunctionTrivChar m =ᶠ[𝓝 z] E * riemannZeta := by
    filter_upwards [eventually_ne_nhds hz] with s hs
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs
  have hZ := analyticAt_LFunction (1 : DirichletCharacter ℂ 1) (Or.inl hz)
  rw [DirichletCharacter.LFunction_modOne_eq] at hZ
  simp only [analyticOrderNatAt, analyticOrderAt_congr heq, analyticOrderAt_mul hA hZ,
    analyticOrderAt_eq_zero.mpr (Or.inr hne), zero_add]

/-- Knapowski 1962, page 171 display 2.5. The narrow square count for the
principal factor follows from the local zeta bound and a fixed compact count. -/
private theorem principal_small_square_count : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) [NeZero m] (t d u : ℝ), 0 < d → d ≤ 1 / 24 → 0 ≤ u → ∀ S : Finset ℂ,
      (∀ z ∈ S, 1 - 2 * d ≤ z.re ∧ |z.im - t| ≤ d ∧ z + (u : ℂ) ≠ 1) →
      (∑ z ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunctionTrivChar m) (z + (u : ℂ)) : ℝ)) ≤
        C * (1 + 3 * d * Real.log ((m : ℝ) * (1 + |t|))) := by
  classical
  obtain ⟨C, hC, hlocal⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_zeta
  obtain ⟨A, hA, hlow⟩ := zero_mult_up_to
  refine ⟨max C (A * 4 * Real.log 5), hC.trans (le_max_left _ _), ?_⟩
  intro m _ t d u hd hdu hu S hS
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  let X := (m : ℝ) * (1 + |t|)
  have hX : (1 : ℝ) ≤ X := by dsimp [X]; nlinarith [abs_nonneg t]
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  let e : ℂ ↪ ℂ := (Equiv.addRight (u : ℂ)).toEmbedding
  let F := S.filter (fun z => riemannZeta (z + (u : ℂ)) = 0)
  have hRe (z : ℂ) (hz : z ∈ S) : 0 < (z + (u : ℂ)).re := by
    simp only [add_re, ofReal_re]
    linarith [(hS z hz).1]
  have hEq : (∑ z ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunctionTrivChar m) (z + (u : ℂ)) : ℝ)) =
      ∑ z ∈ F.map e, (analyticOrderNatAt riemannZeta z : ℝ) := by
    rw [Finset.sum_map]
    simp only [F, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    rw [principal_order_eq_zeta (hS z hz).2.2 (hRe z hz)]
    split_ifs with h
    · rfl
    · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr h)]
      simp
  rw [hEq]
  by_cases ht : 2 ≤ |t|
  · have hF : ∀ z ∈ F.map e, riemannZeta z = 0 ∧ ‖z - (1 + Complex.I * t)‖ ≤ 3 * d := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwR, hwI, _⟩ := hS w hwS
      change riemannZeta (w + (u : ℂ)) = 0 ∧ ‖w + (u : ℂ) - (1 + Complex.I * t)‖ ≤ 3 * d
      refine ⟨hw0, ?_⟩
      have hRe' : (w + (u : ℂ)).re < 1 := by
        by_contra h
        exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h) hw0
      have h := Complex.norm_le_abs_re_add_abs_im (w + (u : ℂ) - (1 + Complex.I * t))
      rw [show (w + (u : ℂ) - (1 + Complex.I * t)).re = w.re + u - 1 by simp [mul_re],
        show (w + (u : ℂ) - (1 + Complex.I * t)).im = w.im - t by simp [mul_im],
        abs_of_nonpos (by simp only [add_re, ofReal_re] at hRe'; linarith)] at h
      linarith
    have h := hlocal t (3 * d) ht (by positivity) (by linarith) (F.map e) hF
    have htX : |t| ≤ X := by dsimp [X]; nlinarith [abs_nonneg t]
    have hlogs : Real.log |t| ≤ Real.log X := Real.log_le_log (by linarith) htX
    exact h.trans (by
      apply mul_le_mul (le_max_left _ _) _ _ (hC.trans (le_max_left _ _))
      · gcongr
      · have hlogt : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
        positivity)
  · have hF : ∀ z ∈ F.map e, z ∈ Zall (1 : DirichletCharacter ℂ 1) ∧ |z.im| ≤ 3 := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwR, hwI, hwn⟩ := hS w hwS
      change (w + (u : ℂ)) ∈ Zall (1 : DirichletCharacter ℂ 1) ∧ |(w + (u : ℂ)).im| ≤ 3
      refine ⟨⟨by simpa only [DirichletCharacter.LFunction_modOne_eq] using hw0,
        by change -1 / 2 ≤ (w + (u : ℂ)).re; linarith [hRe w hwS], hwn⟩, ?_⟩
      simp only [add_im, ofReal_im, add_zero]
      have h := abs_add_le (w.im - t) t
      rw [sub_add_cancel] at h
      linarith
    have h := hlow 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
      3 (by norm_num) (F.map e) hF
    change (∑ z ∈ F.map e, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ _
    simp only [mult, DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul] at h
    have h' : (∑ z ∈ F.map e, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ A * 4 * Real.log 5 := by
      convert h using 1; norm_num
    exact h'.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (hC.trans (le_max_left _ _)) (le_add_of_nonneg_right (by positivity))))

/-- Knapowski 1962, page 171 display 2.5. At a zero after a nonnegative
real translation, the square lies in the disc of radius three times its half height. -/
private theorem shifted_square_zero_distance {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (t d u : ℝ) (hu : 0 ≤ u)
    (z : ℂ) (hR : 1 - 2 * d ≤ z.re) (hI : |z.im - t| ≤ d)
    (hz : χ.LFunction (z + (u : ℂ)) = 0) :
    ‖(z + (u : ℂ)) - (1 + Complex.I * t)‖ ≤ 3 * d := by
  have hRe : (z + (u : ℂ)).re < 1 := by
    by_contra h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (le_of_not_gt h) hz
  have h₁ : (z + (u : ℂ) - (1 + Complex.I * t)).re = z.re + u - 1 := by simp [mul_re]
  have h₂ : (z + (u : ℂ) - (1 + Complex.I * t)).im = z.im - t := by simp [mul_im]
  have hneg : z.re + u - 1 ≤ 0 := by
    simp only [add_re, ofReal_re] at hRe
    linarith
  have hbound := Complex.norm_le_abs_re_add_abs_im (z + (u : ℂ) - (1 + Complex.I * t))
  rw [h₁, h₂, abs_of_nonpos hneg] at hbound
  linarith

/-- LEAF. Class MEDIUM. Knapowski 1962, page 171 display 2.5. For a
nonprincipal factor in a narrow square, the translated weighted count
is bounded by the local density estimate. -/
private theorem knapowski_nonprincipal_small_square_count : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 →
    ∀ t d u : ℝ, 0 < d → d ≤ 1 / 24 → 0 ≤ u → ∀ S : Finset ℂ,
      (∀ z ∈ S, 1 - 2 * d ≤ z.re ∧ |z.im - t| ≤ d) →
      (∑ z ∈ S, (analyticOrderNatAt χ.LFunction (z + (u : ℂ)) : ℝ)) ≤
        C * (1 + 3 * d * Real.log (Bt m t)) := by
  classical
  obtain ⟨C, hC, hCnt⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal
  refine ⟨C, hC, ?_⟩
  intro m _ χ hχ t d u hd hdu hu S hS
  let F := S.filter (fun z => χ.LFunction (z + (u : ℂ)) = 0)
  let e : ℂ ↪ ℂ := (Equiv.addRight (u : ℂ)).toEmbedding
  have hF : ∀ z ∈ F.map e, χ.LFunction z = 0 ∧ ‖z - (1 + Complex.I * t)‖ ≤ 3 * d := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hwS, hw0⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwR, hwI⟩ := hS w hwS
    exact ⟨hw0, shifted_square_zero_distance χ hχ t d u hu w hwR hwI hw0⟩
  have h := hCnt m χ hχ t (3 * d) (by positivity) (by linarith) (F.map e) hF
  rw [Finset.sum_map] at h
  refine le_trans (le_of_eq ?_) h
  change (∑ z ∈ S, (analyticOrderNatAt χ.LFunction (z + (u : ℂ)) : ℝ)) =
    ∑ z ∈ F, (analyticOrderNatAt χ.LFunction (z + (u : ℂ)) : ℝ)
  rw [show F = _ from rfl, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs with hz
  · rfl
  · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hz)]
    simp


/-- Knapowski 1962, page 175 display 6.1. Multiplicity of the shifted
product away from the exceptional point is the sum of the two orders. -/
private theorem product_order_at_regular_point {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β : ℝ) (z : ℂ) (hz : z ≠ (β : ℂ)) :
    analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z = analyticOrderNatAt χ.LFunction z +
      analyticOrderNatAt (χ * χ₁).LFunction (z + ((1 - β : ℝ) : ℂ)) := by
  let g : ℂ → ℂ := fun w => w + ((1 - β : ℝ) : ℂ)
  have hg : AnalyticAt ℂ g z := by dsimp [g]; fun_prop
  have hgd : deriv g z ≠ 0 := by simp [g]
  have hz₂ : g z ≠ 1 := by
    intro h
    apply hz
    dsimp [g] at h
    push_cast at h
    linear_combination h
  have hA := analyticAt_LFunction χ (s := z) (Or.inr hχ)
  have hB := (analyticAt_LFunction (χ * χ₁) (s := g z) (Or.inl hz₂)).comp hg
  have hfst : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    rcases eq_or_ne z 1 with rfl | h
    · rw [analyticOrderAt_eq_zero.mpr (Or.inr (DirichletCharacter.LFunction_apply_one_ne_zero hχ))]
      simp
    · exact analyticOrderAt_LFunction_ne_top χ h
  have h₂ : analyticOrderAt ((χ * χ₁).LFunction ∘ g) z =
      analyticOrderAt (χ * χ₁).LFunction (g z) := analyticOrderAt_comp_of_deriv_ne_zero hg hgd
  change analyticOrderNatAt (χ.LFunction * ((χ * χ₁).LFunction ∘ g)) z = _
  rw [analyticOrderNatAt_mul hA hB hfst (h₂ ▸ analyticOrderAt_LFunction_ne_top (χ * χ₁) hz₂)]
  simp only [analyticOrderNatAt, h₂, g]

/-- Knapowski 1962, page 171 display 2.5. With a positive lower bound on
lambda, the local square estimate holds at every width in the paper. -/
private theorem character_square_count_of_gap : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ (χ : DirichletCharacter ℂ m) (t d u : ℝ),
    0 < d → d ≤ 1 / 2 → 0 ≤ u → c ≤ d * Real.log ((m : ℝ) * (1 + |t|)) →
    ∀ S : Finset ℂ, (∀ z ∈ S, 1 - 2 * d ≤ z.re ∧ |z.im - t| ≤ d ∧ z + (u : ℂ) ≠ 1) →
    (∑ z ∈ S, (analyticOrderNatAt χ.LFunction (z + (u : ℂ)) : ℝ)) ≤
      C * (d * Real.log ((m : ℝ) * (1 + |t|))) := by
  intro c hc
  obtain ⟨A, hA, hUnit⟩ := character_unit_height_order_bound
  obtain ⟨B, hB, hNon⟩ := knapowski_nonprincipal_small_square_count
  obtain ⟨D, hD, hPrin⟩ := principal_small_square_count
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  let C₀ := max B D
  have hC₀ : 0 ≤ C₀ := hB.trans (le_max_left _ _)
  let F := 1 / c + 3 * (1 + K)
  have hF : 0 < F := by dsimp [F]; positivity
  let C := max (48 * A) (C₀ * F)
  refine ⟨C, (by positivity : 0 < 48 * A).trans_le (le_max_left _ _), ?_⟩
  intro m hmZ hm χ t d u hd hdhi hu hlam S hS
  let X := (m : ℝ) * (1 + |t|)
  let L := Real.log X
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmX : (m : ℝ) ≤ X := by dsimp [X]; nlinarith [abs_nonneg t]
  have htX : |t| ≤ X := by dsimp [X]; nlinarith [abs_nonneg t]
  have hL : 0 < L := Real.log_pos (by linarith)
  have hBd : Real.log (Bt m t) ≤ K * L := hBt (hm₂.trans hmX) hmX htX
  change (∑ z ∈ S, (analyticOrderNatAt χ.LFunction (z + (u : ℂ)) : ℝ)) ≤ C * (d * L)
  by_cases hsmall : d ≤ 1 / 24
  · have hCnt : (∑ z ∈ S, (analyticOrderNatAt χ.LFunction (z + (u : ℂ)) : ℝ)) ≤
      C₀ * (1 + 3 * d * ((1 + K) * L)) := by
      by_cases hχ : χ = 1
      · subst χ
        have h := hPrin m t d u hd hsmall hu S hS
        exact h.trans (by
          apply mul_le_mul (le_max_right _ _) _ _ hC₀
          · have hKL : L ≤ (1 + K) * L := by nlinarith
            gcongr
          · positivity)
      · have h := hNon m χ hχ t d u hd hsmall hu S (fun z hz => ⟨(hS z hz).1, (hS z hz).2.1⟩)
        have hLogNon : 0 ≤ Real.log (Bt m t) := Real.log_nonneg (one_lt_Bt _).le
        exact h.trans (by
          apply mul_le_mul (le_max_left _ _) _ _ hC₀
          · have hdBt : Real.log (Bt m t) ≤ (1 + K) * L := by linarith
            gcongr
          · positivity)
    have hscale : 1 ≤ d * L / c := (le_div_iff₀ hc).mpr (by simpa [L, X] using hlam)
    have hBound : 1 + 3 * d * ((1 + K) * L) ≤ F * (d * L) := by
      dsimp [F]
      calc 1 + 3 * d * ((1 + K) * L) ≤ d * L / c + 3 * d * ((1 + K) * L) := by linarith
        _ = _ := by ring
    calc
      _ ≤ C₀ * (1 + 3 * d * ((1 + K) * L)) := hCnt
      _ ≤ C₀ * (F * (d * L)) := mul_le_mul_of_nonneg_left hBound hC₀
      _ ≤ C * (d * L) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · let e : ℂ ↪ ℂ := (Equiv.addRight (u : ℂ)).toEmbedding
    have hMap : ∀ z ∈ S.map e, z ≠ 1 ∧ -1 / 2 ≤ z.re ∧ |z.im - t| ≤ 1 / 2 := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨hwRe, hwIm, hw1⟩ := hS w hw
      change w + (u : ℂ) ≠ 1 ∧ -1 / 2 ≤ (w + (u : ℂ)).re ∧ |(w + (u : ℂ)).im - t| ≤ 1 / 2
      exact ⟨hw1, by simp only [add_re, ofReal_re]; linarith, by simpa using hwIm.trans hdhi⟩
    have h := hUnit m χ t (S.map e) hMap
    rw [Finset.sum_map] at h
    have hX₂ : 0 < (m : ℝ) * (|t| + 2) := by positivity
    have hX₁ : (m : ℝ) * (|t| + 2) ≤ 2 * X := by dsimp [X]; nlinarith [abs_nonneg t]
    have hX₃ : 2 * X ≤ X ^ 2 := by nlinarith
    have hlog : Real.log ((m : ℝ) * (|t| + 2)) ≤ 2 * L := by
      have h' := Real.log_le_log hX₂ (hX₁.trans hX₃)
      simpa [Real.log_pow, L] using h'
    calc
      _ ≤ A * Real.log ((m : ℝ) * (|t| + 2)) := h
      _ ≤ A * (2 * L) := mul_le_mul_of_nonneg_left hlog hA.le
      _ ≤ (48 * A) * (d * L) := by
        have hd' : 1 / 24 ≤ d := le_of_not_ge hsmall
        have h' := mul_le_mul_of_nonneg_right hd' (show 0 ≤ A * L by positivity)
        nlinarith
      _ ≤ C * (d * L) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- LEAF. Class MEDIUM. Knapowski 1962, page 171 display 2.5 and page 175
display 6.1. The uniform near-zero count with multiplicities follows for
the shifted product by adding the two character counts. -/
theorem knapowski_near_weight_bound_proved : ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β → β < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β : ℂ) → fKnap1129 χ₁ χ (1 - β) ρ = 0 →
        1 / 2 ≤ ρ.re → ρ.re < 1 →
        ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β ∩ nearQKnap1129 ρ,
          (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) ≤ c₉ * lamKnap1129 m ρ := by
  classical
  obtain ⟨c₀, c, hc₀, hc, hGap⟩ := KnapowskiSplit1129.lemma_ii_of_principal1129
    PrincipalZeroFree1129.principal_zero_free1129
  obtain ⟨C, hC, hCnt⟩ := character_square_count_of_gap c hc
  refine ⟨2 * C, c₀, 2, by positivity, hc₀, ?_⟩
  intro m hmZ χ₁ χ β hm hβlo hβ hχ₁ hq hz hχ ρ hne hρ0 hlo hhi
  let : NeZero m := hmZ
  have hm₂ : 2 ≤ m := by exact_mod_cast hm
  have hlam : c ≤ lamKnap1129 m ρ := hGap m hmZ χ₁ χ β hβlo hβ hχ₁ hq hz hχ ρ hlo hne hρ0
  obtain ⟨hfinite, _⟩ := LeanLab.ExceptionalSet.UpJ200.KnapowskiNearZeros.knapowski_near_zeros_finite_and_order χ₁ χ hχ β hβ ρ hlo hhi hne
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinite]
  let d := 1 - ρ.re
  let S := hfinite.toFinset
  change ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) ≤ _
  have hd : 0 < d := sub_pos.mpr hhi
  have hdhi : d ≤ 1 / 2 := by dsimp [d]; linarith
  have hmem (z : ℂ) (hz : z ∈ S) : z ∈ zerosKnap1129 χ₁ χ β ∩ nearQKnap1129 ρ :=
    (Set.Finite.mem_toFinset hfinite).mp hz
  have hone (z : ℂ) (hz : z ∈ S) : z ≠ 1 := by
    intro h
    subst z
    have h₁ := DirichletCharacter.LFunction_apply_one_ne_zero hχ
    have hreal : 1 < ((1 : ℂ) + ((1 - β : ℝ) : ℂ)).re := by simp; linarith
    have hnot : (1 : ℂ) + ((1 - β : ℝ) : ℂ) ≠ 1 := by
      intro h
      have he := congrArg Complex.re h
      norm_num at he
      linarith
    have h₂ := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ * χ₁) (Or.inr hnot) hreal.le
    exact mul_ne_zero h₁ h₂ (hmem 1 hz).1.2.2
  have h₁ := hCnt m hm₂ χ ρ.im d 0 hd hdhi le_rfl hlam S (fun z hz => by
    obtain ⟨hI, hR, _⟩ := (hmem z hz).2
    exact ⟨hR, hI, by simpa using hone z hz⟩)
  have h₂ := hCnt m hm₂ (χ * χ₁) ρ.im d (1 - β) hd hdhi (sub_nonneg.mpr hβ.le) hlam S (fun z hz => by
    obtain ⟨hI, hR, _⟩ := (hmem z hz).2
    refine ⟨hR, hI, ?_⟩
    intro h
    apply (hmem z hz).1.1
    push_cast at h
    linear_combination h)
  have horder (z : ℂ) (hz : z ∈ S) := product_order_at_regular_point χ₁ χ hχ β z (hmem z hz).1.1
  calc
    _ = (∑ z ∈ S, (analyticOrderNatAt χ.LFunction z : ℝ)) +
        ∑ z ∈ S, (analyticOrderNatAt (χ * χ₁).LFunction (z + ((1 - β : ℝ) : ℂ)) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      rw [horder z hz, Nat.cast_add]
    _ ≤ C * lamKnap1129 m ρ + C * lamKnap1129 m ρ := add_le_add (by simpa [lamKnap1129, d] using h₁) h₂
    _ = _ := by ring


/-- LEAF. Class MEDIUM. Knapowski 1962, page 171 display 2.5 and page 175
display 6.1. The exact near-zero count input for the Turán step. -/
theorem knapowski_near_zeros_proved : leaf_knapowski_lemma_iii_near_1129_statement :=
  KnapowskiNearZeros.knapowski_near_of_weight_bound knapowski_near_weight_bound_proved

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSquareCount
