module

public import LeanLab.ExceptionalSet.UpJ200.DecompJ200
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import LeanLab.PNTPort.DirichletZF.RealZero
public import LeanLab.PNTPort.DirichletZF.SiegelSigns

/-!
P0082 pages 358 and 362 to 364. Shared exceptional conductor selection.
Source: https://doi.org/10.5802/aif.1621
Selection data and existence for the four cases of Lemma 7.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
/-- The sum of the explicit positive envelopes for Gamma1 and Gamma2.
P0082 page 359 displays 14 and 15. The implicit constants belong in the
pointwise estimate. The integer m is allowed to have either parity. -/
noncomputable def divisorError (r : ℕ) (P : ℝ) (m : ℤ) : ℝ :=
  (r : ℝ) / P *
    ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) +
  (r : ℝ) * ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
    1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0

end LeanLab.ExceptionalSet.UpJ200.Decomp527a

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b
open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- P0082 page 358 display 9. Either there is no real zero in the
exceptional interval or one primitive real character and one zero account
for every real zero there. The upper endpoint one is excluded to avoid
the pole of a principal L function. -/
def SelectedRealZero (a P : ℝ) (r : ℕ) : Prop :=
  (r = 1 ∧ ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
    1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
      ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0) ∨
  ∃ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
    χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
    0 < β ∧ 1 - a / Real.log P ≤ β ∧ β < 1 ∧ χ.LFunction β = 0 ∧
    ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q),
      1 ≤ q → (q : ℝ) ≤ P → ψ.IsPrimitive →
        ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → ψ.LFunction σ = 0 →
          q = r ∧ HEq ψ χ ∧ σ = β

/-- LEAF: P0082 page 358 display 9 and the paragraph before display 10.
Existence and uniqueness of the exceptional real character. This contains
no major arc lower estimate and no counting statement. -/
theorem leaf_selected_real_zero :
    ∃ a : ℝ, 0 < a ∧ ∀ P : ℝ, 2 ≤ P →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ P ∧ SelectedRealZero a P r := by
  have primitive_eq_of_lift_eq (r q M : ℕ) [NeZero M]
      (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hr : r ∣ M) (hq : q ∣ M)
      (heq : DirichletCharacter.changeLevel hr χ = DirichletCharacter.changeLevel hq ψ) :
      r = q ∧ HEq χ ψ := by
    have hlevel : r = q := by
      calc
        r = χ.conductor := hχ.symm
        _ = (DirichletCharacter.changeLevel hr χ).conductor :=
          (DirichletCharacter.conductor_changeLevel χ hr).symm
        _ = (DirichletCharacter.changeLevel hq ψ).conductor := congrArg _ heq
        _ = ψ.conductor := DirichletCharacter.conductor_changeLevel ψ hq
        _ = q := hψ
    subst q
    exact ⟨rfl, heq_of_eq (DirichletCharacter.changeLevel_injective hr heq)⟩

  have selected_zero_pos (a P β : ℝ) (ha : a ≤ 1 / 4) (hP : 2 ≤ P)
      (hβ : 1 - a / Real.log P ≤ β) : 0 < β := by
    have hlog2 : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogP : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
    have hlogP0 : 0 < Real.log P := by linarith
    have hlt : a / Real.log P < 1 := (div_lt_one hlogP0).mpr (by linarith)
    linarith

  have primitive_principal_nonvanishing (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (β : ℝ)
      (hβ0 : 0 < β) (hβ1 : β < 1) : χ = 1 → χ.LFunction β ≠ 0 := by
    intro heq hz
    have hq : q = 1 := by
      have hc : χ.conductor = q := hp
      rw [heq, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst q
    have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hβ0 hβ1).2
    rw [heq, DirichletCharacter.LFunction_modOne_eq] at hz
    rw [hz] at hneg
    simp at hneg

  have log_product_scale (M : ℕ) [NeZero M] (P : ℝ) (hP : 2 ≤ P)
      (hM : (M : ℝ) ≤ P ^ 2) :
      Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) ≤ (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) * Real.log P := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogP : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
    have h6 : (0 : ℝ) < 6 * LeanLab.PNTPort.DirichletZF.Z := by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith
    have hL : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith)
    have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log P := by
      have h := Real.log_le_log hM0 hM
      rwa [Real.log_pow] at h
    have hconstant : Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogP hL
    have hb : LeanLab.PNTPort.DirichletZF.Bt M 0 = (6 * LeanLab.PNTPort.DirichletZF.Z) * M := by unfold LeanLab.PNTPort.DirichletZF.Bt; simp; ring
    rw [hb, Real.log_mul h6.ne' hM0.ne']
    nlinarith only [hconstant, hlogM]

  have selection_strip_inside (c a P β : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a)
      (ha : a ≤ c / (2 * (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2)))
      (M : ℕ) [NeZero M] (hP : 2 ≤ P) (hM : (M : ℝ) ≤ P ^ 2)
      (hβ : 1 - a / Real.log P ≤ β) :
      1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) < β := by
    have hL : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK : 0 < Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2 := by positivity
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have hlogM : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) := by linarith [LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := M) 0]
    have hbound := log_product_scale M P hP hM
    have hak : a * (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) ≤ c / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2))).mp ha
      nlinarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hbound ha0
    have hmul' := mul_le_mul_of_nonneg_right hak hlogP.le
    have hdiv : a / Real.log P < c / Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) := by
      rw [div_lt_div_iff₀ hlogP hlogM]
      nlinarith only [hmul, hmul', mul_pos hc hlogP]
    linarith

  classical
  obtain ⟨c, c', hc, hc', H⟩ := LeanLab.PNTPort.DirichletZF.zero_free_region_real
  let K := Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2
  have hL : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  let a := min (c / (2 * K)) (1 / 4)
  have ha : 0 < a := lt_min (div_pos hc (by positivity)) (by norm_num)
  have ha4 : a ≤ 1 / 4 := min_le_right _ _
  have hac : a ≤ c / (2 * K) := min_le_left _ _
  refine ⟨a, ha, ?_⟩
  intro P hP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hpositive (β : ℝ) (hβ : 1 - a / Real.log P ≤ β) : 0 < β :=
    selected_zero_pos a P β ha4 hP hβ
  have hbox (M : ℕ) [NeZero M] (hM : (M : ℝ) ≤ P ^ 2)
      (β : ℝ) (hβ : 1 - a / Real.log P ≤ β) :
      1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) < β :=
    selection_strip_inside c a P β hc ha.le hac M hP hM hβ
  by_cases hfree : ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
        ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0
  · exact ⟨1, le_rfl, by exact_mod_cast hP1, Or.inl ⟨rfl, hfree⟩⟩
  push Not at hfree
  obtain ⟨r, hrzero, χ, hr1, hrP, hp, β, hβ, hβ1, hz⟩ := hfree
  letI : NeZero r := hrzero
  have hχ : χ ≠ 1 := fun heq => primitive_principal_nonvanishing r χ hp β (hpositive β hβ) hβ1 heq hz
  have hβbox := hbox r (hrP.trans hP2) β hβ
  have hreal : χ ^ 2 = 1 := by
    rcases (H r χ hχ).1 (β : ℂ) hz with hleft | hright
    · simp only [Complex.ofReal_re, Complex.ofReal_im] at hleft
      exact False.elim (not_lt_of_ge hleft hβbox)
    · exact hright.2.2.1
  refine ⟨r, hr1, hrP, Or.inr ⟨hrzero, χ, β, hp, hreal, hχ,
    hpositive β hβ, hβ, hβ1, hz, ?_⟩⟩
  intro q hqzero ψ hq1 hqP hψ σ hσ hσ1 hσzero
  letI : NeZero q := hqzero
  have hψne : ψ ≠ 1 :=
    fun heq => primitive_principal_nonvanishing q ψ hψ σ (hpositive σ hσ) hσ1 heq hσzero
  let M := q * r
  haveI : NeZero M := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne r)⟩
  have hM : (M : ℝ) ≤ P ^ 2 := by
    dsimp [M]
    push_cast
    nlinarith only [mul_le_mul hqP hrP (Nat.cast_nonneg r) hP0.le]
  let dq : q ∣ M := Nat.dvd_mul_right q r
  let dr : r ∣ M := Nat.dvd_mul_left r q
  have hψlift : DirichletCharacter.changeLevel dq ψ ≠ 1 :=
    fun heq => hψne ((DirichletCharacter.changeLevel_eq_one_iff dq).mp heq)
  have hχlift : DirichletCharacter.changeLevel dr χ ≠ 1 :=
    fun heq => hχ ((DirichletCharacter.changeLevel_eq_one_iff dr).mp heq)
  have hσlift : (DirichletCharacter.changeLevel dq ψ).LFunction σ = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel dq ψ (Or.inl hψne), hσzero, zero_mul]
  have hβlift : (DirichletCharacter.changeLevel dr χ).LFunction β = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel dr χ (Or.inl hχ), hz, zero_mul]
  have hlogM : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) := by linarith [LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := M) 0]
  obtain ⟨hlifts, hzeros⟩ := (H M (DirichletCharacter.changeLevel dq ψ) hψlift).2
    (DirichletCharacter.changeLevel dr χ) hχlift (σ : ℂ) (β : ℂ) hσlift hβlift
    (by simpa only [Complex.ofReal_re] using (hbox M hM σ hσ).le)
    (by simp only [Complex.ofReal_im, abs_zero]; positivity)
    (by simpa only [Complex.ofReal_re] using (hbox M hM β hβ).le)
    (by simp only [Complex.ofReal_im, abs_zero]; positivity)
  obtain ⟨hlevels, hcharacters⟩ := primitive_eq_of_lift_eq q r M ψ χ hψ hp dq dr hlifts
  exact ⟨hlevels, hcharacters, Complex.ofReal_injective hzeros⟩

/-- P0082 page 358. A selected exceptional modulus has the exact
primitive real character alternative used by the original leaf.
CONDITIONAL ON the explicit SelectedRealZero premise. -/
theorem selected_shape (a P : ℝ) (r : ℕ) (h : SelectedRealZero a P r) :
    r = 1 ∨ ∃ (_ : NeZero r) (χ : DirichletCharacter ℂ r),
      χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 := by
  rcases h with h | ⟨hr, χ, β, hp, hreal, hne, _⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨hr, χ, hp, hreal, hne⟩

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
