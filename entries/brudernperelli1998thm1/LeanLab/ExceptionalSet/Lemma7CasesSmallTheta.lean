module

public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_gallagher
public import LeanLab.ExceptionalSet.Wire1122Lemma55

/-!
Burst fable-20261129, session S2, unit cases_small, track T1.
Source P0082, J. Bruedern and A. Perelli, The addition of primes and power, Ann. Inst. Fourier 48
(1998), https://doi.org/10.5802/aif.1621, Lemma 3 page 358 and Lemma 7 cases ii a, ii b, ii d on
pages 362 to 364. Lemma 3 rests on P0015, Montgomery and Vaughan 1975, where the exponent `δ`
of the major arcs is a small absolute constant, page 354.

The three exceptional case leaves `leaf_coprime_selected`, `leaf_prime_product_selected` and
`leaf_near_zero_selected` of `UpJ200/Decomp559b.lean` are derived on main from the named
hypothesis `DQCaseIIbP0082.BPLemma3Hyp`, which asks for Lemma 3 at every `θ < 6/100` with
constants independent of `θ`. Montgomery and Vaughan give Lemma 3 only for small `θ`. Each leaf
only asks for `δ < δ₀` with `δ₀` free, so the small `θ` form `BPLemma3SmallTheta` below is
enough: every proof takes `δ₀` also below `θ₀ / 6`, as `Lemma2MVSplit.leaf_absent_selected_of_small`
did for the absent case. The proofs are the existing ones of `UpJ200/CaseIIaFromLemma3.lean`,
`UpJ200/DQCaseIIbP0082.lean` and `UpJ200/CaseIIdFromLemma3.lean`, copied with that one change.
No existing proof uses Lemma 3 at a `θ` other than `6 δ`, so there is no obstruction.

Everything here is CONDITIONAL ON `BPLemma3SmallTheta`, and `theorem1_of_small` also on
`KarLemma1` and `KarLemma2`. AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Lemma7CasesSmallTheta

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries SingSeriesLowerHyp LandauRealZeroHyp)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde singFactor)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082 (char_vanishes)

open LeanLab.ExceptionalSet.UpJ200.DQLeafNearZeroSelected (CaseIIdMajorLowerHyp)
open LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3 (tildeS_eq_twistedSing tildeI_eq_Itilde)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit

/-- NAMED HYPOTHESIS, cited result. P0082 page 358 Lemma 3 with the definitions of page 359
displays 12 and 13, in the small `θ` form: the body of `DQCaseIIbP0082.BPLemma3Hyp` after its
`∃ P₀`, verbatim, asked only for `0 < θ < θ₀`, where `θ₀ ≤ 6/100` is a positive constant that
may depend on the parameter `a`, like `C` and `c₂`. This is what the source gives: P0015,
Montgomery and Vaughan 1975, page 354, takes the major arc exponent `δ` to be a small positive
absolute constant, and P0082 page 357 fixes `δ` small with `P = X^{6δ}`. -/
def BPLemma3SmallTheta : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C c₂ θ₀ : ℝ, 0 < C ∧ 0 < c₂ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
            Real.exp (-(c₂ / θ)) * Real.log (X ^ θ)

/-- P0082 page 358 Lemma 3, display 20 on page 363, for even `m` with `(m, r~) > 1`, small `θ`
form of `CaseIIdFromLemma3.bp_lemma3_shared_of_lemma3`. The middle error term vanishes by
`char_vanishes`, page 363 case ii b. CONDITIONAL ON `BPLemma3SmallTheta`. -/
theorem bp_lemma3_shared_of_small (hL3 : BPLemma3SmallTheta) :
    ∀ a : ℝ, 0 < a → ∃ C c₂ θ₀ : ℝ, 0 < C ∧ 0 < c₂ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
      ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
        χ.LFunction β = 0 →
        ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
          |(R1 (X ^ θ) X m).re - ((m : ℝ) * singSeries m + tildeI β (X ^ θ) m * tildeS χ m)| ≤
            C * X * divisorError r (X ^ θ) m +
            C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
              Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL⟩ := hL3 a ha
  refine ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, ?_⟩
  intro θ hθ hθ1
  obtain ⟨P₀, hP⟩ := hL θ hθ hθ1
  refine ⟨P₀, ?_⟩
  intro X hX hPX r hr hr1 hrX hsel hnz χ β hp hsq hne hβlo hβ1 hz m hm hmX hev hgcd
  have hb := hP X hX hPX r hr hr1 hrX hsel hnz χ β hp hsq hne hβlo hβ1 hz m hm hmX hev
  have hχm : χ (m : ZMod r) = 0 := char_vanishes χ m (by omega) hgcd
  rw [hχm, norm_zero] at hb
  rw [tildeI_eq_Itilde, tildeS_eq_twistedSing]
  have hz0 : C * X * (0 : ℝ) ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) = 0 := by ring
  rw [hz0, add_zero] at hb
  exact hb

/-- P0082 page 364 case ii d. The named hypothesis
`DQLeafNearZeroSelected.CaseIIdMajorLowerHyp`, CONDITIONAL ON `BPLemma3SmallTheta`. The proof of
`CaseIIdFromLemma3.caseIIdMajorLowerHyp_of_lemma3` with `δ₀` also below `θ₀ / 6`. -/
theorem caseIIdMajorLowerHyp_of_small (hL3 : BPLemma3SmallTheta) : CaseIIdMajorLowerHyp := by
  intro γ h1 h2 a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL3θ⟩ := bp_lemma3_shared_of_small hL3 a ha
  obtain ⟨c₀, hc₀, hS⟩ := LeanLab.ExceptionalSet.Task672.singSeriesLowerHyp_proved672
  set K : ℝ := 4 * C * Real.exp a / c₀ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min (min (1 / 100) (c₂ / (6 * (|Real.log K| + 1)))) (θ₀ / 6),
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity), ?_⟩
  intro δ hδ hδlt
  have hδ1 : δ < 1 / 100 := (lt_min_iff.mp (lt_min_iff.mp hδlt).1).1
  have hδ2 : δ < c₂ / (6 * (|Real.log K| + 1)) := (lt_min_iff.mp (lt_min_iff.mp hδlt).1).2
  have hδ3 : δ < θ₀ / 6 := (lt_min_iff.mp hδlt).2
  have hθ : (6 * δ : ℝ) < θ₀ := by linarith
  obtain ⟨P₀, hL3⟩ := hL3θ (6 * δ) (by positivity) hθ
  refine ⟨c₀ * Real.exp (-a) / 4, C, by positivity, hC, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  have hQ : Tendsto (fun N : ℕ => F γ N ^ (1 - 6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 6 * δ)).comp hF
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hP.eventually_ge_atTop (max P₀ 2)).and (hQ.eventually_ge_atTop 2))
  refine ⟨N₀, ?_⟩
  intro N hN r hr hrP hsel m hev hlow hle hgcd hprod hrz χ β hp hreal hne hβ0 hβlo hβ1 hz
  obtain ⟨hPN, hQN⟩ := hN₀ N hN
  have hX : 0 < F γ N := Real.exp_pos _
  have hP2 : 2 ≤ F γ N ^ (6 * δ) := le_trans (le_max_right _ _) hPN
  have hPP₀ : P₀ ≤ F γ N ^ (6 * δ) := le_trans (le_max_left _ _) hPN
  have hsplit : F γ N = F γ N ^ (6 * δ) * F γ N ^ (1 - 6 * δ) := by
    rw [← Real.rpow_add hX]; simp
  have hPX : F γ N ^ (6 * δ) ≤ F γ N / 2 := by
    have hPpos : 0 ≤ F γ N ^ (6 * δ) := by linarith
    have := mul_le_mul_of_nonneg_left hQN hPpos
    rw [← hsplit] at this; linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hmpos
    omega
  have hr1 : r ≠ 1 := by
    rintro rfl; simp at hgcd
  have hbound := hL3 (F γ N) hX hPP₀ r hr hr1 hrP hsel hrz χ β hp
    hreal hne hβlo hβ1 hz m hm1 hle hev hgcd
  have := hrz
  set X := F γ N with hXdef
  set P := X ^ (6 * δ) with hPdef
  set M : ℝ := (m.toNat : ℝ) / (m.toNat.totient : ℝ) with hMdef
  have hmnat : 1 ≤ m.toNat := by omega
  have hφpos : (0 : ℝ) < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM : 1 ≤ M := by
    rw [hMdef, le_div_iff₀ hφpos, one_mul]; exact_mod_cast Nat.totient_le _
  have hSm : c₀ * M ≤ singSeries m := hS m hm1 hev
  have hS0 : 0 ≤ singSeries m := le_trans (by positivity) hSm
  have hSt := leaf_tildeS_le_of_empty r χ m hm1 hev hprod
  obtain ⟨hI0, hI⟩ := tildeI_bounds β P m hβ0 hβ1.le hm1
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have hLm : Real.log P ≤ Real.log m := Real.log_le_log (by linarith) (by linarith)
  have hβa : (1 - β) * Real.log P ≤ a := by
    have h' : 1 - β ≤ a / Real.log P := by linarith
    calc (1 - β) * Real.log P ≤ a / Real.log P * Real.log P :=
          mul_le_mul_of_nonneg_right h' hL.le
      _ = a := div_mul_cancel₀ a hL.ne'
  have hgap := gap_lower m β (Real.log P) a hmpos hL hLm hβ1 hβa
  have hmain := main_term_lower m (singSeries m) (tildeI β P m) (tildeS χ m) ((m : ℝ) ^ β)
    hS0 hI0 hI hSt
  set y := (1 - β) * Real.log P with hydef
  have hy0 : 0 ≤ y := by
    have : 0 < 1 - β := by linarith
    positivity
  have hea : 0 < Real.exp (-a) := Real.exp_pos _
  have hT : c₀ * Real.exp (-a) * M * y * X / 2 ≤
      (m : ℝ) * singSeries m + tildeI β P m * tildeS χ m := by
    have e1 : singSeries m * ((m : ℝ) * y * Real.exp (-a)) ≤ singSeries m * ((m : ℝ) - (m : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left hgap hS0
    have e2 : c₀ * M * ((m : ℝ) * y * Real.exp (-a)) ≤ singSeries m * ((m : ℝ) * y * Real.exp (-a)) :=
      mul_le_mul_of_nonneg_right hSm (by positivity)
    have e3 : c₀ * M * (X / 2 * y * Real.exp (-a)) ≤ c₀ * M * ((m : ℝ) * y * Real.exp (-a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hy0) hea.le
    have e4 : c₀ * Real.exp (-a) * M * y * X / 2 = c₀ * M * (X / 2 * y * Real.exp (-a)) := by ring
    linarith
  have hR := (abs_le.mp hbound).1
  have hcmp : |Real.log K| + 1 < c₂ / (6 * δ) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hδ2
    linarith
  have hexpK : Real.exp (-(c₂ / (6 * δ))) ≤ K⁻¹ := by
    rw [← Real.exp_log hKpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have := le_abs_self (Real.log K)
    linarith
  have hCE : C * Real.exp (-(c₂ / (6 * δ))) ≤ c₀ * Real.exp (-a) / 4 := by
    have hKinv : C * K⁻¹ = c₀ * Real.exp (-a) / 4 := by
      rw [hK, Real.exp_neg]
      field_simp
    calc C * Real.exp (-(c₂ / (6 * δ))) ≤ C * K⁻¹ := mul_le_mul_of_nonneg_left hexpK hC.le
      _ = _ := hKinv
  have hR' : (m : ℝ) * singSeries m + tildeI β P m * tildeS χ m - C * X * divisorError r P m -
      C * Real.exp (-(c₂ / (6 * δ))) * X * M * y ≤ (R1 P X m).re := by
    have e : C * X * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) * Real.log P =
        C * Real.exp (-(c₂ / (6 * δ))) * X * M * y := by rw [hydef]; ring
    linarith
  have hfin := combine_ii_d (R1 P X m).re ((m : ℝ) * singSeries m + tildeI β P m * tildeS χ m)
    (C * X * divisorError r P m) (C * Real.exp (-(c₂ / (6 * δ)))) c₀ (Real.exp (-a)) M X y
    hR' hT hCE hM hX.le hy0 hc₀ hea
  have e : c₀ * Real.exp (-a) / 4 * (1 - β) * Real.log P * X =
      c₀ * Real.exp (-a) / 4 * y * X := by rw [hydef]; ring
  linarith

end LeanLab.ExceptionalSet.Lemma7CasesSmallTheta
