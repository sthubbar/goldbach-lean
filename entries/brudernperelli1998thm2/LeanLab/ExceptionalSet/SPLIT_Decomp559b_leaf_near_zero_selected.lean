module

public import LeanLab.ExceptionalSet.UpJ200.Decomp559bBase
public import LeanLab.Tchudakov1938.Decomp362f
public import LeanLab.ExceptionalSet.Feed1122_near_zero_conductor_power_s134

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Class EASY. P0082 page 364, case ii d, using the conductor
cutoff from the paragraph after display 22. Siegel's theorem gives
an ineffective constant for each positive exponent on the scale E.
AI wrote the Lean code. Goldbach is open. -/
theorem small_conductor_zero_gap (η : ℝ) (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ E : ℝ, 0 < E →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
        (r : ℝ) ≤ E ^ (1 / 7 : ℝ) → χ ≠ 1 → χ ^ 2 = 1 →
        ∀ β : ℝ, β ≤ 1 → χ.LFunction β = 0 → b * E ^ (-η) ≤ 1 - β := by
  obtain ⟨b, hb, hgap⟩ :=
    LeanLab.Tchudakov1938.Decomp362f.zero_gap_upto (7 * η) (by positivity)
  refine ⟨b, hb, fun E hE r _ χ hr hχ hs β hβ hz => ?_⟩
  have h := hgap _ r χ hr hχ hs β hβ hz
  rwa [← Real.rpow_mul hE.le, show (1 / 7 : ℝ) * -(7 * η) = -η by ring] at h


/-- LEAF. Class MEDIUM. P0082 page 364, case ii d after display 22.
An error of order X times E to the power minus one ninth fits inside
half of any fixed positive multiple of X times E to the power minus one tenth. -/
theorem near_zero_ninth_error (γ κ B K : ℝ) (hγ : γ < 3 / 2) (hκ : 0 < κ)
    (hB : 0 < B) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, 0 ≤ X →
      K * X * calE γ κ N ^ (-(1 / 9 : ℝ)) ≤
        B / 2 * X * calE γ κ N ^ (-(1 / 10 : ℝ)) := by
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 90)).comp
    (calE_tendsto_s134 γ hγ κ hκ)
  filter_upwards [hlim.eventually_lt_const (div_pos (half_pos hB) hK)] with N hN
  intro X hX
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hsmall := (lt_div_iff₀ hK).mp hN
  have hexp : calE γ κ N ^ (-(1 / 9 : ℝ)) =
      calE γ κ N ^ (-(1 / 90 : ℝ)) * calE γ κ N ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add hE]
    norm_num
  rw [hexp]
  calc
    _ = (calE γ κ N ^ (-(1 / 90 : ℝ)) * K) *
        (X * calE γ κ N ^ (-(1 / 10 : ℝ))) := by ring
    _ ≤ B / 2 * (X * calE γ κ N ^ (-(1 / 10 : ℝ))) :=
      mul_le_mul_of_nonneg_right hsmall.le (mul_nonneg hX (Real.rpow_nonneg hE.le _))
    _ = _ := by ring




end LeanLab.ExceptionalSet.UpJ200.Decomp559b
