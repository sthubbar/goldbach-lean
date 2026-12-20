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


/-- The statement of the lab lemma `leaf_empty_product_relative_window` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF. Class MEDIUM for the specialization of the signed expansion.
P0082 page 364, case ii d after display 22. Keep the two divisor errors
and the additive error of order X times E to the power minus one ninth.
The relative exceptional short sum in Lemma 3 remains the analytic input. -/
abbrev leaf_empty_product_relative_window_statement : Prop :=
    ∀ (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a),
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ b A K : ℝ, 0 < b ∧ 0 < A ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          let E := calE γ κ N
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              let m := nu γ n + j
              Even m → (m : ℝ) ≤ X → 1 < Int.gcd m r →
              (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
              (r : ℝ) ≤ E ^ (1 / 7 : ℝ) →
              ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
                χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
                1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
                b * X * (1 - β) ≤ (R1 P X m).re + A * X * divisorError r P m +
                  K * X * E ^ (-(1 / 9 : ℝ))

/-- P0082 page 364, case ii d. CONDITIONAL ON the signed upper half
window estimate with the two divisor errors and the ninth-power error. -/
theorem near_zero_selected_of_relative_window
    (hRelative : leaf_empty_product_relative_window_statement) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              1 < Int.gcd (nu γ n + j) r →
                (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) →
                (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) →
                c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨B, hB, hgap⟩ := small_conductor_zero_gap (1 / 10) (by norm_num)
  obtain ⟨δ₀, hδ₀, hδs⟩ := hRelative γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, fun δ hδ hd => ?_⟩
  obtain ⟨κ₀, hκ₀, hκs⟩ := hδs δ hδ hd
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨b, A, K, hb, hA, hK, N₀, hrelative⟩ := hκs κ hκ hk
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (near_zero_ninth_error γ κ (b * B) K h2 hκ (mul_pos hb hB) hK)
  refine ⟨b * B / 2, A, by positivity, hA, max N₀ N₁, ?_⟩
  intro N hN r hr hrP hs j hj n hn hev hm hg hempty hsmall
  obtain ⟨hN₀, hN₁'⟩ := max_le_iff.mp hN
  have hrne : r ≠ 1 := by rintro rfl; simp at hg
  obtain ⟨hrz, χ, β, hp, hsq, hne, hβ, hlo, hi, hz, _⟩ :=
    Or.resolve_left hs (fun h => hrne h.1)
  letI : NeZero r := hrz
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hzGap := hgap _ hE r χ hsmall hne hsq β hi.le hz
  have hmain := hrelative N hN₀ r hr hrP hs j hj n hn hev hm hg hempty hsmall
    hrz χ β hp hsq hne hβ hlo hi hz
  have hnorm := mul_le_mul_of_nonneg_left hzGap (mul_nonneg hb.le hX)
  have herr := hN₁ N hN₁' _ hX
  linarith only [hnorm, hmain, herr]

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
