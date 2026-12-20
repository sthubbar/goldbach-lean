module

public import LeanLab.HeathBrown1985.Lemma1
public import Mathlib
public import LeanLab.PNTPort.DirichletZF.Siegel
public import LeanLab.ExceptionalSet.UpJ200.Decomp559b
public import LeanLab.ExceptionalSet.UpJ200.Decomp559a
public import LeanLab.ExceptionalSet.UpJ200.Decomp371a
public import LeanLab.ExceptionalSet.GammaOne465
public import LeanLab.ExceptionalSet.GammaParameters465
public import LeanLab.ExceptionalSet.NearWindow465
public import LeanLab.ExceptionalSet.GammaSplit465
public import LeanLab.ExceptionalSet.GammaRanges465
public import LeanLab.ExceptionalSet.Decomp465b

/-!
P0082 pages359 to364. Upstream character case and divisor mean helpers.
Source: https://doi.org/10.5802/aif.1621
Existing Supply465 arguments are reused with the upstream floor window.
No file in this import closure imports Decomp505a.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


/-! P0082 page 354. Preserve the paper growth name in downstream proofs.
The analytic import also defines a root scalar F. This export names the
existing paper function and introduces no new kernel declaration. -/
namespace LeanLab.ExceptionalSet
export BrudernPerelli1998 (F)
end LeanLab.ExceptionalSet

/-! Upstream reuse of Endpoint465. All mathematical hypotheses are retained. -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 pages 358 and 362, range of the even integer in Lemma7.
Every interior window index has both adjacent integers below X. -/
theorem adjacent_le_X (γ : ℝ) (hγ : 1 < γ) (N n : ℕ) (hN : 16 ≤ N)
    (hn : n ∈ window γ N) (hnN : n < N) (j : ℤ) (hj : j ≤ 1) :
    (nu γ n + j : ℝ) ≤ F γ N := by
  have hi := mem_Ioc.mp (LeanLab.ExceptionalSet.UpJ200.Decomp371a.window_subset_Ioc γ hγ N hN hn)
  have hn8 : 8 ≤ n := by omega
  have hstep : (1 : ℝ) ≤ (N : ℝ) - n := by
    have hcast : (n : ℝ) + 1 ≤ N := by exact_mod_cast (show n + 1 ≤ N by omega)
    linarith
  have hg := LeanLab.ExceptionalSet.UpJ200.Decomp371a.F_growth γ n N hγ (by exact_mod_cast hn8)
    (by exact_mod_cast hnN.le)
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ γ by linarith)
  have hfloor : (nu γ n : ℝ) ≤ F γ n := Int.floor_le _
  have hjR : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  linarith

/-- P0082 page 364, absorbing one endpoint into the exceptional count.
For kappa at most one and N at least eight, N E to minus one twelfth is at least one. -/
theorem one_le_count_scale (γ κ : ℝ) (hγ : 1 < γ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (N : ℕ) (hN : 8 ≤ N) :
    1 ≤ (N : ℝ) * calE γ κ N ^ (-(1 / 12 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog8 : (1 : ℝ) ≤ Real.log 8 := by
    have h := Real.log_two_gt_d9
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hL : 1 ≤ Real.log (N : ℝ) :=
    hlog8.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hp : Real.log (N : ℝ) ^ (3 - 2 * γ) ≤ Real.log N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show 3 - 2 * γ ≤ 1 by linarith)
  have hp0 : 0 ≤ Real.log (N : ℝ) ^ (3 - 2 * γ) := Real.rpow_nonneg (by linarith) _
  have hk : κ / 12 * Real.log (N : ℝ) ^ (3 - 2 * γ) ≤ Real.log N := by
    have h := mul_le_mul_of_nonneg_right (show κ / 12 ≤ 1 by linarith) hp0
    linarith
  rw [calE, ← Real.exp_mul, ← Real.exp_log hN0, ← Real.exp_add]
  apply Real.one_le_exp
  simp only [Real.log_exp]
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/-! Upstream reuse of Progressions465. All mathematical hypotheses are retained. -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page 360 before display16. A floor residue a modulo d
places the fractional part of x over d in the interval from a over d
to a plus one over d. Only this direction is needed for an upper count. -/
theorem floor_residue_fract (x : ℝ) (d : ℕ) (hd : 0 < d) (a : ℤ)
    (ha : 0 ≤ a) (had : a < d) (hdiv : (d : ℤ) ∣ ⌊x⌋ - a) :
    (a : ℝ) / d ≤ Int.fract (x / d) ∧
      Int.fract (x / d) < ((a : ℝ) + 1) / d := by
  obtain ⟨k, hk⟩ := hdiv
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hadR : (a : ℝ) + 1 ≤ d := by exact_mod_cast (show a + 1 ≤ d by omega)
  have hfloor : (⌊x⌋ : ℝ) - a = (d : ℝ) * k := by exact_mod_cast hk
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  let t := ((a : ℝ) + Int.fract x) / d
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one hd0]
    linarith
  have hx : x / d = (k : ℝ) + t := by
    have he := Int.fract_add_floor x
    dsimp [t]
    field_simp
    linarith [Int.fract_add_floor x]
  rw [hx, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
  constructor
  · dsimp [t]
    exact div_le_div_of_nonneg_right (by linarith) hd0.le
  · dsimp [t]
    exact (div_lt_div_iff_of_pos_right hd0).mpr (by linarith)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a

namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page360 display16 for either adjacent shift. CONDITIONAL ON
Lemma4 as an explicit hypothesis. This supplies divisibility progression
upper counts and does not assert any major coefficient estimate. -/
theorem progression_counts (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              (((window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
                C * ((N : ℝ) / d + N / calE γ κ N) := by
  classical
  obtain ⟨κ₀, B, hκ₀, hdisc⟩ := h4 γ h1 h2
  refine ⟨1 / 12, by norm_num, fun δ hδ hδsmall =>
    ⟨κ₀, hκ₀, fun κ hκ hκsmall => ⟨|B| + 1, by positivity, 16, ?_⟩⟩⟩
  intro N hN d hd hdP j hj
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX : 1 < F γ N := by
    apply Real.one_lt_exp_iff.mpr
    exact Real.rpow_pos_of_pos hL γ
  have hX0 : 0 < F γ N := Real.exp_pos _
  have hdl : (d : ℝ) < F γ N ^ (1 / 2 : ℝ) := hdP.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hX (by linarith))
  have hαlow : F γ N ^ (-(1 / 2 : ℝ)) < |(1 : ℝ) / d| := by
    rw [abs_of_pos (by positivity), Real.rpow_neg hX0.le]
    simpa only [one_div] using one_div_lt_one_div_of_lt hd0 hdl
  have hαhigh : |(1 : ℝ) / d| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one hd0]
    exact hd1
  let a : ℤ := if j = 0 then 0 else (d : ℤ) - 1
  have ha : 0 ≤ a := by rcases hj with rfl | rfl <;> simp [a] <;> omega
  have had : a < d := by rcases hj with rfl | rfl <;> simp [a] <;> omega
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hadR : (a : ℝ) + 1 ≤ d := by exact_mod_cast (show a + 1 ≤ d by omega)
  let z₂ := (a : ℝ) / d
  let z₁ := ((a : ℝ) + 1) / d
  have hz₂ : 0 ≤ z₂ := by dsimp [z₂]; positivity
  have hzlt : z₂ < z₁ := by dsimp [z₁, z₂]; exact (div_lt_div_iff_of_pos_right hd0).mpr (by linarith)
  have hz₁ : z₁ ≤ 1 := by dsimp [z₁]; exact (div_le_one hd0).mpr hadR
  have hsub : (window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j) ⊆
      (Ioc (N / 2) N).filter (fun n : ℕ => z₂ ≤ Int.fract ((1 / d : ℝ) * F γ n) ∧
        Int.fract ((1 / d : ℝ) * F γ n) < z₁) := by
    intro n hn
    obtain ⟨hnw, hnd⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨LeanLab.ExceptionalSet.UpJ200.Decomp371a.window_subset_Ioc γ h1 N hN hnw, ?_⟩
    have hdiv : (d : ℤ) ∣ nu γ n - a := by
      rcases hj with rfl | rfl
      · simpa [a] using hnd
      · have ht := dvd_sub hnd (dvd_refl (d : ℤ))
        convert ht using 1 <;> simp [a] <;> ring
    have hf := floor_residue_fract (F γ n) d (by omega) a ha had hdiv
    simpa only [z₁, z₂, one_div, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv] using hf
  have hD := hdisc N (by omega) (1 / d) hαlow hαhigh z₁ z₂ hz₂ hzlt hz₁
  have hcount := (abs_le.mp hD).2
  have hcard : (((window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
      (((Ioc (N / 2) N).filter (fun n : ℕ => z₂ ≤ Int.fract ((1 / d : ℝ) * F γ n) ∧
        Int.fract ((1 / d : ℝ) * F γ n) < z₁)).card : ℝ) := by exact_mod_cast card_le_card hsub
  have hz : z₁ - z₂ = 1 / d := by dsimp [z₁, z₂]; ring
  have hmain : (z₁ - z₂) * (N : ℝ) / 2 ≤ (N : ℝ) / d := by
    rw [hz]
    have : 0 ≤ (N : ℝ) / d := by positivity
    rw [show (1 / (d : ℝ)) * (N : ℝ) / 2 = (N : ℝ) / d / 2 by ring]
    linarith
  have hpow : 0 ≤ Real.log (N : ℝ) ^ (3 - 2 * γ) := Real.rpow_nonneg hL.le _
  have hexp : Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) ≤
      1 / calE γ κ N := by
    rw [calE, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hB : B * N * Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) ≤
      |B| * (N : ℝ) / calE γ κ N := by
    calc
      _ ≤ |B| * N * Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) (by positivity)
      _ ≤ |B| * N * (1 / calE γ κ N) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hq : 0 ≤ (N : ℝ) / d := by positivity
  have hqE : 0 ≤ (N : ℝ) / calE γ κ N := div_nonneg (Nat.cast_nonneg N) (show 0 ≤ calE γ κ N from (Real.exp_pos _).le)
  calc
    _ ≤ (z₁ - z₂) * (N : ℝ) / 2 +
        B * N * Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) := by linarith
    _ ≤ (N : ℝ) / d + |B| * N / calE γ κ N := add_le_add hmain hB
    _ ≤ _ := by
      rw [show |B| * (N : ℝ) / calE γ κ N = |B| * ((N : ℝ) / calE γ κ N) by ring]
      nlinarith [mul_nonneg (abs_nonneg B) hq]

end LeanLab.ExceptionalSet.UpJ200.Decomp527a

namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page360 display16 in the strict square root modulus range.
CONDITIONAL ON the explicit Lemma4 discrepancy input. This wider range
is used for the finite part of the Gamma2 tail through X to one third. -/
theorem progression_counts_below_sqrt (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ N : ℕ, 16 ≤ N → ∀ d : ℕ, 1 ≤ d → (d : ℝ) < F γ N ^ (1 / 2 : ℝ) →
        ∀ j : ℤ, (j = 0 ∨ j = 1) →
          (((window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
            C * ((N : ℝ) / d + N / calE γ κ N) := by
  classical
  obtain ⟨κ₀, B, hκ₀, hdisc⟩ := h4 γ h1 h2
  refine ⟨κ₀, |B| + 1, hκ₀, by positivity, fun κ hκ hκsmall N hN d hd hdl j hj => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX : 1 < F γ N := by
    apply Real.one_lt_exp_iff.mpr
    exact Real.rpow_pos_of_pos hL γ
  have hX0 : 0 < F γ N := Real.exp_pos _
  have hαlow : F γ N ^ (-(1 / 2 : ℝ)) < |(1 : ℝ) / d| := by
    rw [abs_of_pos (by positivity), Real.rpow_neg hX0.le]
    simpa only [one_div] using one_div_lt_one_div_of_lt hd0 hdl
  have hαhigh : |(1 : ℝ) / d| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one hd0]
    exact hd1
  let a : ℤ := if j = 0 then 0 else (d : ℤ) - 1
  have ha : 0 ≤ a := by rcases hj with rfl | rfl <;> simp [a] <;> omega
  have had : a < d := by rcases hj with rfl | rfl <;> simp [a] <;> omega
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hadR : (a : ℝ) + 1 ≤ d := by exact_mod_cast (show a + 1 ≤ d by omega)
  let z₂ := (a : ℝ) / d
  let z₁ := ((a : ℝ) + 1) / d
  have hz₂ : 0 ≤ z₂ := by dsimp [z₂]; positivity
  have hzlt : z₂ < z₁ := by dsimp [z₁, z₂]; exact (div_lt_div_iff_of_pos_right hd0).mpr (by linarith)
  have hz₁ : z₁ ≤ 1 := by dsimp [z₁]; exact (div_le_one hd0).mpr hadR
  have hsub : (window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j) ⊆
      (Ioc (N / 2) N).filter (fun n : ℕ => z₂ ≤ Int.fract ((1 / d : ℝ) * F γ n) ∧
        Int.fract ((1 / d : ℝ) * F γ n) < z₁) := by
    intro n hn
    obtain ⟨hnw, hnd⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨LeanLab.ExceptionalSet.UpJ200.Decomp371a.window_subset_Ioc γ h1 N hN hnw, ?_⟩
    have hdiv : (d : ℤ) ∣ nu γ n - a := by
      rcases hj with rfl | rfl
      · simpa [a] using hnd
      · have ht := dvd_sub hnd (dvd_refl (d : ℤ))
        convert ht using 1 <;> simp [a] <;> ring
    have hf := floor_residue_fract (F γ n) d (by omega) a ha had hdiv
    simpa only [z₁, z₂, one_div, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv] using hf
  have hD := hdisc N (by omega) (1 / d) hαlow hαhigh z₁ z₂ hz₂ hzlt hz₁
  have hcount := (abs_le.mp hD).2
  have hcard : (((window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
      (((Ioc (N / 2) N).filter (fun n : ℕ => z₂ ≤ Int.fract ((1 / d : ℝ) * F γ n) ∧
        Int.fract ((1 / d : ℝ) * F γ n) < z₁)).card : ℝ) := by exact_mod_cast card_le_card hsub
  have hz : z₁ - z₂ = 1 / d := by dsimp [z₁, z₂]; ring
  have hmain : (z₁ - z₂) * (N : ℝ) / 2 ≤ (N : ℝ) / d := by
    rw [hz]
    have : 0 ≤ (N : ℝ) / d := by positivity
    rw [show (1 / (d : ℝ)) * (N : ℝ) / 2 = (N : ℝ) / d / 2 by ring]
    linarith
  have hpow : 0 ≤ Real.log (N : ℝ) ^ (3 - 2 * γ) := Real.rpow_nonneg hL.le _
  have hexp : Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) ≤
      1 / calE γ κ N := by
    rw [calE, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hB : B * N * Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) ≤
      |B| * (N : ℝ) / calE γ κ N := by
    calc
      _ ≤ |B| * N * Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) (by positivity)
      _ ≤ |B| * N * (1 / calE γ κ N) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hq : 0 ≤ (N : ℝ) / d := by positivity
  have hqE : 0 ≤ (N : ℝ) / calE γ κ N := div_nonneg (Nat.cast_nonneg N) (show 0 ≤ calE γ κ N from (Real.exp_pos _).le)
  calc
    _ ≤ (z₁ - z₂) * (N : ℝ) / 2 +
        B * N * Real.exp (-κ₀ * Real.log (N : ℝ) ^ (3 - 2 * γ)) := by linarith
    _ ≤ (N : ℝ) / d + |B| * N / calE γ κ N := add_le_add hmain hB
    _ ≤ _ := by
      rw [show |B| * (N : ℝ) / calE γ κ N = |B| * ((N : ℝ) / calE γ κ N) by ring]
      nlinarith [mul_nonneg (abs_nonneg B) hq]


end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section port-2.txt -/
/-! Upstream reuse of GammaMean465. All mathematical hypotheses are retained. -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page360 Lemma5, the finite Gamma1 envelope on the literal floor
window. CONDITIONAL ON Lemma4 as an explicit input. It includes both
adjacent shifts and has no new admission. -/
theorem gammaOne_mean_from_lemma4 (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ window γ N, gammaOne r (F γ N ^ (6 * δ)) (nu γ n + j) ≤
                C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hmean⟩ := gammaOne_mean_log
  obtain ⟨δ₀, hδ₀, hp⟩ := progression_counts h4 γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hp⟩ := hp δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨A, hA, Np, hp⟩ := hp κ hκ hκsmall
  obtain ⟨Ns, hs⟩ := gammaOne_parameters γ δ κ h1 h2 hδ hκ
  refine ⟨2 * K * A, by positivity, max 16 (max Np Ns), fun N hN r hr hrP j hj => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNp : Np ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNs : Ns ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hF : 1 ≤ F γ N := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hP : 1 ≤ F γ N ^ (6 * δ) := Real.one_le_rpow hF (by positivity)
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hprog : ∀ d : ℕ, 1 ≤ d → d ≤ ⌊F γ N ^ (6 * δ)⌋₊ →
      (((window γ N).filter (fun n => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
        A * ((N : ℝ) / d + N / calE γ κ N) := by
    intro d hd hdP
    have hdR : (d : ℝ) ≤ F γ N ^ (6 * δ) :=
      (by exact_mod_cast hdP : (d : ℝ) ≤ ⌊F γ N ^ (6 * δ)⌋₊).trans (Nat.floor_le (by linarith))
    exact hp N hNp d hd hdR j hj
  have hm := hmean (window γ N) (fun n => nu γ n + j) r (F γ N ^ (6 * δ))
    (calE γ κ N) A N hr hP hE hA.le hprog
  calc
    _ ≤ K * A * N * (1 + Real.log (F γ N ^ (6 * δ))) ^ 3 *
        ((F γ N ^ (6 * δ)) ^ (-(1 / 2 : ℝ)) + 1 / calE γ κ N) := hm
    _ = (K * A * N) * ((1 + Real.log (F γ N ^ (6 * δ))) ^ 3 *
        ((F γ N ^ (6 * δ)) ^ (-(1 / 2 : ℝ)) + 1 / calE γ κ N)) := by ring
    _ ≤ (K * A * N) * (2 * calE γ κ N ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hs N hNs) (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section port-3.txt -/
/-! Upstream reuse of FarWindow465. All mathematical hypotheses are retained. -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page362 display19. A global divisor bound at exponent one
sixteenth gives a uniform squared divisor bound at each adjacent window integer.
CONDITIONAL ON the explicit arithmetic envelope. -/
theorem window_divisor_sq_le (γ : ℝ) (N n : ℕ) (hn : n ∈ window γ N)
    (j : ℤ) (hj : j = 0 ∨ j = 1) (hX : 1 ≤ F γ N) (D : ℝ) (hD : 0 ≤ D)
    (hτ : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ D * (k : ℝ) ^ (1 / 16 : ℝ)) :
    (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 ≤ 2 * D ^ 2 * F γ N ^ (1 / 8 : ℝ) := by
  let m := nu γ n + j
  have hX0 : 0 < F γ N := Real.exp_pos _
  have hlo := (mem_filter.mp hn).2.1
  have hhi := (mem_filter.mp hn).2.2
  have hj0 : (0 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
  have hj1 : (j : ℝ) ≤ 1 := by rcases hj with rfl | rfl <;> norm_num
  have hmpos : (0 : ℝ) < m := by dsimp [m]; push_cast; linarith
  have hmInt : 0 < m := by exact_mod_cast hmpos
  have hmNat : 1 ≤ m.natAbs := by have := Int.natAbs_pos.mpr hmInt.ne'; omega
  have habs : (m.natAbs : ℝ) = (m : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos hmpos]
  have hmX : (m.natAbs : ℝ) ≤ 2 * F γ N := by rw [habs]; dsimp [m]; push_cast; linarith
  have ht := hτ m.natAbs hmNat
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg m.natAbs.divisors.card) ht 2
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg m.natAbs)] at hs
  norm_num only [show (1 / 16 : ℝ) * 2 = 1 / 8 by norm_num] at hs
  have hpow : (m.natAbs : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * F γ N ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ (2 * F γ N) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hmX (by norm_num)
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) * F γ N ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 2 * F γ N ^ (1 / 8 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
  calc
    _ ≤ D ^ 2 * (m.natAbs : ℝ) ^ (1 / 8 : ℝ) := hs
    _ ≤ D ^ 2 * (2 * F γ N ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    _ = _ := by ring

/-- P0082 page362 display19, the far divisor envelope summed over the
floor window. The small delta condition makes its power at most X to
minus one eighth. No discrepancy or major arc estimate is assumed. -/
theorem far_gammaTwo_window_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (γ δ : ℝ), 1 < γ → 0 < δ → δ ≤ 1 / 100 →
      ∀ N : ℕ, 16 ≤ N → 2 ≤ F γ N ^ (1 / 3 : ℝ) →
        ∀ r : ℕ, (r : ℝ) ≤ F γ N ^ (6 * δ) → ∀ j : ℤ, (j = 0 ∨ j = 1) →
          (r : ℝ) * ∑ n ∈ window γ N,
            4 * (6 + 2 * Real.log (⌊F γ N ^ (1 / 3 : ℝ)⌋₊ : ℕ)) *
              (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 /
                (⌊F γ N ^ (1 / 3 : ℝ)⌋₊ : ℕ) ≤
            B * N * (1 + Real.log (F γ N)) * F γ N ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨D, hD, hτ⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow 16 (by norm_num)
  have hτ16 : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ D * (k : ℝ) ^ (1 / 16 : ℝ) := by simpa using hτ
  refine ⟨128 * D ^ 2, by positivity, fun γ δ hγ hδ hδsmall N hN hXthird r hr j hj => ?_⟩
  let X := F γ N
  let Y := ⌊X ^ (1 / 3 : ℝ)⌋₊
  let H := 1 + Real.log X
  have hX0 : 0 < X := Real.exp_pos _
  have hX : 1 ≤ X := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hY : 1 ≤ Y := Nat.le_floor (by dsimp [Y, X]; linarith)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYhalf : X ^ (1 / 3 : ℝ) / 2 ≤ (Y : ℝ) := by
    have hf := Nat.lt_floor_add_one (X ^ (1 / 3 : ℝ))
    have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    dsimp [Y] at hY1 ⊢
    linarith
  have hYX : (Y : ℝ) ≤ X := by
    refine (Nat.floor_le (Real.rpow_pos_of_pos hX0 _).le).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hCY : 0 ≤ 6 + 2 * Real.log (Y : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hY : (1 : ℝ) ≤ Y)
    linarith
  have hlogY : 6 + 2 * Real.log (Y : ℝ) ≤ 8 * H := by
    have := Real.log_le_log hY0 hYX
    dsimp [H]
    linarith
  have hpoint (n : ℕ) (hn : n ∈ window γ N) :
      (r : ℝ) * (4 * (6 + 2 * Real.log (Y : ℝ)) *
        (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) ≤
          128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ)) := by
    have ht := window_divisor_sq_le γ N n hn j hj hX D hD.le hτ16
    have hnum : 4 * (6 + 2 * Real.log (Y : ℝ)) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 ≤
        (4 * (8 * H)) * (2 * D ^ 2 * X ^ (1 / 8 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogY (by norm_num)) ht (sq_nonneg _) (by positivity)
    have hquot := (div_le_div_of_nonneg_right hnum hY0.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < X ^ (1 / 3 : ℝ) / 2) hYhalf)
    calc
      _ ≤ X ^ (6 * δ) * ((4 * (8 * H)) * (2 * D ^ 2 * X ^ (1 / 8 : ℝ)) /
          (X ^ (1 / 3 : ℝ) / 2)) :=
        mul_le_mul hr hquot (by positivity) (Real.rpow_pos_of_pos hX0 _).le
      _ = (128 * D ^ 2 * H) * (X ^ (6 * δ) * X ^ (1 / 8 : ℝ) / X ^ (1 / 3 : ℝ)) := by ring
      _ = (128 * D ^ 2 * H) * X ^ (6 * δ + 1 / 8 - 1 / 3 : ℝ) := by
        rw [Real.rpow_sub hX0, Real.rpow_add hX0]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
  have hcard : ((window γ N).card : ℝ) ≤ N := by
    have hc := card_le_card (LeanLab.ExceptionalSet.UpJ200.Decomp371a.window_subset_Ioc γ hγ N hN)
    have hn : (Ioc (N / 2) N).card ≤ N := by rw [Nat.card_Ioc]; omega
    exact_mod_cast hc.trans hn
  calc
    _ = ∑ n ∈ window γ N, (r : ℝ) * (4 * (6 + 2 * Real.log (Y : ℝ)) *
        (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) := by rw [mul_sum]
    _ ≤ ∑ _n ∈ window γ N, 128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ)) := sum_le_sum hpoint
    _ = ((window γ N).card : ℝ) * (128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (128 * D ^ 2 * H * X ^ (-(1 / 8 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section port-4.txt -/
/-! Upstream reuse of GammaTwoMean465. All mathematical hypotheses are retained. -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 pages361 and362 displays17 to19. The complete infinite Gamma2
average follows from the near progression estimate and the far divisor
bound. CONDITIONAL ON the explicit Lemma4 input. -/
theorem gammaTwo_mean_from_lemma4 (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ window γ N, (r : ℝ) * (∑' q : ℕ,
                if F γ N ^ (6 * δ) < (q : ℝ) ∧ r ∣ q then
                  1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ)) else 0) ≤
                C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  classical
  obtain ⟨A, hA, hφ⟩ := totient_ratio_log
  obtain ⟨B, hB, hfar⟩ := far_gammaTwo_window_bound
  obtain ⟨κ₀, C, hκ₀, hC, hprog⟩ := progression_counts_below_sqrt h4 γ h1 h2
  refine ⟨1 / 100, by norm_num, fun δ hδ hδsmall => ?_⟩
  obtain ⟨D, hD, hτ⟩ := gammaTwo_divisor_envelope δ hδ
  obtain ⟨Nr, hranges⟩ := gammaTwo_ranges γ δ h1 hδ hδsmall.le
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨Nn, hnearparam⟩ := gammaTwo_near_parameters γ δ κ h1 h2 hδ hκ
  obtain ⟨Nf, hfarparam⟩ := gammaTwo_far_parameters γ κ h1 h2 hκ
  refine ⟨2 * A ^ 2 * (4 * D + 1) * C + B, by positivity,
    max 16 (max Nr (max Nn Nf)), fun N hN r hr hrP j hj => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNr : Nr ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNn : Nn ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNf : Nf ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨hP, hthird, hPY, hYsqrt, hYX⟩ := hranges N hNr
  let X := F γ N
  let P := X ^ (6 * δ)
  let Y := ⌊X ^ (1 / 3 : ℝ)⌋₊
  let t := (Ioc ⌊P⌋₊ Y).filter (fun q => r ∣ q)
  let K := A ^ 2 * (4 * D + 1) * C
  have hX0 : 0 < X := Real.exp_pos _
  have hX : 1 ≤ X := by
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hY : 1 ≤ Y := Nat.le_floor (by dsimp [Y, X]; linarith)
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hp : ∀ d : ℕ, 1 ≤ d → d ≤ Y →
      (((window γ N).filter (fun n : ℕ => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
        C * ((N : ℝ) / d + N / calE γ κ N) := by
    intro d hd hdY
    exact hprog κ hκ hκsmall N hN16 d hd
      ((by exact_mod_cast hdY : (d : ℝ) ≤ Y).trans_lt hYsqrt) j hj
  have htau : ∀ q ∈ Ioc ⌊P⌋₊ Y, (q.divisors.card : ℝ) ≤ D * P ^ (1 / 2 : ℝ) := by
    intro q hq
    have hqI := mem_Ioc.mp hq
    exact hτ X hX q (by have := hqI.1; omega)
      ((by exact_mod_cast hqI.2 : (q : ℝ) ≤ Y).trans hYX)
  have hnear := near_gammaTwo_window_log (window γ N) (fun n => nu γ n + j)
    r Y X P (calE γ κ N) C A D N hr hX hP hPY hYX hE hC.le hA.le hD.le hφ htau hp
  have hnear' : (r : ℝ) * ∑ q ∈ t, ∑ n ∈ window γ N,
      1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ)) ≤
      2 * K * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ K * N * ((1 + Real.log X) ^ 4 * (P ^ (-(1 / 2 : ℝ)) + 1 / calE γ κ N)) := by
        convert hnear using 1 <;> dsimp [K] <;> ring
      _ ≤ K * N * (2 * calE γ κ N ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hnearparam N hNn) (by dsimp [K]; positivity)
      _ = _ := by ring
  have hfar' : (r : ℝ) * ∑ n ∈ window γ N,
      4 * (6 + 2 * Real.log Y) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y ≤
        B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ B * N * (1 + Real.log X) * X ^ (-(1 / 8 : ℝ)) :=
        hfar γ δ h1 hδ hδsmall.le N hN16 hthird r hrP j hj
      _ = (B * N) * ((1 + Real.log X) * X ^ (-(1 / 8 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfarparam N hNf) (by positivity)
  have hsplit (n : ℕ) (hn : n ∈ window γ N) := by
    have hlo := (mem_filter.mp hn).2.1
    have hj0 : (0 : ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
    have hm : nu γ n + j ≠ 0 := by
      intro hm
      have hmR : (nu γ n : ℝ) + (j : ℝ) = 0 := by exact_mod_cast hm
      change X / 2 < (nu γ n : ℝ) at hlo
      linarith
    exact gammaTwo_split_bound r P (by positivity) (nu γ n + j) hm Y hY
  calc
    _ ≤ ∑ n ∈ window γ N,
        ((r : ℝ) * (∑ q ∈ t, 1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ))) +
          (r : ℝ) * (4 * (6 + 2 * Real.log Y) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y)) :=
      sum_le_sum hsplit
    _ = (r : ℝ) * (∑ q ∈ t, ∑ n ∈ window γ N,
          1 / ((q.totient : ℝ) * ((q / Int.gcd (nu γ n + j) q).totient : ℝ))) +
        (r : ℝ) * (∑ n ∈ window γ N,
          4 * (6 + 2 * Real.log Y) * (((nu γ n + j).natAbs.divisors.card : ℝ)) ^ 2 / Y) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    _ ≤ 2 * K * N * calE γ κ N ^ (-(1 / 2 : ℝ)) + B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) :=
      add_le_add hnear' hfar'
    _ = _ := by dsimp [K]; ring
end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section port-5.txt -/
/-! Upstream reuse of LargeGcd465. All mathematical hypotheses are retained. -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open LeanLab.ExceptionalSet.Supply465

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page364 display22 and the next sentence. This has the exact
new large gcd leaf statement, with Lemma4 as an explicit input.
CONDITIONAL ON that discrepancy estimate. No new admission is used. -/
theorem large_gcd_from_lemma4 (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            calE γ κ N ^ (1 / 7 : ℝ) < (r : ℝ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              (((window γ N).filter (fun n =>
                (r : ℝ) / 24 ≤ (Int.gcd (nu γ n + j) r : ℝ))).card : ℝ) ≤
                  B * N * calE γ κ N ^ (-(1 / 12 : ℝ)) := by
  obtain ⟨D, hD, hτ⟩ := divisor_count_ratio
  obtain ⟨δ₀, hδ₀, hp⟩ := progression_counts h4 γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hp⟩ := hp δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨C, hC, Np, hp⟩ := hp κ hκ hκsmall
  obtain ⟨Ng, hg⟩ := logarithmic_error_absorbed γ δ κ h1 h2 hδ hκ
  refine ⟨24 * C * (D + 1), by positivity, max 16 (max Np Ng), fun N hN r hr hrP hlarge j hj => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNp : Np ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNg : Ng ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hrNat : 0 < r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrNat
  have hX : 0 < F γ N := Real.exp_pos _
  have hE : 0 < calE γ κ N := Real.exp_pos _
  have hE1 : 1 ≤ calE γ κ N := by
    apply Real.one_le_exp
    apply mul_nonneg hκ.le
    exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _
  have hprog : ∀ d ∈ r.divisors,
      (((window γ N).filter (fun n => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
        C * ((N : ℝ) / d + N / calE γ κ N) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdr : d ≤ r := Nat.le_of_dvd hrNat (Nat.mem_divisors.mp hd).1
    exact hp N hNp d hd1 ((by exact_mod_cast hdr : (d : ℝ) ≤ r).trans hrP) j hj
  have hcount := large_gcd_of_progressions (window γ N) (fun n => nu γ n + j)
    r hrNat C (calE γ κ N) N hE hprog
  have hτr := hτ (calE γ κ N) hE1 r hr hlarge
  have hlogr : Real.log r ≤ 6 * δ * Real.log (F γ N) := by
    calc
      _ ≤ Real.log (F γ N ^ (6 * δ)) := Real.log_le_log hr0 hrP
      _ = _ := Real.log_rpow hX _
  have hsigma : ((∑ d ∈ r.divisors, (d : ℝ)) / r) / calE γ κ N ≤
      calE γ κ N ^ (-(1 / 12 : ℝ)) := by
    refine (div_le_div_of_nonneg_right ((divisor_sum_ratio r hrNat).trans ?_) hE.le).trans (hg N hNg)
    linarith
  calc
    _ ≤ 24 * (C * N * r.divisors.card + C * N / calE γ κ N * ∑ d ∈ r.divisors, (d : ℝ)) / r := hcount
    _ = (24 * C * N) * ((r.divisors.card : ℝ) / r +
        ((∑ d ∈ r.divisors, (d : ℝ)) / r) / calE γ κ N) := by ring
    _ ≤ (24 * C * N) * (D * calE γ κ N ^ (-(1 / 12 : ℝ)) +
        calE γ κ N ^ (-(1 / 12 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hτr hsigma) (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section error.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 page359 display15. Positive infinite divisor envelope. -/
noncomputable def gammaTwo (r : ℕ) (P : ℝ) (m : ℤ) : ℝ :=
  (r : ℝ) * ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
    1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0

/-- P0082 page 359 displays 14 and 15 are nonnegative error envelopes. -/
theorem divisorError_nonneg (r : ℕ) (P : ℝ) (m : ℤ) (hP : 0 ≤ P) :
    0 ≤ divisorError r P m := by
  unfold divisorError
  apply add_nonneg
  · apply mul_nonneg (by positivity)
    exact sum_nonneg (fun q _ => by positivity)
  · apply mul_nonneg (by positivity)
    exact tsum_nonneg (fun q => by split_ifs <;> positivity)


/-- P0082 pages360 to362, Lemma5. The two divisor means add.
CONDITIONAL ON the explicit discrepancy input h4. -/
theorem error_mean_raw (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ window γ N,
                (gammaOne r (F γ N ^ (6 * δ)) (nu γ n + j) +
                  gammaTwo r (F γ N ^ (6 * δ)) (nu γ n + j)) ≤
                    C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δa, hδa, ha⟩ := gammaOne_mean_from_lemma4 h4 γ h1 h2
  obtain ⟨δb, hδb, hb⟩ := gammaTwo_mean_from_lemma4 h4 γ h1 h2
  refine ⟨min δa δb, lt_min hδa hδb, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κa, hκa, ha⟩ := ha δ hδ (hδsmall.trans_le (min_le_left _ _))
  obtain ⟨κb, hκb, hb⟩ := hb δ hδ (hδsmall.trans_le (min_le_right _ _))
  refine ⟨min κa κb, lt_min hκa hκb, fun κ hκ hκsmall => ?_⟩
  obtain ⟨Ca, hCa, Na, ha⟩ := ha κ hκ (hκsmall.trans (min_le_left _ _))
  obtain ⟨Cb, hCb, Nb, hb⟩ := hb κ hκ (hκsmall.trans (min_le_right _ _))
  refine ⟨Ca + Cb, add_pos hCa hCb, max Na Nb, fun N hN r hr hrP j hj => ?_⟩
  rw [sum_add_distrib]
  have haN := ha N ((le_max_left _ _).trans hN) r hr hrP j hj
  have hbN := hb N ((le_max_right _ _).trans hN) r hr hrP j hj
  calc
    _ ≤ Ca * N * calE γ κ N ^ (-(1 / 2 : ℝ)) +
        Cb * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := add_le_add haN hbN
    _ = _ := by ring

/-- P0082 page362, completion of Lemma5 for the positive error envelope.
CONDITIONAL ON the explicit discrepancy input h4. -/
theorem error_mean (h4 : Lemma4) (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            ∀ j : ℤ, (j = 0 ∨ j = 1) →
              ∑ n ∈ window γ N,
                divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) ≤
                  C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  simpa only [divisorError, gammaOne, gammaTwo] using error_mean_raw h4 γ h1 h2


end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section conductor.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

/-- P0082 page363 case ii c. If every prime above three dividing an odd
squarefree u divides m, then u divides three m. -/
theorem odd_squarefree_dvd_three_mul (u m : ℕ) (hu : Odd u) (hs : Squarefree u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → 3 < p → p ∣ m) : u ∣ 3 * m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply (Nat.prod_primeFactors_dvd_iff (by omega : 3 * m ≠ 0)).mpr
  intro p hpu
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpu
  apply Nat.mem_primeFactors.mpr
  refine ⟨hpp, ?_, by omega⟩
  by_cases hp3 : p = 3
  · subst p
    exact dvd_mul_right 3 m
  · have hp2 : p ≠ 2 := by intro h; subst p; exact hu.not_two_dvd_nat hpd
    have hpgt : 3 < p := by have := hpp.two_le; omega
    exact dvd_mul_of_dvd_right (hp p hpp hpd hpgt) 3

/-- P0082 page363 case ii c. The printed conductor shape and empty
prime product imply r at most twenty four times gcd m r. CONDITIONAL ON
the explicit conductor shape, with no character classification supplied. -/
theorem conductor_large_gcd (r m k u : ℕ) (hr : r = 2 ^ k * u) (hk : k ≤ 3)
    (hu : Odd u) (hs : Squarefree u)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u → 3 < p → p ∣ m) :
    r ≤ 24 * Nat.gcd m r := by
  have hud := odd_squarefree_dvd_three_mul u m hu hs hp
  have htwo : 2 ^ k ∣ 8 := by
    refine ⟨2 ^ (3 - k), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le hk]
    norm_num
  have hrdiv : r ∣ 24 * m := by
    rw [hr]
    convert mul_dvd_mul htwo hud using 1 <;> ring
  have hg : r ∣ 24 * Nat.gcd m r := by
    obtain ⟨c, hc⟩ := dvd_mul_gcd_of_dvd_mul hrdiv
    exact ⟨c, by simpa only [gcd_eq_nat_gcd, Nat.gcd_comm] using hc⟩
  have hrpos : 0 < r := by rw [hr]; exact mul_pos (by positivity) (Nat.pos_of_ne_zero hs.ne_zero)
  have hgp : 0 < Nat.gcd m r := Nat.gcd_pos_of_pos_right m hrpos
  exact Nat.le_of_dvd (by positivity) hg

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section source.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a

open LeanLab.PNTPort.DirichletZF

open LeanLab.ExceptionalSet.UpJ200.Decomp559b

end LeanLab.ExceptionalSet.UpJ200.Decomp527a

/- task527 installed section pointwise.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- LEAF: P0082 page363 case ii c before display22.
The odd part of the conductor of a primitive real character is squarefree.
Only the odd local conductor obstruction is included. -/
theorem leaf_real_primitive_odd_part (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hprimitive : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (hnonprincipal : χ ≠ 1)
    (k u : ℕ) (hr : r = 2 ^ k * u) (hu : Odd u) :
    Squarefree u := by
  exact LeanLab.ExceptionalSet.UpJ200.Decomp559a.real_primitive_odd_part
    r χ hprimitive hreal hnonprincipal k u hr hu

/-- LEAF: P0082 page363 case ii c before display22.
The power of two in a primitive real conductor has exponent at most three.
Only the two primary conductor obstruction is included. -/
theorem leaf_real_primitive_two_part (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hprimitive : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (hnonprincipal : χ ≠ 1)
    (k u : ℕ) (hr : r = 2 ^ k * u) (hu : Odd u) :
    k ≤ 3 := by
  exact LeanLab.ExceptionalSet.UpJ200.Decomp559a.real_primitive_two_part
    r χ hprimitive hreal hnonprincipal k u hr hu

/-- P0082 page363 case ii c before display22. Mathlib supplies the odd
part decomposition. The two local real character inputs give the printed shape.
CONDITIONAL ON the odd and two primary conductor leaves. -/
theorem real_primitive_conductor (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (hprimitive : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (hnonprincipal : χ ≠ 1) :
    ∃ k u : ℕ, r = 2 ^ k * u ∧ k ≤ 3 ∧ Odd u ∧ Squarefree u := by
  obtain ⟨k, u, hu, hr⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne r)
  exact ⟨k, u, hr,
    leaf_real_primitive_two_part r χ hprimitive hreal hnonprincipal k u hr hu, hu,
    leaf_real_primitive_odd_part r χ hprimitive hreal hnonprincipal k u hr hu⟩

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section cases.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- P0082 pages363 and364 cases ii b to ii d. An empty prime product
forces the large gcd alternative for a conductor of the printed shape.
This is CONDITIONAL ON that explicit conductor shape. -/
theorem empty_product_large_gcd (r k u : ℕ) (m : ℤ)
    (hr : r = 2 ^ k * u) (hk : k ≤ 3) (hu : Odd u) (hs : Squarefree u)
    (hnone : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) :
    (r : ℝ) / 24 ≤ (Int.gcd m r : ℝ) := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ u → 3 < p → p ∣ m.natAbs := by
    intro p hprime hpu hp3
    apply Int.natCast_dvd.mp
    by_contra hpm
    exact hnone ⟨p, hprime, by rw [hr]; exact dvd_mul_of_dvd_right hpu _, hp3, hpm⟩
  have hh := conductor_large_gcd r m.natAbs k u hr hk hu hs hp
  have hcast : (r : ℝ) ≤ 24 * (Int.gcd m r : ℝ) := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using
      (show (r : ℝ) ≤ 24 * (Nat.gcd m.natAbs r : ℝ) by exact_mod_cast hh)
  linarith

/-- P0082 pages362 to364 Lemma7. The four pointwise source cases
cover every conductor except the large conductor large gcd alternative.
The four coefficient estimates remain explicit inputs. -/
theorem four_case_lower (r k u : ℕ) (m : ℤ) (c X E Y : ℝ)
    (hshape : r = 1 ∨ (r = 2 ^ k * u ∧ k ≤ 3 ∧ Odd u ∧ Squarefree u))
    (hc : 0 ≤ c) (hX : 0 ≤ X) (hE : 1 ≤ E)
    (hgood : (r : ℝ) ≤ E ^ (1 / 7 : ℝ) ∨ (Int.gcd m r : ℝ) < (r : ℝ) / 24)
    (ha : r = 1 → c * X ≤ Y)
    (hb : r ≠ 1 → Int.gcd m r = 1 → c * X ≤ Y)
    (hd : 1 < Int.gcd m r →
      (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) → c * X ≤ Y)
    (he : 1 < Int.gcd m r →
      (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
      (r : ℝ) ≤ E ^ (1 / 7 : ℝ) → c * X * E ^ (-(1 / 10 : ℝ)) ≤ Y) :
    c * X * E ^ (-(1 / 10 : ℝ)) ≤ Y := by
  have hscale : c * X * E ^ (-(1 / 10 : ℝ)) ≤ c * X :=
    mul_le_of_le_one_right (mul_nonneg hc hX)
      (Real.rpow_le_one_of_one_le_of_nonpos hE (by norm_num))
  by_cases hr : r = 1
  · exact hscale.trans (ha hr)
  by_cases hg : Int.gcd m r = 1
  · exact hscale.trans (hb hr hg)
  have hrpos : 0 < r := by
    rcases hshape with h | ⟨h, _, _, hsq⟩
    · omega
    · rw [h]
      exact mul_pos (by positivity) (Nat.pos_of_ne_zero hsq.ne_zero)
  have hgpos : 0 < Int.gcd m r := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using Nat.gcd_pos_of_pos_right m.natAbs hrpos
  have hg1 : 1 < Int.gcd m r := by omega
  by_cases hp : ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m
  · exact hscale.trans (hd hg1 hp)
  apply he hg1 hp
  rcases hgood with hsmall | hsmall
  · exact hsmall
  · obtain ⟨hrshape, hk, hu, hs⟩ := hshape.resolve_left hr
    exact False.elim (not_lt_of_ge (empty_product_large_gcd r k u m hrshape hk hu hs hp) hsmall)

/-- The statement of the lab lemma `pointwise_lower_from_cases` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: P0082 pages362 to364 Lemma7. The finite source case split gives
one pointwise estimate before the exceptional sets are counted.
CONDITIONAL ON the pointwise major estimate and real character classification. -/
abbrev pointwise_lower_from_cases_statement : Prop :=
    ∀ (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2),
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ F γ N ^ (6 * δ) ∧
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              ((r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) ∨
                (Int.gcd (nu γ n + j) r : ℝ) < (r : ℝ) / 24) →
              c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                  A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section count.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Finset
open LeanLab.ExceptionalSet.Supply465
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE Lemma4)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)

/-- The statement of the lab lemma `adjacent_count_from_inputs` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: P0082 pages362 to364, Lemma7. The pointwise character cases, the
divisor mean and the large gcd count control each adjacent shift. CONDITIONAL. -/
abbrev adjacent_count_from_inputs_statement : Prop :=
    ∀ (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2),
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c₀ B : ℝ, 0 < c₀ ∧ 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ j : ℤ, (j = 0 ∨ j = 1) →
            ((((window γ N).filter (fun n => Even (nu γ n + j))).filter (fun n =>
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re <
                c₀ * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)))).card : ℝ) ≤
                  B * N * calE γ κ N ^ (-(1 / 12 : ℝ))

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


/- task527 installed section zero-gap.txt -/
namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Real Filter Topology
open LeanLab.ExceptionalSet.U1539 (calE)

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a


namespace LeanLab.ExceptionalSet.UpJ200.Decomp527a
open Finset

end LeanLab.ExceptionalSet.UpJ200.Decomp527a
