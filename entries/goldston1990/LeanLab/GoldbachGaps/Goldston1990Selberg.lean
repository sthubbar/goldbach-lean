module

public import Mathlib
public import LeanLab.GoldbachGaps.Goldston1990Main

/-!
# `J(N, h)` as a finite sum

For naturals `N ≥ 1` and `h`, `J(N, h) = Σ_{1 ≤ m < N} (θ(m + h) - θ(m) - h)²`, since `θ` is
constant on `[m, m + 1)`.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Goldston1990
open Real Chebyshev Finset Filter MeasureTheory

/-- Interval integrals over adjacent unit intervals add up. -/
lemma sum_unit_intervals (f : ℝ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hf : ∀ m, a ≤ m → m < b → IntervalIntegrable f volume (m : ℝ) (m + 1)) :
    ∑ m ∈ Finset.Ico a b, ∫ x in (m : ℝ)..(m + 1), f x = ∫ x in (a : ℝ)..b, f x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih (fun m h1 h2 => hf m h1 (by omega))]
    have h1 : IntervalIntegrable f volume (a : ℝ) n := by
      have := fun m (h1 : a ≤ m) (h2 : m < n) => hf m h1 (by omega)
      clear ih
      induction n, hn using Nat.le_induction with
      | base => exact IntervalIntegrable.refl
      | succ k hk ih2 =>
        have e := (ih2 (fun m h1 h2 => hf m h1 (by omega)) (fun m h1 h2 => this m h1 (by omega))).trans
          (this k hk (by omega))
        push_cast; exact e
    push_cast
    exact intervalIntegral.integral_add_adjacent_intervals h1 (hf n hn (by omega))

/-- `θ` is constant on `[m, m + 1)`, so the window error is. -/
lemma theta_window_const {m h : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (m : ℝ) (m + 1)) :
    θ (x + h) - θ x - h = θ ((m : ℝ) + h) - θ m - h := by
  obtain ⟨h1, h2⟩ := hx
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg m) h1
  have f1 : ⌊x⌋₊ = m := (Nat.floor_eq_iff hx0).mpr ⟨h1, h2⟩
  have f2 : ⌊x + h⌋₊ = m + h := by
    rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  rw [theta_eq_theta_coe_floor x, theta_eq_theta_coe_floor (x + h), f1, f2]
  push_cast; ring

/-- **`J(N, h)` as a sum.** -/
theorem jg_eq_sum {N h : ℕ} (hN : 1 ≤ N) :
    Jg N h = ∑ m ∈ Ico 1 N, (θ ((m : ℝ) + h) - θ m - h) ^ 2 := by
  set f := fun x : ℝ => (θ (x + h) - θ x - h) ^ 2 with hf
  have hpiece : ∀ m : ℕ, ∫ x in (m : ℝ)..(m + 1), f x = (θ ((m : ℝ) + h) - θ m - h) ^ 2 := by
    intro m
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (θ ((m : ℝ) + h) - θ m - h) ^ 2)
        (fun x hx => by simp only [hf]; rw [theta_window_const ⟨hx.1.le, hx.2⟩]),
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hii : ∀ m, 1 ≤ m → m < N → IntervalIntegrable f volume (m : ℝ) (m + 1) := by
    intro m _ _
    have hc : IntegrableOn (fun _ : ℝ => (θ ((m : ℝ) + h) - θ m - h) ^ 2) (Set.Ioo (m : ℝ) (m + 1)) :=
      integrableOn_const (by simp)
    have hIoo : IntegrableOn f (Set.Ioo (m : ℝ) (m + 1)) :=
      hc.congr_fun (fun x hx => by
        simp only [hf]; rw [theta_window_const ⟨hx.1.le, hx.2⟩]) measurableSet_Ioo
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr hIoo
  have h := sum_unit_intervals f hN hii
  unfold Jg
  push_cast at h ⊢
  rw [← h]
  exact sum_congr rfl fun m _ => hpiece m

end LeanLab.GoldbachGaps.Goldston1990
