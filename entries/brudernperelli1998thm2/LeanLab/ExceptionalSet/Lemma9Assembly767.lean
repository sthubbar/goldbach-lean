module

public import LeanLab.ExceptionalSet.SPLIT_lemma9_truncated_even_phase
public import LeanLab.ExceptionalSet.SPLIT_lemma9_shift_minor_arc

/-!
P0082 page 368 Lemma 9 and page 370 displays 40 and 41.
The finite parity approximation supplies the cutoff bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Task767

open Filter Finset U1539
open BrudernPerelli1998 (F)

/-- P0082 page 368 Lemma 9 from Theorem 2. The proof uses the finite parity
detector at a cutoff below the printed height limit.
CONDITIONAL ON P0082 Theorem 2 on page 354. -/
theorem lemma9_of_theorem2 (hT : Theorem2) : Lemma9 := by
  obtain ⟨C, hC, hdet⟩ := lemma9_truncated_even_phase
  intro γ hγ1 hγ2
  refine ⟨(γ - 1) / 8, by linarith, fun δ hδ hδγ => ?_⟩
  obtain ⟨κ, hκ, hcancel⟩ := lemma9_shift_minor_arc hT γ δ hγ1 hγ2 hδ hδγ
  refine ⟨κ, hκ, Filter.eventually_atTop.mp ?_⟩
  let p := 3 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hγp : 0 < γ - p := by dsimp [p]; linarith
  let A : ℝ := max 2 (8 * C)
  have hA0 : 0 < A := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hcancel,
    (log_power_tendsto p hp).eventually_ge_atTop (Real.log A / (κ / 6)),
    (log_power_tendsto (γ - p) hγp).eventually_ge_atTop (κ / δ)]
    with N hN hsmall hlarge hratio
  intro α hα hPhie
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hX : 1 < F γ N := Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hlog γ)
  have hXδ : 1 ≤ F γ N ^ δ :=
    Real.one_le_rpow hX.le hδ.le
  have hradius : F γ N ^ (δ - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hX (by linarith)
  let u := κ * Real.log (N : ℝ) ^ p
  have hu : 0 ≤ u := mul_nonneg hκ.le (Real.rpow_nonneg hlog.le _)
  have hlogA : Real.log A ≤ u / 6 := by
    have h := (div_le_iff₀ (by positivity : 0 < κ / 6)).mp hlarge
    dsimp [u]
    linarith
  have hcut : A ≤ Real.exp (u / 6) := by
    rw [← Real.exp_log hA0]
    exact Real.exp_le_exp.mpr hlogA
  let H : ℕ := ⌈Real.exp (u / 2)⌉₊
  have he1 : 1 ≤ Real.exp (u / 2) := Real.one_le_exp (by linarith)
  have heH : Real.exp (u / 2) ≤ (H : ℝ) := Nat.le_ceil _
  have hH1 : 1 ≤ H := by exact_mod_cast he1.trans heH
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hHle : (H : ℝ) ≤ 2 * Real.exp (u / 2) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos (u / 2)).le
    change (H : ℝ) < Real.exp (u / 2) + 1 at h
    linarith
  have hHheight : (H : ℝ) ≤ calE γ κ N ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ 2 * Real.exp (u / 2) := hHle
      _ ≤ Real.exp (u / 6) * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hcut) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, calE, ← Real.exp_mul]
        congr 1
        dsimp [u, p]
        ring
  have hHfreq : (H : ℝ) ≤ F γ N ^ δ := by
    refine hHheight.trans ?_
    simp only [calE, F, ← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have hpow : 0 ≤ Real.log (N : ℝ) ^ p := Real.rpow_nonneg hlog.le _
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hratio) hpow
    rw [mul_right_comm, ← Real.rpow_add hlog, show γ - p + p = γ by ring] at h
    change u * (2 / 3 : ℝ) ≤ _
    nlinarith
  have hexp_inv : 1 / calE γ κ N = Real.exp (-u) := by
    change 1 / Real.exp u = Real.exp (-u)
    rw [Real.exp_neg, one_div]
  by_contra hnone
  let s := Ioc (N / 2) N
  have hsN : (s.card : ℝ) ≤ N := by simp [s, Nat.card_Ioc]
  let U := (N : ℝ) * Real.exp (-u)
  have hnorm (β : ℝ) (hlo : F γ N ^ (δ - 1) < |β|)
      (hhi : |β| ≤ 2 * F γ N ^ δ) :
      ‖∑ n ∈ s, eC (β * F γ n)‖ ≤ U := by
    calc
      _ ≤ N / calE γ κ N := hsmall β hlo hhi
      _ = U := by rw [div_eq_mul_one_div, hexp_inv]
  have hsh : ∀ h ∈ Icc (-(H : ℤ)) H, ‖∑ n ∈ s, eC ((α - h / 2) * F γ n)‖ ≤ U := by
    intro h hh
    have hm : |(h : ℝ)| ≤ H := by exact_mod_cast (abs_le.mpr (mem_Icc.mp hh))
    have hlo : F γ N ^ (δ - 1) < |α - (h : ℝ) / 2| :=
      lt_of_not_ge (fun hnear => hnone ⟨h, hm.trans hHheight, hnear⟩)
    apply hnorm _ hlo
    calc
      _ ≤ |α| + |(h : ℝ) / 2| := abs_sub _ _
      _ ≤ _ := by rw [abs_div, abs_two]; linarith [hm.trans hHfreq]
  have hint : ∀ k ∈ Icc (1 : ℕ) H, ‖∑ n ∈ s, eC (k * F γ n)‖ ≤ U := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hkH : (k : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hk).2
    apply hnorm
    · simpa using hradius.trans_le hk1
    · rw [abs_of_nonneg (Nat.cast_nonneg k)]
      linarith [hkH.trans hHfreq]
  have hbound := hdet s (fun n => F γ n) H hH1 α U hsh hint
  change ‖Phie γ N α‖ ≤ C * ((s.card : ℝ) / H + (3 * (H : ℝ) + 1) * U) at hbound
  let m := Real.exp (-u / 2)
  have hm0 : 0 < m := Real.exp_pos _
  have hm : m * Real.exp (u / 2) = 1 := by
    dsimp only [m]
    rw [← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
  have hU : U = (N : ℝ) * (m * m) := by
    dsimp only [U, m]
    rw [← Real.exp_add, show -u / 2 + -u / 2 = -u by ring]
  have hfirst : (s.card : ℝ) / H ≤ (N : ℝ) * m := by
    apply (div_le_iff₀ hH0).mpr
    calc
      _ ≤ (N : ℝ) := hsN
      _ = (N : ℝ) * m * Real.exp (u / 2) := by rw [mul_assoc, hm, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left heH (by positivity)
  have hsecond : (3 * (H : ℝ) + 1) * U ≤ 7 * N * m := by
    calc
      _ ≤ (7 * Real.exp (u / 2)) * U :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 7 * N * m * (m * Real.exp (u / 2)) := by rw [hU]; ring
      _ = _ := by rw [hm, mul_one]
  apply (not_le_of_gt hPhie)
  calc
    _ ≤ C * ((s.card : ℝ) / H + (3 * (H : ℝ) + 1) * U) := hbound
    _ ≤ (8 * C) * ((N : ℝ) * m) := by
      calc
        _ ≤ C * ((N : ℝ) * m + 7 * N * m) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le
        _ = _ := by ring
    _ ≤ Real.exp (u / 6) * ((N : ℝ) * m) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hcut) (by positivity)
    _ = _ := by
      rw [mul_comm (Real.exp (u / 6)), mul_assoc, show m = Real.exp (-u / 2) from rfl,
        ← Real.exp_add, calE, ← Real.exp_mul]
      congr 2
      dsimp [u, p]
      ring

end LeanLab.ExceptionalSet.Task767
