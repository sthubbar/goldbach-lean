module

public import Mathlib
public import LeanLab.PNTPort.BV.Characters
public import LeanLab.PNTPort.Gallagher.Basic

/-!
Perelli 1996, page 485, equation 25.
Discrete Gallagher windows and the continuous short interval integral.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Perelli1996.CharacterSampling784

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz 1993, pages 47 and 48, equations 21 and 24.
An integer length window with a real endpoint is constant on each unit cell. -/
theorem window_eq_on_unit_cell (f : ℕ → ℂ) (M L m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
    LeanLab.PNTPort.Gallagher.win f M L m =
      ∑ n ∈ (range M).filter (fun n : ℕ => x - (L : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ x), f n := by
  have hle (j : ℕ) : (j : ℝ) ≤ x ↔ j ≤ m := by
    constructor
    · intro hj
      have hjm : j < m + 1 := by exact_mod_cast hj.trans_lt hx.2
      omega
    · intro hj
      exact (by exact_mod_cast hj : (j : ℝ) ≤ m).trans hx.1
  have hlt (j : ℕ) : x < (j : ℝ) ↔ m < j := by
    rw [lt_iff_not_ge, hle, not_le]
  unfold LeanLab.PNTPort.Gallagher.win
  congr 1
  ext n
  rw [mem_filter, mem_filter, sub_lt_iff_lt_add, ← Nat.cast_add, hlt, hle]
  exact and_congr_right fun _ => and_comm

example :
    LeanLab.PNTPort.Gallagher.win (fun _ => (1 : ℂ)) 2 1 0 =
      ∑ _n ∈ (range 2).filter (fun n : ℕ => (1 / 2 : ℝ) - 1 < (n : ℝ) ∧ (n : ℝ) ≤ 1 / 2), (1 : ℂ) :=
  by
    simpa using window_eq_on_unit_cell (fun _ => (1 : ℂ)) 2 1 0
      (x := 1 / 2) (by norm_num)


/-- Perelli and Pintz 1993, pages 47 and 48, equations 21 and 24.
The sum of squared discrete windows equals the continuous variance
over the corresponding union of unit cells. The same identity covers
windows at the clipped ends of the coefficient support. -/
theorem sum_window_sq_eq_integral (f : ℕ → ℂ) (M L a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Ico a b, ‖LeanLab.PNTPort.Gallagher.win f M L m‖ ^ 2) =
      ∫ x in (a : ℝ)..(b : ℝ),
        ‖∑ n ∈ (range M).filter (fun n : ℕ => x - (L : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ x), f n‖ ^ 2 := by
  let g := fun x : ℝ =>
    ‖∑ n ∈ (range M).filter (fun n : ℕ => x - (L : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ x), f n‖ ^ 2
  have hle (m : ℕ) : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have hcell (m : ℕ) : (Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ)).EqOn
      (fun _ => ‖LeanLab.PNTPort.Gallagher.win f M L m‖ ^ 2) g := by
    intro x hx
    exact congrArg (fun v : ℂ => ‖v‖ ^ 2)
      (window_eq_on_unit_cell f M L m ⟨hx.1.le, hx.2⟩)
  have hint (m : ℕ) : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    apply intervalIntegrable_const.congr_uIoo
    simpa only [Set.uIoo_of_le (hle m)] using hcell m
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := g) (a := fun m : ℕ => (m : ℝ)) hab (fun m _ => hint m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← intervalIntegral.integral_congr_Ioo_of_le (hle m) (hcell m),
    intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

example :
    (∑ m ∈ Ico 0 2, ‖LeanLab.PNTPort.Gallagher.win (fun _ => (1 : ℂ)) 2 1 m‖ ^ 2) =
      ∫ x in (0 : ℝ)..2,
        ‖∑ _n ∈ (range 2).filter (fun n : ℕ => x - 1 < (n : ℝ) ∧ (n : ℝ) ≤ x), (1 : ℂ)‖ ^ 2 := by
  simpa using sum_window_sq_eq_integral (fun _ => (1 : ℂ)) 2 1 0 2 (by decide)



/-- Perelli and Pintz 1993 page 48 equations 21 and 22.
On the interior, a centered finite window with integer length is exactly
the difference of the two twisted Chebyshev values minus its center. -/
theorem centered_window_eq_psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℂ)
    (M L : ℕ) {x : ℝ} (hL : (L : ℝ) ≤ x) (hxM : x < M) :
    (∑ n ∈ (range M).filter (fun n : ℕ => x - (L : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ x),
      ((Λ n : ℂ) * χ (n : ZMod q) - δ)) =
      LeanLab.PNTPort.BV.psiChi x χ - LeanLab.PNTPort.BV.psiChi (x - L) χ - δ * (L : ℂ) := by
  let a := ⌊x - (L : ℝ)⌋₊
  let b := ⌊x⌋₊
  have ha : 0 ≤ x - (L : ℝ) := sub_nonneg.mpr hL
  have hx : 0 ≤ x := (Nat.cast_nonneg L).trans hL
  have hb : b = a + L := by
    dsimp only [a, b]
    conv_lhs => rw [show x = (x - (L : ℝ)) + (L : ℝ) by ring]
    rw [Nat.floor_add_natCast ha]
  have hM : b < M := by
    exact (Nat.floor_lt hx).2 hxM
  have hs : (range M).filter (fun n : ℕ => x - (L : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ x) =
      Ico (a + 1) (b + 1) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico]
    have hlo : x - (L : ℝ) < (n : ℝ) ↔ a < n := by
      rw [lt_iff_not_ge, ← Nat.le_floor_iff ha, not_le]
    rw [hlo, ← Nat.le_floor_iff hx]
    change n < M ∧ a < n ∧ n ≤ b ↔ a + 1 ≤ n ∧ n < b + 1
    omega
  have hset : Ico (a + 1) (b + 1) = Icc 1 b \ Icc 1 a := by
    ext n
    simp only [mem_Ico, mem_sdiff, mem_Icc]
    omega
  have hsub : Icc 1 a ⊆ Icc 1 b := by
    intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  rw [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
    show b + 1 - (a + 1) = L by omega, hset, Finset.sum_sdiff_eq_sub hsub]
  unfold LeanLab.PNTPort.BV.psiChi
  ring

example := centered_window_eq_psiChi (1 : DirichletCharacter ℂ 1) 1 3 1
  (x := 3 / 2) (by norm_num) (by norm_num)


/-- Perelli and Pintz 1993 page 48 equations 21 through 24.
Replace the discrete centered variance on a full interior block by
the continuous variance of the centered twisted Chebyshev difference. -/
theorem sum_centered_interior_sq_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℂ)
    (M L a b : ℕ) (hLa : L ≤ a) (hab : a ≤ b) (hbM : b ≤ M) :
    (∑ m ∈ Ico a b, ‖LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - δ) M L m‖ ^ 2) =
      ∫ x in (a : ℝ)..(b : ℝ),
        ‖LeanLab.PNTPort.BV.psiChi x χ - LeanLab.PNTPort.BV.psiChi (x - L) χ - δ * (L : ℂ)‖ ^ 2 := by
  rw [sum_window_sq_eq_integral _ M L a b hab]
  refine intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast hab) ?_
  intro x hx
  have hLa' : (L : ℝ) ≤ a := by exact_mod_cast hLa
  have hbM' : (b : ℝ) ≤ M := by exact_mod_cast hbM
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (centered_window_eq_psiChi χ δ M L (hLa'.trans hx.1.le) (hx.2.trans_le hbM'))

example := sum_centered_interior_sq_eq_integral (1 : DirichletCharacter ℂ 1) 1 3 1 1 3
  (by decide) (by decide) (by decide)



/-- Perelli and Pintz 1993 page 48 equations 22 to 25.
A continuous mean square and the mean square of its derivative control
integer samples of a differentiable zero increment. -/
theorem sum_sq_samples_le_integrals (f f' : ℝ → ℂ) (a b : ℕ) (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Set.Icc (a : ℝ) (b : ℝ))) :
    (∑ m ∈ Ico a b, ‖f (m : ℝ)‖ ^ 2) ≤
      2 * (∫ x in (a : ℝ)..(b : ℝ), ‖f x‖ ^ 2) +
      2 * ∫ x in (a : ℝ)..(b : ℝ), ‖f' x‖ ^ 2 := by
  have hf : ContinuousOn f (Set.Icc (a : ℝ) (b : ℝ)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  let s := fun m : ℕ => (m : ℝ)
  have hle (m : ℕ) : s m ≤ s (m + 1) := by
    dsimp [s]
    exact_mod_cast Nat.le_succ m
  have hseg (m : ℕ) (hm : m ∈ Ico a b) :
      Set.Icc (s m) (s (m + 1)) ⊆ Set.Icc (a : ℝ) (b : ℝ) := by
    have h := mem_Ico.mp hm
    dsimp [s]
    exact Set.Icc_subset_Icc (by exact_mod_cast h.1) (by exact_mod_cast Nat.succ_le_of_lt h.2)
  have hfi (m : ℕ) (hm : m ∈ Ico a b) :
      IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume (s m) (s (m + 1)) :=
    ((hf.mono (hseg m hm)).norm.pow 2).intervalIntegrable_of_Icc (hle m)
  have hgi (m : ℕ) (hm : m ∈ Ico a b) :
      IntervalIntegrable (fun x => ‖f' x‖ ^ 2) volume (s m) (s (m + 1)) :=
    ((hc.mono (hseg m hm)).norm.pow 2).intervalIntegrable_of_Icc (hle m)
  have hu (m : ℕ) (hm : m ∈ Ico a b) :
      ‖f (s m)‖ ^ 2 ≤ 2 * (∫ x in s m..s (m + 1), ‖f x‖ ^ 2) +
        2 * ∫ x in s m..s (m + 1), ‖f' x‖ ^ 2 := by
    let l := s m
    let r := s (m + 1)
    let g := fun x => ‖f' x‖
    let D := ∫ x in l..r, g x
    let V := ∫ x in l..r, g x ^ 2
    have hlr : l ≤ r := hle m
    have hlen : r - l = 1 := by dsimp [l, r, s]; push_cast; ring
    have hgc : ContinuousOn g (Set.Icc l r) := (hc.mono (hseg m hm)).norm
    have hgi' : IntervalIntegrable g volume l r := hgc.intervalIntegrable_of_Icc hlr
    have hV : D ^ 2 ≤ V := by
      have hsq := intervalIntegral.integral_nonneg (μ := volume) hlr
        (f := fun x => (g x - D) ^ 2) (fun x _ => sq_nonneg (g x - D))
      simp_rw [show ∀ x : ℝ, (g x - D) ^ 2 = g x ^ 2 - (2 * D) * g x + D ^ 2 by intro; ring] at hsq
      rw [intervalIntegral.integral_add ((hgi m hm).sub (hgi'.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hgi m hm) (hgi'.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hlen] at hsq
      change 0 ≤ V - (2 * D) * D + 1 * D ^ 2 at hsq
      nlinarith
    have hpoint (x : ℝ) (hx : x ∈ Set.Icc l r) : ‖f l‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * V := by
      have hseg' : Set.Icc l x ⊆ Set.Icc l r := Set.Icc_subset_Icc le_rfl hx.2
      have h' : IntervalIntegrable f' volume l x :=
        (hc.mono (hseg'.trans (hseg m hm))).intervalIntegrable_of_Icc hx.1
      have hFTC : (∫ t in l..x, f' t) = f x - f l := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · rw [Set.uIcc_of_le hx.1]
          exact fun t ht => hd t (hseg m hm (hseg' ht))
        · exact h'
      have hD : ‖f x - f l‖ ≤ D := by
        rw [← hFTC]
        refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
        exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Filter.Eventually.of_forall fun y => norm_nonneg (f' y)) hgi'
      have hn : ‖f l‖ ≤ ‖f x‖ + ‖f x - f l‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (f x) (f x - f l)
      have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans hV
      nlinarith [sq_nonneg (‖f x‖ - ‖f x - f l‖)]
    have hsum := intervalIntegral.integral_mono_on (μ := volume) hlr
      (f := fun _ => ‖f l‖ ^ 2) (g := fun x => 2 * ‖f x‖ ^ 2 + 2 * V)
      intervalIntegrable_const (((hfi m hm).const_mul _).add intervalIntegrable_const) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul,
      intervalIntegral.integral_add ((hfi m hm).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at hsum
    exact hsum
  refine (Finset.sum_le_sum hu).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a := s) hab (fun k hk => hfi k (by simpa using hk)),
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a := s) hab (fun k hk => hgi k (by simpa using hk))]

example := sum_sq_samples_le_integrals (fun _ => (1 : ℂ)) (fun _ => 0) 0 2
  (by decide) (fun x _ => hasDerivAt_const x (1 : ℂ)) continuousOn_const




/-- Perelli and Pintz 1993 page 48 equations 22 to 25.
Integer samples of a finite zero increment cost its continuous variance
plus the continuous squared sum of the differentiated zero terms. -/
theorem sampled_zero_increment_sq_le_integrals (Z : Finset ℂ) (c : ℂ → ℂ) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (h : ℝ) (hh : 0 ≤ h) (hZ : ∀ ρ ∈ Z, ρ ≠ 0) :
    (∑ m ∈ Ico a b, ‖∑ ρ ∈ Z, c ρ * ((((m : ℝ) + h : ℝ) : ℂ) ^ ρ - (m : ℂ) ^ ρ) / ρ‖ ^ 2) ≤
      2 * (∫ x in (a : ℝ)..(b : ℝ),
        ‖∑ ρ ∈ Z, c ρ * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ‖ ^ 2) +
      8 * ∫ x in (a : ℝ)..((b : ℝ) + h), ‖∑ ρ ∈ Z, c ρ * (x : ℂ) ^ (ρ - 1)‖ ^ 2 := by
  let F (x : ℝ) := ∑ ρ ∈ Z, c ρ * (x : ℂ) ^ ρ / ρ
  let D (x : ℝ) := ∑ ρ ∈ Z, c ρ * (x : ℂ) ^ (ρ - 1)
  let G (x : ℝ) := F (x + h) - F x
  let E (x : ℝ) := D (x + h) - D x
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt F (D x) x := by
    apply HasDerivAt.fun_sum
    intro ρ hρ
    convert ((hasDerivAt_ofReal_cpow_const hx.ne' (hZ ρ hρ)).const_mul (c ρ)).div_const ρ using 1
    field_simp [hZ ρ hρ]
  have hcD : ContinuousOn D (Set.Ioi (0 : ℝ)) := by
    apply continuousOn_finsetSum
    intro ρ _
    refine continuousOn_const.mul ?_
    intro x hx
    exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hcG (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) : HasDerivAt G (E x) x := by
    have hx0 := ha0.trans_le hx.1
    have hshift : HasDerivAt (fun t : ℝ => t + h) 1 x := (hasDerivAt_id x).add_const h
    have hs := (hD (x + h) (by linarith)).scomp x hshift
    have hs' : HasDerivAt (fun t : ℝ => F (t + h)) (D (x + h)) x := by
      rw [one_smul] at hs
      exact hs
    exact hs'.fun_sub (hD x hx0)
  have hcE : ContinuousOn E (Set.Icc (a : ℝ) (b : ℝ)) := by
    apply ContinuousOn.sub
    · exact hcD.comp (continuous_id.add continuous_const).continuousOn (fun x hx =>
        show 0 < x + h by linarith [hx.1])
    · exact hcD.mono (fun _ hx => ha0.trans_le hx.1)
  have hsample := sum_sq_samples_le_integrals G E a b hab hcG hcE
  have hcont : ContinuousOn (fun x => ‖D x‖ ^ 2) (Set.Icc (a : ℝ) ((b : ℝ) + h)) := by
    apply ContinuousOn.pow _ 2
    exact (hcD.mono (fun _ hx => ha0.trans_le hx.1)).norm
  have hcont₁ : ContinuousOn (fun x => ‖D x‖ ^ 2) (Set.Icc (a : ℝ) (b : ℝ)) :=
    hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have hcont₂ : ContinuousOn (fun x => ‖D (x + h)‖ ^ 2) (Set.Icc (a : ℝ) (b : ℝ)) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn (fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hwhole : IntervalIntegrable (fun x => ‖D x‖ ^ 2) volume (a : ℝ) ((b : ℝ) + h) :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  have h₁ := intervalIntegral.integral_mono_interval
    (f := fun x => ‖D x‖ ^ 2) le_rfl hab' (by linarith : (b : ℝ) ≤ (b : ℝ) + h)
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖D x‖) hwhole
  have h₂ : (∫ x in (a : ℝ)..(b : ℝ), ‖D (x + h)‖ ^ 2) ≤
      ∫ x in (a : ℝ)..((b : ℝ) + h), ‖D x‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun x => ‖D x‖ ^ 2)]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖D x‖) hwhole
  have hE : (∫ x in (a : ℝ)..(b : ℝ), ‖E x‖ ^ 2) ≤
      4 * ∫ x in (a : ℝ)..((b : ℝ) + h), ‖D x‖ ^ 2 := by
    have hint₁ := (hcont₁.intervalIntegrable_of_Icc (μ := volume) hab').const_mul 2
    have hint₂ := (hcont₂.intervalIntegrable_of_Icc (μ := volume) hab').const_mul 2
    have hupper := intervalIntegral.integral_mono_on (μ := volume) hab'
      (f := fun x => ‖E x‖ ^ 2) (g := fun x => 2 * ‖D (x + h)‖ ^ 2 + 2 * ‖D x‖ ^ 2)
      ((hcE.norm.pow 2).intervalIntegrable_of_Icc hab') (hint₂.add hint₁)
      (fun x _ => by
        have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (D (x + h)) (D x)) 2
        change ‖D (x + h) - D x‖ ^ 2 ≤ _
        nlinarith [sq_nonneg (‖D (x + h)‖ - ‖D x‖)])
    rw [intervalIntegral.integral_add hint₂ hint₁, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hupper
    linarith
  have hG (x : ℝ) :
      G x = ∑ ρ ∈ Z, c ρ * (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ := by
    simp only [G, F, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hr := hsample.trans (by linarith : 2 * (∫ x in (a : ℝ)..(b : ℝ), ‖G x‖ ^ 2) +
    2 * (∫ x in (a : ℝ)..(b : ℝ), ‖E x‖ ^ 2) ≤
      2 * (∫ x in (a : ℝ)..(b : ℝ), ‖G x‖ ^ 2) +
      8 * ∫ x in (a : ℝ)..((b : ℝ) + h), ‖D x‖ ^ 2)
  simpa only [hG, Complex.ofReal_natCast, D] using hr

example := sampled_zero_increment_sq_le_integrals ({1} : Finset ℂ) (fun _ => 1) 1 3
  (by decide) (by decide) 2 (by norm_num) (by simp)



/-- Perelli and Pintz 1993 page 48 equation 22. With the same finite zero
family at both endpoints, the centered Gallagher window has an error
bounded by the sum of the two explicit formula errors. -/
theorem window_error_le_of_endpoint_bounds {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℂ)
    (Z : Finset ℂ) (c : ℂ → ℂ) (a b M : ℕ) (hab : a ≤ b) (hbM : b < M) (Ea Eb : ℝ)
    (ha : ‖LeanLab.PNTPort.BV.psiChi (a : ℝ) χ - δ * (a : ℂ) +
      ∑ ρ ∈ Z, c ρ * (a : ℂ) ^ ρ / ρ‖ ≤ Ea)
    (hb : ‖LeanLab.PNTPort.BV.psiChi (b : ℝ) χ - δ * (b : ℂ) +
      ∑ ρ ∈ Z, c ρ * (b : ℂ) ^ ρ / ρ‖ ≤ Eb) :
    ‖LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - δ) M (b - a) b +
      ∑ ρ ∈ Z, c ρ * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ Ea + Eb := by
  let P (n : ℕ) := LeanLab.PNTPort.BV.psiChi (n : ℝ) χ - δ * (n : ℂ)
  let U (n : ℕ) := ∑ ρ ∈ Z, c ρ * (n : ℂ) ^ ρ / ρ
  have hwin : LeanLab.PNTPort.Gallagher.win (fun n => (Λ n : ℂ) * χ (n : ZMod q) - δ) M (b - a) b = P b - P a := by
    rw [window_eq_on_unit_cell _ _ _ _ (x := (b : ℝ)) (by simp),
      centered_window_eq_psiChi χ δ M (b - a) (by exact_mod_cast Nat.sub_le b a)
        (by exact_mod_cast hbM), Nat.cast_sub hab, sub_sub_cancel]
    dsimp only [P]
    push_cast [Nat.cast_sub hab]
    ring
  have hsum : (∑ ρ ∈ Z, c ρ * ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ) = U b - U a := by
    simp only [U, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hwin, hsum, show P b - P a + (U b - U a) = (P b + U b) - (P a + U a) by abel]
  exact (norm_sub_le (P b + U b) (P a + U a)).trans (by simpa [add_comm] using add_le_add hb ha)

example := window_error_le_of_endpoint_bounds (1 : DirichletCharacter ℂ 1) 0 ∅ (fun _ => 0)
  0 1 2 (by decide) (by decide) 0 0 (by simp [LeanLab.PNTPort.BV.psiChi])
  (by simp [LeanLab.PNTPort.BV.psiChi])

end LeanLab.Perelli1996.CharacterSampling784
