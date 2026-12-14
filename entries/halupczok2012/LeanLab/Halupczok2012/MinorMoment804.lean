module

public import LeanLab.Halupczok2012.MinorGallagher804
public import LeanLab.Halupczok2012.MinorZeroWeight804
public import LeanLab.Halupczok2012.MinorZeros804

/-!
Perelli and Pintz 1993 page 48 displays 23 through 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorMoment

open Finset MeasureTheory
open scoped Classical
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Split398aMajor (log_rpow_le_eventually)
open LeanLab.Halupczok2012.Task804MinorZeros (pp1993_zero_window)
open LeanLab.Halupczok2012.Task804MinorZeroWeight (uniform_zeroWeight_bound)
open LeanLab.Halupczok2012.Task804MinorGallagher (pp1993_gallagher)
open LeanLab.Halupczok2012.Task804MinorWindows (pp1993_window_reduction)

set_option maxHeartbeats 1300000 in
/-- PP1993 page 48 displays 23 through 26. The good character moment follows
from the weighted right strip zero estimate. The low real part term and the
terminal strip have enough power saving to absorb their logarithmic factors.
CONDITIONAL ON the relative zero window and the density consequence in
display 26 expressed with the uniform smooth right strip weight. -/
theorem character_moment_of_relative_window (hZ : StmtB13)
    (hW : ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
            (Y ^ (2 * ρ.re - 1) / (1 + (((q : ℝ) * Qs Y ε) * ρ.im / Y) ^ 2))) ≤
        K * Y * Real.log N ^ (-(2 * A + 10))) :
    ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ K N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Qs Y ε →
      (q : ℝ) / q.totient *
        (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
          ∫ η in Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε)),
            ‖W2 Y χ η‖ ^ 2) ≤ K * Y * Real.log N ^ (-(2 * A + 3)) := by
  intro ε A hε hε' hA
  obtain ⟨Cg, hCg, hg⟩ := pp1993_gallagher
  obtain ⟨Cw, hCw, hw⟩ := pp1993_window_reduction
  obtain ⟨Cz, hCz, hZ⟩ := hZ
  obtain ⟨Nz, hz⟩ := hZ ε A hε hA
  obtain ⟨Ce, Ne, he⟩ := leaf_B11 ε A hε hε' hA
  obtain ⟨K, Nw, hWeight⟩ := hW ε A hε hε' hA
  let δ := (1 - 3 * ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N₁, h1⟩ := Filter.eventually_atTop.mp
    (log_rpow_le_eventually (2 * A + 10) (by norm_num : (0 : ℝ) < 7 / 72)
      (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨N₂, h2⟩ := Filter.eventually_atTop.mp
    (log_rpow_le_eventually (2 * A + 5) (show 0 < 7 / 12 * δ by positivity) one_pos)
  obtain ⟨N₃, h3⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).eventually_ge_atTop 4096)
  refine ⟨Cg * (Cw * Cz * (17 * |K| + 2) + Cw + |Ce|),
    max (max (max Nz Ne) Nw) (max (max N₁ N₂) (max N₃ (Real.exp 1))), ?_⟩
  intro N Y hN hlow hYN q inst hqQ
  have hNwall := (le_max_left _ _).trans hN
  have hNz := (le_max_left Nz Ne).trans ((le_max_left _ _).trans hNwall)
  have hNe := (le_max_right Nz Ne).trans ((le_max_left _ _).trans hNwall)
  have hNw := (le_max_right _ _).trans hNwall
  have hNnum := (le_max_right _ _).trans hN
  have hN1 := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hNnum)
  have hN2 := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hNnum)
  have hN3 := (le_max_left N₃ (Real.exp 1)).trans ((le_max_right _ _).trans hNnum)
  have hExp := (le_max_right N₃ (Real.exp 1)).trans ((le_max_right _ _).trans hNnum)
  let L := Real.log N
  let Q := Qs Y ε
  let h := (q : ℝ) * Q
  let E := Y * L ^ (-(2 * A + 3))
  have hNp : 0 < N := (Real.exp_pos 1).trans_le hExp
  have hNge : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hExp
  have hLp : 0 < L := by linarith
  have hYlow : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hNge (by linarith)).trans hlow
  have hYlarge := (h3 N hN3).trans hYlow
  have hY1 : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hLY : Real.log Y ≤ L := Real.log_le_log hYp hYN
  have hLY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hQ : Q = Y ^ (1 / 6 + ε / 2) / 2 := by
    dsimp [Q, Qs]
    rw [Split398aMinor.Hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hYp.le]
    congr 2
    ring
  have hQlow : Y ^ (1 / 6 : ℝ) / 2 ≤ Q := by
    rw [hQ]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) (by norm_num)
  have hQ2 : 2 ≤ Q := by
    have hx := Real.rpow_le_rpow (by norm_num) hYlarge (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have hx' : (4096 : ℝ) ^ (1 / 6 : ℝ) = 4 := by
      rw [show (4096 : ℝ) = (4 : ℝ) ^ (6 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hx'] at hx
    linarith
  have hh2 : 2 ≤ h := by
    dsimp [h]
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith) (show 0 ≤ Q by linarith)]
  have hhp : 0 < h := by linarith
  have hLow : L ^ (2 * A + 10) ≤ Q := by
    have ht : N ^ (7 / 72 : ℝ) ≤ Y ^ (1 / 6 : ℝ) := by
      rw [show (7 / 72 : ℝ) = 7 / 12 * (1 / 6) by norm_num, Real.rpow_mul hNp.le]
      exact Real.rpow_le_rpow (by positivity) hYlow (by norm_num)
    exact (h1 N hN1).trans ((by linarith : 1 / 2 * N ^ (7 / 72 : ℝ) ≤
      Y ^ (1 / 6 : ℝ) / 2).trans hQlow)
  have hEdge1 : (q : ℝ) * h ≤ Q ^ 3 := by
    have hq2 : (q : ℝ) * q ≤ Q * Q := mul_le_mul hqQ hqQ (by linarith) (by linarith)
    dsimp [h]
    nlinarith [mul_le_mul_of_nonneg_right hq2 (show 0 ≤ Q by linarith)]
  have hEdge2 : Q ^ 3 ≤ Y / Y ^ δ := by
    rw [hQ, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le]
    have hh : (1 / 6 + ε / 2) * (3 : ℝ) = 1 - δ := by dsimp [δ]; ring
    push_cast
    rw [hh, Real.rpow_sub hYp, Real.rpow_one]
    have hy0 : 0 ≤ Y / Y ^ δ := by positivity
    norm_num
    linarith
  have hEdge3 : L ^ (2 * A + 5) ≤ Y ^ δ := by
    have hh := h2 N hN2
    rw [one_mul, Real.rpow_mul hNp.le] at hh
    exact hh.trans (Real.rpow_le_rpow (by positivity) hYlow hδ.le)
  have hLowFinal : (q : ℝ) * (L ^ 7 * Y * (h + 1) / h ^ 2) ≤ 2 * E := by
    have hL7 : L ^ 7 * L ^ (2 * A + 3) = L ^ (2 * A + 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      push_cast
      congr 1
      ring
    have hc : L ^ 7 * (h + 1) ≤ 2 * h * Q * L ^ (-(2 * A + 3)) := by
      rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ = (h + 1) * L ^ (2 * A + 10) := by rw [← hL7]; ring
        _ ≤ (2 * h) * Q := mul_le_mul (by linarith) hLow (by positivity) (by linarith)
    calc
      _ = (Y / (h * Q)) * (L ^ 7 * (h + 1)) := by
        have hQp : 0 < Q := by linarith
        dsimp [h]
        field_simp <;> ring
      _ ≤ (Y / (h * Q)) * (2 * h * Q * L ^ (-(2 * A + 3))) :=
        mul_le_mul_of_nonneg_left hc (by positivity [show 0 < Q by linarith])
      _ = 2 * E := by
        have hQp : 0 < Q := by linarith
        dsimp [E]
        field_simp <;> ring
  have hEdgeFinal : (q : ℝ) * (h * L ^ 2) ≤ E := by
    have hL2 : L ^ 2 * L ^ (2 * A + 3) = L ^ (2 * A + 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
      push_cast
      congr 1
      ring
    dsimp [E]
    rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = ((q : ℝ) * h) * L ^ (2 * A + 5) := by rw [← hL2]; ring
      _ ≤ (Y / Y ^ δ) * Y ^ δ :=
        mul_le_mul (hEdge1.trans hEdge2) hEdge3 (by positivity) (by positivity)
      _ = Y := div_mul_cancel₀ _ (by positivity)
  let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
  let F (χ : DirichletCharacter ℂ q) := ∑ᶠ ρ ∈ zeroSet χ (1 / 2) Y,
    (analyticOrderNatAt χ.LFunction ρ : ℝ) * (Y ^ (2 * ρ.re - 1) / (1 + (h * ρ.im / Y) ^ 2))
  let Near (χ : DirichletCharacter ℂ q) := 1 / h ^ 2 *
    ∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2
  let W := (q : ℝ) / q.totient
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hF0 (χ : DirichletCharacter ℂ q) : 0 ≤ F χ := by
    dsimp [F]
    exact finsum_nonneg fun ρ => finsum_nonneg fun _ => by positivity
  have hCcard : W * G.card ≤ q := by
    have hc := card_le_univ G
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hc
    calc
      _ ≤ W * q.totient := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hW0
      _ = _ := by dsimp [W]; field_simp
  have hNear : W * ∑ χ ∈ G, Near χ ≤ |Ce| * E := by
    have hh := he N Y hNe hlow hYN q hqQ
    change W * (∑ χ : DirichletCharacter ℂ q, Near χ) ≤ Ce * Y * L ^ (-(2 * A + 3)) at hh
    have hgU : (∑ χ ∈ G, Near χ) ≤ ∑ χ : DirichletCharacter ℂ q, Near χ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun χ _ _ => by
        dsimp [Near]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hgU hW0).trans
      ((by simpa only [E, mul_assoc] using hh : _ ≤ Ce * E).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hE))
  have hSumF : W * ∑ χ ∈ G, F χ ≤ |K| * Y * L ^ (-(2 * A + 10)) := by
    have hh := hWeight N Y hNw hlow hYN q hqQ
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hYp.le) (by positivity))
  let V (χ : DirichletCharacter ℂ q) := Cz * L ^ 6 * (17 * h ^ 2 * F χ + Y * (h + 1))
  have hV0 (χ : DirichletCharacter ℂ q) : 0 ≤ V χ := by dsimp [V]; positivity [hF0 χ]
  have hLong (χ : DirichletCharacter ℂ q) (hχ : χ ∈ G) :
      (1 / h ^ 2) * (∫ x in Set.Icc (100 * h) Y, ‖winSum Y χ x (h / 2)‖ ^ 2) ≤
        Cw * Cz * (L ^ 7 * (17 * F χ + Y * (h + 1) / h ^ 2)) + Cw * (h * L ^ 2) := by
    by_cases hy : 100 * h ≤ Y
    · have hwindow := hw Y h (V χ) q χ hh2 hy (hV0 χ) (by
        intro M θ hM hMY hlo hhi
        have hMp : 0 < M := by linarith
        have hθ : 0 ≤ θ := (by positivity : 0 ≤ h / (64 * M)).trans hlo
        have hθM := (le_div_iff₀ hMp).mp hhi
        have hvo := uniform_zeroWeight_bound χ hMp (show M ≤ Y by linarith) hhp hθ hθM
        change M / h ^ 2 * zeroWeight χ M θ Y ≤ 17 * F χ at hvo
        have hvo' : M * zeroWeight χ M θ Y ≤ 17 * h ^ 2 * F χ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < h ^ 2)] at hvo
          nlinarith only [hvo]
        have hx := hz N Y hNz hlow hYN q χ hqQ (mem_filter.mp hχ).2 M θ hM hMY hlo hhi
        refine hx.trans ?_
        dsimp [V]
        calc
          _ = Cz * L ^ 6 * (M * zeroWeight χ M θ Y + M * (h + 1)) := by dsimp [L, h, Q]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add hvo' (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
            (by positivity))
      calc
        _ ≤ (1 / h ^ 2) * (Cw * Real.log Y * V χ + Cw * h ^ 3 * Real.log Y ^ 2) :=
          mul_le_mul_of_nonneg_left hwindow (by positivity)
        _ ≤ (1 / h ^ 2) * (Cw * L * V χ + Cw * h ^ 3 * L ^ 2) := by gcongr <;> exact hV0 χ
        _ = _ := by dsimp [V]; field_simp
    · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hy), setIntegral_empty, mul_zero]
      positivity [hF0 χ]
  have hpoint (χ : DirichletCharacter ℂ q) (hχ : χ ∈ G) :
      (∫ η in Set.Icc (-(1 / h)) (1 / h), ‖W2 Y χ η‖ ^ 2) ≤
        Cg * (Cw * Cz * (L ^ 7 * (17 * F χ + Y * (h + 1) / h ^ 2)) +
          Cw * (h * L ^ 2) + Near χ) := by
    have hg' := hg Y h q χ hY1 hh2
    refine hg'.trans ?_
    dsimp [Near]
    have hn := hLong χ hχ
    calc
      _ = Cg * ((1 / h ^ 2) * (∫ x in Set.Icc (100 * h) Y, ‖winSum Y χ x (h / 2)‖ ^ 2) +
          (1 / h ^ 2) * (∫ x in Set.Icc (-(h / 2)) (100 * h), ‖winSum Y χ x (h / 2)‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) hCg.le
  have hSum : W * (∑ χ ∈ G, ∫ η in Set.Icc (-(1 / h)) (1 / h), ‖W2 Y χ η‖ ^ 2) ≤
      Cg * (Cw * Cz * ((17 * L ^ 7) * (W * ∑ χ ∈ G, F χ) +
        (W * G.card) * (L ^ 7 * Y * (h + 1) / h ^ 2)) +
        Cw * ((W * G.card) * (h * L ^ 2)) + W * ∑ χ ∈ G, Near χ) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hpoint) hW0).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hFdec : (17 * L ^ 7) * (W * ∑ χ ∈ G, F χ) ≤ 17 * |K| * E := by
    refine (mul_le_mul_of_nonneg_left hSumF (by positivity)).trans_eq ?_
    dsimp [E]
    rw [← Real.rpow_natCast, show (-(2 * A + 3) : ℝ) = (7 : ℕ) + -(2 * A + 10) by push_cast; ring,
      Real.rpow_add hLp]
    ring
  have hLow' := (mul_le_mul_of_nonneg_right hCcard
    (show 0 ≤ L ^ 7 * Y * (h + 1) / h ^ 2 by positivity)).trans hLowFinal
  have hEdge' := (mul_le_mul_of_nonneg_right hCcard
    (show 0 ≤ h * L ^ 2 by positivity)).trans hEdgeFinal
  refine hSum.trans ?_
  calc
    _ ≤ Cg * (Cw * Cz * (17 * |K| * E + 2 * E) + Cw * E + |Ce| * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add hFdec hLow') (by positivity))
        (mul_le_mul_of_nonneg_left hEdge' hCw.le)) hNear) hCg.le
    _ = _ := by dsimp [E, L]; ring

/-- PP1993 page 48 displays 22 through 26. Apply the relative zero window
result to the explicit formula. CONDITIONAL ON the printed explicit formula
and the density consequence for the common right strip weight. -/
theorem character_moment_of_zero_weights (hEF : ExplicitFormulaHyp) :
    type_of% (character_moment_of_relative_window (pp1993_zero_window hEF)) :=
  character_moment_of_relative_window (pp1993_zero_window hEF)

end LeanLab.Halupczok2012.Task804MinorMoment
