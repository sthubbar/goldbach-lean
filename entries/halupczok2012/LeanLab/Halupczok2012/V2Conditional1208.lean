module

public import LeanLab.Halupczok2012.Display4Proof398c
public import LeanLab.Halupczok2012.Split398aMinor
public import LeanLab.Halupczok2012.U1510Final
public import Mathlib.Analysis.Real.Sqrt

/-!
# Halupczok 2012 Theorem 1.2, v2 route, conditional on six hypotheses

In the lab this module also states `theorem2_v2`, a wiring with eleven named inputs. The
entry keeps only the parts that `Task804Route.theorem2_from_printed_inputs` in `Route804`
uses; that theorem needs six hypotheses, the project-formulated PPS1984Display5, motivated by
display 5 of PPS1984 page 531, then PPS1984 page 531 display 6, PP1993 page 45 display 6,
page 47 displays 16 to 18 and page 48 display 22.

Two route changes, both proved here:
* The minor arc energy is wired only for ε below 1/3, see the module doc of
  Split398aMinor, display 23. The consumer `theorem5_of_PP` of U1496PP uses PP1993Goldbach only
  at δ at most 1/24, so `piece_small` and `theorem5_small` are copies of `piece` and
  `theorem5_of_PP` with the hypothesis restricted to ε below 1/3; only the hypothesis type and
  one application line change.
* `pps_uniform_v2` is the proof of `Resplit398c.pps_uniform_of_display4` with display 4 from the
  proved `Resplit398c.display4_reduction_proved` and displays 5 and 6 as hypotheses.

AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.V2Conditional1208

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Decomp398a

-- Theorem 3 side, PPS1984 page 531 displays 4, 5 and 6

section PPS

open LeanLab.Halupczok2012.Resplit398c

/-- Copy of `Resplit398c.all_conductors` with the two HARD leaves of Resplit398c passed as
the hypotheses `hHI`, PPS1984 page 531 display 5, and `hPD`, PPS1984 page 531 display 6.
AI wrote this Lean code. Goldbach is open. -/
lemma all_conductors_v2
    (hHI :
        ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
          x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) →
          ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          Resplit398c.primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c))
    (hPD :
        ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ B : ℝ, 0 < B ∧ ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
          x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → x ^ (1 / 100 : ℝ) ≤ Q' →
          Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
          ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          Resplit398c.primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c))
    {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x y Q' : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' →
      Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
      ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
      (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
      primSum Q' h z ≤ K * y * Q' * Real.log x ^ (-A - c) := by
  obtain ⟨Cb, xb, hb⟩ := hHI A c ε hA hc hε
  obtain ⟨B, hB, Cc, xc, hcc⟩ := hPD A c ε hA hc hε
  refine ⟨B, hB, max (max Cb Cc) 0, max (max xb xc) 1, le_max_right _ _, ?_⟩
  intro x y Q' hx hy1 hy2 hQ1 hQ2 h z hh hz
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hy0 : 0 ≤ y := (Real.rpow_nonneg (by linarith) _).trans hy1
  have hw : 0 ≤ y * Q' * Real.log x ^ (-A - c) :=
    mul_nonneg (mul_nonneg hy0 (by linarith)) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have key : ∀ K : ℝ, K ≤ max (max Cb Cc) 0 →
      K * y * Q' * Real.log x ^ (-A - c) ≤ max (max Cb Cc) 0 * y * Q' * Real.log x ^ (-A - c) := by
    intro K hK
    have := mul_le_mul_of_nonneg_right hK hw
    simpa only [mul_assoc] using this
  rcases le_or_gt Q' (x ^ (1 / 100 : ℝ)) with hs | hl
  · exact (hb x y Q' ((le_max_left _ _).trans ((le_max_left _ _).trans hx)) hy1 hy2 hQ1 hs
      h z hh hz).trans (key Cb ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (hcc x y Q' ((le_max_right _ _).trans ((le_max_left _ _).trans hx)) hy1 hy2 hl.le hQ2
      h z hh hz).trans (key Cc ((le_max_right _ _).trans (le_max_left _ _)))

/-- `PPS1984Uniform` from the proved display 4, `Resplit398c.display4_reduction_proved`,
and the hypotheses `hHI` and `hPD`; the proof is that of `Resplit398c.pps_uniform_of_display4`.
AI wrote this Lean code. Goldbach is open. -/
theorem pps_uniform_v2
    (hHI :
        ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
          x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) →
          ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          Resplit398c.primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c))
    (hPD :
        ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ B : ℝ, 0 < B ∧ ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
          x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → x ^ (1 / 100 : ℝ) ≤ Q' →
          Q' ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
          ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
          (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
          Resplit398c.primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c)) :
    PPS1984Uniform := by
  intro A ε hA hε
  obtain ⟨c, hc, Ca, xa, ha⟩ := Resplit398c.display4_reduction_proved
  obtain ⟨B, hB, K, xk, hK0, hK⟩ := all_conductors_v2 hHI hPD hA hc hε
  obtain ⟨x1, hx1⟩ := eventually_log_rpow_le (3 - B + A) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨B, hB, max Ca 0 * K + max Ca 0, max (max xa xk) (max x1 3), ?_⟩
  intro x y Q hx hy1 hy2 hQ a h z hag hh hz
  have hxa : xa ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxk : xk ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx1' : x1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := one_le_log_of_three_le hx3
  have hLpos : 0 < Real.log x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hy1
  have hCa : 0 ≤ max Ca 0 := le_max_right _ _
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hRHS : 0 ≤ (max Ca 0 * K + max Ca 0) * y * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hCa hK0) hCa) hy0.le) hLA
  rcases lt_or_ge Q 1 with hQ1 | hQ1
  · have he : Icc 1 ⌊Q⌋₊ = ∅ := by
      rw [Finset.Icc_eq_empty_iff, not_le]
      have : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr hQ1
      omega
    rw [he, sum_empty]
    exact hRHS
  have hxh : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hLB : Real.log x ^ (-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hQx : Q ≤ x := by
    calc Q ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) := hQ
      _ ≤ y * 1 * 1 := by
          gcongr
      _ ≤ x := by linarith
  obtain ⟨Q', hQ'1, hQ'Q, h', z', hh', hz', hred⟩ :=
    ha x y Q hxa hy0 hy2 hQ1 hQx a h z hag hh hz
  have hprim := hK x y Q' hxk hy1 hy2 hQ'1 (hQ'Q.trans hQ) h' z' hh' hz'
  have hmain : Real.log x ^ c / Q' * primSum Q' h' z' ≤ K * y * Real.log x ^ (-A) := by
    have hQ'pos : 0 < Q' := by linarith
    have hLc : 0 ≤ Real.log x ^ c / Q' := div_nonneg (Real.rpow_nonneg hLpos.le _) hQ'pos.le
    calc Real.log x ^ c / Q' * primSum Q' h' z'
        ≤ Real.log x ^ c / Q' * (K * y * Q' * Real.log x ^ (-A - c)) :=
          mul_le_mul_of_nonneg_left hprim hLc
      _ = K * y * (Real.log x ^ c * Real.log x ^ (-A - c)) * (Q' / Q') := by ring
      _ = K * y * Real.log x ^ (-A) := by
          rw [← Real.rpow_add hLpos, div_self hQ'pos.ne']
          ring_nf
  have htail : Q * Real.log x ^ 3 ≤ y * Real.log x ^ (-A) := by
    have hD := hx1 x hx1'
    have hL3 : Real.log x ^ (3 : ℕ) = Real.log x ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
    have hxx : x ^ (-(1 / 2) : ℝ) * x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hsplit : Real.log x ^ (-B) * Real.log x ^ (3 : ℝ) =
        Real.log x ^ (3 - B + A) * Real.log x ^ (-A) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
    calc Q * Real.log x ^ 3
        ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) * Real.log x ^ 3 :=
          mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (3 - B + A) * Real.log x ^ (-A) := by
          rw [hL3, mul_assoc, hsplit]; ring
      _ ≤ y * x ^ (-(1 / 2) : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
          gcongr
      _ = y * Real.log x ^ (-A) := by rw [mul_assoc y, hxx, mul_one]
  have hred' : ∑ q ∈ Icc 1 ⌊Q⌋₊, ppsTerm (z q) (h q) q (a q) ≤
      max Ca 0 * (Real.log x ^ c / Q' * primSum Q' h' z') + max Ca 0 * Q * Real.log x ^ 3 := by
    rcases le_or_gt 0 Ca with hC | hC
    · rw [max_eq_left hC]; exact hred
    · rw [max_eq_right hC.le]
      have h1 : 0 ≤ Real.log x ^ c / Q' * primSum Q' h' z' :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg hLpos.le _) (by linarith)) (primSum_nonneg _ _ _)
      have h2 : 0 ≤ Q * Real.log x ^ 3 := by positivity
      nlinarith
  calc _ ≤ max Ca 0 * (Real.log x ^ c / Q' * primSum Q' h' z') + max Ca 0 * Q * Real.log x ^ 3 :=
        hred'
    _ ≤ max Ca 0 * (K * y * Real.log x ^ (-A)) + max Ca 0 * (y * Real.log x ^ (-A)) := by
        rw [mul_assoc (max Ca 0) Q]
        exact add_le_add (mul_le_mul_of_nonneg_left hmain hCa) (mul_le_mul_of_nonneg_left htail hCa)
    _ = (max Ca 0 * K + max Ca 0) * y * Real.log x ^ (-A) := by ring

end PPS

-- Theorem 5 side, PP1993 major arcs

-- Theorem 5 side, PP1993 minor arcs, for ε below 1/3

-- The PP1993 Goldbach input for ε below 1/3, and Theorem 5

/-- The proof of `Decomp398a.pp1993_goldbach`, from the two energies, for ε below 1/3.
AI wrote this Lean code. Goldbach is open. -/
theorem pp_small
    (hM :
        ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
          N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
          ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
            ‖arcCoeff N Y (2 * k) (majorArcs N Y ε A) -
              ((S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)‖ ^ 2 ≤
            C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A))
    (hm :
        ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
          N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
          ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
            ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2 ≤
            C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A)) :
  ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ, N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        (ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y) ^ 2 ≤
      C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A) := by
  intro ε A hε hε3 hA
  obtain ⟨CM, NM, hM⟩ := hM ε A hε hA
  obtain ⟨Cm, Nm, hm⟩ := hm ε A hε hε3 hA
  refine ⟨2 * (CM + Cm), max 1 (max NM Nm), ?_⟩
  intro N Y hN hlow hYN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hY0 : 0 ≤ Y := (Real.rpow_nonneg (by linarith : 0 ≤ N) _).trans hlow
  have hM' := hM N Y ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hlow hYN
  have hm' := hm N Y ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hlow hYN
  have hsplit : ∀ k : ℕ,
      (ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y) ^ 2 ≤
        2 * (‖arcCoeff N Y (2 * k) (majorArcs N Y ε A) -
          ((S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)‖ ^ 2 +
          ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2) := by
    intro k
    let u := arcCoeff N Y (2 * k) (majorArcs N Y ε A) -
      ((S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)
    let v := arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)
    have he : ((ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ) = u + v := by
      push_cast
      rw [Decomp398a.fourier_partition ε A N Y hN1 hY0 hYN]
      dsimp [u, v]
      push_cast
      ring
    have hn := norm_add_le u v
    have hsq := pow_le_pow_left₀ (norm_nonneg (u + v)) hn 2
    have hr : ‖((ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)‖ ^ 2 =
        (ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y) ^ 2 := by
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [he] at hr
    dsimp [u, v] at *
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  calc
    _ ≤ ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        2 * (‖arcCoeff N Y (2 * k) (majorArcs N Y ε A) -
          ((S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)‖ ^ 2 +
          ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2) :=
      sum_le_sum fun k _ => hsplit k
    _ = 2 * ((∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
        ‖arcCoeff N Y (2 * k) (majorArcs N Y ε A) -
          ((S (2 * k) * ppM (2 * k) N Y : ℝ) : ℂ)‖ ^ 2) +
        ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
          ‖arcCoeff N Y (2 * k) (arcBase Y ε \ majorArcs N Y ε A)‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- Copy of `piece` of U1496PP, CONDITIONAL ON `PP1993Goldbach` restricted to ε below 1/3,
which `piece` uses only at δ at most 1/24.
AI wrote this Lean code. Goldbach is open. -/
theorem piece_small
    (hPP :
      ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ, N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
        ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
            (ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y) ^ 2 ≤
          C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A))
    {A ε2 δ : ℝ} (hA : 0 < A) (hε2 : 0 < ε2) (hδ : 0 < δ)
    (hδ2 : δ ≤ ε2 / 2) (hδ1 : δ ≤ 1 / 24) {c1 c4 c5 : ℝ} (hc1 : 0 < c1) (hc4 : 0 < c4)
    (hc5 : 0 < c5) :
    ∃ C Y0 : ℝ, ∀ X1 X2 Y R : ℝ, Y0 ≤ Y → c1 * X2 ^ (7 / 12 + ε2) ≤ Y → Y ≤ X2 →
      c4 * Y ≤ 2 * X1 - X2 - Y → 2 * X1 - X2 - Y ≤ c5 * Y →
      (c4 * Y) ^ (1 / 3 + δ) / 4 ≤ R → R ≤ (c4 * Y) ^ (1 / 3 + δ) / 2 →
      ∑ k ∈ kRange X1 R, (binSum X2 Y (2 * k) - S (2 * k) * Y) ^ 2 ≤
        C * R * Y ^ 2 * Real.log Y ^ (-A) := by
  obtain ⟨C0, N0, hC0⟩ := hPP δ A hδ (by linarith) hA
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / 3 + δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 7 / 12 + δ := ⟨_, rfl⟩
  rw [← ha, ← hb] at hC0
  rw [← ha]
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha3 : a ≤ 2 / 5 := by rw [ha]; linarith
  have ha13 : 1 / 3 ≤ a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨Kpp, hKpp⟩ : ∃ K : ℝ, K = (c5 + 2) ^ b / (c4 * c1) := ⟨_, rfl⟩
  have hKpp0 : 0 ≤ Kpp := by rw [hKpp]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (max (c4 ^ a) (c4 ^ a / c4)) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact le_trans zero_le_one (le_max_left _ _)
  obtain ⟨KM, hKM⟩ : ∃ K : ℝ, K = (c5 + 3) * (1 / c1) ^ (12 / 7 : ℝ) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  obtain ⟨KE, hKE⟩ : ∃ K : ℝ, K = 3 * c4 ^ a * (100 * KM ^ (1 / 100 : ℝ)) ^ 2 +
      8 * (100 * KM ^ (1 / 100 : ℝ)) ^ 3 * KM ^ (1 / 2 : ℝ) + 2 ^ 17 * KM ^ (1 / 4 : ℝ) :=
    ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKE]; positivity
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = max C0 0 * (4 * ((c5 + 1) / c4) ^ a) * (c5 + 1) ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨6 * K1 + 6 * KE ^ 2 * (175 * A / 18) ^ A,
    max (max 2 N0) (max (Kpp ^ (2 / ε2)) (max (T ^ (175 : ℕ)) (64 / c4))), ?_⟩
  intro X1 X2 Y R hY0 h1 h2 h4 h5 hR1 hR2
  have hY2 : 2 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY0
  have hYN0 : N0 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY0
  have hYK : Kpp ^ (2 / ε2) ≤ Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY0
  have hYT : T ^ (175 : ℕ) ≤ Y :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hY0
  have hY64 : 64 / c4 ≤ Y :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hY0
  have hYpos : 0 < Y := by linarith
  have hX21 : 1 ≤ X2 := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Y ^ (1 / 175 : ℝ) := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hYu : Y = u ^ (175 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have huT : T ≤ u := by
    have := Real.rpow_le_rpow (pow_nonneg hT0 175) hYT (show (0 : ℝ) ≤ 1 / 175 by norm_num)
    rw [rpow_natpow hT0 175 1 (by norm_num), pow_one, ← hu] at this
    exact this
  have hupow : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j hij => pow_le_pow_right₀ hu1 hij
  have hc4a0 : 0 ≤ c4 ^ a := by positivity
  have hYa : Y ^ a ≤ u ^ (70 : ℕ) := by
    calc Y ^ a ≤ Y ^ (2 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha3
      _ = u ^ (70 : ℕ) := by rw [hYu]; exact rpow_natpow hu0 175 70 (by norm_num)
  have hcY : (c4 * Y) ^ a ≤ c4 ^ a * u ^ (70 : ℕ) := by
    rw [Real.mul_rpow hc4.le hYpos.le]; exact mul_le_mul_of_nonneg_left hYa hc4a0
  have hTa : c4 ^ a ≤ u := by
    refine le_trans ?_ huT; rw [hT]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hTa' : c4 ^ a / c4 ≤ u := by
    refine le_trans ?_ huT; rw [hT]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hu105 : u ≤ u ^ (105 : ℕ) := by simpa using hupow 1 105 (by norm_num)
  have hu175 : u ^ (105 : ℕ) * u ^ (70 : ℕ) = u ^ (175 : ℕ) := by rw [← pow_add]
  have hu70 : 0 ≤ u ^ (70 : ℕ) := by positivity
  have hcYY : (c4 * Y) ^ a ≤ Y := by
    calc (c4 * Y) ^ a ≤ c4 ^ a * u ^ (70 : ℕ) := hcY
      _ ≤ u ^ (105 : ℕ) * u ^ (70 : ℕ) := mul_le_mul_of_nonneg_right (hTa.trans hu105) hu70
      _ = Y := by rw [hu175, hYu]
  have hcYc : (c4 * Y) ^ a ≤ c4 * Y := by
    have e : c4 ^ a ≤ c4 * u ^ (105 : ℕ) := by
      rw [div_le_iff₀ hc4] at hTa'; nlinarith
    calc (c4 * Y) ^ a ≤ c4 ^ a * u ^ (70 : ℕ) := hcY
      _ ≤ c4 * u ^ (105 : ℕ) * u ^ (70 : ℕ) := mul_le_mul_of_nonneg_right e hu70
      _ = c4 * Y := by rw [mul_assoc, hu175, hYu]
  have hcY4 : 4 ≤ (c4 * Y) ^ a := by
    have h64 : (64 : ℝ) ≤ c4 * Y := by rw [div_le_iff₀ hc4] at hY64; linarith
    calc (4 : ℝ) = ((4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [rpow_natpow (by norm_num) 3 1 (by norm_num), pow_one]
      _ ≤ (c4 * Y) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num; linarith)
          (by norm_num)
      _ ≤ (c4 * Y) ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha13
  have hR0 : 1 ≤ R := by linarith
  have h2R : 2 * R ≤ Y := by linarith
  have hV : 2 * R ≤ 2 * X1 - X2 - Y := by linarith
  have hc5X : c5 * Y ≤ c5 * X2 := mul_le_mul_of_nonneg_left h2 hc5.le
  have hc4Y : 0 ≤ c4 * Y := by positivity
  have hX2u := x2_le hc1 hε2.le hX21 h1 hYu hu0
  have hM1 : 1 ≤ 2 * X1 + 2 * R := by linarith
  have hMu : 2 * X1 + 2 * R ≤ KM * u ^ (300 : ℕ) := by
    have : 2 * X1 + 2 * R ≤ (c5 + 3) * X2 := by linarith
    calc 2 * X1 + 2 * R ≤ (c5 + 3) * X2 := this
      _ ≤ (c5 + 3) * ((1 / c1) ^ (12 / 7 : ℝ) * u ^ (300 : ℕ)) :=
          mul_le_mul_of_nonneg_left hX2u (by linarith)
      _ = KM * u ^ (300 : ℕ) := by rw [hKM]; ring
  have hR3 : 2 * R + 1 ≤ 3 / 2 * (c4 ^ a * u ^ (70 : ℕ)) := by linarith
  have hEm := emax_le hu1 hM1 hKM0 hMu hc4a0 hR3
  rw [← hKE] at hEm
  have hN0 : N0 ≤ 2 * X1 := by linarith
  have hXpow : Kpp ≤ X2 ^ (ε2 / 2) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hKpp0 _) (hYK.trans h2)
      (by positivity : 0 ≤ ε2 / 2)
    rwa [← Real.rpow_mul hKpp0, show 2 / ε2 * (ε2 / 2) = 1 by field_simp, Real.rpow_one] at this
  have hNb : (2 * X1) ^ b ≤ 2 * X1 - X2 - Y := by
    have e1 : (2 * X1) ^ b ≤ (c5 + 2) ^ b * X2 ^ b := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hb0.le
    have e2 : X2 ^ b * X2 ^ (ε2 / 2) ≤ X2 ^ (7 / 12 + ε2) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hX21 (by rw [hb]; linarith)
    have e3 : (c5 + 2) ^ b = c4 * c1 * Kpp := by rw [hKpp]; field_simp
    have hXb : 0 ≤ X2 ^ b := by positivity
    have e4 : c4 * c1 * X2 ^ (7 / 12 + ε2) ≤ c4 * Y := by
      have := mul_le_mul_of_nonneg_left h1 hc4.le; linarith
    calc (2 * X1) ^ b ≤ (c5 + 2) ^ b * X2 ^ b := e1
      _ = c4 * c1 * (Kpp * X2 ^ b) := by rw [e3]; ring
      _ ≤ c4 * c1 * (X2 ^ (ε2 / 2) * X2 ^ b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXpow hXb) (by positivity)
      _ ≤ c4 * c1 * X2 ^ (7 / 12 + ε2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ ≤ c4 * Y := e4
      _ ≤ 2 * X1 - X2 - Y := h4
  have hhi := hC0 (2 * X1) (2 * X1 - X2) hN0 (by linarith) (by linarith)
  have hlo := hC0 (2 * X1) (2 * X1 - X2 - Y) hN0 hNb (by linarith)
  have e2X : 2 * X1 / 2 = X1 := by ring
  rw [e2X] at hhi hlo
  have hRlo : R ≤ (2 * X1 - X2 - Y) ^ a / 2 := by
    have := Real.rpow_le_rpow (by positivity) h4 ha0.le
    linarith
  have hRhi : R ≤ (2 * X1 - X2) ^ a / 2 := by
    have := Real.rpow_le_rpow (by linarith) (show 2 * X1 - X2 - Y ≤ 2 * X1 - X2 by linarith)
      ha0.le
    linarith
  have hcore := core_sum hhi hlo hYpos (by linarith) (by linarith) h2R hV hRhi hRlo
  have hR4 : (c4 * Y) ^ a ≤ 4 * R := by linarith
  have hB1 := ppterm_le (C0 := C0) (X1 := X1) (R := R) (Y := Y) hA hc4 hc5 ha0 (by linarith) (by linarith)
    (show 0 ≤ 2 * X1 - X2 by linarith) (show 2 * X1 - X2 ≤ (c5 + 1) * Y by linarith) hR4
  have hB2 := ppterm_le (C0 := C0) (X1 := X1) (R := R) (Y := Y) hA hc4 hc5 ha0 (by linarith) (by linarith)
    (show 0 ≤ 2 * X1 - X2 - Y by linarith) (show 2 * X1 - X2 - Y ≤ (c5 + 1) * Y by linarith) hR4
  rw [← hK1] at hB1 hB2
  have hEmax0 : 0 ≤ Emax R (2 * X1 + 2 * R) := by
    unfold Emax
    have := Real.log_nonneg hM1
    positivity
  have hEsq : Emax R (2 * X1 + 2 * R) ^ 2 ≤ KE ^ 2 * u ^ (332 : ℕ) := by
    calc Emax R (2 * X1 + 2 * R) ^ 2 ≤ (KE * u ^ (166 : ℕ)) ^ 2 := pow_le_pow_left₀ hEmax0 hEm 2
      _ = _ := by ring
  have hlp := logpow_le hA (by linarith) hYu hu0
  have hT3 : 3 * (R + 1) * Emax R (2 * X1 + 2 * R) ^ 2 ≤
      6 * KE ^ 2 * (175 * A / 18) ^ A * (R * Y ^ 2 * Real.log Y ^ (-A)) := by
    have e1 : 3 * (R + 1) * Emax R (2 * X1 + 2 * R) ^ 2 ≤ 6 * R * (KE ^ 2 * u ^ (332 : ℕ)) := by
      have : 3 * (R + 1) ≤ 6 * R := by linarith
      exact mul_le_mul this hEsq (sq_nonneg _) (by linarith)
    calc 3 * (R + 1) * Emax R (2 * X1 + 2 * R) ^ 2 ≤ 6 * R * (KE ^ 2 * u ^ (332 : ℕ)) := e1
      _ ≤ 6 * R * (KE ^ 2 * ((175 * A / 18) ^ A * (Y ^ 2 * Real.log Y ^ (-A)))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left hlp (sq_nonneg _)
      _ = _ := by ring
  have e : (6 * K1 + 6 * KE ^ 2 * (175 * A / 18) ^ A) * R * Y ^ 2 * Real.log Y ^ (-A) =
      6 * (K1 * (R * Y ^ 2 * Real.log Y ^ (-A))) +
        6 * KE ^ 2 * (175 * A / 18) ^ A * (R * Y ^ 2 * Real.log Y ^ (-A)) := by ring
  rw [e]
  linarith

/-- Copy of `theorem5_of_PP` of U1496PP, CONDITIONAL ON `PP1993Goldbach` restricted to ε below 1/3.
AI wrote this Lean code. Goldbach is open. -/
theorem theorem5_small
    (hPP :
      ∀ ε A : ℝ, 0 < ε → ε < 1 / 3 → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ, N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
        ∑ k ∈ kRange (N / 2) (Y ^ (1 / 3 + ε) / 2),
            (ppR (2 * k) N Y - S (2 * k) * ppM (2 * k) N Y) ^ 2 ≤
          C * Y ^ (1 / 3 + ε) * Y ^ 2 * Real.log N ^ (-A)) :
    Theorem5 := by
  intro A ε ε2 hA hε hε2 c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5
  set δ : ℝ := min (min ε ε2) (1 / 12) / 2 with hδ
  have hm1 := min_le_left (min ε ε2) (1 / 12)
  have hm2 := min_le_right (min ε ε2) (1 / 12)
  have hm3 := min_le_left ε ε2
  have hm4 := min_le_right ε ε2
  have hδ0 : 0 < δ := by
    rw [hδ]; have : 0 < min (min ε ε2) (1 / 12) := lt_min (lt_min hε hε2) (by norm_num)
    linarith
  have hδε : δ ≤ ε / 2 := by rw [hδ]; linarith
  have hδ2 : δ ≤ ε2 / 2 := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 24 := by rw [hδ]; linarith
  obtain ⟨C, Y0, hC⟩ := piece_small hPP hA hε2 hδ0 hδ2 hδ1 hc1 hc4
    (show 0 < c5 + 2 * c3 by positivity)
  set a : ℝ := 1 / 3 + δ with ha
  set K : ℝ := c4 ^ a / (4 * c2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C, max (max Y0 1) (K ^ (2 / ε)), ?_⟩
  intro X1 X2 Y R hY h1 h2 h3 h4 h5 h6 h7 h8
  have hY0 : Y0 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hY1 : 1 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYK : K ^ (2 / ε) ≤ Y := le_trans (le_max_right _ _) hY
  set R0 := (c4 * Y) ^ a / 4 with hR0def
  have hR0 : 0 < R0 := by
    rw [hR0def]; have : 0 < (c4 * Y) ^ a := Real.rpow_pos_of_pos (by positivity) _
    linarith
  have hR0R : R0 ≤ R := by
    have e1 : (c4 * Y) ^ a = c4 ^ a * Y ^ a := Real.mul_rpow hc4.le (by linarith)
    have e2 : K ≤ Y ^ (ε / 2) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) hYK (by positivity : 0 ≤ ε / 2)
      rwa [← Real.rpow_mul hK0, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at this
    have e3 : Y ^ (ε / 2) * Y ^ a ≤ Y ^ (1 / 3 + ε) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by rw [ha]; linarith)
    have e4 : c4 ^ a = 4 * c2 * K := by rw [hK]; field_simp
    have hYa : 0 ≤ Y ^ a := by positivity
    calc R0 = c2 * (K * Y ^ a) := by rw [hR0def, e1, e4]; ring
      _ ≤ c2 * (Y ^ (ε / 2) * Y ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 hYa) hc2.le
      _ ≤ c2 * Y ^ (1 / 3 + ε) := mul_le_mul_of_nonneg_left e3 hc2.le
      _ ≤ R := h3
  obtain ⟨hm1, hlo, hhi⟩ := floor_pieces hR0 hR0R
  set m := ⌊R / R0⌋₊ with hmdef
  have hm0 : 0 < m := hm1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hRpos : 0 < R := lt_of_lt_of_le hR0 hR0R
  set g : ℕ → ℝ := fun k => (binSum X2 Y (2 * k) - S (2 * k) * Y) ^ 2 with hg
  have hgnn : ∀ k, 0 ≤ g k := fun k => sq_nonneg _
  have hpiece : ∀ j ∈ range m, ∑ k ∈ kRange (X1 + j * (R / m)) (R / m), g k ≤
      C * (R / m) * Y ^ 2 * Real.log Y ^ (-A) := by
    intro j hj
    have hj' : (j : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjR : (j : ℝ) * (R / m) ≤ R := by
      rw [mul_div_assoc']; rw [div_le_iff₀ hmR]; nlinarith
    have hjR0 : 0 ≤ (j : ℝ) * (R / m) := by positivity
    exact hC (X1 + j * (R / m)) X2 Y (R / m) hY0 h1 h2 (by linarith) (by nlinarith)
      (by rw [hR0def] at hlo; exact hlo) (by rw [hR0def] at hhi; linarith)
  calc ∑ k ∈ kRange X1 R, (binSum X2 Y (2 * k) - S (2 * k) * Y) ^ 2
      = ∑ k ∈ kRange X1 R, g k := rfl
    _ ≤ ∑ j ∈ range m, ∑ k ∈ kRange (X1 + j * (R / m)) (R / m), g k :=
        sum_kRange_le_pieces X1 R hRpos m hm0 g hgnn
    _ ≤ ∑ j ∈ range m, C * (R / m) * Y ^ 2 * Real.log Y ^ (-A) := Finset.sum_le_sum hpiece
    _ = C * R * Y ^ 2 * Real.log Y ^ (-A) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

end LeanLab.Halupczok2012.V2Conditional1208
