module

public import LeanLab.Vendor.GoldbachRH.Prop13Arith
public import LeanLab.Vendor.GoldbachRH.Prop13LemmaEn
public import LeanLab.Vendor.GoldbachRH.Prop13LemmaR

/-!
# The `𝒯` row of Proposition 13 from cited results

`prop13T_of_cited` derives `Prop13T` from two specialised Weil explicit formulas and seven cited
results; `goldbach_log_sq_of_cited` is the main theorem with `Prop13T` replaced by them.

## Provenance

Vendored from `lean/GoldbachRH/Prop13Main.lean` of
https://github.com/anser-software/goldbach-numbers-in-short-intervals, commit
471d1c374c326bb26730940269cca3677e5c0817, Zenodo doi:10.5281/zenodo.24441477.
Copyright (c) 2026 Anton Vynohradov. MIT License; the licence text is in
`THIRD_PARTY/GoldbachRH-LICENSE` of this entry.
The proof of the script T row of Proposition 13 from cited results, the `Prop13*`
files, is by Avinash Bhojanapalli, pull request 2 of that repository.
Changes made in this copy are listed in `PORTING.md`.
-/

@[expose] public section


set_option linter.unusedSectionVars false

open Real

namespace GoldbachRH.Prop13

open scoped ENNReal

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- One prime term: the contribution of `n` after Lemma 10. -/
lemma prime_term {δ V : ℝ} (hδ : 0 < δ) (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : |r + δ * Λ n / √(n : ℝ)| ≤ δ ^ 2 * (√(n : ℝ) + 2.4 / √(n : ℝ))) :
    -(pc V n * r) ≤ δ * (Λ n ^ 2 / (n : ℝ) * W V (log n))
      + δ ^ 2 * (Λ n + 2.4 * (Λ n / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨s, hs0, hsn⟩ : ∃ s : ℝ, 0 < s ∧ √(n : ℝ) = s := ⟨_, sqrt_pos.2 hn0, rfl⟩
  have hn2 : (n : ℝ) = s ^ 2 := by rw [← hsn, sq_sqrt hn0.le]
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hW0 := W_nonneg hV (log n)
  have hW1 := W_le_one hV (log n)
  unfold pc
  obtain ⟨w, hw⟩ : ∃ w : ℝ, W V (log n) = w := ⟨_, rfl⟩
  rw [hw] at hW0 hW1 ⊢
  rw [hsn] at hr ⊢
  rw [hn2]
  have hlow : -(δ * Λ n / s) - δ ^ 2 * (s + 2.4 / s) ≤ r := by
    have := (abs_le.1 hr).1; linarith
  have hp : 0 ≤ Λ n / s * w := by positivity
  have h1 : -(Λ n / s * w * r)
      ≤ Λ n / s * w * (δ * Λ n / s + δ ^ 2 * (s + 2.4 / s)) := by
    have := mul_le_mul_of_nonneg_left hlow hp; linarith
  have e : Λ n / s * w * (δ * Λ n / s + δ ^ 2 * (s + 2.4 / s))
      = δ * (Λ n ^ 2 / s ^ 2 * w)
        + δ ^ 2 * (w * (Λ n + 2.4 * (Λ n / s ^ 2))) := by
    field_simp
  have hB : 0 ≤ Λ n + 2.4 * (Λ n / s ^ 2) := by positivity
  have h2 : δ ^ 2 * (w * (Λ n + 2.4 * (Λ n / s ^ 2)))
      ≤ δ ^ 2 * (Λ n + 2.4 * (Λ n / s ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **The `𝒯` row of Proposition 13 from Lemmas 9–12.** -/
theorem prop13T_of_lemmas (hR : LemmaR) (hEn : LemmaEn) (hMn : LemmaMain) (h4 : L4)
    (hAr : ArithInputs) : Prop13T := by
  intro hRH x hx
  have hL := log_ge_of_ge hx
  set L := log x with hLdef
  have hδ0 := dl_pos hL
  have hδ1 := dl_le_hundredth hL
  have hVge := Vp_ge hL
  have hV0 : 0 < Vp L := by linarith
  have hδV : dl L * exp (Vp L) < 1 := by
    rw [dl_mul_exp_Vp]
    have hu := uL_ge hL
    have hLu := L_le_two_u hL
    have hL0 := L_pos hL
    have h1 := pow_mul_exp_neg_le (k := 2) (c := 1) (u0 := 23.15) (u := uL L)
      (by norm_num) (by norm_num) hu
    have h2 := num_RT
    have hE : 0 < exp (-(1 * (23.15 : ℝ))) := exp_pos _
    have hE' : 0 ≤ exp (-(1 * uL L)) := (exp_pos _).le
    have h3 : L ^ 2 ≤ 4 * uL L ^ 2 := by nlinarith
    have h4' : L ^ 2 * exp (-(1 * uL L)) ≤ 4 * (uL L ^ 2 * exp (-(1 * uL L))) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 hE']
    have h5 : 4 * ((23.15 : ℝ) ^ 2 * exp (-(1 * 23.15))) < 1 := by nlinarith
    linarith
  have hV73 : log 73.2 ≤ Vp L := by
    rw [log_le_iff_le_exp (by norm_num)]
    have := quadratic_le_exp_of_nonneg hV0.le
    nlinarith
  obtain ⟨hS1, hB1⟩ := hMn hRH (dl L) hδ0 hδ1
  obtain ⟨hS4, hB4⟩ := h4
  obtain ⟨hA1, hA2, hA3⟩ := hAr hRH (Vp L) hV73
  set I := Finset.Icc 2 ⌊exp (Vp L)⌋₊ with hI
  have hEn' : ∀ n ∈ I, ZSummable (fun ρ => c2 (dl L) ρ * cos (ρ.im * log n)) ∧
      |rsum (fun ρ => c2 (dl L) ρ * cos (ρ.im * log n)) + dl L * Λ n / √(n : ℝ)|
        ≤ dl L ^ 2 * (√(n : ℝ) + 2.4 / √(n : ℝ)) := by
    intro n hn
    have hn' := Finset.mem_Icc.1 hn
    exact hEn hRH (dl L) (Vp L) hδ0 hδ1 hδV n hn'.1
      ((Nat.cast_le.2 hn'.2).trans (Nat.floor_le (exp_pos _).le))
  -- the three families of real sums
  let μ : Zero → ℝ := fun ρ => (zeroMult (ρ : ℂ) : ℝ)
  have hμ : ∀ ρ, 0 ≤ μ ρ := fun ρ => Nat.cast_nonneg _
  have hc2 : ∀ ρ : Zero, 0 ≤ c2 (dl L) ρ := fun ρ => Complex.normSq_nonneg _
  have hc2le : ∀ ρ : Zero, c2 (dl L) ρ ≤ dl L ^ 2 * (1 + dl L) := fun ρ => cco_normSq_le hδ0 _
  let g1 : Zero → ℝ := fun ρ => μ ρ * (c2 (dl L) ρ * log (|(ρ : ℂ).im| / (2 * π)))
  let g2 : Zero → ℝ := fun ρ => μ ρ * (c2 (dl L) ρ * (1 / (ρ : ℂ).im ^ 2))
  let g3 : ℕ → Zero → ℝ := fun n ρ => μ ρ * (c2 (dl L) ρ * cos ((ρ : ℂ).im * log n))
  have hg2le : ∀ ρ, g2 ρ ≤ dl L ^ 2 * (1 + dl L) * (μ ρ * (1 / (ρ : ℂ).im ^ 2)) := by
    intro ρ
    have h1 : (0 : ℝ) ≤ 1 / (ρ : ℂ).im ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (hc2le ρ) (mul_nonneg (hμ ρ) h1)
    simp only [g2]; linarith
  have hg2nn : ∀ ρ, 0 ≤ g2 ρ := fun ρ =>
    mul_nonneg (hμ ρ) (mul_nonneg (hc2 ρ) (by positivity))
  have hS2 : Summable g2 := Summable.of_nonneg_of_le hg2nn hg2le (hS4.mul_left _)
  have hB2 : ∑' ρ, g2 ρ ≤ 0.12 * (dl L ^ 2 * (1 + dl L)) := by
    calc ∑' ρ, g2 ρ ≤ ∑' ρ : Zero, dl L ^ 2 * (1 + dl L) * (μ ρ * (1 / (ρ : ℂ).im ^ 2)) :=
          hS2.tsum_le_tsum hg2le (hS4.mul_left _)
      _ = dl L ^ 2 * (1 + dl L) * rsum (fun ρ => 1 / ρ.im ^ 2) := by
          rw [tsum_mul_left]; rfl
      _ ≤ dl L ^ 2 * (1 + dl L) * 0.12 := mul_le_mul_of_nonneg_left hB4 (by positivity)
      _ = _ := by ring
  -- the bound for the whole sum
  let g : Zero → ℝ := fun ρ => μ ρ * (c2 (dl L) ρ * Rbound (Vp L) (ρ : ℂ).im)
  have hgeq : g = fun ρ => g1 ρ + poleC (Vp L) * g2 ρ - 2 * ∑ n ∈ I, pc (Vp L) n * g3 n ρ := by
    funext ρ
    have hs : ∑ n ∈ I, pc (Vp L) n * g3 n ρ
        = μ ρ * c2 (dl L) ρ * ∑ n ∈ I, pc (Vp L) n * cos ((ρ : ℂ).im * log n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by simp only [g3]; ring
    rw [hs]
    simp only [g, g1, g2, Rbound, ← hI]
    ring
  have hsum : HasSum g (rsum (fun ρ => c2 (dl L) ρ * log (|ρ.im| / (2 * π)))
      + poleC (Vp L) * ∑' ρ, g2 ρ
      - 2 * ∑ n ∈ I, pc (Vp L) n * rsum (fun ρ => c2 (dl L) ρ * cos (ρ.im * log n))) := by
    rw [hgeq]
    refine (hS1.hasSum.add (hS2.hasSum.mul_left _)).sub (HasSum.mul_left _ ?_)
    exact hasSum_sum fun n hn => ((hEn' n hn).1.hasSum).mul_left _
  have hgnn : ∀ ρ, 0 ≤ g ρ := fun ρ =>
    mul_nonneg (hμ ρ) (mul_nonneg (hc2 ρ) (hR hRH (Vp L) hV0 ρ ρ.2).1)
  -- ENNReal step
  have hT : Tsum (dl L) (Vp L) ≤ ENNReal.ofReal (∑' ρ, g ρ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hgnn hsum.summable]
    unfold Tsum zsum
    refine ENNReal.tsum_le_tsum (f := _) (g := _) fun ρ => ?_
    have h1 := (hR hRH (Vp L) hV0 ρ ρ.2).2
    calc (zeroMult (ρ : ℂ) : ℝ≥0∞) *
          (ENNReal.ofReal (Complex.normSq (cco (dl L) (ρ : ℂ).im)) * Rsum (Vp L) (ρ : ℂ).im)
        ≤ (zeroMult (ρ : ℂ) : ℝ≥0∞) *
          (ENNReal.ofReal (c2 (dl L) ρ) * ENNReal.ofReal (Rbound (Vp L) (ρ : ℂ).im)) := by
          gcongr; exact le_of_eq rfl
      _ = ENNReal.ofReal (g ρ) := by
          simp only [g, μ]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (hc2 ρ),
            ENNReal.ofReal_natCast]
  refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hsum.tsum_eq]
  -- the prime terms
  have hprime : -(∑ n ∈ I, pc (Vp L) n * rsum (fun ρ => c2 (dl L) ρ * cos (ρ.im * log n)))
      ≤ dl L * (∑ n ∈ I, Λ n ^ 2 / (n : ℝ) * W (Vp L) (log n))
        + dl L ^ 2 * (∑ n ∈ I, Λ n + 2.4 * ∑ n ∈ I, Λ n / (n : ℝ)) := by
    have h := Finset.sum_le_sum fun n (hn : n ∈ I) =>
      prime_term hδ0 hV0 (Finset.mem_Icc.1 hn).1 (hEn' n hn).2
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hpsi : ∑ n ∈ I, Λ n ≤ Chebyshev.psi (exp (Vp L)) := by
    unfold Chebyshev.psi
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg
    intro n hn
    have := Finset.mem_Icc.1 hn
    exact Finset.mem_Ioc.2 ⟨by omega, this.2⟩
  have hEabs : dl L ^ 2 * (∑ n ∈ I, Λ n + 2.4 * ∑ n ∈ I, Λ n / (n : ℝ))
      ≤ dl L ^ 2 * (exp (Vp L) + exp (Vp L / 2) * Vp L ^ 2 / (8 * π)
        + 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e : 2.4 * (Vp L ^ 2 / 2 + 0.04) / log 2 = 2.4 * ((Vp L ^ 2 / 2 + 0.04) / log 2) := by
      ring
    rw [e]; linarith
  have hfin := final_ineq hL hB1 hB2 hA1 hEabs
  have hpole : poleC (Vp L) = (1 / 4 + sg L ^ 2) / 2
      + 4 * (sg L ^ 2 + sg L + 1 / 4) * exp (Vp L / 2) := by
    unfold poleC sg; rfl
  rw [hpole]
  unfold mainBound at hB1
  linarith


/-- **`Prop13T` from the paper's lemmas and the cited explicit results.** -/
theorem prop13T_of_cited (hWR : WeilR) (hCh : Chandee) (hWEn : WeilEn)
    (hZ : ZeroCount) (hLow : NoLowZeros) (hMom : SincLogMoments) (h4 : L4)
    (h2 : L2) (hSch : SchoenfeldPsi) : Prop13T :=
  prop13T_of_lemmas (lemmaR_of hWR (gBound_of hCh) poleBound hLow) (lemmaEn_of hWEn h4 hLow)
    (lemmaMain_of hZ hLow hMom) h4 (arithInputs_of h2 (l2W_of_l2 h2) hSch)

/-- The main theorem of the repository with `Prop13T` replaced by these inputs. -/
theorem goldbach_log_sq_of_cited (hRH : RiemannHypothesis)
    (hSchθ : RiemannHypothesis → SchoenfeldTheta) (hEF : ExplicitFormulaPsi)
    (hOHP : GoldbachVerifiedUpTo (4 * 10 ^ 18))
    (hWR : WeilR) (hCh : Chandee) (hWEn : WeilEn)
    (hZ : ZeroCount) (hLow : NoLowZeros) (hMom : SincLogMoments) (h4 : L4)
    (h2 : L2) (hSch : SchoenfeldPsi) :
    ∀ x : ℝ, 4 ≤ x → 6 ≤ x + log x ^ 2 →
      ∃ n : ℕ, IsGoldbachNumber n ∧ x < n ∧ (n : ℝ) ≤ x + log x ^ 2 :=
  goldbach_log_sq_main hRH hSchθ hEF hOHP
    (prop13T_of_cited hWR hCh hWEn hZ hLow hMom h4 h2 hSch)

end GoldbachRH.Prop13
