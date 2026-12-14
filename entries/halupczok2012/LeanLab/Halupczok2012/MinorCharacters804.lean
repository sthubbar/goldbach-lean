module

public import LeanLab.Halupczok2012.Split398aMinor
public import LeanLab.Perelli1996.Bad1122

/-!
Perelli and Pintz 1993 page 47 display 20.
The pointwise character decomposition is available in the Perelli 1996 formalization.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.Halupczok2012.Task804MinorCharacters

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open LeanLab.Halupczok2012.Decomp398a LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Split398aMajor (log_rpow_le_eventually)
open LeanLab.Halupczok2012.Split398aMajorLeaves (kRange_eq_floor_Ioc)
open LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp582a
open LeanLab.Perelli1996.Bad1122 (pointwise_bound arc_le_full_period)

private theorem sum_inclusive {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ n ∈ range (⌊Y⌋₊ + 1), f n) = (∑ n ∈ kRange 0 Y, f n) + f 0 := by
  have hform : kRange 0 Y = (range (⌊Y⌋₊ + 1)).erase 0 := by
    rw [kRange_eq_floor_Ioc (by norm_num) hY, Nat.floor_zero, zero_add]
    ext n
    simp only [mem_Ioc, mem_erase, mem_range]
    omega
  rw [hform, sum_erase_add _ _ (by simp)]

/-- PP1993 page 47 display 20. The unweighted term at the inclusive zero endpoint
accounts for the difference between the two remainder conventions. -/
theorem character_endpoint (Y : ℝ) (hY : 0 ≤ Y) (q a : ℕ)
    (χ : DirichletCharacter ℂ q) (η : ℝ) :
    R2 Y q a η = characterRemainder ⌊Y⌋₊ q a η + (μ q : ℂ) / q.totient ∧
      W2 Y χ η = twistedRemainder ⌊Y⌋₊ χ η + deltaChi χ := by
  have hphase (x : ℝ) : LeanLab.Perelli1996.Kernel.e x = phase x := rfl
  have hT (x : ℝ) : LeanLab.Perelli1996.Kernel.T 0 (⌊Y⌋₊ + 1) x = T2 Y x + 1 := by
    unfold LeanLab.Perelli1996.Kernel.T T2
    simp_rw [Nat.zero_add, hphase]
    rw [sum_inclusive _ hY]
    simp [phase, LeanLab.PNTPort.LargeSieve.e_zero]
  have hzero : (Λ 0 : ℂ) = 0 := by simp
  constructor
  · unfold characterRemainder primeSum R2 secondPoly
    rw [hT]
    simp_rw [hphase, Int.cast_natCast]
    rw [sum_inclusive _ hY]
    simp only [hzero, zero_mul, add_zero]
    push_cast
    ring
  · unfold W2 twistedRemainder
    rw [hT]
    simp_rw [hphase]
    rw [sum_inclusive _ hY]
    simp only [hzero, zero_mul, add_zero,
      sub_mul, sum_sub_distrib, ← mul_sum]
    change (∑ n ∈ kRange 0 Y, (Λ n : ℂ) * χ n * phase ((n : ℝ) * η)) -
      deltaChi χ * T2 Y η = _
    unfold deltaChi
    split_ifs <;> ring

set_option maxHeartbeats 1100000 in
/-- PP1993 page 47 display 20. The good character energy controls the remainder
with an additive error outside the sum and integral. CONDITIONAL ON the zero
free and zero density inputs in displays 16 through 18. -/
theorem pp1993_character_energy (hZ : ZeroFreeHyp) (hD : DensityHyp) :
    ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ C N0 : ℝ, ∀ N Y : ℝ,
      N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N → ∀ (q : ℕ) [NeZero q] (a : ℕ),
      (q : ℝ) ≤ Qs Y ε → a.Coprime q →
      (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
        ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2) ≤
        C * ((q : ℝ) / q.totient *
          (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ),
            ∫ η in Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε)),
              ‖W2 Y χ η‖ ^ 2) + Y * Real.log N ^ (-(2 * A + 3))) := by
  intro ε A hε hA
  let B := Bs ε A
  let P := 12 * B + (2 * A + 3) + 4
  let E := 2 * A + 3
  have hB : 0 < B := by dsimp [B, Bs]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨c, NC, hc, hC⟩ := hZ (1 / (2 * P)) B (by positivity) hB
  obtain ⟨NY, hNY⟩ := leaf_B7 hD ε A hε hA
  obtain ⟨CW, NW, hCW, _, hW⟩ := character_full_period_scaled 1 one_pos
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (((log_rpow_le_eventually (E + 4) (show (0 : ℝ) < 7 / 12 by norm_num) one_pos).and
      ((tendsto_rpow_atTop (show (0 : ℝ) < 7 / 12 by norm_num)).eventually_ge_atTop
        (max NW 4096))).and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨200 + 100 * CW / c, max N0 (max NC NY), ?_⟩
  intro N Y hN hlow hYN q inst a hqQ ha
  obtain ⟨⟨hL4small, hYlarge⟩, hNexp⟩ := hN0 N ((le_max_left _ _).trans hN)
  let L := Real.log N
  have hN1 : 1 < N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNp : 0 < N := by linarith
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hNp).mpr hNexp
  have hLpos : 0 < L := by linarith
  have hYlow : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)).trans hlow
  have hY4096 : 4096 ≤ Y := (le_max_right _ _).trans (hYlarge.trans hYlow)
  have hY1 : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hYNW : NW ≤ Y := (le_max_left _ _).trans (hYlarge.trans hYlow)
  have hεmax : ε ≤ 5 / 12 := by
    have ht := (Real.rpow_le_rpow_left_iff hN1).mp
      (hlow.trans (hYN.trans_eq (Real.rpow_one N).symm))
    linarith
  let Q := Qs Y ε
  have hQ2 : 2 ≤ Q := by
    have hHs : 16 ≤ Split398aMinor.Hs Y ε := by
      calc
        16 = (4096 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (4096 : ℝ) = (16 : ℝ) ^ (3 : ℝ) by norm_num [Real.rpow_natCast],
            ← Real.rpow_mul (by norm_num)]
          norm_num
        _ ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hY4096 (by norm_num)
        _ ≤ Split398aMinor.Hs Y ε := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hs := Real.sqrt_le_sqrt hHs
    have hh : Real.sqrt 16 = 4 := by norm_num
    rw [hh] at hs
    dsimp [Q, Qs]
    linarith
  have hQY : Q ≤ Y := by
    have hs : Split398aMinor.Hs Y ε ≤ Y ^ 2 := by
      unfold Split398aMinor.Hs
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have h := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq hYp.le] at h
    dsimp [Q, Qs]
    linarith
  have hq : 0 < q := NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlogq : Real.log q ≤ L :=
    Real.log_le_log (by linarith) (hqQ.trans (hQY.trans hYN))
  have hqlog0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  let M := ⌊Y⌋₊
  let r : ℝ := 1 / ((q : ℝ) * Q)
  let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
  let D := univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)
  let J := Set.Icc (-r) r
  let f : ℝ → ℝ := fun η => ‖R2 Y q a η‖ ^ 2
  let fG : ℝ → ℝ := fun η => (q : ℝ) / q.totient *
    ∑ χ ∈ G, ‖W2 Y χ η‖ ^ 2
  let fD : ℝ → ℝ := fun η => (q : ℝ) / (q.totient : ℝ) ^ 2 * (D.card : ℝ) *
    ∑ χ ∈ D, ‖twistedRemainder M χ η‖ ^ 2
  let K := 2 * Real.log q * Real.log ((M : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r ≤ 1 / 2 := by
    dsimp [r]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith) (show 0 ≤ Q by linarith)]
  have hqwidth : (q : ℝ) * (r - -r) ≤ 1 := by
    have heq : (q : ℝ) * (r - -r) = 2 / Q := by dsimp [r]; field_simp; ring
    rw [heq, div_le_iff₀ (by linarith : 0 < Q)]
    linarith
  have hGcard : (G.card : ℝ) ≤ q.totient := by
    have h := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ q))
      (fun χ => ¬ badChar N Y ε A χ)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
    exact_mod_cast h
  have hDcard : (D.card : ℝ) ≤ L ^ (6 * B) :=
    hNY N Y ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hlow hYN q hqQ
  have hδ (χ : DirichletCharacter ℂ q) : ‖deltaChi χ‖ ≤ 1 := by
    unfold deltaChi
    split_ifs <;> simp
  have hμ : ‖(μ q : ℂ) / q.totient‖ ≤ 1 := by
    rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_le_iff₀ hφ, one_mul]
    exact (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q) : |(μ q : ℝ)| ≤ 1).trans
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hq)))
  have hsquare (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hpt (η : ℝ) : f η ≤ 12 * fG η + 6 * fD η + 12 * q + 6 * K ^ 2 + 2 := by
    have hp := pointwise_bound M q (a : ℤ) (by simpa using ha)
      (fun χ => ¬ badChar N Y ε A χ) η
    have hDform (d : DecidablePred (fun χ : DirichletCharacter ℂ q => ¬¬ badChar N Y ε A χ)) :
        @Finset.filter _ (fun χ => ¬¬ badChar N Y ε A χ) d univ = D := by
      ext χ
      simp [D]
    have hGform (d : DecidablePred (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)) :
        @Finset.filter _ (fun χ => ¬ badChar N Y ε A χ) d univ = G := by
      ext χ
      simp [G]
    simp only [hDform, hGform] at hp
    have hW2 (χ : DirichletCharacter ℂ q) :
        ‖twistedRemainder M χ η‖ ^ 2 ≤ 2 * ‖W2 Y χ η‖ ^ 2 + 2 := by
      have he : twistedRemainder M χ η = W2 Y χ η + -deltaChi χ :=
        eq_add_neg_of_add_eq (character_endpoint Y hYp.le q a χ η).2.symm
      have hn := hsquare (W2 Y χ η) (-deltaChi χ)
      rw [← he, norm_neg] at hn
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hδ χ) 2]
    have hs : (∑ χ ∈ G, ‖twistedRemainder M χ η‖ ^ 2) ≤
        2 * (∑ χ ∈ G, ‖W2 Y χ η‖ ^ 2) + 2 * G.card := by
      calc
        _ ≤ ∑ χ ∈ G, (2 * ‖W2 Y χ η‖ ^ 2 + 2) := sum_le_sum fun χ _ => hW2 χ
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
    have hs' : (q : ℝ) / q.totient *
        (∑ χ ∈ G, ‖twistedRemainder M χ η‖ ^ 2) ≤ 2 * fG η + 2 * q := by
      refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
      calc
        _ ≤ (q : ℝ) / q.totient *
            (2 * (∑ χ ∈ G, ‖W2 Y χ η‖ ^ 2) + 2 * q.totient) := by gcongr
        _ = _ := by dsimp [fG]; field_simp
    have hR2 := hsquare (characterRemainder M q a η) ((μ q : ℂ) / q.totient)
    rw [← (character_endpoint Y hYp.le q a (1 : DirichletCharacter ℂ q) η).1] at hR2
    have hp' : ‖characterRemainder M q (a : ℤ) η‖ ^ 2 ≤
        3 * ((q : ℝ) / q.totient * (∑ χ ∈ G, ‖twistedRemainder M χ η‖ ^ 2) +
          fD η + K ^ 2) := by simpa only [fD, K] using hp
    dsimp [f]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hμ 2]
  have hfc : Continuous f := by
    unfold f R2 T2 secondPoly phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hGc (χ : DirichletCharacter ℂ q) : Continuous (fun η => ‖W2 Y χ η‖ ^ 2) := by
    unfold W2 phase LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hDc (χ : DirichletCharacter ℂ q) : Continuous (fun η => ‖twistedRemainder M χ η‖ ^ 2) :=
    (continuous_twistedRemainder M χ).norm.pow 2
  have hFG : Continuous fG := continuous_const.mul (continuous_finsetSum _ fun χ _ => hGc χ)
  have hFD : Continuous fD := continuous_const.mul (continuous_finsetSum _ fun χ _ => hDc χ)
  have hMajor : (∫ η in J, f η) ≤
      ∫ η in J, 12 * fG η + 6 * fD η + 12 * (q : ℝ) + 6 * K ^ 2 + 2 := by
    apply setIntegral_mono_on hfc.integrableOn_Icc ?_ measurableSet_Icc (fun η _ => hpt η)
    apply Continuous.integrableOn_Icc
    fun_prop
  have hdom : fareyArc Y ε q a ∩ minorArcs N Y ε A ⊆ fareyArc Y ε q a := Set.inter_subset_left
  let u := (a : ℝ) / q
  have heval : fareyArc Y ε q a = Set.Icc (-r + u) (r + u) := by
    change Set.Icc (u - r) (u + r) = _
    rw [sub_eq_add_neg, add_comm u (-r), add_comm u r]
  have hshift : (∫ α in fareyArc Y ε q a, f (α - u)) = ∫ η in J, f η := by
    rw [heval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r + u ≤ r + u),
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    have hs := intervalIntegral.integral_comp_add_right (fun α => f (α - u)) (a := -r) (b := r) u
    simpa only [add_sub_cancel_right] using hs.symm
  have hfirst : (∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A, f (α - u)) ≤
      ∫ η in J, f η := by
    rw [← hshift]
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hdom)
    rw [heval]
    exact (hfc.comp (by fun_prop)).integrableOn_Icc
  have hBadSq (χ : DirichletCharacter ℂ q) : ∫ η in J, ‖twistedRemainder M χ η‖ ^ 2 ≤ CW * Y * L := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    refine (arc_le_full_period M q χ r hr hr2).trans ?_
    have h := hW Y hYNW q χ (deltaChi χ) (hδ χ)
    simp only [one_mul] at h
    have he (η : ℝ) :
        twistedRemainder M χ η = (∑ n ∈ range (M + 1),
          (Λ n : ℂ) * χ n * LeanLab.Perelli1996.Kernel.e ((n : ℝ) * η)) -
          deltaChi χ * LeanLab.Perelli1996.Kernel.T 0 (M + 1) η := by
      unfold twistedRemainder deltaChi
      split_ifs <;> simp
    simp_rw [he]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hYp hYN) (by positivity))
  have hBad : ∫ η in J, fD η ≤ (16 * CW / c) * (Y * L ^ (-E)) := by
    by_cases hDE : D = ∅
    · simp [fD, hDE]
      positivity
    obtain ⟨χ, hχ⟩ := Finset.nonempty_iff_ne_empty.mpr hDE
    obtain ⟨ρ, hρ, hlowρ, hρ1, htime⟩ := (mem_filter.mp hχ).2
    have hqbig := hC N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) q χ ρ
      hρ hlowρ hρ1 (htime.trans hYN)
    have hP' : 1 / (2 * (1 / (2 * P))) = P := by field_simp
    rw [hP'] at hqbig
    have hco := bad_character_totient_factor q hq L hL1 hlogq
    dsimp [fD]
    rw [integral_const_mul, integral_finsetSum _ (fun χ _ => (hDc χ).integrableOn_Icc)]
    calc
      _ ≤ (q : ℝ) / (q.totient : ℝ) ^ 2 * (D.card : ℝ) * ((D.card : ℝ) * (CW * Y * L)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [sum_const, nsmul_eq_mul] using
          (sum_le_sum (fun χ _ => hBadSq χ) :
            (∑ χ ∈ D, ∫ η in J, ‖twistedRemainder M χ η‖ ^ 2) ≤ (∑ _χ ∈ D, CW * Y * L))
      _ ≤ (16 * L ^ 2 / (c * L ^ P)) * L ^ (6 * B) *
          (L ^ (6 * B) * (CW * Y * L)) := by
        have hratio : (q : ℝ) / (q.totient : ℝ) ^ 2 ≤ 16 * L ^ 2 / (c * L ^ P) :=
          hco.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hqbig)
        have hm : (D.card : ℝ) * (CW * Y * L) ≤ L ^ (6 * B) * (CW * Y * L) :=
          mul_le_mul_of_nonneg_right hDcard (by positivity)
        exact mul_le_mul (mul_le_mul hratio hDcard (by positivity) (by positivity))
          hm (by positivity) (by positivity)
      _ = (16 * CW / c) * (Y * L ^ (12 * B + 3 - P)) := by
        have hPowers : L ^ (12 * B + 3) = L ^ (6 * B) * L ^ (6 * B) * L ^ 3 := by
          rw [Real.rpow_add hLpos, show (12 * B : ℝ) = 6 * B + 6 * B by ring,
            Real.rpow_add hLpos, Real.rpow_ofNat]
        rw [Real.rpow_sub hLpos, hPowers]
        ring
      _ ≤ _ := by
        have he : 12 * B + 3 - P ≤ -E := by dsimp [P, E]; linarith
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 he) hYp.le)
          (by positivity)
  have hK : K ^ 2 ≤ 16 * L ^ 4 := by
    have hmlog : Real.log ((M : ℝ) + 1) ≤ 2 * L := by
      have h1 : (M : ℝ) + 1 ≤ 2 * N := by
        have hfloor := Nat.floor_le hYp.le
        linarith
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_mul two_ne_zero hNp.ne']
      change Real.log 2 + L ≤ 2 * L
      have := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
      linarith
    calc
      K ^ 2 ≤ (2 * L * (2 * L)) ^ 2 := by
        have hMlog0 : 0 ≤ Real.log ((M : ℝ) + 1) := Real.log_nonneg (by have hn := Nat.cast_nonneg (α := ℝ) M; linarith)
        dsimp [K]
        gcongr
      _ = _ := by ring
  have hL4 : L ^ 4 ≤ Y * L ^ (-E) := by
    have hlog : L ^ (E + 4) ≤ Y :=
      (show L ^ (E + 4) ≤ N ^ (7 / 12 : ℝ) by simpa only [one_mul] using hL4small).trans hYlow
    calc
      L ^ 4 = L ^ (E + 4) * L ^ (-E) := by
        rw [← Real.rpow_add hLpos, show E + 4 + -E = 4 by ring, Real.rpow_ofNat]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (by positivity)
  have hwidth : 0 ≤ r - -r ∧ r - -r ≤ 1 := ⟨by linarith, by linarith⟩
  have hboundK : (r - -r) * ((12 * (q : ℝ) + 6 * K ^ 2 + 2)) ≤ 110 * (Y * L ^ (-E)) := by
    have h1 : (1 : ℝ) ≤ Y * L ^ (-E) := (one_le_pow₀ hL1).trans hL4
    have h2 : (r - -r) * K ^ 2 ≤ 16 * (Y * L ^ (-E)) :=
      (mul_le_of_le_one_left (sq_nonneg _) hwidth.2).trans
        (hK.trans (mul_le_mul_of_nonneg_left hL4 (by norm_num)))
    nlinarith only [hqwidth, h2, hwidth.2, h1]
  have hIg : (∫ η in J, fG η) = (q : ℝ) / q.totient *
      ∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2 := by
    dsimp [fG]
    rw [integral_const_mul, integral_finsetSum _ (fun χ _ => (hGc χ).integrableOn_Icc)]
  have hIe : (∫ η in J, 12 * fG η + 6 * fD η + 12 * (q : ℝ) + 6 * K ^ 2 + 2) =
      12 * (∫ η in J, fG η) + 6 * (∫ η in J, fD η) +
      (r - -r) * (12 * (q : ℝ) + 6 * K ^ 2 + 2) := by
    have he : ∀ η, 12 * fG η + 6 * fD η + 12 * (q : ℝ) + 6 * K ^ 2 + 2 =
        (12 * fG η + 6 * fD η) + (12 * (q : ℝ) + 6 * K ^ 2 + 2) := by intro η; ring
    have hGi : IntegrableOn (fun η => 12 * fG η) J := hFG.integrableOn_Icc.const_mul _
    have hDi : IntegrableOn (fun η => 6 * fD η) J := hFD.integrableOn_Icc.const_mul _
    have hCi : IntegrableOn (fun _ : ℝ => 12 * (q : ℝ) + 6 * K ^ 2 + 2) J :=
      continuous_const.integrableOn_Icc
    have hGDi : IntegrableOn (fun η => 12 * fG η + 6 * fD η) J := by
      apply Continuous.integrableOn_Icc
      fun_prop
    simp_rw [he]
    rw [integral_add hGDi hCi, integral_add hGi hDi, integral_const_mul 12 fG,
      integral_const_mul 6 fD, setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal hwidth.1, smul_eq_mul]
  have hgood0 : 0 ≤ ∫ η in J, fG η :=
    integral_nonneg (fun η => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
  have hErr0 : 0 ≤ Y * L ^ (-E) := by positivity
  have hfinal : (∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A, f (α - u)) ≤
      (200 + 100 * CW / c) * ((q : ℝ) / q.totient *
        (∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2) + Y * L ^ (-E)) := by
    rw [← hIg]
    refine hfirst.trans (hMajor.trans ?_)
    rw [hIe]
    let I := ∫ η in J, fG η
    let X := Y * L ^ (-E)
    have hcoef : 0 ≤ CW / c := by positivity
    have hc1 : (12 : ℝ) ≤ 200 + 100 * CW / c := by
      rw [mul_div_assoc]
      linarith only [hcoef]
    have hc2 : (110 : ℝ) + 96 * CW / c ≤ 200 + 100 * CW / c := by
      rw [mul_div_assoc, mul_div_assoc]
      linarith only [hcoef]
    calc
      _ ≤ 12 * I + 6 * ((16 * CW / c) * X) + 110 * X :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBad (by norm_num))) hboundK
      _ = 12 * I + (110 + 96 * CW / c) * X := by ring
      _ ≤ (200 + 100 * CW / c) * I + (200 + 100 * CW / c) * X :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hgood0)
          (mul_le_mul_of_nonneg_right hc2 hErr0)
      _ = _ := by ring
  have hGform (d : DecidablePred (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)) :
      @Finset.filter _ (fun χ => ¬ badChar N Y ε A χ) d univ = G := by
    ext χ
    simp [G]
  simp only [hGform]
  exact hfinal

end LeanLab.Halupczok2012.Task804MinorCharacters
