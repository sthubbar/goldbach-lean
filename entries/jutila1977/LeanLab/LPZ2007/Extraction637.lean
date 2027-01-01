module

public import LeanLab.LPZ2007.ZeroFamily373
public import LeanLab.LPZ2007.Selection637
public import LeanLab.Linnik.Decomp1532b2

/-!
Local counting input for the finite selection in Jutila 1977 page 51.
DOI https://doi.org/10.7146/math.scand.a-11701.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.Extraction637

attribute [local instance] Classical.propDecidable

/-- Jutila page 51, Lemma 8, the elementary cost of enlarging the square.
The enlarged width is H over log X plus twice the height mesh.
This bounds the source logarithmic cost but does not count any zeros. -/
theorem width_cost_le {X H T P q τ : ℝ} (hX : 1 < X) (hH : 0 ≤ H)
    (hT : 1 ≤ T) (hP : 2 ≤ P) (hTP : T ≤ P) (hPX : P ≤ Real.sqrt X)
    (hq : 1 ≤ q) (hqP : q ≤ P) (hτ : |τ| ≤ T) :
    (H / Real.log X + 2 / Real.log (P ^ 2 * T)) * Real.log (q * (|τ| + 3)) + 1 ≤
      5 * (H + 1) := by
  have hPpos : 0 < P := by linarith
  have hTpos : 0 < T := by linarith
  have hLX : 0 < Real.log X := Real.log_pos hX
  have hD4 : 4 ≤ P ^ 2 * T := by nlinarith [mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hT)]
  have hLD : 0 < Real.log (P ^ 2 * T) := Real.log_pos (by linarith)
  have hP2 : P ^ 2 ≤ X := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ X)]
  have hLP : 2 * Real.log P ≤ Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < P ^ 2) hP2
  have hLT : Real.log T ≤ Real.log P := Real.log_le_log hTpos hTP
  have hD : Real.log (P ^ 2 * T) ≤ (3 / 2 : ℝ) * Real.log X := by
    rw [Real.log_mul (by positivity : P ^ 2 ≠ 0) hTpos.ne', Real.log_pow]
    linarith
  have hPP : 2 * P ≤ P ^ 2 := by nlinarith
  have hPPT := mul_le_mul_of_nonneg_right hPP hTpos.le
  have hqarg : q * (|τ| + 3) ≤ 2 * (P ^ 2 * T) := by
    calc
      _ ≤ P * (T + 3) := mul_le_mul hqP (by linarith) (by positivity) hPpos.le
      _ ≤ P * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) hPpos.le
      _ ≤ _ := by nlinarith
  have hlog2 : Real.log 2 ≤ Real.log (P ^ 2 * T) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hqlog : Real.log (q * (|τ| + 3)) ≤ 2 * Real.log (P ^ 2 * T) := by
    have hh := Real.log_le_log (by positivity : 0 < q * (|τ| + 3)) hqarg
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : P ^ 2 * T ≠ 0)] at hh
    linarith
  have hmul := mul_le_mul_of_nonneg_left hqlog
    (by positivity : 0 ≤ H / Real.log X + 2 / Real.log (P ^ 2 * T))
  have hdiv : H / Real.log X * Real.log (P ^ 2 * T) ≤ (3 / 2 : ℝ) * H := by
    have hh := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ H / Real.log X)
    convert hh using 1
    field_simp [hLX.ne']
  have he : (H / Real.log X + 2 / Real.log (P ^ 2 * T)) *
      (2 * Real.log (P ^ 2 * T)) =
      2 * (H / Real.log X * Real.log (P ^ 2 * T)) + 4 := by
    field_simp [hLD.ne']
    ring
  rw [he] at hmul
  linarith

/-! ### Private helpers transplanted from the in-tree Jutila development

`LeanLab.PNTPort.ExplicitPsi1.one_le_mult1122` and `LeanLab.LPZ2007.Decomp407a.bounded_moduli_empty`
are not importable here (`Decomp407a` imports this file), so both are reproduced below from their
proofs; the analytic input `LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal` is
imported and used directly. -/

/-- A zero of `L(s, ψ)` for nonprincipal `ψ` has analytic order at least one.
Same proof as `LeanLab.PNTPort.ExplicitPsi1.one_le_mult1122`, transported to `ℝ`. -/
private theorem one_le_mult637 {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1)
    {ρ : ℂ} (hρ : ψ.LFunction ρ = 0) : (1 : ℝ) ≤ (analyticOrderNatAt ψ.LFunction ρ : ℝ) := by
  have hent : AnalyticOnNhd ℂ ψ.LFunction Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hψ).analyticAt z
  have h2 : analyticOrderAt ψ.LFunction 2 ≠ ⊤ := by
    rw [(hent 2 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num))]
    simp
  have htop : analyticOrderAt ψ.LFunction ρ ≠ ⊤ :=
    hent.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 2) (Set.mem_univ ρ) h2
  have h0 : analyticOrderAt ψ.LFunction ρ ≠ 0 := by
    rw [ne_eq, analyticOrderAt_eq_zero]
    push Not
    exact ⟨hent ρ (Set.mem_univ _), hρ⟩
  have h1 : 1 ≤ analyticOrderNatAt ψ.LFunction ρ := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast]
    rw [← hn] at h0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)
  exact_mod_cast h1

/-- For large `X` the exceptional family with modulus bounded by `M` is empty.
Same proof as `LeanLab.LPZ2007.Decomp407a.bounded_moduli_empty`. -/
private theorem bounded_moduli_empty637 (H T M : ℝ) :
    ∃ X0 : ℝ, ∀ X P : ℝ, X0 ≤ X → P ≤ M → EZero X H T P = ∅ := by
  let S := EZero (Real.exp 1) 1 T M
  have hfinite : S.Finite := ZeroFamily373.EZero_finite _ _ _ _
  have hlim : Filter.Tendsto (fun X : ℝ => H / Real.log X) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hgap : ∀ᶠ X : ℝ in Filter.atTop, ∀ z ∈ S, H / Real.log X < 1 - z.2.2.re := by
    apply hfinite.eventually_all.2
    intro z hz
    have hlt := ZeroFamily373.primitive_zero_re_lt_one hz.1 z.2.1 hz.2.2.1 hz.2.2.2.1
    exact hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 - z.2.2.re))
  have hsmall : ∀ᶠ X : ℝ in Filter.atTop, H / Real.log X < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 (hgap.and hsmall)
  refine ⟨X0, fun X P hX hP => Set.eq_empty_iff_forall_notMem.2 ?_⟩
  intro z hz
  obtain ⟨hg, hs⟩ := hX0 X hX
  have hzS : z ∈ S := by
    refine ⟨hz.1, hz.2.1.trans hP, hz.2.2.1, hz.2.2.2.1, ?_, hz.2.2.2.2.2⟩
    simp only [Real.log_exp, div_one, sub_self]
    linarith [hz.2.2.2.2.1]
  have := hg z hzS
  linarith [hz.2.2.2.2.1]

/-- Jutila 1977 page 51, Lemma 8 at the height mesh of display 3.1, with analytic multiplicity.
The shrinking disc count bounds every finite set in one character window. -/
private theorem local_window_multiplicity637 :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
        ∀ u : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ w ∈ u, w ∈ EZero X H T P) →
          (∀ w ∈ u,
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ ∧
            |z.2.2.im - w.2.2.im| < 1 / Real.log (P ^ 2 * T)) →
          (u.card : ℝ) ≤ ∑ w ∈ u, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ) ∧
            (∑ w ∈ u, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ)) ≤ C * (H + 1) := by
  classical
  obtain ⟨B, hB, hb⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal
  have hzlog : 0 ≤ Real.log (2 * LeanLab.PNTPort.DirichletZF.Z) :=
    Real.log_nonneg (by linarith [LeanLab.PNTPort.DirichletZF.one_le_Z])
  refine ⟨B * (5 + Real.log (2 * LeanLab.PNTPort.DirichletZF.Z)) + 1, by positivity, ?_⟩
  intro H T hH hT
  obtain ⟨Y, hY⟩ := bounded_moduli_empty637 H T (Real.exp 32)
  have hlim : Filter.Tendsto (fun X : ℝ => H / Real.log X) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  obtain ⟨W, hW⟩ := Filter.eventually_atTop.1 (hlim.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  refine ⟨max 2 (max Y W), ?_⟩
  intro X P hX hP hTP hPX z hz u hu hnear
  rcases z with ⟨q, χ, ρ⟩
  have hX1 : 1 < X := by linarith [le_trans (le_max_left 2 (max Y W)) hX]
  have hYW := (le_max_right 2 (max Y W)).trans hX
  have hsmall := hW X ((le_max_right _ _).trans hYW)
  obtain ⟨hq', hqP, hp, hzero, hre, him⟩ := hz
  change 1 ≤ q at hq'
  have : NeZero q := ⟨by omega⟩
  have hqbig : Real.exp 32 < (q : ℝ) := by
    by_contra! h
    have hmem : (⟨q, χ, ρ⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) ∈
        EZero X H T (Real.exp 32) := ⟨hq', h, hp, hzero, hre, him⟩
    rw [hY X (Real.exp 32) ((le_max_left _ _).trans hYW) le_rfl] at hmem
    exact hmem
  have hχ : χ ≠ 1 := by
    intro he
    rw [DirichletCharacter.isPrimitive_def, he, DirichletCharacter.conductor_one] at hp
    simp only at hp
    have h1 : q = 1 := hp.symm
    rw [h1, Nat.cast_one] at hqbig
    linarith [Real.add_one_le_exp (32 : ℝ)]
  let D := P ^ 2 * T
  have hDP : P ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (sq_nonneg P) (sub_nonneg.mpr hT)]
  have hLD : 32 < Real.log D := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (hqbig.trans_le (hqP.trans hDP))
  have hmesh : 1 / Real.log D ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) hLD.le
  let r := H / Real.log X + 2 / Real.log D
  have hmeshpos : 0 < 1 / Real.log D := one_div_pos.mpr (by linarith)
  have hr : 0 < r := by dsimp [r]; positivity [Real.log_pos hX1]
  have hdbl : 2 / Real.log D = 2 * (1 / Real.log D) := by ring
  have hr8 : r ≤ 1 / 8 := by
    rw [show r = H / Real.log X + 2 / Real.log D from rfl, hdbl]
    linarith only [hsmall, hmesh]
  let S := u.image (fun w => w.2.2)
  have hpair : ∀ w ∈ u, ∃ ξ : ℂ, w = ⟨q, χ, ξ⟩ := by
    rintro ⟨s, ψ, ξ⟩ hw
    have he := (hnear _ hw).1
    cases he
    exact ⟨_, rfl⟩
  have hinj : Set.InjOn (fun w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ => w.2.2) u := by
    intro v hv w hw he
    obtain ⟨a, rfl⟩ := hpair v hv
    obtain ⟨b, rfl⟩ := hpair w hw
    change a = b at he
    subst b
    rfl
  have hS : ∀ ξ ∈ S, χ.LFunction ξ = 0 ∧ ‖ξ - (1 + Complex.I * ρ.im)‖ ≤ r := by
    intro ξ hξ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hξ
    obtain ⟨ξ, rfl⟩ := hpair w hw
    obtain ⟨_, _, hprim, hf, hleft, _⟩ := hu _ hw
    have hright := ZeroFamily373.primitive_zero_re_lt_one hq' χ hprim hf
    have hdist := (hnear _ hw).2
    change |ρ.im - ξ.im| < 1 / Real.log D at hdist
    have hq0 : q ≠ 0 := NeZero.ne _
    refine ⟨by simpa [Lfun, hq0] using hf, ?_⟩
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      mul_zero, add_zero, zero_add, sub_self]
    rw [abs_of_nonpos (by linarith : ξ.re - 1 ≤ 0), abs_sub_comm ξ.im ρ.im]
    change 1 - H / Real.log X ≤ ξ.re at hleft
    rw [show r = H / Real.log X + 2 / Real.log D from rfl, hdbl]
    linarith only [hleft, hdist, hmeshpos]
  have hmult : (S.card : ℝ) ≤ ∑ ξ ∈ S, (analyticOrderNatAt χ.LFunction ξ : ℝ) := by
    calc
      _ = ∑ _ξ ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun ξ hξ => one_le_mult637 hχ (hS ξ hξ).1
  have hw := width_cost_le hX1 (by linarith : 0 ≤ H) hT hP hTP hPX
    (show 1 ≤ (q : ℝ) by exact_mod_cast hq') hqP him
  change r * Real.log ((q : ℝ) * (|ρ.im| + 3)) + 1 ≤ 5 * (H + 1) at hw
  have hbt : Real.log (LeanLab.PNTPort.DirichletZF.Bt q ρ.im) =
      Real.log ((q : ℝ) * (|ρ.im| + 3)) + Real.log (2 * LeanLab.PNTPort.DirichletZF.Z) := by
    rw [← Real.log_mul (by positivity) (by positivity [LeanLab.PNTPort.DirichletZF.Z_pos])]
    unfold LeanLab.PNTPort.DirichletZF.Bt
    congr 1
    ring
  have hweight : (∑ w ∈ u, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℝ)) =
      ∑ ξ ∈ S, (analyticOrderNatAt χ.LFunction ξ : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨ξ, rfl⟩ := hpair w hw
    have hf : Lfun χ = χ.LFunction := by funext z; simp [Lfun, NeZero.ne q]
    change (analyticOrderNatAt (Lfun χ) ξ : ℝ) = _
    rw [hf]
  rw [hweight, ← Finset.card_image_of_injOn hinj]
  refine ⟨hmult, (hb q χ hχ ρ.im r hr hr8 S hS).trans ?_⟩
  rw [hbt, mul_add]
  have hz := mul_le_mul_of_nonneg_right (show r ≤ H + 1 by linarith) hzlog
  have hm : 1 + (r * Real.log ((q : ℝ) * (|ρ.im| + 3)) +
      r * Real.log (2 * LeanLab.PNTPort.DirichletZF.Z)) ≤
      (5 + Real.log (2 * LeanLab.PNTPort.DirichletZF.Z)) * (H + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hm hB]

/-- Jutila 1977 page 51, Lemma 8, specialized to the display 3.1 scale.
The union of the neighboring height cells has bounded local zero count.
Enlarge the square to include both the exceptional strip and these cells.
This counts distinct zeros, which is weaker than counting multiplicity. -/
theorem local_window_count :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
        ∀ u : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ w ∈ u, w ∈ EZero X H T P) →
          (∀ w ∈ u,
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ ∧
            |z.2.2.im - w.2.2.im| < 1 / Real.log (P ^ 2 * T)) →
          (u.card : ℝ) ≤ C * (H + 1) := by
  obtain ⟨C, hC, Hc⟩ := local_window_multiplicity637
  refine ⟨C, hC, fun H T hH hT => ?_⟩
  obtain ⟨Y, hY⟩ := Hc H T hH hT
  refine ⟨Y, fun X P hX hp htp hpx z hz u hu hnear => ?_⟩
  have h := hY X P hX hp htp hpx z hz u hu hnear
  exact h.1.trans h.2

/-- Jutila page 51, display 3.1, extraction from the local count.
The maximal packing is an alternative to taking the larger parity class.
The local window count is the hypothesis `hlocal`, proved above. -/
theorem extraction_of_local_count
    (hlocal : ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∀ z ∈ EZero X H T P,
        ∀ u : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ w ∈ u, w ∈ EZero X H T P) →
          (∀ w ∈ u,
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ ∧
            |z.2.2.im - w.2.2.im| < 1 / Real.log (P ^ 2 * T)) →
          (u.card : ℝ) ≤ C * (H + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ,
      ∀ X P : ℝ, X0 ≤ X → 2 ≤ P → T ≤ P → P ≤ Real.sqrt X →
        ∃ s : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ s, z ∈ EZero X H T P) ∧
          (∀ z ∈ s, ∀ w ∈ s, z ≠ w →
            (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
              1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) ∧
          ((EZero X H T P).ncard : ℝ) ≤ C * (H + 1) * s.card := by
  classical
  obtain ⟨C, hC, hc⟩ := hlocal
  refine ⟨C, hC, fun H T hH hT => ?_⟩
  obtain ⟨X0, hx⟩ := hc H T hH hT
  refine ⟨X0, fun X P hX hP hTP hPX => ?_⟩
  let u := (ZeroFamily373.EZero_finite X H T P).toFinset
  let R := fun z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ =>
    (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨w.1, w.2.1⟩ ∨
      1 / Real.log (P ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|
  have hlog : 0 < Real.log (P ^ 2 * T) := by
    apply Real.log_pos
    nlinarith
  have hsymm : ∀ {z w}, R z w → R w z := by
    intro z w h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by simpa only [abs_sub_comm] using h)
  have hirr : ∀ z, ¬ R z z := by
    intro z h
    rcases h with h | h
    · exact h rfl
    · simp only [sub_self, abs_zero] at h
      exact (one_div_pos.mpr hlog).not_ge h
  obtain ⟨s, hsu, hsep, hcard⟩ := Selection637.packing u R (@hsymm) hirr (C * (H + 1)) (by
    intro z hz v hv hvR
    apply hx X P hX hP hTP hPX z (by simpa [u] using hz) v
    · intro w hw
      simpa [u] using hv hw
    · intro w hw
      have hn := hvR w hw
      dsimp only [R] at hn
      push Not at hn
      exact hn)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z hz
    simpa [u] using hsu hz
  · intro z hz w hw hne heq
    exact (hsep hz hw hne).resolve_left (not_not.mpr heq)
  · rw [Set.ncard_eq_toFinset_card _ (ZeroFamily373.EZero_finite X H T P)]
    exact hcard

end LeanLab.LPZ2007.Extraction637

