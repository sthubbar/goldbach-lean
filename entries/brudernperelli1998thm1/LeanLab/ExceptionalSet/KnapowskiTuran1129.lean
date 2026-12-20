module

public import LeanLab.ExceptionalSet.KnapowskiSplit1129
public import LeanLab.ExceptionalSet.SPLIT_SPLIT_knapowski_sections3to6_1129_824

/-!
Knapowski 1962, sections 2 to 6, the LEAF `leaf_knapowski_display64_1129`,
split. PARTIAL and COARSE split, said plainly: the integral `J_r`, lemma (i),
lemma (iii) and displays (3.6), (4.2), (5.1), (6.1), (6.2) are NOT formalized
one by one. They stay inside one coarse LEAF,
`leaf_knapowski_sections3to6_1129`, and no Lean definition of `J_r` is given.

Source read on the rendered page images, pages 169, 170 and 175:
S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178.

Contents.
* `leaf_turan_second_main1129`, LEAF HARD: Turan's second main theorem in the
  improved form of Sos and Turan, displays (1.5), (1.6) page 169, as printed,
  constant 23. The lab has only the special case `g = M` with constant `1/50`,
  `LeanLab.Linnik.Decomp1532b.turan_power_sum_lower_bound`. Not used by the
  assembly below, because the objects it is applied to in (6.1) are not yet
  defined in Lean.
* `turan_display61_1129`, PROVED, CONDITIONAL ON the Turan statement taken as
  a hypothesis: the parameter choice `g = c₁₂ λ'`, `M = c₉ λ'` of display
  (6.1) page 175, with the base `c₉ / (23 c₁₃)`, `c₁₃ = c₁₂ + c₉`.
* `Display63_1129`, a statement: display (6.3) page 175 in the primed
  variables of lemma (i) page 170.
* `primePowSum_mono1129`, `display64_of_display63_1129`, PROVED: the step from
  (6.3) to (6.4) on page 175, with `c₃₁ = c₂₇ / 2`, `c₃₂ = 2 c₂₈`,
  `c₃₃ = 2 c₂₉`.
* `log_compare1129`, PROVED: the remark `log kU' ≤ 2 log kU`,
  `log kU ≤ 2 log kU'` after (6.3), for `k ≥ (1 + 2 e^(5α))^2`.
* `leaf_knapowski_lemma_i_1129`, LEAF MEDIUM: lemma (i) page 170.
* `leaf_knapowski_lemma_iii_1129`, LEAF HARD: lemma (iii) page 171, display
  (2.5), the zero count. Not used by the assembly, like the Turan LEAF.
* `leaf_knapowski_sections3to6_1129`, LEAF HARD, coarse: lemma (iii) and
  displays (3.6), (4.2), (5.1), (6.1), (6.2), (6.3) for a zero as in lemma (i).
* `display63_of_pieces1129`, `knapowski_display64_of_pieces1129`,
  `knapowski_display64_of_lemma_i_and_sections1129`, PROVED: the last has
  conclusion `type_of%` of the parent LEAF and takes the two LEAFs above as
  hypotheses.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex

/-- Radius choice on a short interval: for every `δ > 0` the product gap is at
least `(δ/2)^n / 2^(n-1)` somewhere in `[ρ, ρ+δ]`. Chebyshev step of Vaughan
Vol.3 p.351 applied on the interval `[ρ, ρ+δ]` instead of `[1/2, 1]`. -/
private theorem exists_radius_gap_short {n : ℕ} (a : Fin n → ℝ) {ρ δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Icc ρ (ρ + δ), (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ i, |r - a i| := by
  classical
  let p : ℝ[X] := ∏ i, (X - C (a i))
  let l : ℝ[X] := C (δ / 2) * X + C (ρ + δ / 2)
  let q : ℝ[X] := p.comp l
  have hp : p.Monic := monic_prod_X_sub_C a univ
  have hpn : p.natDegree = n := by
    dsimp [p]
    rw [natDegree_prod _ _ (fun i _ => (monic_X_sub_C (a i)).ne_zero)]
    simp
  have hcδ : (δ / 2) ≠ 0 := by positivity
  have hln : l.natDegree = 1 := natDegree_linear hcδ
  have hqn : q.natDegree = n := by simp only [q, natDegree_comp, hpn, hln, mul_one]
  have hqc : q.coeff n = (δ / 2) ^ n := by
    calc q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hqn]
      _ = (δ / 2) ^ n := by
        dsimp [q]
        rw [leadingCoeff_comp (by rw [hln]; omega), hp.leadingCoeff, one_mul, hpn]
        rw [show l.leadingCoeff = (δ / 2 : ℝ) from leadingCoeff_linear hcδ]
  obtain ⟨x, hx, hval⟩ := LeanLab.Linnik.Decomp1532b2.exists_large_polynomial_value q n
    (degree_le_of_natDegree_le (by omega)) (by rw [hqc]; positivity)
  refine ⟨δ / 2 * x + (ρ + δ / 2), ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
  have he : |q.eval x| = ∏ i, |δ / 2 * x + (ρ + δ / 2) - a i| := by
    simp only [q, p, l, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_prod,
      eval_sub, abs_prod]
  rw [hqc, he] at hval
  exact hval

/-- Vaughan Vol.3 p.352 denominator estimate, with the radius only assumed in
`[0, 1]` instead of `[1/2, 1]`. -/
private theorem prefix_circle_norm_ge_short (z : ℕ → ℂ) (n k : ℕ) {r D : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ j < n, ‖z j‖ ≤ 1)
    (hgap : D ≤ ∏ j ∈ range n, |r - ‖z j‖|) (hk : k ≤ n)
    (u : ℂ) (hu : ‖u‖ = r) :
    D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z k).eval u‖ := by
  simp only [LeanLab.Linnik.Decomp1532b2.rootPrefix, eval_prod, eval_sub, eval_X, eval_C,
    norm_prod]
  calc D ≤ ∏ j ∈ range k, |r - ‖z j‖| := by
        apply hgap.trans
        exact prod_le_prod_of_subset_of_le_one₀ (range_mono hk) (fun j _ => abs_nonneg _)
          (fun j hj _ => abs_le.mpr
            ⟨by linarith [hz j (mem_range.mp hj), hr.1],
             by linarith [norm_nonneg (z j), hr.2]⟩)
    _ ≤ _ := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
        rw [← hu]; exact abs_norm_sub_norm_le u (z j))

/-- Vaughan Vol.3 p.352 coefficient estimate with the radius kept: `(1/r)^M / D`
instead of `2^M / D`. -/
private theorem circleNewtonCoeff_norm_le_short (z : ℕ → ℂ) (M k : ℕ) {r D : ℝ}
    (hr : 0 < r) (hD : 0 < D)
    (hgap : ∀ u : ℂ, ‖u‖ = r →
      D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u‖) :
    ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤ (1 / r) ^ M / D := by
  have hb : ∀ u ∈ sphere (0 : ℂ) r,
      ‖(u ^ (M + 1) * (LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u)⁻¹‖ ≤
        1 / (r ^ (M + 1) * D) := by
    intro u hu
    have hun : ‖u‖ = r := by simpa using hu
    rw [norm_inv, norm_mul, norm_pow, hun]
    rw [one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hgap u hun) (by positivity))
  have hc := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hb
  have he : ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤
      r * (1 / (r ^ (M + 1) * D)) := by
    simpa only [LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient, neg_mul, norm_neg,
      smul_eq_mul] using hc
  refine he.trans (le_of_eq ?_)
  rw [pow_succ, div_pow, one_pow]
  field_simp

/-- Sos-Turan form of Turan's second main theorem, interpolant stage: for `n`
points in the unit disc, one of unit norm, a shift `M + 1` and a radius
interval `[ρ, ρ + δ]`, the power sums at the `n` consecutive exponents
`M + 1 + j` are bounded below by `ρ^M δ^n / 2^(3n-1)` at the best `j`.
Radius choice and coefficient bound of Vaughan Vol.3 pp.351 to 353, with the
radius kept as a free parameter. -/
private theorem turan_shift_core {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hunit : ∃ i, ‖z i‖ = 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hρδ : ρ + δ ≤ 1) (M : ℕ) :
    ∃ j : Fin n, ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) ≤ ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
  classical
  obtain ⟨r, hr, hgap⟩ := exists_radius_gap_short (fun i => ‖z i‖) (ρ := ρ) (δ := δ) hδ
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 hρδ
  have hDpos : 0 < (δ / 2) ^ n / 2 ^ (n - 1) := by
    have h1 : (0 : ℝ) < (δ / 2) ^ n := by positivity
    have h2 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    exact div_pos h1 h2
  let w : ℕ → ℂ := fun j => if hj : j < n then z ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < n) : w j = z ⟨j, hj⟩ := dite_eq_left hj
  have hwz : ∀ j < n, ‖w j‖ ≤ 1 := fun j hj => by rw [hw j hj]; exact hz _
  have hgap' : (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ j ∈ range n, |r - ‖w j‖| := by
    rw [prod_range]
    simpa only [w, Fin.isLt, dite_true] using hgap
  have hwcircle : ∀ j < n, ‖w j‖ ≠ r := by
    intro j hj he
    have he0 : (∏ i ∈ range n, |r - ‖w i‖|) = 0 :=
      prod_eq_zero (mem_range.mpr hj) (by rw [he]; simp)
    rw [he0] at hgap'
    exact (not_le_of_gt hDpos) hgap'
  let c : ℕ → ℂ := LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient w M r
  let P : ℂ[X] := ∑ k ∈ range n, C (c k) * LeanLab.Linnik.Decomp1532b2.rootPrefix w k
  have hPn : P.natDegree < n := LeanLab.Linnik.Decomp1532b2.newton_sum_natDegree_lt w c hn
  have hcp : ∀ k < n, ‖c k‖ ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) := by
    intro k hk
    have hgapk : ∀ u : ℂ, ‖u‖ = r →
        (δ / 2) ^ n / 2 ^ (n - 1) ≤
          ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix w (k + 1)).eval u‖ :=
      fun u hu => prefix_circle_norm_ge_short w n (k + 1) ⟨hr0.le, hr1⟩ hwz hgap' (by omega) u hu
    refine (circleNewtonCoeff_norm_le_short w M k hr0 hDpos hgapk).trans ?_
    gcongr
    exact hr.1
  let J : Finset (Fin n) := univ.filter (fun i => r < ‖z i‖)
  have hJne : J.Nonempty :=
    LeanLab.Linnik.Decomp1532b2.radius_outer_nonempty z hunit hr1 hDpos hgap
  have hident : ∀ i : Fin n, z i ^ (M + 1) * (∑ j : Fin n, P.coeff j.val * z i ^ j.val) =
      if i ∈ J then 1 else 0 := by
    intro i
    have hp : (∑ j : Fin n, P.coeff j.val * z i ^ j.val) = P.eval (z i) := by
      rw [← sum_range (fun j : ℕ => P.coeff j * z i ^ j)]
      exact (eval_eq_sum_range' hPn (z i)).symm
    rw [hp]
    have hi := LeanLab.Linnik.Decomp1532b2.circle_newton_interpolates w M n hr0 hwcircle i.val i.isLt
    rw [hw i.val i.isLt] at hi
    simpa only [J, mem_filter, mem_univ, true_and, P, eval_finsetSum, eval_mul, eval_C, c]
      using hi
  have hB : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have h1 : (0 : ℝ) < ρ ^ M := by positivity
    have h2 : (0 : ℝ) < δ ^ n := by positivity
    positivity
  have hcoeff : (∑ j : Fin n, ‖P.coeff j.val‖) ≤ 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have hb := LeanLab.Linnik.Decomp1532b2.newton_sum_coeff_norm w c n (by positivity :
      (0 : ℝ) ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1))) hwz hcp
    have h2 : (∑ j : Fin n, ‖P.coeff j.val‖) ≤
        (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) * 2 ^ n := by
      rw [← sum_range (fun j : ℕ => ‖P.coeff j‖)]
      exact hb
    refine h2.trans (le_of_eq ?_)
    have h3 : (2 : ℝ) ^ (3 * n - 1) = 2 ^ (2 * n - 1) * 2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hd : (δ / 2) ^ n = δ ^ n / 2 ^ n := by rw [div_pow]
    have hρ : (1 / ρ) ^ M = 1 / ρ ^ M := by rw [div_pow, one_pow]
    rw [hd, hρ, h3]
    field_simp
    rw [← pow_add]
    congr 1
    omega
  have hJeq : ‖∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val‖
      = (J.card : ℝ) := by
    have h1 : (∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val)
        = (J.card : ℂ) := by
      simp_rw [one_mul, hident]
      simp only [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      simp [univ_inter]
    rw [h1, Complex.norm_natCast]
  have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hJne.card_pos
  obtain ⟨j, hj⟩ := LeanLab.Linnik.Decomp1532b.power_sum_lower_bound_of_interpolant hn z
    (fun _ => 1) (fun j => P.coeff j.val) M hB hcoeff (le_of_eq hJeq.symm)
  have hj' : (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
    simpa using hj
  have hBpos : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := hB
  have h2 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) := by
    gcongr
  have h3 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) = ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) := by
    field_simp
  refine ⟨j, ?_⟩
  rw [← h3]
  exact h2.trans hj'

/-- The Turan allowance `x log (23 (c + x) / x)` is monotone in `x > 0`: the
extra factor `M / N` in the leaf's exponent is what pays for the window. -/
private theorem arith_allow_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    a * Real.log (23 * (c + a) / a) ≤ b * Real.log (23 * (c + b) / b) := by
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * Real.log (23 * (c + y) / y))
      (Real.log (23 * (c + x) / x) - c / (c + x)) x := by
    intro x hx
    have hx' : x ≠ 0 := hx.ne'
    have hnum : HasDerivAt (fun y : ℝ => 23 * (c + y)) 23 x := by
      have h2 : HasDerivAt (fun y : ℝ => c + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add c
      simpa using h2.const_mul (23 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => 23 * (c + y) / y) (23 / x - 23 * (c + x) / x ^ 2) x := by
      have h3 := hnum.div (hasDerivAt_id x) hx'
      simp only [id] at h3
      have hfun : ((fun y : ℝ => 23 * (c + y)) / id) = fun y => 23 * (c + y) / y := by
        funext y; rfl
      rw [hfun] at h3
      convert h3 using 1
      field_simp
    have h4 := hq.log (by positivity : 23 * (c + x) / x ≠ 0)
    have hval : (23 / x - 23 * (c + x) / x ^ 2) / (23 * (c + x) / x)
        = 1 / (c + x) - 1 / x := by
      have h1 : (0:ℝ) < 23 * (c + x) / x := by positivity
      field_simp
    rw [hval] at h4
    have h5 := (hasDerivAt_id x).mul h4
    have hfun : id * (fun y : ℝ => Real.log (23 * (c + y) / y))
        = fun y => y * Real.log (23 * (c + y) / y) := by
      funext y; rfl
    rw [hfun] at h5
    have hval2 : 1 * Real.log (23 * (c + x) / x) + id x * (1 / (c + x) - 1 / x)
        = Real.log (23 * (c + x) / x) - c / (c + x) := by
      simp only [id]
      field_simp
      ring
    rw [hval2] at h5
    exact h5
  have hcont : ContinuousOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    apply ContinuousOn.mul continuousOn_id
    refine ContinuousOn.log ?_ (fun x hx => ?_)
    · exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div continuousOn_id
        (fun x hx => hx.ne')
    · have hx0 : (0:ℝ) < x := hx
      positivity
  have hmono : MonotoneOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont
      (f' := fun x => Real.log (23 * (c + x) / x) - c / (c + x)) ?_ ?_
    · intro x hx
      exact (hderiv x (by simpa using hx)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      have hlog : (1:ℝ) ≤ Real.log (23 * (c + x) / x) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have h2 : (3:ℝ) ≤ 23 * (c + x) / x := by
          rw [le_div_iff₀ hx0]
          nlinarith [mul_nonneg hc hx0.le]
        linarith [Real.exp_one_lt_three]
      have hc1 : c / (c + x) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  exact hmono (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (lt_of_lt_of_le ha hab)) hab

/-- The exponent comparison at natural arguments: the cost of the `N` power
sums at the shift `s` and the `N`-point radius gap is below the allowance
`N log (23 (s + N - 1) / N)` with the constant 23. Split at `s + N = 19`. -/
private theorem log_arith_core {s N : ℕ} (hs : 0 < s) (hN : 0 < N) :
    ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
      + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
      + (3 * (N : ℝ) - 1) * Real.log 2
      ≤ (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hsR : (0:ℝ) < (s:ℝ) := by linarith
  have hNR : (0:ℝ) < (N:ℝ) := by linarith
  have hWs : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  have hWs1 : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
  by_cases h19 : 19 ≤ s + N
  · have hlog1 : Real.log (((s + N : ℕ) : ℝ) / (s:ℝ)) ≤ (N:ℝ) / (s:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (x := ((s + N : ℕ) : ℝ) / (s:ℝ)) (by positivity)
      rw [hWs] at h ⊢
      have he : ((s:ℝ) + N) / (s:ℝ) - 1 = (N:ℝ) / (s:ℝ) := by
        field_simp
        ring
      linarith
    have hstep1 : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
        ≤ (N:ℝ) - (N:ℝ) / (s:ℝ) := by
      have h0 : (0:ℝ) ≤ (s:ℝ) - 1 := by linarith
      calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          ≤ ((s:ℝ) - 1) * ((N:ℝ) / (s:ℝ)) := mul_le_mul_of_nonneg_left hlog1 h0
        _ = (N:ℝ) - (N:ℝ) / (s:ℝ) := by field_simp
    have h8e : Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2
        = Real.log (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) := by
      have hW : (0:ℝ) < ((s + N : ℕ) : ℝ) / (N:ℝ) := by positivity
      rw [show (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ)))
            = 8 * (Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) by ring]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hW.ne', Real.log_exp 1]
      have h3 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith
    have hmul : (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
        ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
      rw [h8e]
      apply mul_le_mul_of_nonneg_left _ hNR.le
      apply Real.log_le_log (by positivity)
      rw [hWs, hWs1]
      have hW19 : (19:ℝ) ≤ (s:ℝ) + (N:ℝ) := by exact_mod_cast h19
      have hmain : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) ≤ 23 * ((s:ℝ) + N - 1) := by
        nlinarith [Real.exp_one_lt_d9, hW19]
      have h2 : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) / (N:ℝ)
          ≤ 23 * ((s:ℝ) + N - 1) / (N:ℝ) := by
        gcongr
      simpa only [mul_div_assoc] using h2
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + (3 * (N:ℝ) - 1) * Real.log 2
        ≤ ((N:ℝ) - (N:ℝ) / (s:ℝ)) + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
            + (3 * (N:ℝ) - 1) * Real.log 2 := by linarith
      _ ≤ (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
            - (N:ℝ) / (s:ℝ) := by nlinarith [hlog2]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) - (N:ℝ) / (s:ℝ) := by
          linarith [hmul]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
          have h0 : (0:ℝ) ≤ (N:ℝ) / (s:ℝ) := by positivity
          linarith
  · have h18 : s + N ≤ 18 := by omega
    have hs17 : s ≤ 17 := by omega
    have hN17 : N ≤ 17 := by omega
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by linarith
    have e1 : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)) := by
      rw [Real.log_pow, Nat.cast_sub hs]; ring
    have e2 : (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) := by
      rw [Real.log_pow]
    have e3 : (3 * (N : ℝ) - 1) * Real.log 2 = Real.log (2 ^ (3 * N - 1)) := by
      rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    have e4 : Real.log ((23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N)
        = (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Real.log_pow]
    have hAB : (((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
          * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)
        ≤ (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N := by
      rw [hWs, hWs1]
      interval_cases s <;> interval_cases N <;> norm_num
    have hL : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        + (3 * (N : ℝ) - 1) * Real.log 2
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
            * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)) := by
      rw [e1, e2, e3, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      try ring
    rw [hL]
    exact (Real.log_le_log (by positivity) hAB).trans (le_of_eq e4)

/-- The exponent comparison in the form the leaf needs: at `s = ⌈g⌉` and a real
window length `M ≥ N` the leaf's bound is below the interpolation output. -/
private theorem arith_main {N : ℕ} (hN : 0 < N) {g M : ℝ} (hg : 0 < g) (hNM : (N : ℝ) ≤ M) :
    (M / (23 * (g + M))) ^ M ≤
      ((Nat.ceil g : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ (Nat.ceil g - 1)
        * (((N : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ N / 2 ^ (3 * N - 1)) := by
  set s : ℕ := Nat.ceil g with hsdef
  have hs : 0 < s := Nat.ceil_pos.mpr hg
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hM1 : (0:ℝ) < M := lt_of_lt_of_le hNR hNM
  have hgs : (s:ℝ) - 1 ≤ g := by
    have h := Nat.ceil_lt_add_one (a := g) hg.le
    have h3 : (s:ℝ) < g + 1 := by
      rw [hsdef]
      exact_mod_cast h
    linarith
  have hmono1 : (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) ≤ M * Real.log (23 * (g + M) / M) := by
    have h := arith_allow_mono (c := g) (a := (N:ℝ)) (b := M) hg.le hNR hNM
    simpa only using h
  have hmono2 : (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ))
      ≤ (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hNR.le
    have hc : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + N - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
    rw [hc]
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by
      have h2 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
      linarith
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  have hcore := log_arith_core hs hN
  have hkey : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
      + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
      + (3 * (N:ℝ) - 1) * Real.log 2 ≤ M * Real.log (23 * (g + M) / M) := by
    linarith
  have hLpos : (0:ℝ) < M / (23 * (g + M)) := by positivity
  have hRpos : (0:ℝ) < ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
      * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)) := by positivity
  have hlogL : Real.log (M / (23 * (g + M))) = - Real.log (23 * (g + M) / M) := by
    rw [Real.log_div hM1.ne' (by positivity), Real.log_div (by positivity) hM1.ne']
    ring
  have hlogR : Real.log (((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
        * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)))
      = - (((s:ℝ) - 1) * Real.log (((s:ℝ) + (N:ℝ)) / (s:ℝ))
          + (N:ℝ) * Real.log (((s:ℝ) + (N:ℝ)) / (N:ℝ))
          + (3 * (N:ℝ) - 1) * Real.log 2) := by
    have hP : (0:ℝ) < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hQ : (0:ℝ) < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hZ : (0:ℝ) < 2 ^ (3 * N - 1) := by positivity
    have hSN : (0:ℝ) < (s:ℝ) + (N:ℝ) := by positivity
    have hQN : (0:ℝ) < ((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1) := by positivity
    rw [Real.log_mul (pow_ne_zero _ hP.ne') hQN.ne']
    rw [Real.log_div (pow_ne_zero _ hQ.ne') hZ.ne']
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    rw [Real.log_div hsR.ne' hSN.ne', Real.log_div hNR.ne' hSN.ne',
      Real.log_div hSN.ne' hsR.ne', Real.log_div hSN.ne' hNR.ne']
    rw [Nat.cast_sub hs]
    have hN31 : ((3 * N - 1 : ℕ) : ℝ) = 3 * (N:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    rw [hN31]
    ring
  have hsN : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  rw [hsN] at hkey
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hLpos M) hRpos, Real.log_rpow hLpos]
  rw [hlogL, hlogR]
  linarith

/-- LEAF: Knapowski 1962 page 169, displays (1.5) and (1.6), Turan's second
main theorem in the improved form cited there to Sos and Turan, reference [6],
original form theorem X of Turan's book, reference [7]. Class HARD. As printed:
if `|z₁| ≥ |z₂| ≥ ... ≥ |z_N|` are arbitrary complex, `g > 0` arbitrary and
`N ≤ M`, then there is an integer `κ` with `g ≤ κ ≤ g + M` and
`|z₁^κ + ... + z_N^κ| ≥ (M / (23 (g + M)))^M |z₁|^κ`.
Here `g` and `M` are real, as in the use at display (6.1) where
`M = c₉ λ'`, and `N ≥ 1` so that `z₁` exists.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_turan_second_main1129 {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M) :
    ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  classical
  have hNe : NeZero N := ⟨hN.ne'⟩
  haveI := hNe
  by_cases hR : ‖z ⟨0, hN⟩‖ = 0
  · have hzero : ∀ i : Fin N, z i = 0 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hR] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hκ : 0 < Nat.ceil g := Nat.ceil_pos.mpr hg
    refine ⟨Nat.ceil g, Nat.le_ceil g, ?_, ?_⟩
    · have h2 : ((Nat.ceil g : ℕ) : ℝ) < g + 1 := Nat.ceil_lt_add_one hg.le
      have h3 : (1:ℝ) ≤ M := le_trans (by exact_mod_cast hN) hNM
      linarith
    · have hsum : (∑ i, z i ^ Nat.ceil g) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hzero i]
        exact zero_pow hκ.ne'
      rw [hsum, norm_zero, hR, zero_pow hκ.ne', mul_zero]
  · have hRpos : 0 < ‖z ⟨0, hN⟩‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    set s : ℕ := Nat.ceil g with hsdef
    have hs : 0 < s := Nat.ceil_pos.mpr hg
    have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
    set w : Fin N → ℂ := fun i => z i / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) with hwdef
    have hwz : ∀ i, ‖w i‖ ≤ 1 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [div_le_one hRpos]
      exact h1
    have hw1 : ∃ i, ‖w i‖ = 1 := by
      refine ⟨⟨0, hN⟩, ?_⟩
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      exact div_self hRpos.ne'
    have hρ : 0 < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hδ : 0 < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hρδ : (s:ℝ) / ((s:ℝ) + (N:ℝ)) + (N:ℝ) / ((s:ℝ) + (N:ℝ)) ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]
    obtain ⟨j, hj⟩ := turan_shift_core hN w hwz hw1 hρ hδ hρδ (s - 1)
    have hexp : s - 1 + 1 + j.val = s + j.val := by omega
    rw [hexp] at hj
    refine ⟨s + j.val, ?_, ?_, ?_⟩
    · have h1 := Nat.le_ceil g
      have h2 : ((s:ℕ):ℝ) ≤ ((s + j.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right s j.val
      linarith
    · have h2g : (s:ℝ) - 1 ≤ g := by
        have h := Nat.ceil_lt_add_one (a := g) hg.le
        have h3 : (s:ℝ) < g + 1 := by rw [hsdef]; exact_mod_cast h
        linarith
      have h3j : ((j.val : ℕ) : ℝ) ≤ (N:ℝ) - 1 := by
        have h4 : j.val < N := j.isLt
        have h5 : (j.val : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h4
        linarith
      have h4 : ((s + j.val : ℕ) : ℝ) = (s:ℝ) + (j.val : ℝ) := by push_cast; try ring
      rw [h4]
      linarith
    · have hsum : (∑ i, w i ^ (s + j.val))
          = (∑ i, z i ^ (s + j.val)) / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) ^ (s + j.val) := by
        rw [hwdef]
        simp only [div_pow]
        rw [Finset.sum_div]
      have hnorm : ‖∑ i, w i ^ (s + j.val)‖
          = ‖∑ i, z i ^ (s + j.val)‖ / ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
        rw [hsum, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [hnorm] at hj
      have hRk : 0 < ‖z ⟨0, hN⟩‖ ^ (s + j.val) := pow_pos hRpos _
      have harith := arith_main hN hg hNM
      have harith' : (M / (23 * (g + M))) ^ M
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) := by
        refine harith.trans (le_of_eq ?_)
        ring
      have h2 : ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
          * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ‖∑ i, z i ^ (s + j.val)‖ := by
        have h5 := (le_div_iff₀ hRk).mp hj
        linarith
      calc (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
            apply mul_le_mul_of_nonneg_right harith' (by positivity)
        _ ≤ ‖∑ i, z i ^ (s + j.val)‖ := h2


/-- Knapowski 1962 display (6.3) page 175, as a statement, in the primed
variables of lemma (i) page 170 display (2.3). Same standing hypotheses as the
parent LEAF. There is a zero `ρ' = β' + i γ'` of
`f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with `β₀ ≤ β' ≤ 1`, and with `X' = k U'`,
`U' = 1 + |γ'|`, `λ' = (1 - β') log X'`, the prime power sum over
`X'^c₂₇ ≤ p^m ≤ X'^c₂₈`, `c₂₇ ≥ 12`, exceeds `exp (- c₂₉ λ')`. The two
logarithm comparisons are the printed remark after (6.3). A definition only so
that the two assembly steps can name it; it is PROVED from the pieces in
`display63_of_pieces1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display63_1129 : Prop := ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∃ ρ' : ℂ,
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            ρ₀.re ≤ ρ'.re ∧ ρ'.re ≤ 1 ∧
            Real.log (m * (1 + |ρ'.im|)) ≤ 2 * Real.log (m * (1 + |ρ₀.im|)) ∧
            Real.log (m * (1 + |ρ₀.im|)) ≤ 2 * Real.log (m * (1 + |ρ'.im|)) ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|))

/-- Knapowski 1962 page 175, between (6.3) and (6.4): the summands
`(1 + χ₁(n) n^(-δ₁)) / n` are nonnegative, so the sum over
`X'^a ≤ n ≤ X'^b` is at most the sum over `X^(a/2) ≤ n ≤ X^(2b)` when
`log X ≤ 2 log X'` and `log X' ≤ 2 log X`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem primePowSum_mono1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {δ a b X X' : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 < X) (hX' : 0 < X')
    (h1 : Real.log X' ≤ 2 * Real.log X) (h2 : Real.log X ≤ 2 * Real.log X') :
    primePowSum1129 χ₁ δ a b X' ≤ primePowSum1129 χ₁ δ (a / 2) (2 * b) X := by
  unfold primePowSum1129
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨le_trans (Nat.ceil_mono ?_) hn.1.1, le_trans hn.1.2 (Nat.floor_mono ?_)⟩, hn.2⟩
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
  · intro n hn _
    rw [Finset.mem_filter] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.one_lt.le
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (n : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hpow0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hn0.le _
    have hre : |(χ₁ ((n : ℕ) : ZMod m)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ₁ _)
    have hlow : -1 ≤ (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ) := by
      have := (abs_le.1 hre).1
      nlinarith
    exact div_nonneg (by linarith) hn0.le

/-- Knapowski 1962 page 175: display (6.3) gives display (6.4), with
`c₃₁ = c₂₇ / 2 ≥ 6`, `c₃₂ = 2 c₂₈` and `c₃₃ = 2 c₂₉`, from `δ' ≤ δ`,
`log kU' ≤ 2 log kU` and `log kU ≤ 2 log kU'`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display64_of_display63_1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    {δ₁ a b c β₀ β' γ₀ γ' : ℝ} (hδ : 0 ≤ δ₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hβ : β₀ ≤ β') (hβ1 : β' ≤ 1)
    (h1 : Real.log (m * (1 + |γ'|)) ≤ 2 * Real.log (m * (1 + |γ₀|)))
    (h2 : Real.log (m * (1 + |γ₀|)) ≤ 2 * Real.log (m * (1 + |γ'|)))
    (h63 : Real.exp (-(c * ((1 - β') * Real.log (m * (1 + |γ'|))))) <
      primePowSum1129 χ₁ δ₁ a b (m * (1 + |γ'|))) :
    Real.exp (-(2 * c * ((1 - β₀) * Real.log (m * (1 + |γ₀|))))) <
      primePowSum1129 χ₁ δ₁ (a / 2) (2 * b) (m * (1 + |γ₀|)) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hX : (1 : ℝ) ≤ m * (1 + |γ₀|) := by nlinarith [abs_nonneg γ₀]
  have hX' : (1 : ℝ) ≤ m * (1 + |γ'|) := by nlinarith [abs_nonneg γ']
  have hL : 0 ≤ Real.log (m * (1 + |γ₀|)) := Real.log_nonneg hX
  have hL' : 0 ≤ Real.log (m * (1 + |γ'|)) := Real.log_nonneg hX'
  have hmono := primePowSum_mono1129 χ₁ hδ ha hb (by linarith : (0:ℝ) < m * (1 + |γ₀|))
    (by linarith : (0:ℝ) < m * (1 + |γ'|)) h1 h2
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h63 hmono)
  apply Real.exp_le_exp.2
  have e1 : (1 - β') * Real.log (m * (1 + |γ'|)) ≤ (1 - β₀) * Real.log (m * (1 + |γ'|)) :=
    mul_le_mul_of_nonneg_right (by linarith) hL'
  have e2 : (1 - β₀) * Real.log (m * (1 + |γ'|)) ≤
      (1 - β₀) * (2 * Real.log (m * (1 + |γ₀|))) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- Knapowski 1962 page 175, the remark after (6.3): owing to
`|U' - U| ≤ c₃₀ λ ≤ c₃₀ log kU` one has `log kU' ≤ 2 log kU` and
`log kU ≤ 2 log kU'`, for `k` large. Here `λ ≤ (1/2) log kU` and the
threshold is `k ≥ (1 + 2 E)^2`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem log_compare1129 {E m U U' : ℝ} (hE : 0 ≤ E) (hm : (1 + 2 * E) ^ 2 ≤ m)
    (hU : 1 ≤ U) (hU' : 1 ≤ U') (h : |U' - U| ≤ E * (1 / 2 * Real.log (m * U))) :
    Real.log (m * U') ≤ 2 * Real.log (m * U) ∧ Real.log (m * U) ≤ 2 * Real.log (m * U') := by
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  have hX : (1 : ℝ) ≤ m * U := by nlinarith
  have hX' : (1 : ℝ) ≤ m * U' := by nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hs0 : 0 ≤ Real.sqrt (m * U) := Real.sqrt_nonneg _
    have hss : Real.sqrt (m * U) ^ 2 = m * U := Real.sq_sqrt (by linarith)
    have hs : 1 + 2 * E ≤ Real.sqrt (m * U) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hlog : Real.log (m * U) ≤ 2 * (Real.sqrt (m * U) - 1) := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < m * U))
      rw [Real.log_sqrt (by linarith)] at h3
      linarith
    have hU'le : U' ≤ U + E * (Real.sqrt (m * U) - 1) := by nlinarith
    have key : m * U' ≤ (m * U) ^ 2 := by
      have a1 : m * U' ≤ m * U + m * (E * (Real.sqrt (m * U) - 1)) := by nlinarith
      have a2 : m * (E * (Real.sqrt (m * U) - 1)) ≤ (m * U) * (E * Real.sqrt (m * U)) := by
        have b1 : E * (Real.sqrt (m * U) - 1) ≤ E * Real.sqrt (m * U) := by nlinarith
        have b2 : 0 ≤ E * Real.sqrt (m * U) := by positivity
        have b3 : m ≤ m * U := by nlinarith
        have b4 : 0 ≤ E * (Real.sqrt (m * U) - 1) := by nlinarith
        nlinarith
      have a3 : 1 + E * Real.sqrt (m * U) ≤ m * U := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U') key
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  · have key : m * U ≤ (m * U') ^ 2 := by
      by_contra hcon
      rw [not_le] at hcon
      have hUgt : m * U' ^ 2 < U := by
        have : m * (m * U' ^ 2) < m * U := by nlinarith
        exact lt_of_mul_lt_mul_left this (by linarith)
      have hmU : m < U := by nlinarith
      set u := Real.sqrt U with hu
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have huu : u ^ 2 = U := Real.sq_sqrt (by linarith)
      have hupos : 0 < u := Real.sqrt_pos.2 (by linarith)
      have hlogu : Real.log U ≤ 2 * (u - 1) := by
        have h3 := Real.log_le_sub_one_of_pos hupos
        rw [hu, Real.log_sqrt (by linarith)] at h3
        rw [hu]
        linarith
      have hL : Real.log (m * U) ≤ 2 * Real.log U := by
        have := Real.log_le_log (by linarith : (0:ℝ) < m * U)
          (by nlinarith : m * U ≤ U ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hU'u : U' < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      have hUle : U ≤ U' + E * (2 * (u - 1)) := by nlinarith
      have hu1 : 1 + 2 * E < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U) key
    rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- The statement of the lab lemma `leaf_knapowski_lemma_i_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 page 170, lemma (i), displays (2.3) and (2.4).
Class MEDIUM. For `α > 1` there is a zero `ρ' = β' + i γ'` of
`f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with `β' ≥ β₀`, `|γ' - γ₀| ≤ e^(5α) λ`, and
`f(s) ≠ 0` for `β' + 1 / (α log kU) ≤ σ ≤ 2`, `|t - γ'| ≤ e^(4α)`.
Lean detail, not in the print: the point `s = β₁` is excluded from the zeros
throughout, because for `χ = χ₁` the Lean product vanishes there, the pole of
the second factor having a finite value in Mathlib, while the printed `f` does
not. The printed proof is a finite iteration over rectangles.
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_lemma_i_1129_statement : Prop :=
    ∀ (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ₁ : χ₁ ≠ 1)
    (hquad : χ₁ * χ₁ = 1) (hz : χ₁.LFunction (β₁ : ℂ) = 0) (hχ : χ ≠ 1)
    (ρ₀ : ℂ) (hre : 1 / 2 ≤ ρ₀.re) (hne : ρ₀ ≠ (β₁ : ℂ))
    (hf : χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0),
    ∃ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re ≤ ρ'.re ∧
      |ρ'.im - ρ₀.im| ≤
        Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) ∧
      ∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
        |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
        χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0


/-! ## Re-land of the in-tree split

The coarse LEAFs of this file, `leaf_knapowski_lemma_iii_1129` and
`leaf_knapowski_sections3to6_1129`, are already proved in the tree, in
`LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129`, but that module
imports this file, so its theorems cannot be used here. The micro-split it
rests on, `LeanLab.ExceptionalSet.SPLIT_SPLIT_knapowski_sections3to6_1129_824`,
does not import this file. The block below restates the four display LEAFs of
the split, together with its elementary steps, over the micro-split, and
discharges the two coarse LEAFs of this file. Nothing is weakened: the four
display statements and the assembly are copied verbatim from
`SPLIT_knapowski_sections3to6_1129`, only the names carry the suffix
`_glue1129` and the two conclusions are written out instead of `type_of%`. -/

section KnapowskiSec36Glue1129

open LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

end KnapowskiSec36Glue1129

/-- The statement of the lab lemma `leaf_knapowski_sections3to6_1129` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: Knapowski 1962 pages 171 to 175, lemma (iii) display (2.5), the
integral `J_r` of section 3 with (3.6), the residue evaluation (4.1), (4.2),
the far zeros (5.1), Turan (1.6) in (6.1), then (6.2) and (6.3). Class HARD.
Coarse: these displays are not split further here. For a suitable fixed
`α > 1` and every zero `ρ'` with the properties (2.3), (2.4) of lemma (i),
display (6.3) holds in the primed variables with `c₂₇ ≥ 12`. The conclusion
`β' ≤ 1` is the silent `δ' ≥ 0` of the print. The point `β₁` is excluded as
in lemma (i).
AI wrote the Lean code. Binary Goldbach is open. -/
abbrev leaf_knapowski_sections3to6_1129_statement : Prop :=
    ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|))

/-- Display (6.3) in the form `Display63_1129` from lemma (i)
and the coarse sections 3 to 6 LEAF, both taken as hypotheses. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display63_of_pieces1129
    (hi : leaf_knapowski_lemma_i_1129_statement)
    (h36 : leaf_knapowski_sections3to6_1129_statement) :
    Display63_1129 := by
  obtain ⟨α, c₀, a, b, c, K, hα, hc₀, ha, hab, hc, h⟩ := h36
  refine ⟨c₀, a, b, c, max K ((1 + 2 * Real.exp (5 * α)) ^ 2), hc₀, ha, hab, hc, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', hne', hf', hβ', hγ, hfree⟩ :=
    hi α hα m χ₁ χ β₁ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨hle1, hS⟩ := h m hm0 χ₁ χ β₁ ((le_max_left _ _).trans hK) hβ hβ1 hχ₁ hquad hz hχ
    ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hL : 0 ≤ Real.log (m * (1 + |ρ₀.im|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg ρ₀.im])
  have hE : 0 ≤ Real.exp (5 * α) := (Real.exp_pos _).le
  have hcmp : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤
      Real.exp (5 * α) * (1 / 2 * Real.log (m * (1 + |ρ₀.im|))) := by
    have e1 : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤ |ρ'.im - ρ₀.im| := by
      have := abs_abs_sub_abs_le_abs_sub ρ'.im ρ₀.im
      simpa using this
    have e2 : (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ≤
        1 / 2 * Real.log (m * (1 + |ρ₀.im|)) :=
      mul_le_mul_of_nonneg_right (by linarith) hL
    exact e1.trans (hγ.trans (mul_le_mul_of_nonneg_left e2 hE))
  obtain ⟨h1, h2⟩ := log_compare1129 hE ((le_max_right _ _).trans hK)
    (by linarith [abs_nonneg ρ₀.im]) (by linarith [abs_nonneg ρ'.im]) hcmp
  exact ⟨ρ', hf', hβ', hle1, h1, h2, hS⟩

/-- Assembly: the parent LEAF `leaf_knapowski_display64_1129` from display
(6.3), `Display63_1129`, taken as a hypothesis. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display64_of_pieces1129
    (h63 : Display63_1129) :
    leaf_knapowski_display64_1129_statement := by
  obtain ⟨c₀, a, b, c, K, hc₀, ha, hab, hc, h⟩ := h63
  refine ⟨c₀, a / 2, 2 * b, 2 * c, K, hc₀, by linarith, by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', -, hβ', hβ'1, h1, h2, hS⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  exact display64_of_display63_1129 χ₁ (by linarith) (by linarith) (by linarith) hc
    hβ' hβ'1 h1 h2 hS

/-- Full assembly of this file: the parent LEAF from lemma (i) and the coarse
sections 3 to 6 LEAF. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display64_of_lemma_i_and_sections1129
    (hi : leaf_knapowski_lemma_i_1129_statement)
    (h36 : leaf_knapowski_sections3to6_1129_statement) :
    leaf_knapowski_display64_1129_statement :=
  knapowski_display64_of_pieces1129 (display63_of_pieces1129 hi h36)

end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
