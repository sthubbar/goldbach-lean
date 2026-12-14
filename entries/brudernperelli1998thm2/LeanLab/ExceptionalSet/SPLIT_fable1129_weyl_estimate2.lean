module

public import LeanLab.ExceptionalSet.SPLIT_fable1129_weyl_estimate
public import LeanLab.ExceptionalSet.KarLemma1Cube

/-!
Fifth split, of `leaf_karLemma2_power_mean_bound` of `SPLIT_fable1129_weyl_estimate`, the rest of
Karacuba 1971 Lemma 2 for `n ≥ 12`.

Source read for this split: I. M. Vinogradov, The Method of Trigonometrical Sums in the Theory of
Numbers, translation of the 1947 monograph by K. F. Roth and A. Davenport, Chapter VI, Lemma 6
p. 96 to 101 and Theorem I p. 101 to 105. That edition has implied constants. The explicit
constants below come from a fresh bookkeeping with the lab inputs, recorded in the notes file; the
1971 edition that Karacuba cites was not readable. The bookkeeping closes: the parameter arithmetic
with the constant `(8n)^(0.5 n l)` is PROVED here.

* `karTStar`: NEW DEFINITION, the sum `T_1*` of the enunciation of Lemma 6 p. 97.
* `karOmega`: NEW DEFINITION, the region `Ω_y` p. 98.
* `karTaylorCoeff_top_w`: PROVED, display (28) p. 98, `Y_{n+1} = m α_{n+1}`.
* `karLemma2_box_pointwise_w`, `karLemma2_box_integration_w`: PROVED, p. 98 to 99, the perturbation
  on `Ω_y` with the explicit constant `π n` and the integration over `Ω_y`.
* `karLemma2_weighted_cube_moment_le`, `karLemma2_extra_phase`: PROVED, p. 103, Lemma 4 of
  Chapter I: the fixed top coefficient does not increase the mean value.
* `leaf_karLemma2_overlap_integral`: PROVED in unit weyl2-leaf1, was a LEAF, p. 99, the sum of
  the box integrals is at most the overlap bound times the integral over the unit cube.
* `leaf_karLemma2_elimination`: PROVED in unit weyl2-elim, was a LEAF, p. 99 to 100, the
  triangular elimination with explicit `D = (n+1)!/(r-1)!` and error constant, by a strong
  downward induction over an abstract triangular system, `elim_tri` and `elim_tri_geom`.
* `karLemma2_count_near_integers_w`: PROVED, a counting lemma in the place of Chapter I Lemma 8c
  p. 27 to 28, with the bound `(4 δ q + 1)(2 M P'/q + 1)`.
* `karLemma2_overlap_count_w`: PROVED from the last two, p. 99 to 101, the overlap count
  `H = (8n)^(n^3) m (1 + q P^(1-r-ρ'))(P/q + 1)`.
* `karLemma2_display30_w`, `karLemma2_display34_w`: PROVED, p. 102 and p. 104, with explicit constants.
* `karLemma2_parameters_w`: PROVED, p. 102 to 105, the choice of parameters and the final
  arithmetic with the explicit constant `(8n)^(0.5 n l)`, real numbers only.
* `karLemma2_overlap_count_and_parameters_w`: PROVED from the overlap count and the parameters.
* `leaf_karLemma2_power_mean_bound_of_leaves`: the parent leaf verbatim, PROVED from the two
  leaves and `KarLemma1`.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- Vinogradov 1947, Roth and Davenport translation, Chapter VI, enunciation of Lemma 6 p. 97:
`T_1*(α_1, ..., α_n) = Σ_{x=1}^P e(α_1 x + ... + α_n x^n + γ x^(n+1))` with the fixed top
coefficient `γ = m α_{n+1}`. As in `KarLemma1`, `α j` is `α_{j+1}`. -/
noncomputable def karTStar (n P : ℕ) (γ : ℝ) (α : Fin n → ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 P,
    eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1) + γ * (x : ℝ) ^ (n + 1))

/-- Vinogradov 1947, Chapter VI p. 98, the region `Ω_y`: the points `(α_1, ..., α_n)` with
`|α_s - Y_s| ≤ P^(-s-ρ')/2` for `s = 1, ..., n`, round the centre `(c 1, ..., c n)`. As in
`KarLemma1`, `α j` is `α_{j+1}`. -/
def karOmega (n P : ℕ) (ρ' : ℝ) (c : ℕ → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun j : Fin n =>
    Set.Icc (c ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2)
      (c ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2)

/-- PROVED: display (28) p. 98, "in particular `Y_{n+1} = m α_{n+1}`". -/
theorem karTaylorCoeff_top_w (m n : ℕ) (α : ℕ → ℝ) (y : ℕ) :
    karTaylorCoeff m n α y (n + 1) = m * α (n + 1) := by
  unfold karTaylorCoeff
  rw [Finset.sum_eq_single (n + 1)]
  · simp
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩) h

private theorem sum_Icc_one_eq_range2 (g : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, g s = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private theorem sum_range_succ_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ)) = ((n * (n + 1) : ℕ) : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- PROVED: Vinogradov 1947 Chapter VI p. 98, "Hence `S_1*(y) = T_1*(α_1, ..., α_n) + O(P^(1-ρ'))`
for any such point" and "It follows from this that
`|S_1*(y)|^(2b(k+h)) ≪ |T_1*|^(2b(k+h)) + Y^(2b(k+h))`", in explicit form: for every point `β` of
the region `Ω` round `(c 1, ..., c n)` the sum with coefficients `c` satisfies
`|S|^(2B) ≤ 2^(2B-1) (|T_1*(β)|^(2B) + (π n P^(1-ρ'))^(2B))`. From `karLemma2_coeff_perturb_w`. -/
theorem karLemma2_box_pointwise_w (n P B : ℕ) (hP : 0 < P) (ρ' : ℝ) (c : ℕ → ℝ)
    (β : Fin n → ℝ) (hβ : β ∈ karOmega n P ρ' c) :
    ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
      2 ^ (2 * B - 1) *
        (‖karTStar n P (c (n + 1)) β‖ ^ (2 * B)
          + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  let c' : ℕ → ℝ := fun s => if h : 1 ≤ s ∧ s ≤ n then β ⟨s - 1, by omega⟩ else c s
  have hc'top : c' (n + 1) = c (n + 1) := by
    simp only [c']; rw [dif_neg (by omega)]
  have hc'fin : ∀ j : Fin n, c' ((j : ℕ) + 1) = β j := by
    intro j
    simp only [c']
    rw [dif_pos ⟨by omega, by have := j.isLt; omega⟩]
    congr 1
  have hT : ∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c' s * (x : ℝ) ^ s) =
      karTStar n P (c (n + 1)) β := by
    unfold karTStar
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Finset.sum_Icc_succ_top (by omega), hc'top,
      sum_Icc_one_eq_range2 (fun s => c' s * (x : ℝ) ^ s),
      ← Fin.sum_univ_eq_sum_range (fun i => c' (i + 1) * (x : ℝ) ^ (i + 1)) n]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hc'fin]
  have hpert := karLemma2_coeff_perturb_w n P c c'
  rw [hT] at hpert
  have hterm : ∀ x ∈ Finset.Icc 1 P, ∑ s ∈ Finset.Icc 1 (n + 1), |c s - c' s| * (x : ℝ) ^ s ≤
      n * ((P : ℝ) ^ (-ρ') / 2) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.sum_Icc_succ_top (by omega), hc'top, sub_self, abs_zero, zero_mul, add_zero]
    have hle : ∀ s ∈ Finset.Icc 1 n, |c s - c' s| * (x : ℝ) ^ s ≤ (P : ℝ) ^ (-ρ') / 2 := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hmem := hβ ⟨s - 1, by omega⟩ (Set.mem_univ _)
      have hs1 : s - 1 + 1 = s := by omega
      simp only [hs1] at hmem
      have hcs : c' s = β ⟨s - 1, by omega⟩ := by
        simp only [c']; rw [dif_pos ⟨hs.1, hs.2⟩]
      rw [hcs]
      have habs : |c s - β ⟨s - 1, by omega⟩| ≤ (P : ℝ) ^ (-(s : ℝ) - ρ') / 2 := by
        rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
      have hxs : (x : ℝ) ^ s ≤ (P : ℝ) ^ s :=
        pow_le_pow_left₀ (Nat.cast_nonneg x) (by exact_mod_cast hx.2) s
      have hsplit : (P : ℝ) ^ (-(s : ℝ) - ρ') * (P : ℝ) ^ s = (P : ℝ) ^ (-ρ') := by
        rw [← Real.rpow_natCast (P : ℝ) s, ← Real.rpow_add hPpos]
        congr 1; ring
      calc |c s - β ⟨s - 1, by omega⟩| * (x : ℝ) ^ s
          ≤ (P : ℝ) ^ (-(s : ℝ) - ρ') / 2 * (P : ℝ) ^ s :=
            mul_le_mul habs hxs (by positivity) (by positivity)
        _ = (P : ℝ) ^ (-ρ') / 2 := by rw [div_mul_eq_mul_div, hsplit]
    refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
    simp [Finset.sum_const, Nat.card_Icc]
  have herr : 2 * Real.pi * ∑ x ∈ Finset.Icc 1 P, ∑ s ∈ Finset.Icc 1 (n + 1),
      |c s - c' s| * (x : ℝ) ^ s ≤ Real.pi * n * (P : ℝ) ^ (1 - ρ') := by
    have h1 : ∑ x ∈ Finset.Icc 1 P, ∑ s ∈ Finset.Icc 1 (n + 1), |c s - c' s| * (x : ℝ) ^ s ≤
        P * (n * ((P : ℝ) ^ (-ρ') / 2)) := by
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      simp [Finset.sum_const, Nat.card_Icc]
    have h2 : (P : ℝ) ^ (1 - ρ') = P * (P : ℝ) ^ (-ρ') := by
      rw [sub_eq_add_neg, Real.rpow_add hPpos, Real.rpow_one]
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    refine this.trans (le_of_eq ?_)
    ring
  have hle : ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s)‖ ≤
      ‖karTStar n P (c (n + 1)) β‖ + Real.pi * n * (P : ℝ) ^ (1 - ρ') := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans
    (add_pow_le (norm_nonneg _) (by positivity) _)

private theorem karTStar_continuous (n P : ℕ) (γ : ℝ) :
    Continuous fun β : Fin n → ℝ => karTStar n P γ β := by
  unfold karTStar
  refine continuous_finsetSum _ fun x _ => ?_
  unfold eC
  fun_prop

private theorem karOmega_volume (n P : ℕ) (hP : 0 < P) (ρ' : ℝ) (c : ℕ → ℝ) :
    (MeasureTheory.volume (karOmega n P ρ' c)).toReal =
      (P : ℝ) ^ (-(((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ')) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  unfold karOmega
  rw [Set.pi_univ_Icc, Real.volume_Icc_pi_toReal]
  · have hside : ∀ j : Fin n,
        (c ((j : ℕ) + 1) + (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) -
          (c ((j : ℕ) + 1) - (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2) =
        (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') := fun j => by ring
    rw [Finset.prod_congr rfl fun j _ => hside j, ← Real.rpow_sum_of_pos hPpos]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun i => (((i + 1 : ℕ) : ℝ))) n, sum_range_succ_cast]
    simp [Finset.sum_const]
    ring
  · intro j
    have : (0 : ℝ) ≤ (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') / 2 := by positivity
    simp only
    linarith

/-- PROVED: Vinogradov 1947 Chapter VI p. 98 to 99, from "Since `e(β) = 1 + O(|β|)`" to the display
after "we obtain" on p. 99, in explicit form. The pointwise bound `karLemma2_box_pointwise_w` is
integrated over the box of volume `V = P^(-n(n+1)/2 - n ρ')` and divided by `V`. -/
theorem karLemma2_box_integration_w (n P B : ℕ) (hP : 0 < P) (ρ' : ℝ) (c : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
      2 ^ (2 * B - 1) *
        ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
            (∫ β in karOmega n P ρ' c, ‖karTStar n P (c (n + 1)) β‖ ^ (2 * B))
          + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hcompact : IsCompact (karOmega n P ρ' c) := isCompact_univ_pi fun _ => isCompact_Icc
  have hint : MeasureTheory.IntegrableOn
      (fun β : Fin n → ℝ => ‖karTStar n P (c (n + 1)) β‖ ^ (2 * B)) (karOmega n P ρ' c) :=
    ((karTStar_continuous n P (c (n + 1))).norm.pow (2 * B)).continuousOn.integrableOn_compact
      hcompact
  have h2pos : (0 : ℝ) < 2 ^ (2 * B - 1) := by positivity
  have hpt : ∀ β ∈ karOmega n P ρ' c,
      ‖∑ x ∈ Finset.Icc 1 P, eC (∑ s ∈ Finset.Icc 1 (n + 1), c s * (x : ℝ) ^ s)‖ ^ (2 * B)
          / 2 ^ (2 * B - 1) - (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) ≤
        ‖karTStar n P (c (n + 1)) β‖ ^ (2 * B) := by
    intro β hβ
    have h := karLemma2_box_pointwise_w n P B hP ρ' c β hβ
    rw [sub_le_iff_le_add, div_le_iff₀' h2pos]
    exact h
  have hge := MeasureTheory.setIntegral_ge_of_const_le_real hcompact.measurableSet
    hcompact.measure_lt_top.ne hpt hint
  rw [MeasureTheory.measureReal_def, karOmega_volume n P hP ρ' c] at hge
  have hW : (0 : ℝ) ≤ (P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') :=
    Real.rpow_nonneg hPpos.le _
  have hmul := mul_le_mul_of_nonneg_left hge hW
  have hone : (P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
      (P : ℝ) ^ (-(((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ')) = 1 := by
    rw [← Real.rpow_add hPpos, add_neg_cancel, Real.rpow_zero]
  rw [mul_comm _ ((P : ℝ) ^ (-(((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ'))), ← mul_assoc, hone,
    one_mul, sub_le_iff_le_add, div_le_iff₀' h2pos] at hmul
  exact hmul

open MeasureTheory Pointwise in
/-- PROVED: Vinogradov 1947 Chapter VI p. 99, "of period one in each variable": the integral of a
function of period one in each variable over a half open unit box with any corner equals the
integral over the half open unit cube. -/
private theorem pi_Ico_shift_integral (n : ℕ) (a : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hg : ∀ (β : Fin n → ℝ) (z : Fin n → ℤ), g (fun j => β j + z j) = g β) :
    ∫ β in Set.pi Set.univ (fun j => Set.Ico (a j) (a j + 1)), g β =
      ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1), g β := by
  have h0 := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin n)) (volume : Measure (Fin n → ℝ))
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))))
      (Fin n → ℝ) volume :=
    ⟨fun c s _ => by
      show volume ((fun x => (c : Fin n → ℝ) + x) ⁻¹' s) = volume s
      exact measure_preimage_add volume _ s⟩
  have h1 := h0.vadd_of_comm (G' := Fin n → ℝ) a
  rw [ZSpan.fundamentalDomain_pi_basisFun] at h0 h1
  have hset : a +ᵥ Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1) =
      Set.pi Set.univ (fun j => Set.Ico (a j) (a j + 1)) := by
    ext β
    simp only [Set.mem_vadd_set, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies, vadd_eq_add]
    constructor
    · rintro ⟨x, hx, rfl⟩ j
      have := hx j
      simp only [Pi.add_apply]
      constructor <;> linarith [this.1, this.2]
    · intro h
      refine ⟨fun j => β j - a j, fun j => ⟨by linarith [(h j).1], by linarith [(h j).2]⟩, ?_⟩
      ext j; simp
  rw [hset] at h1
  refine h1.setIntegral_eq h0 ?_
  intro z x
  obtain ⟨z, hz⟩ := z
  rw [Module.Basis.mem_span_iff_repr_mem] at hz
  choose w hw using hz
  have : (⟨z, ‹_›⟩ : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))) +ᵥ x
      = fun j => x j + w j := by
    ext j
    have := hw j
    simp at this
    show z j + x j = _
    rw [← this]; ring
  rw [this]; exact hg x w


/-- PROVED: `e(x + k) = e(x)` for an integer `k`. -/
private theorem eC_add_int_ov (x : ℝ) (k : ℤ) : eC (x + k) = eC x := by
  unfold eC
  push_cast
  rw [mul_add, Complex.exp_add]
  have h : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = k * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [h, mul_one]

/-- PROVED: p. 99, `T_1*` has period one in each variable. -/
private theorem karTStar_add_int (n P : ℕ) (γ : ℝ) (β : Fin n → ℝ) (z : Fin n → ℤ) :
    karTStar n P γ (fun j => β j + z j) = karTStar n P γ β := by
  unfold karTStar
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (∑ j : Fin n, (β j + z j) * (x : ℝ) ^ ((j : ℕ) + 1) + γ * (x : ℝ) ^ (n + 1)) =
      (∑ j : Fin n, β j * (x : ℝ) ^ ((j : ℕ) + 1) + γ * (x : ℝ) ^ (n + 1)) +
        ((∑ j : Fin n, z j * (x : ℤ) ^ ((j : ℕ) + 1) : ℤ) : ℝ) := by
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  rw [h, eC_add_int_ov]

open Classical MeasureTheory in
/-- PROVED, was a LEAF of class MEDIUM: Vinogradov 1947 Chapter VI p. 99, the step from the display after "Substituting in (27)"
to (26): with `τ(Ω_y)` the characteristic function of `Ω_y` modulo one and `T_1*` of period one
in each variable, `Σ_y ∫_{Ω_y} |T_1*|^(2B) = ∫_{[0,1]^n} |T_1*|^(2B) Σ_y τ(Ω_y)`, and this is at
most `H` times the integral over the unit cube as soon as every point lies modulo one in at most
`H` of the regions. MEDIUM. The centres `c y` are arbitrary; the sides `P^(-s-ρ')` are at most
one because `P ≥ 1` and `ρ' ≥ 0`. -/
theorem leaf_karLemma2_overlap_integral (n P B Y : ℕ) (hP : 0 < P) (ρ' : ℝ) (hρ : 0 ≤ ρ')
    (γ : ℝ) (c : ℕ → ℕ → ℝ) (H : ℝ)
    (hH : ∀ β : Fin n → ℝ, (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (c y)).card : ℝ) ≤ H) :
    ∑ y ∈ Finset.Icc 1 Y, ∫ β in karOmega n P ρ' (c y), ‖karTStar n P γ β‖ ^ (2 * B) ≤
      H * ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖karTStar n P γ β‖ ^ (2 * B) := by
  set f : (Fin n → ℝ) → ℝ := fun β => ‖karTStar n P γ β‖ ^ (2 * B) with hf
  have hfc : Continuous f := (karTStar_continuous n P γ).norm.pow (2 * B)
  have hf0 : ∀ β, 0 ≤ f β := fun β => by positivity
  have hfper : ∀ (β : Fin n → ℝ) (z : Fin n → ℤ), f (fun j => β j + z j) = f β := by
    intro β z
    simp only [hf, karTStar_add_int]
  set T : ℕ → Set (Fin n → ℝ) := fun y =>
    {β | ∃ z : Fin n → ℤ, (fun j => β j + z j) ∈ karOmega n P ρ' (c y)} with hT
  have hTm : ∀ y, MeasurableSet (T y) := by
    intro y
    have h : T y = ⋃ z : Fin n → ℤ,
        (fun β : Fin n → ℝ => fun j => β j + z j) ⁻¹' karOmega n P ρ' (c y) := by
      ext β; simp [hT]
    rw [h]
    refine MeasurableSet.iUnion fun z => ?_
    have hcl : IsClosed (karOmega n P ρ' (c y)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).isClosed
    exact hcl.measurableSet.preimage (by fun_prop)
  set Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1) with hQ
  have hgper : ∀ y (β : Fin n → ℝ) (z : Fin n → ℤ),
      (T y).indicator f (fun j => β j + z j) = (T y).indicator f β := by
    intro y β z
    have hmem : (fun j => β j + z j) ∈ T y ↔ β ∈ T y := by
      simp only [hT, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨z + w, ?_⟩
        convert hw using 2
        simp [add_assoc]
      · rintro ⟨w, hw⟩
        refine ⟨w - z, ?_⟩
        convert hw using 2
        simp
    by_cases hb : β ∈ T y
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem (hmem.2 hb), hfper]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h => hb (hmem.1 h))]
  have hfint : ∀ a : Fin n → ℝ,
      IntegrableOn f (Set.pi Set.univ (fun j => Set.Ico (a j) (a j + 1))) := by
    intro a
    exact (hfc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun j => isCompact_Icc (a := a j) (b := a j + 1))).mono_set
      (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)
  have hfQ : IntegrableOn f Q := by
    have := hfint (fun _ => 0)
    simpa [hQ] using this
  have hstep : ∀ y, ∫ β in karOmega n P ρ' (c y), f β ≤ ∫ β in Q, (T y).indicator f β := by
    intro y
    set w : Fin n → ℝ := fun j => (P : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ) - ρ') with hw
    have hw1 : ∀ j, w j ≤ 1 := by
      intro j
      refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hP) ?_
      have : (0 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by positivity
      linarith
    set a : Fin n → ℝ := fun j => c y ((j : ℕ) + 1) - w j / 2 with ha
    set I : Set (Fin n → ℝ) := Set.pi Set.univ fun j : Fin n =>
      Set.Ioo (c y ((j : ℕ) + 1) - w j / 2) (c y ((j : ℕ) + 1) + w j / 2) with hI
    have hIΩ : I ⊆ karOmega n P ρ' (c y) := Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
    have hIbox : I ⊆ Set.pi Set.univ (fun j => Set.Ico (a j) (a j + 1)) := by
      refine Set.pi_mono fun j _ => ?_
      intro t ht
      refine ⟨ht.1.le, ?_⟩
      have := hw1 j
      simp only [ha]
      linarith [ht.2]
    have hIm : MeasurableSet I := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have h1 : ∫ β in karOmega n P ρ' (c y), f β = ∫ β in I, f β := by
      have hΩ : karOmega n P ρ' (c y) =
          Set.Icc (fun j : Fin n => c y ((j : ℕ) + 1) - w j / 2)
            (fun j : Fin n => c y ((j : ℕ) + 1) + w j / 2) :=
        Set.pi_univ_Icc _ _
      rw [hΩ]
      exact (setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc).symm
    have h2 : ∫ β in I, f β = ∫ β in I, (T y).indicator f β := by
      refine setIntegral_congr_fun hIm fun β hβ => ?_
      have : β ∈ T y := ⟨0, by simpa using hIΩ hβ⟩
      exact (Set.indicator_of_mem this f).symm
    have h3 : ∫ β in I, (T y).indicator f β ≤
        ∫ β in Set.pi Set.univ (fun j => Set.Ico (a j) (a j + 1)), (T y).indicator f β := by
      refine setIntegral_mono_set ((hfint a).indicator (hTm y)) ?_ hIbox.eventuallyLE
      exact Filter.Eventually.of_forall fun β => Set.indicator_nonneg (fun β _ => hf0 β) β
    rw [h1, h2]
    exact h3.trans (pi_Ico_shift_integral n a _ (hgper y)).le
  calc ∑ y ∈ Finset.Icc 1 Y, ∫ β in karOmega n P ρ' (c y), f β
      ≤ ∑ y ∈ Finset.Icc 1 Y, ∫ β in Q, (T y).indicator f β :=
        Finset.sum_le_sum fun y _ => hstep y
    _ = ∫ β in Q, ∑ y ∈ Finset.Icc 1 Y, (T y).indicator f β :=
        (integral_finsetSum _ fun y _ => hfQ.indicator (hTm y)).symm
    _ ≤ ∫ β in Q, H * f β := by
        refine integral_mono ?_ (hfQ.const_mul H) fun β => ?_
        · exact integrable_finsetSum _ fun y _ => hfQ.indicator (hTm y)
        · have hsum : ∑ y ∈ Finset.Icc 1 Y, (T y).indicator f β =
              (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
                (fun j => β j + z j) ∈ karOmega n P ρ' (c y)).card : ℝ) * f β := by
            rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Set.indicator_apply]
            rfl
          show ∑ y ∈ Finset.Icc 1 Y, (T y).indicator f β ≤ H * f β
          rw [hsum]
          exact mul_le_mul_of_nonneg_right (hH β) (hf0 β)
    _ = H * ∫ β in Q, f β := integral_const_mul H _
    _ = H * ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1), f β := by
        have hIcc : Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) =
            Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1) :=
          Set.pi_univ_Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => 1)
        rw [hIcc]
        exact congrArg (H * ·) (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc)

open MeasureTheory in
/-- PROVED: Vinogradov 1947 Chapter I Lemma 4 as used in Chapter VI p. 103, for a finite family of
integer frequencies with unimodular weights: the even moment over the unit cube of the weighted
character sum is a sum of unimodular numbers over the collisions, so it is at most the moment of
the unweighted sum, which counts the collisions by `cube_moment_eq_collisions`. -/
theorem karLemma2_weighted_cube_moment_le {n : ℕ} {X : Type*} [Fintype X] (V : X → Fin n → ℤ)
    (w : X → ℂ) (hw : ∀ x, ‖w x‖ = 1) (b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b)) ≤
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, cubeCharacter α (V x)‖^(2*b) := by
  classical
  rw [cube_moment_eq_collisions]
  let box := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)
  let A (u : Fin b → X) := ∑ i, V (u i)
  let W (u : Fin b → X) : ℂ := ∏ i, w (u i)
  have hW (u : Fin b → X) : ‖W u‖ = 1 := by simp [W, norm_prod, hw]
  have hpow (α : Fin n → ℝ) : (∑ x, w x * cubeCharacter α (V x))^b =
      ∑ u : Fin b → X, W u * cubeCharacter α (A u) := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (map_prod (cubeCharacter α).toMonoidHom
      (fun i => Multiplicative.ofAdd (V (u i))) Finset.univ).symm
  have hpt (α : Fin n → ℝ) : ((‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X,
        (W u * (starRingEnd ℂ) (W v)) * cubeCharacter α (A u - A v) := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, hpow]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, map_mul]
    have hconj : (starRingEnd ℂ) (cubeCharacter α (A v)) = cubeCharacter α (-A v) := by
      change (starRingEnd ℂ) (eC _) = eC _
      rw [r1p_conj_eC]
      simp [← Finset.sum_neg_distrib]
    rw [hconj]
    ring
  have hcompact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hint (z : Fin n → ℤ) : IntegrableOn (fun α => cubeCharacter α z) box := by
    apply ContinuousOn.integrableOn_compact hcompact
    apply Continuous.continuousOn
    change Continuous (fun α : Fin n → ℝ => eC (∑ j, α j * (z j : ℝ)))
    unfold eC
    fun_prop
  have hcomplex : ((∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X,
        (W u * (starRingEnd ℂ) (W v)) * (if A u = A v then 1 else 0) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ
      (fun u _ => integrable_finsetSum _ fun v _ => (hint (A u - A v)).const_mul _)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_finsetSum Finset.univ (fun v _ => (hint (A u - A v)).const_mul _)]
    apply Finset.sum_congr rfl
    intro v _
    rw [integral_const_mul, cubeCharacter_integral]
    simp only [sub_eq_zero]
  have hreal : (∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b)) ≤
      ‖((∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact le_abs_self _
  refine hreal.trans ?_
  rw [hcomplex]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, hW, hW, one_mul, one_mul]
  split_ifs <;> simp

/-- PROVED: Vinogradov 1947 Chapter VI p. 103, "by Lemma 4 of Chapter I this does not exceed the
number of points": the integral over the unit cube of `|T_1*|^(2b)` is a sum of unimodular
numbers `e(γ (Σ u^(n+1) - Σ v^(n+1)))` over the solutions of the system of `n` power sum
equations, so it is at most the number of solutions, which is the same integral without the top
coefficient, the mean value of `KarLemma1`. -/
theorem karLemma2_extra_phase (n P b : ℕ) (γ : ℝ) :
    ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖karTStar n P γ β‖ ^ (2 * b) ≤
      ∫ β in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, β j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * b) := by
  classical
  let V (x : Fin P) (j : Fin n) : ℤ := ((x.val : ℤ) + 1) ^ (j.val + 1)
  let w (x : Fin P) : ℂ := eC (γ * (((x.val : ℕ) : ℝ) + 1) ^ (n + 1))
  have hsum (α : Fin n → ℝ) :
      ∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ (j.val + 1)) =
        ∑ x : Fin P, cubeCharacter α (V x) := by
    symm
    refine Finset.sum_bij (fun x _ => x.val + 1) ?_ ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x _ y _ he; apply Fin.ext; omega
    · intro y hy
      have := Finset.mem_Icc.mp hy
      exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro x _
      change eC _ = eC _
      simp [V]
  have hsumw (α : Fin n → ℝ) :
      karTStar n P γ α = ∑ x : Fin P, w x * cubeCharacter α (V x) := by
    unfold karTStar
    symm
    refine Finset.sum_bij (fun x _ => x.val + 1) ?_ ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x _ y _ he; apply Fin.ext; omega
    · intro y hy
      have := Finset.mem_Icc.mp hy
      exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro x _
      change eC _ * eC _ = eC _
      rw [← r1p_eC_add, add_comm]
      simp [V]
  have h := karLemma2_weighted_cube_moment_le V w (fun x => norm_eC _) b
  rw [show (fun α : Fin n → ℝ => ‖karTStar n P γ α‖ ^ (2 * b)) =
      (fun α => ‖∑ x : Fin P, w x * cubeCharacter α (V x)‖ ^ (2 * b)) from
      funext fun α => by rw [hsumw],
    show (fun α : Fin n → ℝ => ‖∑ x ∈ Finset.Icc 1 P,
      eC (∑ j : Fin n, α j * (x : ℝ) ^ (j.val + 1))‖ ^ (2 * b)) =
      (fun α => ‖∑ x : Fin P, cubeCharacter α (V x)‖ ^ (2 * b)) from
      funext fun α => by rw [hsum]]
  exact h

/-- PROVED: the abstract triangular elimination. If each `v j + Σ_{i>j} b j i * v i` is within
`ε j` of an integer, the `b j i` natural numbers, and `E` dominates the propagated error, then
each `v j` is within `E j` of an integer. Strong induction on `L - j`. -/
private theorem elim_tri (L : ℕ) (v : ℕ → ℝ) (b : ℕ → ℕ → ℕ) (ε E : ℕ → ℝ) (r : ℕ)
    (hrel : ∀ j, r ≤ j → j ≤ L →
      ∃ Z : ℤ, |v j + ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * v i - Z| ≤ ε j)
    (hE : ∀ j, r ≤ j → j ≤ L →
      ε j + ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * E i ≤ E j) :
    ∀ d j, L - j = d → r ≤ j → j ≤ L → ∃ C : ℤ, |v j - C| ≤ E j := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hd hrj hjL
    have hC : ∀ i, ∃ C : ℤ, i ∈ Finset.Ico (j + 1) (L + 1) → |v i - C| ≤ E i := by
      intro i
      by_cases hi : i ∈ Finset.Ico (j + 1) (L + 1)
      · rw [Finset.mem_Ico] at hi
        obtain ⟨C, hC⟩ := ih (L - i) (by omega) i rfl (by omega) (by omega)
        exact ⟨C, fun _ => hC⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose C hC using hC
    obtain ⟨Z, hZ⟩ := hrel j hrj hjL
    refine ⟨Z - ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℤ) * C i, ?_⟩
    have hsplit : v j - ((Z - ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℤ) * C i : ℤ) : ℝ) =
        (v j + ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * v i - Z) -
          ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * (v i - C i) := by
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hsum : |∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * (v i - C i)| ≤
        ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * E i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hC i hi) (Nat.cast_nonneg _)
    have h1 := abs_le.mp hZ
    have h2 := abs_le.mp hsum
    have h3 := hE j hrj hjL
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- PROVED: the geometric sum behind the constant `K (1 + K)^(L - j)`. -/
private theorem elim_geom (K : ℝ) (L : ℕ) : ∀ d j, j + d = L →
    ∑ i ∈ Finset.Ico (j + 1) (L + 1), K * (1 + K) ^ (L - i) = (1 + K) ^ (L - j) - 1 := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have : j = L := by omega
    subst this
    simp
  | succ d ih =>
    intro j hj
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (j + 1) (by omega)]
    have : L - j = (L - (j + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring

/-- PROVED: the triangular elimination with a geometric error budget. If every relation has
tolerance `K δ j` and every coefficient satisfies `b j i * δ i ≤ K δ j`, then `v j` is within
`K (1 + K)^(L - j) δ j` of an integer. -/
private theorem elim_tri_geom (L : ℕ) (v : ℕ → ℝ) (b : ℕ → ℕ → ℕ) (δ : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (r : ℕ)
    (hrel : ∀ j, r ≤ j → j ≤ L →
      ∃ Z : ℤ, |v j + ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * v i - Z| ≤ K * δ j)
    (hb : ∀ j i, r ≤ j → j < i → i ≤ L → (b j i : ℝ) * δ i ≤ K * δ j)
    (j : ℕ) (hrj : r ≤ j) (hjL : j ≤ L) :
    ∃ C : ℤ, |v j - C| ≤ K * (1 + K) ^ (L - j) * δ j := by
  refine elim_tri L v b (fun j => K * δ j) (fun j => K * (1 + K) ^ (L - j) * δ j) r hrel ?_
    (L - j) j rfl hrj hjL
  intro j hrj hjL
  have hsum : ∑ i ∈ Finset.Ico (j + 1) (L + 1), (b j i : ℝ) * (K * (1 + K) ^ (L - i) * δ i) ≤
      ∑ i ∈ Finset.Ico (j + 1) (L + 1), K * (1 + K) ^ (L - i) * (K * δ j) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have h := hb j i hrj (by omega) (by omega)
    have hc : 0 ≤ K * (1 + K) ^ (L - i) := mul_nonneg hK (pow_nonneg (by linarith) _)
    calc (b j i : ℝ) * (K * (1 + K) ^ (L - i) * δ i)
        = K * (1 + K) ^ (L - i) * ((b j i : ℝ) * δ i) := by ring
      _ ≤ K * (1 + K) ^ (L - i) * (K * δ j) := mul_le_mul_of_nonneg_left h hc
  rw [← Finset.sum_mul, elim_geom K L (L - j) j (by omega)] at hsum
  have hring : K * δ j + ((1 + K) ^ (L - j) - 1) * (K * δ j) = K * (1 + K) ^ (L - j) * δ j := by
    ring
  linarith

/-- The divided difference `G_t = (y^t - y_0^t)/(y - y_0) = Σ_{k<t} y^k y_0^(t-1-k)`. -/
private def elimG (y y₀ t : ℕ) : ℕ := ∑ k ∈ Finset.range t, y ^ k * y₀ ^ (t - 1 - k)

private theorem elimG_mul (y y₀ t : ℕ) :
    ((elimG y y₀ t : ℕ) : ℝ) * ((y : ℝ) - y₀) = (y : ℝ) ^ t - (y₀ : ℝ) ^ t := by
  unfold elimG
  push_cast
  exact geom_sum₂_mul (y : ℝ) (y₀ : ℝ) t

private theorem elimG_le (y y₀ P t : ℕ) (hyP : y ≤ P) (hy₀P : y₀ ≤ P) :
    elimG y y₀ t ≤ t * P ^ (t - 1) := by
  unfold elimG
  calc ∑ k ∈ Finset.range t, y ^ k * y₀ ^ (t - 1 - k)
      ≤ ∑ _k ∈ Finset.range t, P ^ (t - 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        calc y ^ k * y₀ ^ (t - 1 - k) ≤ P ^ k * P ^ (t - 1 - k) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hyP k) (Nat.pow_le_pow_left hy₀P _)
          _ = P ^ (t - 1) := by rw [← pow_add]; congr 1; omega
    _ = t * P ^ (t - 1) := by simp

private theorem elim_fdiv_cast (a c : ℕ) (h : a ≤ c) :
    ((c.factorial / a.factorial : ℕ) : ℝ) = (c.factorial : ℝ) / (a.factorial : ℝ) :=
  Nat.cast_div (Nat.factorial_dvd_factorial h) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))

private theorem elim_fdiv_mul (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((b.factorial / a.factorial : ℕ) : ℝ) * ((c.factorial / b.factorial : ℕ) : ℝ) =
      ((c.factorial / a.factorial : ℕ) : ℝ) := by
  rw [elim_fdiv_cast a b hab, elim_fdiv_cast b c hbc, elim_fdiv_cast a c (hab.trans hbc)]
  have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  field_simp

private theorem elim_fdiv_succ (s c : ℕ) (h : s + 1 ≤ c) :
    ((c.factorial / (s + 1).factorial : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
      ((c.factorial / s.factorial : ℕ) : ℝ) := by
  rw [elim_fdiv_cast (s + 1) c h, elim_fdiv_cast s c (by omega), Nat.factorial_succ]
  have hs : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hs1 : ((s : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

private theorem elim_abs_scale (M x Z b : ℝ) (hM : 0 ≤ M) (h : |x - Z| ≤ b) :
    |M * x - M * Z| ≤ M * b := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left h hM

/-- PROVED: the relations of p. 99. With `u_i = m α_i (y - y_0)`,
`Y_s(y) - Y_s(y_0) = (s+1) u_{s+1} + Σ_{i>s+1} C(i, s) G_{i-s} u_i`. -/
private theorem karTaylorCoeff_sub (m n : ℕ) (α : ℕ → ℝ) (y y₀ s : ℕ) (hsn : s ≤ n) :
    karTaylorCoeff m n α y s - karTaylorCoeff m n α y₀ s =
      ((s + 1 : ℕ) : ℝ) * (m * α (s + 1) * ((y : ℝ) - y₀)) +
        ∑ i ∈ Finset.Ico (s + 1 + 1) (n + 1 + 1),
          ((Nat.choose i s * elimG y y₀ (i - s) : ℕ) : ℝ) * (m * α i * ((y : ℝ) - y₀)) := by
  unfold karTaylorCoeff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsub : Finset.Ico (s + 1) (n + 1 + 1) ⊆ Finset.Icc 1 (n + 1) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), mul_add, Finset.mul_sum]
    congr 1
    · have h1 : s + 1 - s = 1 := by omega
      rw [h1, pow_one, pow_one, Nat.choose_succ_self_right]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h := elimG_mul y y₀ (i - s)
      push_cast
      linear_combination (-((m : ℝ) * (Nat.choose i s : ℝ) * α i)) * h
  · intro i hi hni
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Ico] at hni
    have hle : i ≤ s := by omega
    rcases Nat.lt_or_eq_of_le hle with h | h
    · rw [Nat.choose_eq_zero_of_lt h]
      simp
    · subst h
      simp

/- Bookkeeping for the next step, in full in the notes file: with `u_j = m α_j (y - y_0)` the
relations of p. 99 are `Y_{j-1}(y) - Y_{j-1}(y_0) = j u_j + Σ_{i>j} C(i, j-1) G_{i-j+1} u_i`,
`G_t = (y^t - y_0^t)/(y - y_0)`, `|G_t| ≤ t P^(t-1)`, each within `P^(1-j-ρ')` of an integer; a
downward induction on `j` from `n+1` to `r` gives `N_j u_j = integer + O(c_j P^(1-j-ρ'))` with
`N_j = j (j+1) ... (n+1)` and `c_j = N_{j+1} + Σ_{i>j} C(i, j-1) (i-j+1) (N_{j+1}/N_i) c_i`,
whence `c_r ≤ (1 + (n+1)! (n+1) 2^(n+1))^n`. -/

/-- PROVED in unit weyl2-elim, was a LEAF: Vinogradov 1947 Chapter VI, the elimination in the
proof of Lemma 6 p. 99 to 100, from
"Let `Ω_y` and `Ω_{y_0}` correspond to two such values of `y`" to "there remains one equation of
the form `D α_r m (y - y_0) = C + O(P^(-r+1-ρ'))`", with `D` and the implied constant explicit.
If the regions round the Taylor points of `y` and of `y_0`, `1 ≤ y, y_0 ≤ P`, both contain
a point that differs from `β` by integers, then `D m α_r (y - y_0)` is within `c' P^(1-r-ρ')` of
an integer, with `D = (n+1)!/(r-1)!` and `c' = (1 + (n+1)! (n+1) 2^(n+1))^n`. -/
theorem leaf_karLemma2_elimination (n m P : ℕ) (hn : 1 ≤ n) (hP : 0 < P) (α : ℕ → ℝ) (r : ℕ)
    (hr2 : 2 ≤ r) (hr : r ≤ n + 1) (ρ' : ℝ) (β : Fin n → ℝ) (y y₀ : ℕ)
    (hy : 1 ≤ y) (hyP : y ≤ P) (hy₀ : 1 ≤ y₀) (hy₀P : y₀ ≤ P)
    (hmem : ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y))
    (hmem₀ : ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y₀)) :
    ∃ C : ℤ, |(((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ) * m * α r * ((y : ℝ) - y₀) - C| ≤
      (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n *
        (P : ℝ) ^ (1 - (r : ℝ) - ρ') := by
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨z₀, hz₀⟩ := hmem₀
  unfold karOmega at hz hz₀
  rw [Set.mem_pi] at hz hz₀
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = (n + 1).factorial * (n + 1) * 2 ^ (n + 1) := ⟨_, rfl⟩
  have hK1 : (n + 1).factorial ≤ K := by
    rw [hKdef]
    calc (n + 1).factorial = (n + 1).factorial * 1 * 1 := by ring
      _ ≤ (n + 1).factorial * (n + 1) * 2 ^ (n + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) Nat.one_le_two_pow
  -- the two boxes give the relations of p. 99
  have hbox : ∀ s, 1 ≤ s → s ≤ n → ∃ Z : ℤ,
      |karTaylorCoeff m n α y s - karTaylorCoeff m n α y₀ s - Z| ≤
        (P : ℝ) ^ (-(s : ℝ) - ρ') := by
    intro s hs hsn
    have h1 := hz ⟨s - 1, by omega⟩ (Set.mem_univ _)
    have h2 := hz₀ ⟨s - 1, by omega⟩ (Set.mem_univ _)
    have hs' : s - 1 + 1 = s := by omega
    simp only [hs', Set.mem_Icc] at h1 h2
    refine ⟨z ⟨s - 1, by omega⟩ - z₀ ⟨s - 1, by omega⟩, ?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hrel : ∀ j, r ≤ j → j ≤ n + 1 → ∃ Z : ℤ,
      |(((n + 1).factorial / (j - 1).factorial : ℕ) : ℝ) * (m * α j * ((y : ℝ) - y₀)) +
        ∑ i ∈ Finset.Ico (j + 1) (n + 1 + 1),
          ((Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) *
              ((i - 1).factorial / j.factorial) : ℕ) : ℝ) *
            ((((n + 1).factorial / (i - 1).factorial : ℕ) : ℝ) *
              (m * α i * ((y : ℝ) - y₀))) - Z| ≤
        (K : ℝ) * (P : ℝ) ^ (1 - (j : ℝ) - ρ') := by
    intro j hrj hjn
    obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    obtain ⟨Z, hZ⟩ := hbox s (by omega) (by omega)
    rw [karTaylorCoeff_sub m n α y y₀ s (by omega)] at hZ
    refine ⟨((n + 1).factorial / (s + 1).factorial : ℕ) * Z, ?_⟩
    have hhead := elim_fdiv_succ s (n + 1) (by omega)
    have hsum : ∑ i ∈ Finset.Ico (s + 1 + 1) (n + 1 + 1),
          ((Nat.choose i s * elimG y y₀ (i - s) *
              ((i - 1).factorial / (s + 1).factorial) : ℕ) : ℝ) *
            ((((n + 1).factorial / (i - 1).factorial : ℕ) : ℝ) *
              (m * α i * ((y : ℝ) - y₀))) =
        (((n + 1).factorial / (s + 1).factorial : ℕ) : ℝ) *
          ∑ i ∈ Finset.Ico (s + 1 + 1) (n + 1 + 1),
            ((Nat.choose i s * elimG y y₀ (i - s) : ℕ) : ℝ) * (m * α i * ((y : ℝ) - y₀)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have h := elim_fdiv_mul (s + 1) (i - 1) (n + 1) (by omega) (by omega)
      simp only [Nat.cast_mul]
      rw [← h]
      ring
    have hMnn : (0 : ℝ) ≤ (((n + 1).factorial / (s + 1).factorial : ℕ) : ℝ) := Nat.cast_nonneg _
    have hfin := elim_abs_scale _ _ _ _ hMnn hZ
    refine le_trans (le_of_eq ?_) (hfin.trans ?_)
    · congr 1
      rw [hsum, ← hhead, Int.cast_mul, Int.cast_natCast]
      ring
    · have he : (1 - ((s + 1 : ℕ) : ℝ) - ρ') = -(s : ℝ) - ρ' := by
        push_cast
        ring
      rw [he]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hPpos.le _)
      exact_mod_cast (Nat.div_le_self _ _).trans hK1
  have hb : ∀ j i, r ≤ j → j < i → i ≤ n + 1 →
      ((Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) *
          ((i - 1).factorial / j.factorial) : ℕ) : ℝ) * (P : ℝ) ^ (1 - (i : ℝ) - ρ') ≤
        (K : ℝ) * (P : ℝ) ^ (1 - (j : ℝ) - ρ') := by
    intro j i hrj hji hin
    have h1 : Nat.choose i (j - 1) ≤ 2 ^ (n + 1) :=
      (Nat.choose_le_two_pow i (j - 1)).trans (Nat.pow_le_pow_right (by norm_num) hin)
    have h2 : elimG y y₀ (i - (j - 1)) ≤ (n + 1) * P ^ (i - j) := by
      refine (elimG_le y y₀ P _ hyP hy₀P).trans ?_
      have : i - (j - 1) - 1 = i - j := by omega
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 : (i - 1).factorial / j.factorial ≤ (n + 1).factorial :=
      (Nat.div_le_self _ _).trans (Nat.factorial_le (by omega))
    have hnat : Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) *
        ((i - 1).factorial / j.factorial) ≤ K * P ^ (i - j) := by
      calc Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) * ((i - 1).factorial / j.factorial)
          ≤ 2 ^ (n + 1) * ((n + 1) * P ^ (i - j)) * (n + 1).factorial :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = K * P ^ (i - j) := by rw [hKdef]; ring
    have hcast : ((Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) *
        ((i - 1).factorial / j.factorial) : ℕ) : ℝ) ≤ (K : ℝ) * (P : ℝ) ^ (i - j) := by
      exact_mod_cast hnat
    calc ((Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) *
          ((i - 1).factorial / j.factorial) : ℕ) : ℝ) * (P : ℝ) ^ (1 - (i : ℝ) - ρ')
        ≤ (K : ℝ) * (P : ℝ) ^ (i - j) * (P : ℝ) ^ (1 - (i : ℝ) - ρ') :=
          mul_le_mul_of_nonneg_right hcast (Real.rpow_nonneg hPpos.le _)
      _ = (K : ℝ) * (P : ℝ) ^ (1 - (j : ℝ) - ρ') := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hPpos]
        congr 2
        rw [Nat.cast_sub hji.le]
        ring
  obtain ⟨C, hC⟩ := elim_tri_geom (n + 1)
    (fun j => (((n + 1).factorial / (j - 1).factorial : ℕ) : ℝ) * (m * α j * ((y : ℝ) - y₀)))
    (fun j i => Nat.choose i (j - 1) * elimG y y₀ (i - (j - 1)) *
      ((i - 1).factorial / j.factorial))
    (fun j => (P : ℝ) ^ (1 - (j : ℝ) - ρ')) (K : ℝ) (Nat.cast_nonneg _) r hrel hb r le_rfl hr
  refine ⟨C, ?_⟩
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hfin : (K : ℝ) * (1 + K) ^ (n + 1 - r) ≤
      (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n := by
    rw [← hKdef]
    push_cast
    calc (K : ℝ) * (1 + K) ^ (n + 1 - r) ≤ (1 + K) * (1 + K) ^ (n + 1 - r) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
      _ = (1 + (K : ℝ)) ^ (n + 1 - r + 1) := by ring
      _ ≤ (1 + (K : ℝ)) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hpos : 0 ≤ (P : ℝ) ^ (1 - (r : ℝ) - ρ') := Real.rpow_nonneg hPpos.le _
  rw [show (((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ) * m * α r * ((y : ℝ) - y₀) =
    (((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ) * (m * α r * ((y : ℝ) - y₀)) from by ring]
  exact hC.trans (mul_le_mul_of_nonneg_right hfin hpos)

private theorem near_int_spacing (M : ℕ) (hM : 0 < M) (a : ℤ) (q : ℕ) (θ : ℝ)
    (hg : Int.gcd a q = 1) (hq : 0 < q) (hθ : |θ| ≤ 1) (d : ℤ) (hd : d ≠ 0)
    (hd2 : 2 * (M : ℤ) * |d| ≤ q) (C : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |(a * M / q + θ * M / (q : ℝ) ^ 2) * d - C| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hdpos : 0 < |d| := abs_pos.mpr hd
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = a * M * d - C * q := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by
    intro h0
    have hdiv : (q : ℤ) ∣ (M * d) * a := ⟨C, by rw [h0] at hz; linarith⟩
    have hco : Int.gcd (q : ℤ) a = 1 := by rw [Int.gcd_comm]; exact hg
    have hdiv2 : (q : ℤ) ∣ M * d := Int.dvd_of_dvd_mul_left_of_gcd_one hdiv hco
    have hMd : (M : ℤ) * d ≠ 0 := mul_ne_zero hMz.ne' hd
    have hle : (q : ℤ) ≤ |(M : ℤ) * d| := Int.le_of_dvd (abs_pos.mpr hMd) ((dvd_abs _ _).mpr hdiv2)
    rw [abs_mul, abs_of_pos hMz] at hle
    have : 0 < (M : ℤ) * |d| := mul_pos hMz hdpos
    linarith
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast this
  have key : (a * M / q + θ * M / (q : ℝ) ^ 2) * d - C = z / q + θ * (M * d) / (q : ℝ) ^ 2 := by
    rw [hz]; push_cast; field_simp; ring
  rw [key]
  have h1 : |(z : ℝ) / q| = |(z : ℝ)| / q := by rw [abs_div, abs_of_pos hq0]
  have hMd : |(M : ℝ) * d| ≤ q / 2 := by
    have h' : (2 : ℝ) * M * |(d : ℝ)| ≤ q := by exact_mod_cast hd2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M)]; linarith
  have h2 : |θ * (M * d) / (q : ℝ) ^ 2| ≤ 1 / (2 * q) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul hθ hMd (abs_nonneg _) zero_le_one)
      (by positivity : (0 : ℝ) ≤ 2 * q)
    nlinarith [h6]
  have h3 : 1 / (q : ℝ) ≤ |(z : ℝ) / q| := by
    rw [h1]; exact div_le_div_of_nonneg_right hz1 hq0.le
  have h4 := abs_sub_abs_le_abs_sub ((z : ℝ) / q) (-(θ * (M * d) / (q : ℝ) ^ 2))
  rw [sub_neg_eq_add, abs_neg] at h4
  have h5 : 1 / (q : ℝ) - 1 / (2 * q) = 1 / (2 * q) := by field_simp; ring
  linarith

private theorem card_separated_le (S : Finset ℤ) (u : ℤ → ℝ) (δ g : ℝ) (hg : 0 < g) (hδ : 0 ≤ δ)
    (hu : ∀ t ∈ S, |u t| ≤ δ)
    (hsep : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → g ≤ |u t - u t'|) :
    (S.card : ℝ) ≤ 2 * δ / g + 1 := by
  have hcard : S.card ≤ (Finset.range (⌊2 * δ / g⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t => ⌊(u t + δ) / g⌋₊) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      have := abs_le.mp (hu t ht)
      exact div_le_div_of_nonneg_right (by linarith [this.2]) hg.le
    · intro t ht t' ht' heq
      by_contra hne
      have h1 := abs_le.mp (hu t ht)
      have h2 := abs_le.mp (hu t' ht')
      have hx : 0 ≤ (u t + δ) / g := div_nonneg (by linarith [h1.1]) hg.le
      have hx' : 0 ≤ (u t' + δ) / g := div_nonneg (by linarith [h2.1]) hg.le
      have a1 := Nat.floor_le hx
      have a2 := Nat.lt_floor_add_one ((u t + δ) / g)
      have b1 := Nat.floor_le hx'
      have b2 := Nat.lt_floor_add_one ((u t' + δ) / g)
      dsimp only at heq
      rw [heq] at a1 a2
      have hlt : |(u t + δ) / g - (u t' + δ) / g| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hsub : (u t + δ) / g - (u t' + δ) / g = (u t - u t') / g := by ring
      rw [hsub, abs_div, abs_of_pos hg, div_lt_one hg] at hlt
      linarith [hsep t ht t' ht' hne]
  rw [Finset.card_range] at hcard
  have hfl := Nat.floor_le (by positivity : 0 ≤ 2 * δ / g)
  calc (S.card : ℝ) ≤ ((⌊2 * δ / g⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * δ / g + 1 := by push_cast; linarith

open Classical in
/-- PROVED: a counting lemma in the place of Vinogradov 1947 Chapter I Lemma 8c p. 27 to 28, with
a slightly different shape of the bound. Let `M > 0`, `δ ≥ 0`, `α = a M / q + θ M / q^2`,
`(a, q) = 1`, `q > 0`, `|θ| ≤ 1`. Among `P'` consecutive integers `t` the number with `α t` within
`δ` of an integer is at most `(4 δ q + 1)(2 M P'/q + 1)`. Proof: cut the range into blocks of
`[q/(2M)] + 1` consecutive integers; for two different `t, t'` of a block `α (t - t')` is at
distance at least `1/(2q)` from every integer, so the block holds at most `4 δ q + 1` solutions. -/
theorem karLemma2_count_near_integers_w (M : ℕ) (hM : 0 < M) (δ : ℝ) (hδ : 0 ≤ δ) (a : ℤ) (q : ℕ)
    (θ : ℝ) (hg : Int.gcd a q = 1) (hq : 0 < q) (hθ : |θ| ≤ 1) (N : ℤ) (P' : ℕ) :
    (((Finset.Ico N (N + P')).filter fun t : ℤ =>
        ∃ C : ℤ, |(a * M / q + θ * M / (q : ℝ) ^ 2) * t - C| ≤ δ).card : ℝ) ≤
      (4 * δ * q + 1) * (2 * M * P' / q + 1) := by
  obtain ⟨α', hα'⟩ : ∃ α' : ℝ, α' = a * M / q + θ * M / (q : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hα']
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = q / (2 * M) + 1 := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; exact Nat.succ_pos _
  have hmaps : ((((Finset.Ico N (N + P')).filter fun t : ℤ =>
      ∃ C : ℤ, |α' * t - C| ≤ δ) : Finset ℤ) : Set ℤ).MapsTo (fun t => (t - N).toNat / L)
      (Finset.range (P' / L + 1)) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.div_le_div_right
    rw [Int.toNat_le]; linarith [ht.1.2]
  have hfib : ∀ j ∈ Finset.range (P' / L + 1),
      (((((Finset.Ico N (N + P')).filter fun t : ℤ => ∃ C : ℤ, |α' * t - C| ≤ δ).filter
        fun t => (t - N).toNat / L = j).card : ℕ) : ℝ) ≤ 4 * δ * q + 1 := by
    intro j _
    let Cf : ℤ → ℤ := fun t => if h : ∃ C : ℤ, |α' * t - C| ≤ δ then h.choose else 0
    have hCf : ∀ t : ℤ, (∃ C : ℤ, |α' * t - C| ≤ δ) → |α' * t - Cf t| ≤ δ := by
      intro t ht
      have : Cf t = ht.choose := dif_pos ht
      rw [this]; exact ht.choose_spec
    have hsep := card_separated_le
      (((Finset.Ico N (N + P')).filter fun t : ℤ => ∃ C : ℤ, |α' * t - C| ≤ δ).filter
        fun t => (t - N).toNat / L = j)
      (fun t => α' * t - Cf t) δ (1 / (2 * q)) (by positivity) hδ
      (fun t ht => hCf t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
      (by
        intro t ht t' ht' hne
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at ht ht'
        have ht0 : 0 ≤ t - N := by linarith [ht.1.1.1]
        have ht0' : 0 ≤ t' - N := by linarith [ht'.1.1.1]
        have hk := Int.toNat_of_nonneg ht0
        have hk' := Int.toNat_of_nonneg ht0'
        have e1 : (((t - N).toNat : ℕ) : ℤ) = L * (j : ℤ) + (((t - N).toNat % L : ℕ) : ℤ) := by
          have := Nat.div_add_mod (t - N).toNat L
          rw [ht.2] at this
          exact_mod_cast this.symm
        have e2 : (((t' - N).toNat : ℕ) : ℤ) = L * (j : ℤ) + (((t' - N).toNat % L : ℕ) : ℤ) := by
          have := Nat.div_add_mod (t' - N).toNat L
          rw [ht'.2] at this
          exact_mod_cast this.symm
        have m1 : (((t - N).toNat % L : ℕ) : ℤ) < L := by exact_mod_cast Nat.mod_lt _ hLpos
        have m2 : (((t' - N).toNat % L : ℕ) : ℤ) < L := by exact_mod_cast Nat.mod_lt _ hLpos
        have n1 : (0 : ℤ) ≤ (((t - N).toNat % L : ℕ) : ℤ) := Int.natCast_nonneg _
        have n2 : (0 : ℤ) ≤ (((t' - N).toNat % L : ℕ) : ℤ) := Int.natCast_nonneg _
        have hLz : (L : ℤ) = ((q / (2 * M) : ℕ) : ℤ) + 1 := by rw [hL]; push_cast; rfl
        have habs : |t - t'| ≤ ((q / (2 * M) : ℕ) : ℤ) := by
          rw [abs_le]; constructor <;> linarith
        have hmd : (2 * (M : ℤ)) * ((q / (2 * M) : ℕ) : ℤ) ≤ q := by
          exact_mod_cast Nat.mul_div_le q (2 * M)
        have hd : 2 * (M : ℤ) * |t - t'| ≤ q :=
          (mul_le_mul_of_nonneg_left habs (by positivity)).trans hmd
        have hsp := near_int_spacing M hM a q θ hg hq hθ (t - t') (sub_ne_zero.mpr hne) hd
          (Cf t - Cf t')
        rw [← hα'] at hsp
        have e : (α' * t - Cf t) - (α' * t' - Cf t') =
            α' * ((t - t' : ℤ) : ℝ) - ((Cf t - Cf t' : ℤ) : ℝ) := by push_cast; ring
        rw [e]; exact hsp)
    calc _ ≤ 2 * δ / (1 / (2 * (q : ℝ))) + 1 := hsep
      _ = 4 * δ * q + 1 := by field_simp; ring
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hJle : ((P' / L + 1 : ℕ) : ℝ) ≤ 2 * M * P' / q + 1 := by
    push_cast
    have h1 : ((P' / L : ℕ) : ℝ) ≤ (P' : ℝ) / L := Nat.cast_div_le
    have hLr : (q : ℝ) ≤ 2 * M * L := by
      have := Nat.lt_mul_div_succ q (by omega : 0 < 2 * M)
      rw [← hL] at this
      exact_mod_cast this.le
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
    have h2 : (P' : ℝ) / L ≤ 2 * M * P' / q := by
      rw [div_le_div_iff₀ hL0 hq0]
      nlinarith [mul_le_mul_of_nonneg_left hLr (Nat.cast_nonneg P' : (0 : ℝ) ≤ P')]
    linarith
  rw [hsum]
  push_cast
  calc ∑ j ∈ Finset.range (P' / L + 1),
        (((((Finset.Ico N (N + P')).filter fun t : ℤ => ∃ C : ℤ, |α' * t - C| ≤ δ).filter
          fun t => (t - N).toNat / L = j).card : ℕ) : ℝ)
      ≤ ∑ _j ∈ Finset.range (P' / L + 1), (4 * δ * q + 1) := Finset.sum_le_sum hfib
    _ = ((P' / L + 1 : ℕ) : ℝ) * (4 * δ * q + 1) := by simp; ring
    _ ≤ (2 * M * P' / q + 1) * (4 * δ * q + 1) :=
        mul_le_mul_of_nonneg_right hJle (by positivity)
    _ = (4 * δ * q + 1) * (2 * M * P' / q + 1) := by ring

private theorem overlap_const_prod (n r : ℕ) (hn : 12 ≤ n) :
    (4 * (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n + 1) *
      (2 * (((n + 1).factorial / (r - 1).factorial : ℕ) : ℝ)) ≤ (8 * n : ℝ) ^ (n ^ 3) := by
  have h0 : (n + 1).factorial ≤ (n + 1) ^ (n + 1) := Nat.factorial_le_pow (n + 1)
  have hD : (n + 1).factorial / (r - 1).factorial ≤ (8 * n) ^ (n + 1) :=
    (Nat.div_le_self _ _).trans (h0.trans (Nat.pow_le_pow_left (by omega) _))
  have h1 : 1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) ≤ (8 * n) ^ (n + 2) := by
    have hpos : 1 ≤ (n + 1) ^ (n + 1) * (n + 1) * 2 ^ (n + 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)
        ≤ 1 + (n + 1) ^ (n + 1) * (n + 1) * 2 ^ (n + 1) := by gcongr
      _ ≤ 2 * ((n + 1) ^ (n + 1) * (n + 1) * 2 ^ (n + 1)) := by omega
      _ = (2 * (n + 1)) ^ (n + 2) := by rw [mul_pow]; ring
      _ ≤ (8 * n) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
  have hc1 : 1 ≤ (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n :=
    Nat.one_le_pow _ _ (by omega)
  have h2 : (4 * (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n + 1) *
      (2 * ((n + 1).factorial / (r - 1).factorial)) ≤ (8 * n) ^ (n ^ 3) := by
    calc (4 * (1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1)) ^ n + 1) *
          (2 * ((n + 1).factorial / (r - 1).factorial))
        ≤ (5 * ((8 * n) ^ (n + 2)) ^ n) * (2 * (8 * n) ^ (n + 1)) := by
          refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left 2 hD)
          have := Nat.pow_le_pow_left h1 n
          omega
      _ = 10 * ((8 * n) ^ ((n + 2) * n) * (8 * n) ^ (n + 1)) := by rw [← pow_mul]; ring
      _ ≤ (8 * n) * ((8 * n) ^ ((n + 2) * n) * (8 * n) ^ (n + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (8 * n) ^ ((n + 2) * n + (n + 1) + 1) := by
          rw [← pow_add, ← pow_succ']
      _ ≤ (8 * n) ^ (n ^ 3) := Nat.pow_le_pow_right (by omega) (by
          have a1 : 12 * n ≤ n * n := Nat.mul_le_mul_right n hn
          have a2 : 12 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn
          have a3 : n ^ 3 = n * (n * n) := by ring
          nlinarith [a1, a2, a3])
  exact_mod_cast h2

open Classical in
/-- PROVED from `leaf_karLemma2_elimination` and `karLemma2_count_near_integers_w`: Vinogradov 1947
Chapter VI, the overlap count of Lemma 6 p. 99 to 101, the display
`Σ_y τ(Ω_y) ≪ H` p. 99 with the implied constant made explicit as `(8 n)^(n^3)` and with
`H = m (1 + q P^(1-r-ρ'))(P q^(-1) + 1)`, a little weaker than the `(m + q P^(-r-ρ'+1))(P q^(-1) + 1)`
of the source and enough for display (34). For `1 ≤ y ≤ Y ≤ P` at most that many of the regions
`Ω_y` round the Taylor points contain a point that differs from `β` by integers: fix one such
`y_0`, the elimination puts every other `y` among the `t = y - y_0` with
`‖D m α_r t‖ ≤ c' P^(1-r-ρ')`, and the counting lemma with `D m` for `M` counts them. -/
theorem karLemma2_overlap_count_w (n m P Y : ℕ) (hn : 12 ≤ n) (hm : 0 < m) (hP : 0 < P)
    (hY : Y ≤ P) (α : ℕ → ℝ) (r : ℕ) (hr2 : 2 ≤ r) (hr : r ≤ n + 1) (a : ℤ) (q : ℕ) (θ : ℝ)
    (hg : Int.gcd a q = 1) (hq : 1 < q) (hθ : |θ| ≤ 1)
    (hα : α r = a / q + θ / (q : ℝ) ^ 2) (ρ' : ℝ) (β : Fin n → ℝ) :
    (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
        (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)).card : ℝ) ≤
      (8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
        ((P : ℝ) / q + 1) := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Pp, hPp⟩ : ∃ Pp : ℝ, Pp = (P : ℝ) ^ (1 - (r : ℝ) - ρ') := ⟨_, rfl⟩
  rw [← hPp]
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  rcases ((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)).eq_empty_or_nonempty
    with hE | ⟨y₀, hy₀⟩
  · rw [hE, Finset.card_empty, Nat.cast_zero]
    positivity
  rw [Finset.mem_filter, Finset.mem_Icc] at hy₀
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = (n + 1).factorial / (r - 1).factorial := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hDdef]; exact Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ,
      c' = (((1 + (n + 1).factorial * (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ)) ^ n := ⟨_, rfl⟩
  have hc'1 : 1 ≤ c' := by
    rw [hc'def]; exact one_le_pow₀ (by exact_mod_cast Nat.le_add_right 1 _)
  have hcnt := karLemma2_count_near_integers_w (D * m) (Nat.mul_pos hDpos hm) (c' * Pp)
    (mul_nonneg (by linarith) hPp0) a q θ hg (by omega) hθ (1 - y₀) Y
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 Y).filter fun y =>
      ∃ z : Fin n → ℤ, (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y))
    (t := (Finset.Ico (1 - (y₀ : ℤ)) (1 - (y₀ : ℤ) + Y)).filter fun t : ℤ =>
      ∃ C : ℤ, |(a * ((D * m : ℕ) : ℝ) / q + θ * ((D * m : ℕ) : ℝ) / (q : ℝ) ^ 2) * t - C| ≤
        c' * Pp)
    (fun y : ℕ => (y : ℤ) - y₀)
    (by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      dsimp only
      have hy1 := hy.1.1
      have hy2 := hy.1.2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨C, hC⟩ := leaf_karLemma2_elimination n m P (by omega) hP α r hr2 hr ρ' β y y₀
        hy.1.1 (hy.1.2.trans hY) hy₀.1.1 (hy₀.1.2.trans hY) hy.2 hy₀.2
      refine ⟨C, ?_⟩
      have heq : (a * ((D * m : ℕ) : ℝ) / q + θ * ((D * m : ℕ) : ℝ) / (q : ℝ) ^ 2) *
          (((y : ℤ) - (y₀ : ℤ) : ℤ) : ℝ) = (D : ℝ) * m * α r * ((y : ℝ) - y₀) := by
        rw [hα]; push_cast; ring
      rw [heq, hDdef, hc'def, hPp]
      exact hC)
    (by
      intro y _ y' _ h
      simpa using h)
  have hcardR : (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
      (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)).card : ℝ) ≤
      (4 * (c' * Pp) * q + 1) * (2 * ((D * m : ℕ) : ℝ) * Y / q + 1) :=
    (Nat.cast_le.mpr hcard).trans hcnt
  refine hcardR.trans ?_
  have hconst := overlap_const_prod n r hn
  rw [← hDdef, ← hc'def] at hconst
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hYP : (Y : ℝ) ≤ P := by exact_mod_cast hY
  have hX0 : (0 : ℝ) ≤ q * Pp := mul_nonneg hqpos.le hPp0
  have hf1 : 4 * (c' * Pp) * q + 1 ≤ (4 * c' + 1) * (1 + q * Pp) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * c') hX0]
  have hf2 : 2 * ((D * m : ℕ) : ℝ) * Y / q + 1 ≤ (2 * D) * (m * ((P : ℝ) / q + 1)) := by
    push_cast
    have hYq : (Y : ℝ) / q ≤ P / q := div_le_div_of_nonneg_right hYP hqpos.le
    have hPq0 : (0 : ℝ) ≤ P / q := by positivity
    have hDm : (1 : ℝ) ≤ 2 * D * m := by nlinarith
    have e : 2 * ((D : ℝ) * m) * Y / q = 2 * D * m * (Y / q) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hYq (by positivity : (0 : ℝ) ≤ 2 * D * m)]
  have hf10 : (0 : ℝ) ≤ 4 * (c' * Pp) * q + 1 := by positivity
  have hrhs0 : (0 : ℝ) ≤ (2 * D) * (m * ((P : ℝ) / q + 1)) := by positivity
  calc (4 * (c' * Pp) * q + 1) * (2 * ((D * m : ℕ) : ℝ) * Y / q + 1)
      ≤ ((4 * c' + 1) * (1 + q * Pp)) * ((2 * D) * (m * ((P : ℝ) / q + 1))) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = ((4 * c' + 1) * (2 * D)) * ((m * (1 + q * Pp)) * ((P : ℝ) / q + 1)) := by ring
    _ ≤ (8 * n : ℝ) ^ (n ^ 3) * ((m * (1 + q * Pp)) * ((P : ℝ) / q + 1)) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * Pp)) * ((P : ℝ) / q + 1) := by ring

/-- PROVED: Vinogradov 1947
Chapter VI display (34) p. 104, `H ≪ m P^(1-τ)` "in the three cases in the enunciation", with the
explicit constant 4, for the overlap bound of `karLemma2_overlap_count_w`:
`m (1 + q P^(1-r-ρ'))(P/q + 1) ≤ 4 m P^(1-τ)`. -/
theorem karLemma2_display34_w (m P r q : ℕ) (hm : 0 < m) (hP : 1 < P) (hr2 : 2 ≤ r) (hq : 1 < q)
    (ρ' : ℝ) (hρ : 0 ≤ ρ') :
    ((m : ℝ) * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) * ((P : ℝ) / q + 1) ≤
      4 * m * (P : ℝ) ^ (1 - karTau P q r) := by
  have hPr : (1 : ℝ) < P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hlP : 0 < Real.log P := Real.log_pos hPr
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hpow : (P : ℝ) ^ (Real.log q / Real.log P) = q := by
    rw [Real.rpow_def_of_pos hP0, mul_div_cancel₀ _ hlP.ne', Real.exp_log hq0]
  have hXnn : (0 : ℝ) ≤ q * (P : ℝ) ^ (1 - (r : ℝ) - ρ') := by positivity
  have hmono : (P : ℝ) ^ (1 - (r : ℝ) - ρ') ≤ (P : ℝ) ^ (1 - (r : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hPr.le (by linarith)
  have hcast : (P : ℝ) ^ (r - 1) = (P : ℝ) ^ ((r : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hprod : (P : ℝ) ^ ((r : ℝ) - 1) * (P : ℝ) ^ (1 - (r : ℝ)) = 1 := by
    rw [← Real.rpow_add hP0]; simp
  unfold karTau
  split_ifs with h1 h2
  · have hτ : (P : ℝ) ^ (1 - Real.log q / Real.log P) = P / q := by
      rw [Real.rpow_sub hP0, Real.rpow_one, hpow]
    rw [hτ]
    have hle1 : (P : ℝ) ^ (1 - (r : ℝ)) ≤ (P : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hPr.le (by linarith)
    rw [Real.rpow_neg_one] at hle1
    have hx : (q : ℝ) * (P : ℝ) ^ (1 - (r : ℝ) - ρ') ≤ 1 := by
      calc (q : ℝ) * (P : ℝ) ^ (1 - (r : ℝ) - ρ') ≤ P * (P : ℝ)⁻¹ :=
            mul_le_mul h1 (hmono.trans hle1) (by positivity) hP0.le
        _ = 1 := mul_inv_cancel₀ hP0.ne'
    have hPq : (1 : ℝ) ≤ P / q := by rw [le_div_iff₀ hq0]; linarith
    calc ((m : ℝ) * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) * ((P : ℝ) / q + 1)
        ≤ (m * 2) * (2 * (P / q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hm0) (by linarith) (by positivity)
            (by positivity)
      _ = 4 * m * (P / q) := by ring
  · rw [sub_self, Real.rpow_zero, mul_one]
    rw [hcast] at h2
    have hx : (q : ℝ) * (P : ℝ) ^ (1 - (r : ℝ) - ρ') ≤ 1 := by
      calc (q : ℝ) * (P : ℝ) ^ (1 - (r : ℝ) - ρ')
          ≤ (P : ℝ) ^ ((r : ℝ) - 1) * (P : ℝ) ^ (1 - (r : ℝ)) :=
            mul_le_mul h2 hmono (by positivity) (by positivity)
        _ = 1 := hprod
    have hPq : (P : ℝ) / q ≤ 1 := by rw [div_le_one hq0]; linarith
    calc ((m : ℝ) * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) * ((P : ℝ) / q + 1)
        ≤ (m * 2) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hm0) (by linarith) (by positivity)
            (by positivity)
      _ = 4 * m := by ring
  · rw [not_le] at h1 h2
    rw [hcast] at h2
    have hτ : (P : ℝ) ^ (1 - ((r : ℝ) - Real.log q / Real.log P)) =
        (P : ℝ) ^ (1 - (r : ℝ)) * q := by
      rw [show (1 : ℝ) - ((r : ℝ) - Real.log q / Real.log P) =
        (1 - (r : ℝ)) + Real.log q / Real.log P by ring, Real.rpow_add hP0, hpow]
    rw [hτ]
    have hpos : (0 : ℝ) < (P : ℝ) ^ (1 - (r : ℝ)) := Real.rpow_pos_of_pos hP0 _
    have hx1 : (1 : ℝ) ≤ (P : ℝ) ^ (1 - (r : ℝ)) * q := by
      calc (1 : ℝ) = (P : ℝ) ^ (1 - (r : ℝ)) * (P : ℝ) ^ ((r : ℝ) - 1) := by
            rw [mul_comm]; exact hprod.symm
        _ ≤ (P : ℝ) ^ (1 - (r : ℝ)) * q := mul_le_mul_of_nonneg_left h2.le hpos.le
    have hx : (q : ℝ) * (P : ℝ) ^ (1 - (r : ℝ) - ρ') ≤ (P : ℝ) ^ (1 - (r : ℝ)) * q := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmono hq0.le
    have hPq : (P : ℝ) / q ≤ 1 := by rw [div_le_one hq0]; linarith
    calc ((m : ℝ) * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) * ((P : ℝ) / q + 1)
        ≤ (m * (2 * ((P : ℝ) ^ (1 - (r : ℝ)) * q))) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hm0) (by linarith) (by positivity)
            (by positivity)
      _ = 4 * m * ((P : ℝ) ^ (1 - (r : ℝ)) * q) := by ring

private theorem exp_five_lt : Real.exp 5 < 1872 := by
  have h := Real.exp_one_lt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [h5]
  calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
    _ < 1872 := by norm_num

/-- PROVED: Vinogradov 1947 Chapter VI display (30) p. 102: if `k ≥ n log(3n(n+1)/τ)` then
`σ = (1 - 1/n)^k ≤ τ / (3n(n+1))`, from `1 - ν ≤ e^(-ν)`. -/
theorem karLemma2_display30_w (n k : ℕ) (hn : 2 ≤ n) (τ : ℝ) (hτ : 0 < τ)
    (hk : (n : ℝ) * Real.log (3 * n * (n + 1) / τ) ≤ k) :
    (1 - 1 / (n : ℝ)) ^ k ≤ τ / (3 * n * (n + 1)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hN]; exact hN1
  have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  calc (1 - 1 / (n : ℝ)) ^ k ≤ Real.exp (-(1 / (n : ℝ))) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = Real.exp (k * (-(1 / (n : ℝ)))) := (Real.exp_nat_mul _ k).symm
    _ ≤ Real.exp (-Real.log (3 * n * (n + 1) / τ)) := by
        apply Real.exp_le_exp.mpr
        have h2 : Real.log (3 * n * (n + 1) / τ) ≤ k / n := by rw [le_div_iff₀ hN]; linarith
        have e : (k : ℝ) * (-(1 / (n : ℝ))) = -(k / n) := by ring
        rw [e]; linarith
    _ = τ / (3 * n * (n + 1)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

private theorem param_const_cmp (n : ℕ) (hn : 12 ≤ n) (L : ℝ) (hL : 5 ≤ L) :
    16 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) + 2 * Real.pi * n + 2 <
      (8 * n : ℝ) ^ (0.5 * n * L) := by
  have hN : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have h8 : (1 : ℝ) < 8 * n := by linarith
  have h80 : (0 : ℝ) < 8 * n := by linarith
  have ha2 : (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) ≤ (8 * n : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    have h20 : (20 * n : ℝ) ≤ (8 * n : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    calc (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) ≤ ((8 * n : ℝ) ^ (2 : ℝ)) ^ (((n : ℝ) + 1) / 4) :=
          Real.rpow_le_rpow (by positivity) h20 (by positivity)
      _ = (8 * n : ℝ) ^ (((n : ℝ) + 1) / 2) := by
          rw [← Real.rpow_mul h80.le]; congr 1; ring
  have hone : (8 * n : ℝ) = (8 * n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
  have hbig : (8 * n : ℝ) ^ (1 : ℝ) ≤ (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) :=
    Real.rpow_le_rpow_of_exponent_le h8.le (by linarith)
  have hprod : 16 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) ≤
      (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by
    have e : (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) =
        (8 * n : ℝ) ^ (1 : ℝ) * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (8 * n : ℝ) ^ (((n : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add h80, ← Real.rpow_add h80]; congr 1; ring
    rw [e, Real.rpow_one]
    have hp1 : (0 : ℝ) ≤ (8 * n : ℝ) ^ ((n : ℝ) / 2) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hp1) ha2 (by positivity)
      (by positivity)
  have hpi : 2 * Real.pi * n + 2 ≤ (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by
    have : 2 * Real.pi * n + 2 ≤ 8 * n := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [hone] at this
    exact this.trans hbig
  have hsum : 16 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) +
      2 * Real.pi * n + 2 ≤ (8 * n : ℝ) ^ ((n : ℝ) + 5 / 2) := by
    have e : (8 * n : ℝ) ^ ((n : ℝ) + 5 / 2) =
        (8 * n : ℝ) ^ (1 : ℝ) * (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by
      rw [← Real.rpow_add h80]; congr 1; ring
    rw [e, Real.rpow_one]
    have hpos : (0 : ℝ) ≤ (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) := by positivity
    have h2 : 2 * (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) ≤ 8 * n * (8 * n : ℝ) ^ ((n : ℝ) + 3 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    linarith
  refine lt_of_le_of_lt hsum (Real.rpow_lt_rpow_of_exponent_lt h8 ?_)
  nlinarith

set_option maxHeartbeats 1600000 in
private theorem param_core (n m P r q : ℕ) (hn : 12 ≤ n) (hm : 0 < m) (hP1 : 1 < P)
    (τ L ρ : ℝ) (hL : L = Real.log (12 * n * (n + 1) / τ)) (hρ : ρ = τ / (3 * (n : ℝ) ^ 2 * L))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (h34' : ∀ ρ' : ℝ, 0 ≤ ρ' →
      ((m : ℝ) * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) * ((P : ℝ) / q + 1) ≤
        4 * m * (P : ℝ) ^ (1 - τ)) :
    ∃ (Y k B : ℕ) (ρ' : ℝ), 1 ≤ Y ∧ Y ≤ P ∧ 1 ≤ k ∧
        B = n * k + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ∧ 0 ≤ ρ' ∧
        (2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              ((8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
                  ((P : ℝ) / q + 1) *
                ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
                (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                  + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k))) / Y
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B))) ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * L) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  have hN : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hPr : (1 : ℝ) < P := by exact_mod_cast hP1
  have hP0 : (0 : ℝ) < P := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hx3 : (0 : ℝ) < 3 * n * (n + 1) / τ := by positivity
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (3 * n * (n + 1) / τ) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c4 : ℝ, c4 = Real.log 4 := ⟨_, rfl⟩
  have hL4 : L = c4 + ℓ := by
    rw [hL, hℓ, hc4, ← Real.log_mul (by norm_num) hx3.ne']; congr 1; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hc4lo : (1.38 : ℝ) ≤ c4 := by rw [hc4, hlog4]; linarith [Real.log_two_gt_d9]
  have hc4hi : c4 ≤ 1.387 := by rw [hc4, hlog4]; linarith [Real.log_two_lt_d9]
  have hL5 : 5 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have hnn : (156 : ℝ) ≤ n * (n + 1) := by nlinarith
    have h1872 : (1872 : ℝ) ≤ 12 * n * (n + 1) / τ := by
      rw [le_div_iff₀ hτ0]; linarith
    linarith [exp_five_lt]
  have hℓlo : 3.6 ≤ ℓ := by linarith
  have hNℓ : (0 : ℝ) ≤ n * ℓ := mul_nonneg hN0.le (by linarith)
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈(n : ℝ) * ℓ⌉₊ := ⟨_, rfl⟩
  have hk_lo : (n : ℝ) * ℓ ≤ k := by rw [hkdef]; exact Nat.le_ceil _
  have hk_hi : (k : ℝ) < n * ℓ + 1 := by rw [hkdef]; exact Nat.ceil_lt_add_one hNℓ
  have hk1r : (1 : ℝ) ≤ k := by
    have : (1 : ℝ) ≤ n * ℓ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  have hk1 : 1 ≤ k := by exact_mod_cast hk1r
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ, F = ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ := ⟨_, rfl⟩
  have hcastD : ((n * (n + 1) : ℕ) : ℝ) = n * (n + 1) := by push_cast; ring
  have hF_hi : (F : ℝ) ≤ (n : ℝ) * (n + 1) / 4 + 1 := by
    rw [hFdef, ← hcastD]; exact Nat.floor_le (by positivity)
  have hF_lo : (n : ℝ) * (n + 1) / 4 < F := by
    have := Nat.lt_floor_add_one (((n * (n + 1) : ℕ) : ℝ) / 4 + 1)
    rw [← hFdef, hcastD] at this; linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = n * k + F := ⟨_, rfl⟩
  have hBr : (B : ℝ) = n * k + F := by rw [hBdef]; push_cast; ring
  have hNN : 12 * (n : ℝ) ≤ n ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hN hN0.le
  have hN2 : (144 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hN2L : (n : ℝ) ^ 2 * L = n ^ 2 * c4 + n ^ 2 * ℓ := by rw [hL4]; ring
  have h_a : (n : ℝ) ^ 2 * ℓ ≤ n * k := by
    have := mul_le_mul_of_nonneg_left hk_lo hN0.le; linarith
  have h_f : (n : ℝ) * k ≤ n ^ 2 * ℓ + n := by
    have := mul_le_mul_of_nonneg_left hk_hi.le hN0.le; linarith
  have h_c : (n : ℝ) ^ 2 * c4 ≤ n ^ 2 * 1.387 := mul_le_mul_of_nonneg_left hc4hi (by positivity)
  have h_g : (n : ℝ) ^ 2 * 1.38 ≤ n ^ 2 * c4 := mul_le_mul_of_nonneg_left hc4lo (by positivity)
  have h_d : (n : ℝ) ^ 2 * 5 ≤ n ^ 2 * L := mul_le_mul_of_nonneg_left hL5 (by positivity)
  have hB_lo : 3 * (n : ℝ) ^ 2 * L ≤ 4 * B := by
    rw [hBr]; linarith [h_a, h_c, h_d, hN2L, hF_lo, hN0]
  have hB_hi : (B : ℝ) ≤ (n : ℝ) ^ 2 * L := by
    rw [hBr]; linarith [h_f, h_g, hN2L, hF_hi, hNN, hN]
  have hB_N2 : (n : ℝ) ^ 2 ≤ B := by linarith [hB_lo, h_d]
  have hB0 : (0 : ℝ) < B := by linarith [hB_N2, hN2]
  have hNkB : (n : ℝ) * k ≤ B := by
    rw [hBr]; have : (0 : ℝ) ≤ F := Nat.cast_nonneg F; linarith
  have hLpos : 0 < L := by linarith
  have hDd : (0 : ℝ) < 3 * (n : ℝ) ^ 2 * L := by positivity
  have hρpos : 0 < ρ := by rw [hρ]; exact div_pos hτ0 hDd
  have hρN : (n : ℝ) ^ 2 * L * ρ = τ / 3 := by rw [hρ]; field_simp
  have hρ1 : ρ ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right h_d hρpos.le, mul_le_mul_of_nonneg_right hN2 hρpos.le,
      hρN, hτ1]
  have h_np1ρ : ((n : ℝ) + 1) * ρ ≤ τ / 6 := by
    have h1 : 0 ≤ (n : ℝ) ^ 2 * L - 2 * n - 2 := by linarith [h_d, hNN, hN]
    have := mul_nonneg h1 hρpos.le
    linarith [hρN]
  have hBρ : (B : ℝ) * ρ ≤ τ / 3 := by
    have := mul_le_mul_of_nonneg_right hB_hi hρpos.le; linarith
  have h34 := h34' ρ hρpos.le
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (P : ℝ) ^ (1 - ρ) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Real.one_le_rpow hPr.le (by linarith)
  have hX0 : 0 < X := by linarith
  have hXP : X ≤ P := by
    rw [hXdef]
    calc (P : ℝ) ^ (1 - ρ) ≤ (P : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hPr.le (by linarith)
      _ = P := Real.rpow_one _
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = ⌊X⌋₊ := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hYdef]; exact Nat.floor_pos.mpr hX1
  have hYX : (Y : ℝ) ≤ X := by rw [hYdef]; exact Nat.floor_le (by linarith)
  have hYlt : X < Y + 1 := by rw [hYdef]; exact Nat.lt_floor_add_one X
  have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYP : Y ≤ P := by exact_mod_cast hYX.trans hXP
  refine ⟨Y, k, B, ρ, hY1, hYP, hk1, by rw [hBdef, hFdef], hρpos.le, ?_⟩
  rw [← hXdef]
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = ((n * (n + 1) : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  rw [← hDn]
  have hDnv : Dn = n * (n + 1) / 2 := by rw [hDn, hcastD]
  have hDn0 : 0 ≤ Dn := by rw [hDnv]; positivity
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (1 - 1 / (n : ℝ)) ^ k := ⟨_, rfl⟩
  rw [← hσdef]
  have hσ : Dn * σ ≤ τ / 6 := by
    have h30 := karLemma2_display30_w n k (by omega) τ hτ0 (by rw [← hℓ]; exact hk_lo)
    rw [← hσdef] at h30
    rw [hDnv]
    calc (n : ℝ) * (n + 1) / 2 * σ ≤ n * (n + 1) / 2 * (τ / (3 * n * (n + 1))) :=
          mul_le_mul_of_nonneg_left h30 (by positivity)
      _ = τ / 6 := by field_simp; ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (8 * n : ℝ) ^ (n ^ 3) := ⟨_, rfl⟩
  rw [← hKdef]
  have hK0 : 0 < K := by rw [hKdef]; positivity
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (20 * n : ℝ) ^ (Dn * k) := ⟨_, rfl⟩
  rw [← hTdef]
  have hT0 : 0 < T := by rw [hTdef]; positivity
  have hKTm : (0 : ℝ) < 4 * K * T * m := by positivity
  have hstep1 : (P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y ≤ 8 * K * T * m * X ^ (2 * B) := by
    have hW0 : (0 : ℝ) ≤ (P : ℝ) ^ (Dn + n * ρ) := by positivity
    have hM0 : (0 : ℝ) ≤ T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ) := by positivity
    have hH : K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) ≤
        K * (4 * m * (P : ℝ) ^ (1 - τ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h34 hK0.le
    have hnum : (P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) ≤
        (P : ℝ) ^ (Dn + n * ρ) * (K * (4 * m * (P : ℝ) ^ (1 - τ)) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH hM0) hW0
    have hcomb : (P : ℝ) ^ (Dn + n * ρ) * (P : ℝ) ^ (1 - τ) *
        (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ) =
        (P : ℝ) ^ ((2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ) := by
      rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 1; ring
    have hexp : (2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ ≤ (1 - ρ) * ((2 * B : ℕ) : ℝ) + (1 - ρ) := by
      push_cast; linarith [h_np1ρ, hσ, hBρ]
    have hpow : (P : ℝ) ^ ((2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ) ≤ X ^ (2 * B) * X := by
      calc (P : ℝ) ^ ((2 * B : ℝ) + 1 - τ + n * ρ + Dn * σ)
          ≤ (P : ℝ) ^ ((1 - ρ) * ((2 * B : ℕ) : ℝ) + (1 - ρ)) :=
            Real.rpow_le_rpow_of_exponent_le hPr.le hexp
        _ = X ^ (2 * B) * X := by
            rw [Real.rpow_add hP0, Real.rpow_mul hP0.le, Real.rpow_natCast, ← hXdef]
    rw [div_le_iff₀ hY0]
    calc (P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ)))
        ≤ (P : ℝ) ^ (Dn + n * ρ) * (K * (4 * m * (P : ℝ) ^ (1 - τ)) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) := hnum
      _ = 4 * K * T * m * ((P : ℝ) ^ (Dn + n * ρ) * (P : ℝ) ^ (1 - τ) *
          (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ)) := by ring
      _ ≤ 4 * K * T * m * (X ^ (2 * B) * X) := by
          rw [hcomb]; exact mul_le_mul_of_nonneg_left hpow hKTm.le
      _ ≤ 8 * K * T * m * X ^ (2 * B) * Y := by
          have hXY : X ≤ 2 * Y := by linarith
          have hc : (0 : ℝ) ≤ 4 * K * T * m * X ^ (2 * B) :=
            mul_nonneg hKTm.le (pow_nonneg hX0.le _)
          linarith [mul_le_mul_of_nonneg_left hXY hc]
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = 8 * K * T * m := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  have hpin : (0 : ℝ) ≤ Real.pi * n := by positivity
  have hinner : 2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B)) ≤
      (2 * X) ^ (2 * B) * (G + (Real.pi * n) ^ (2 * B)) := by
    have h2 : (2 : ℝ) ^ (2 * B - 1) ≤ 2 ^ (2 * B) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hsum : (P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B) ≤
        G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B) := by
      rw [mul_pow (Real.pi * n) X, hGdef]; exact add_le_add hstep1 le_rfl
    have hR0 : 0 ≤ G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B) :=
      add_nonneg (mul_nonneg hG0 (pow_nonneg hX0.le _))
        (mul_nonneg (pow_nonneg hpin _) (pow_nonneg hX0.le _))
    calc 2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
        (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
          (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B))
        ≤ 2 ^ (2 * B - 1) * (G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 2 ^ (2 * B) * (G * X ^ (2 * B) + (Real.pi * n) ^ (2 * B) * X ^ (2 * B)) :=
          mul_le_mul_of_nonneg_right h2 hR0
      _ = (2 * X) ^ (2 * B) * (G + (Real.pi * n) ^ (2 * B)) := by rw [mul_pow]; ring
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = (1 : ℝ) / (2 * B) := ⟨_, rfl⟩
  rw [← hedef]
  have he0 : 0 < e := by rw [hedef]; positivity
  have he1 : e ≤ 1 := by
    rw [hedef, div_le_one (by positivity)]; linarith [hB_N2, hN2]
  have heinv : e = (((2 * B : ℕ) : ℝ))⁻¹ := by rw [hedef]; push_cast; rw [one_div]
  have h2B0 : (2 * B) ≠ 0 := by
    have : 0 < B := by exact_mod_cast hB0
    omega
  have hbase0 : (0 : ℝ) ≤ 2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B)) := by
    positivity
  have hroot : (2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B))) ^ e ≤
      2 * X * (G ^ e + Real.pi * n) := by
    have h1 := Real.rpow_add_le_add_rpow hG0 (pow_nonneg hpin (2 * B)) he0.le he1
    have h2 : ((Real.pi * n) ^ (2 * B)) ^ e = Real.pi * n := by
      rw [heinv, Real.pow_rpow_inv_natCast hpin h2B0]
    have h3 : ((2 * X) ^ (2 * B)) ^ e = 2 * X := by
      rw [heinv, Real.pow_rpow_inv_natCast (by positivity) h2B0]
    rw [h2] at h1
    calc _ ≤ ((2 * X) ^ (2 * B) * (G + (Real.pi * n) ^ (2 * B))) ^ e :=
          Real.rpow_le_rpow hbase0 hinner he0.le
      _ = 2 * X * (G + (Real.pi * n) ^ (2 * B)) ^ e := by
          rw [Real.mul_rpow (by positivity) (add_nonneg hG0 (pow_nonneg hpin _)), h3]
      _ ≤ 2 * X * (G ^ e + Real.pi * n) := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨me, hmedef⟩ : ∃ me : ℝ, me = (m : ℝ) ^ (2 * ρ / τ) := ⟨_, rfl⟩
  rw [← hmedef]
  have hme1 : 1 ≤ me := by rw [hmedef]; exact Real.one_le_rpow hm1 (by positivity)
  have h2ρτ : 2 * ρ / τ = 2 / (3 * (n : ℝ) ^ 2 * L) := by rw [hρ]; field_simp
  have hGe : G ^ e ≤ 8 * (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) * me := by
    have h8e : (8 : ℝ) ^ e ≤ 8 := by
      calc (8 : ℝ) ^ e ≤ (8 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
        _ = 8 := Real.rpow_one _
    have hKe : K ^ e ≤ (8 * n : ℝ) ^ ((n : ℝ) / 2) := by
      rw [hKdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [hedef]; push_cast
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left hB_N2 hN0.le]
    have hTe : T ^ e ≤ (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) := by
      rw [hTdef, ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [hedef, hDnv, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left hNkB (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hme : (m : ℝ) ^ e ≤ me := by
      rw [hmedef]; apply Real.rpow_le_rpow_of_exponent_le hm1
      rw [h2ρτ, hedef, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [hGdef, Real.mul_rpow (by positivity) hm0.le, Real.mul_rpow (by positivity) hT0.le,
      Real.mul_rpow (by norm_num) hK0.le]
    have p1 : (0 : ℝ) ≤ K ^ e := Real.rpow_nonneg hK0.le _
    have p2 : (0 : ℝ) ≤ T ^ e := Real.rpow_nonneg hT0.le _
    have p3 : (0 : ℝ) ≤ (m : ℝ) ^ e := Real.rpow_nonneg hm0.le _
    exact mul_le_mul (mul_le_mul (mul_le_mul h8e hKe p1 (by norm_num)) hTe p2 (by positivity))
      hme p3 (by positivity)
  have hconst := param_const_cmp n hn L hL5
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = (8 * n : ℝ) ^ (0.5 * n * L) := ⟨_, rfl⟩
  rw [← hC0def] at hconst ⊢
  obtain ⟨a12, ha12⟩ : ∃ a : ℝ,
      a = (8 * n : ℝ) ^ ((n : ℝ) / 2) * (20 * n : ℝ) ^ (((n : ℝ) + 1) / 4) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a12 := by rw [ha12]; positivity
  have hGe' : G ^ e ≤ 8 * a12 * me := by rw [ha12]; linarith [hGe]
  have hconst' : 16 * a12 + 2 * Real.pi * n + 2 < C0 := by rw [ha12]; linarith [hconst]
  have hmeX : 0 < me * X := mul_pos (by linarith) hX0
  calc (2 ^ (2 * B - 1) * ((P : ℝ) ^ (Dn + n * ρ) *
      (K * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ))) * ((P : ℝ) / q + 1) *
        (T * (P : ℝ) ^ ((2 * B : ℝ) - Dn + Dn * σ))) / Y + (Real.pi * n * X) ^ (2 * B))) ^ e
        + 2 * (Y : ℝ)
      ≤ 2 * X * (G ^ e + Real.pi * n) + 2 * X := add_le_add hroot (by linarith)
    _ ≤ 2 * X * (8 * a12 * me + Real.pi * n) + 2 * X := by
        have := mul_le_mul_of_nonneg_left hGe' (by linarith : (0 : ℝ) ≤ 2 * X)
        linarith
    _ ≤ (16 * a12 + 2 * Real.pi * n + 2) * (me * X) := by
        have h1 : (0 : ℝ) ≤ (2 * Real.pi * n + 2) * X := by positivity
        linarith [mul_le_mul_of_nonneg_left hme1 h1]
    _ < C0 * (me * X) := mul_lt_mul_of_pos_right hconst' hmeX
    _ = C0 * me * X := by ring

/- The next theorem in words: there are a shift length `Y ≤ P`, a level `k` of the mean value
theorem with moment order `B = n k + [n(n+1)/4 + 1]` and a box exponent `ρ' ≥ 0` such that
`2^(2B-1) (P^(n(n+1)/2 + n ρ') H M / Y + (π n P^(1-ρ'))^(2B))`, with the overlap bound
`H = (8n)^(n^3) m (1 + q P^(1-r-ρ'))(P/q + 1)` and the mean value bound
`M = (20n)^(n(n+1)k/2) P^(2B - n(n+1)/2 + n(n+1)/2 (1-1/n)^k)` of `KarLemma1`, has root of order
`2B` which, plus the shift loss `2 Y`, is below `(8n)^(0.5 n l) m^(2ρ/τ) P^(1-ρ)`. -/

/-- PROVED: Vinogradov 1947 Chapter VI Theorem I p. 102 to 105, the choice of the parameters,
displays (30) and (31), the insertion into Lemma 6, displays (33) and (34), and the exponent
arithmetic, display (35), redone with the explicit lab constants for `n ≥ 12`. A statement about
real numbers only. Witnesses `ρ' = ρ`, `k = ⌈n log(3n(n+1)/τ)⌉`, `Y = [P^(1-ρ)]`. The range
hypotheses `P ≥ (8 n)^(13 n^3)` and `m < P^(τ/2)` are used only to get `P > 1`. -/
theorem karLemma2_parameters_w :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ q : ℕ, 1 < q → (q : ℝ) < (P : ℝ) ^ r →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ (Y k B : ℕ) (ρ' : ℝ), 1 ≤ Y ∧ Y ≤ P ∧ 1 ≤ k ∧
        B = n * k + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ∧ 0 ≤ ρ' ∧
        (2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              ((8 * n : ℝ) ^ (n ^ 3) * (m * (1 + q * (P : ℝ) ^ (1 - (r : ℝ) - ρ'))) *
                  ((P : ℝ) / q + 1) *
                ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
                (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                  + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k))) / Y
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B))) ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP r hr2 hr q hq hqP hlarge hs
  have hN : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 13 * n ^ 3 ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hP1r : (1 : ℝ) < P := lt_of_lt_of_le (one_lt_pow₀ (by linarith) hn0) hlarge
  have hP1 : 1 < P := by exact_mod_cast hP1r
  obtain ⟨hτ0, hτ1⟩ := s5_03_karTau_pos_le_one (P : ℝ) (q : ℝ) r hP1r (by exact_mod_cast hq) hqP
  intro τ l ρ
  exact param_core n m P r q hn hm hP1 τ l ρ rfl rfl hτ0 hτ1
    (fun ρ' hρ' => karLemma2_display34_w m P r q hm hP1 hr2 hq ρ' hρ')

open Classical in
/-- PROVED from `karLemma2_overlap_count_w` and `karLemma2_parameters_w`: the overlap count
of Lemma 6 p. 99 to 101 together with the choice of parameters of Theorem I p. 102 to 105, in the
form the assembly uses, with the overlap bound `H` and the parameters as witnesses. Does not use
the mean value theorem. -/
theorem karLemma2_overlap_count_and_parameters_w :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ (Y k B : ℕ) (ρ' H : ℝ), 1 ≤ Y ∧ 1 ≤ k ∧
        B = n * k + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ ∧ 0 ≤ ρ' ∧
        (∀ β : Fin n → ℝ, (((Finset.Icc 1 Y).filter fun y => ∃ z : Fin n → ℤ,
          (fun j => β j + z j) ∈ karOmega n P ρ' (karTaylorCoeff m n α y)).card : ℝ) ≤ H) ∧
        (2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              (H * ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
                (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                  + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k))) / Y
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B))) ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, k, B, ρ', hY, hYP, hk, hBdef, hρ', hfin⟩ :=
    karLemma2_parameters_w n m P hn hm hP r hr2 hr q hq hqP hlarge hs
  intro τ l ρ
  exact ⟨Y, k, B, ρ', _, hY, hk, hBdef, hρ',
    fun β => karLemma2_overlap_count_w n m P Y hn hm hP hYP α r hr2 hr a q θ hg hq hθ hα
      ρ' β, hfin⟩

/-- PROVED from the two leaves, the proved steps of this file and `KarLemma1`: the statement of
`leaf_karLemma2_power_mean_bound` verbatim. Box integration for each `y`, the sum over `y`
through the overlap bound, the removal of the top coefficient, then the mean value theorem at
level `k` and order `B`. -/
theorem leaf_karLemma2_power_mean_bound_of_leaves (h1 : KarLemma1) :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y B : ℕ, 1 ≤ Y ∧ 1 ≤ B ∧
        ((1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B))
          ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, k, B, ρ', H, hY, hk, hBdef, hρ', hH, hfin⟩ :=
    karLemma2_overlap_count_and_parameters_w n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα
      hlarge hs
  intro τ l ρ
  have hB1 : 1 ≤ B := by
    have : 1 ≤ n * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hHnn : (0 : ℝ) ≤ H := le_trans (Nat.cast_nonneg _) (hH 0)
  -- box integration for each `y`
  have hA : ∀ y : ℕ,
      ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
        2 ^ (2 * B - 1) *
          ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
              (∫ β in karOmega n P ρ' (karTaylorCoeff m n α y),
                ‖karTStar n P (m * α (n + 1)) β‖ ^ (2 * B))
            + (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
    intro y
    have h := karLemma2_box_integration_w n P B hP ρ' (karTaylorCoeff m n α y)
    rw [karTaylorCoeff_top_w] at h
    exact h
  -- the sum of the box integrals, the top coefficient, the mean value theorem
  have hC1 := leaf_karLemma2_overlap_integral n P B Y hP ρ' hρ' (m * α (n + 1))
    (karTaylorCoeff m n α) H hH
  have hC2 := karLemma2_extra_phase n P B (m * α (n + 1))
  have hK := h1 n hn k hk B (le_of_eq hBdef.symm) P hP
  have hI := hC1.trans (mul_le_mul_of_nonneg_left (hC2.trans hK.le) hHnn)
  have hsum : ∑ y ∈ Finset.Icc 1 Y,
      ‖∑ x ∈ Finset.Icc 1 P,
          eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B) ≤
      2 ^ (2 * B - 1) *
        ((P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') *
            (H * ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * k) *
              (P : ℝ) ^ ((2 * B : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
                + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ k)))
          + Y * (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B)) := by
    refine (Finset.sum_le_sum fun y _ => hA y).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : ∑ _y ∈ Finset.Icc 1 Y, (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) =
        Y * (Real.pi * n * (P : ℝ) ^ (1 - ρ')) ^ (2 * B) := by
      simp [Finset.sum_const, Nat.card_Icc]
    rw [hconst]
    have hW : (0 : ℝ) ≤ (P : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 + n * ρ') :=
      Real.rpow_nonneg (Nat.cast_nonneg P) _
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * B - 1) := by positivity
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hI hW) le_rfl) h2
  refine ⟨Y, B, hY, hB1, lt_of_le_of_lt ?_ hfin⟩
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (2 * B) := by positivity
  refine add_le_add (Real.rpow_le_rpow ?_ ?_ hexp) le_rfl
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity)
  · refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
    field_simp


end LeanLab.ExceptionalSet.U1539.KaracubaSplit

