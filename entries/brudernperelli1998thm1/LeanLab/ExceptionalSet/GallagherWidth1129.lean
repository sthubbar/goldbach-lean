module

public import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
public import LeanLab.Linnik.ExplicitFormula.DensityLayer

/-!
Gallagher 1970, A large sieve density estimate near σ = 1, Invent. Math. 11,
page 338, the display after display 30: "Using Theorem 6, and assuming
`T ^ c ≤ x ^ (1/2)`, this is ... `≪ x ^ (-η(T) / 2)`". The zero sum density layer
with the strip width `η` as a variable.

This file proves the statement of the LEAF
`ShortSumsExceptional1129.leaf_zero_sum_width_gallagher30_1129` of the parent file
`SPLIT_short_sums_exceptional1129.lean`, by redoing the lemmas `weighted_count`,
`series_bound`, `zero_sum_high`, `low_asymp` and `zero_sum_low` of
`Linnik/ExplicitFormula/DensityLayer.lean` with the width as a variable, and
reusing `mult_local`, `distinct_count`, `layer_point`, `mult_total_le`,
`card_prim_le` and `zsum_split` of that file unchanged.

Contents.
* `weighted_count_width1129`, PROVED: the multiplicity weighted count, no gap hypothesis.
* `series_width1129`, PROVED: the layer series with a variable start `a ≥ 0`.
* `zero_sum_high_width1129`, PROVED: zeros with `7/8 ≤ β ≤ 1 - η`.
* `low_asymp_width1129`, `zero_sum_low_width1129`, PROVED: zeros with `β < 7/8`.
* `zero_sum_width_gallagher30_1129`, PROVED: the statement of the LEAF.
* `exceptional_zero_mass_of_width1129`, PROVED, CONDITIONAL ON displays 27 and 28:
  how the parent's assembly consumes it.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.GallagherWidth1129

open Complex Finset
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

/-- The hypothesis on the zero sets used in this file, Gallagher 1970 page 338: zeros of
`L(s, χ)` in the critical strip up to height `(N ^ θ) ^ 10`. No gap is assumed here.
AI wrote the Lean code. Binary Goldbach is open. -/
def ZeroSetPlain1129 (θ : ℝ) (N : ℕ)
    (S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ) : Prop :=
  ∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    |ρ.im| ≤ ((N : ℝ) ^ θ) ^ 10

/-- Gallagher 1970 page 338, the use of Theorem 6 in the display after display 30: the
multiplicity weighted count of zeros with `7/8 ≤ β`, `1 - β < v`. It is `weighted_count` of
`DensityLayer.lean` with the unused gap hypothesis removed, proved from `mult_local` and
`distinct_count`. AI wrote the Lean code. Binary Goldbach is open. -/
theorem weighted_count_width1129 :
    ∃ c₂ C₂ : ℝ, 0 ≤ c₂ ∧ 0 ≤ C₂ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ, ZeroSetPlain1129 θ N S →
      ∀ v : ℝ, 0 ≤ v →
      ∑ k ∈ range ⌊(N : ℝ) ^ θ⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < v), (mult χ ρ : ℝ)
        ≤ C₂ * (v * Real.log ((N : ℝ) ^ θ) + 1) * Real.exp (c₂ * (v * Real.log ((N : ℝ) ^ θ))) := by
  obtain ⟨C₁, hC₁, hloc⟩ := mult_local
  obtain ⟨c₃, C₃, hc₃, hC₃, hcnt⟩ := distinct_count
  refine ⟨10 * c₃, 10 * C₁ * C₃, by positivity, by positivity, fun θ hθ _ => ?_⟩
  refine ⟨⌈(Real.exp 1) ^ (1 / θ)⌉₊, fun N hN S hS v hv => ?_⟩
  set n : ℝ := (N : ℝ) with hn
  have hnM : (Real.exp 1) ^ (1 / θ) ≤ n := (Nat.le_ceil _).trans (by rw [hn]; exact_mod_cast hN)
  set P : ℝ := n ^ θ with hP
  have hPe : Real.exp 1 ≤ P := by
    calc Real.exp 1 = ((Real.exp 1) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (Real.exp_pos 1).le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
      _ ≤ P := Real.rpow_le_rpow (by positivity) hnM hθ.le
  have hP1 : 1 ≤ P := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hPe
  have hP0 : 0 < P := by linarith
  set L : ℝ := Real.log P with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hPe
  set T : ℝ := P ^ 10 with hT
  have hlogT : Real.log T = 10 * L := by rw [hT, Real.log_pow]; push_cast; ring
  have hPT : P ≤ T := le_self_pow₀ hP1 (by norm_num)
  have hT8 : Real.exp 8 ≤ T := by
    have : Real.exp 8 = (Real.exp 1) ^ 10 * Real.exp (-2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    rw [this, hT]
    have h1 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : (Real.exp 1) ^ 10 ≤ P ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le hPe 10
    nlinarith [pow_pos (Real.exp_pos 1) 10]
  have hT2 : 2 ≤ T := le_trans (by linarith [Real.add_one_le_exp (8 : ℝ)]) hT8
  -- each multiplicity is at most `C₁ (10 v L + 1)`
  have hm : ∀ k ∈ range ⌊P⌋₊, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter
      (fun χ => χ.IsPrimitive), ∀ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < v),
      (mult χ ρ : ℝ) ≤ C₁ * (v * (10 * L) + 1) := by
    intro k hk χ hχ ρ hρ
    obtain ⟨hρS, h78, hv'⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, -, hre1, hTρ⟩ := hS k χ ρ hρS
    have hkP : ((k + 1 : ℕ) : ℝ) ≤ P := by
      have h1 : k + 1 ≤ ⌊P⌋₊ := Finset.mem_range.mp hk
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by linarith))
    have h := hloc T hT8 (k + 1) (hkP.trans hPT) χ (Finset.mem_filter.mp hχ).2 ρ hz h78 hre1 hTρ
    rw [hlogT] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    have : 0 ≤ 10 * L := by linarith
    nlinarith
  have hS' : ∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ |ρ.im| ≤ T :=
    fun k χ ρ hρ => ⟨(hS k χ ρ hρ).1, (hS k χ ρ hρ).2.2.2⟩
  have hc := hcnt T hT2 S hS' v hv
  rw [hlogT] at hc
  have hsub : range ⌊P⌋₊ ⊆ range ⌊T⌋₊ :=
    Finset.range_subset_range.mpr (Nat.floor_le_floor hPT)
  have hstep : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < v), (mult χ ρ : ℝ)
      ≤ C₁ * (v * (10 * L) + 1) * ∑ k ∈ range ⌊T⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          (((S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < v)).card : ℝ) := by
    set A : ℝ := C₁ * (v * (10 * L) + 1) with hAdef
    have hA0 : 0 ≤ A := by positivity
    set g : ℕ → ℝ := fun k => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter
      (fun χ => χ.IsPrimitive),
        (((S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < v)).card : ℝ) with hg
    have hg0 : ∀ k, 0 ≤ g k := fun k => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hin : ∀ k ∈ range ⌊P⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < v), (mult χ ρ : ℝ)
        ≤ A * g k := by
      intro k hk
      rw [hg]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun χ hχ => ?_
      refine (Finset.sum_le_sum fun ρ hρ => hm k hk χ hχ ρ hρ).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ k ∈ range ⌊P⌋₊, A * g k ≤ ∑ k ∈ range ⌊T⌋₊, A * g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => mul_nonneg hA0 (hg0 k)
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hin).trans h2
  refine hstep.trans ?_
  have hA : 0 ≤ C₁ * (v * (10 * L) + 1) := by positivity
  refine (mul_le_mul_of_nonneg_left hc hA).trans ?_
  have hvL : 0 ≤ v * L := by positivity
  have e : c₃ * (v * (10 * L)) = 10 * c₃ * (v * L) := by ring
  rw [e]
  have hE : 0 ≤ Real.exp (10 * c₃ * (v * L)) := (Real.exp_pos _).le
  have : C₁ * (v * (10 * L) + 1) * C₃ ≤ 10 * C₁ * C₃ * (v * L + 1) := by
    have := mul_nonneg hC₁ hC₃
    nlinarith
  nlinarith

/-- Gallagher 1970 page 338, the integral `∫ x ^ ((α - 1) / 2) log x dα ≪ x ^ (-η / 2)` in
the display after display 30, in the discrete layer form of `series_bound` of
`DensityLayer.lean`, with the start `a = η log Q` of the layers a variable and the
constants independent of it. Elementary. AI wrote the Lean code. Binary Goldbach is open. -/
theorem series_width1129 (c₂ C₂ : ℝ) (hc₂ : 0 ≤ c₂) (hC₂ : 0 ≤ C₂) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ a : ℝ, 0 ≤ a → ∀ J : ℕ,
      ∑ j ∈ range J, Real.exp (-((1 / θ - 8) * (a + j))) *
        (C₂ * ((a + j + 1) + 1) * Real.exp (c₂ * (a + j + 1)))
        ≤ C * Real.exp (-a / (2 * θ)) := by
  set K : ℝ := 2 * C₂ * Real.exp c₂ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * K + 1, 1 / (18 + 2 * c₂), by positivity, by positivity,
    fun θ hθ hθle a ha J => ?_⟩
  set t : ℝ := 1 / θ with ht
  have ht18 : 18 + 2 * c₂ ≤ t := by
    rw [ht, le_div_iff₀ hθ]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 18 + 2 * c₂)).mp hθle
    linarith
  have hat : -a / (2 * θ) = -(a * t / 2) := by rw [ht]; field_simp
  set r : ℝ := Real.exp (-1) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hr2 : r ≤ 1 / 2 := by
    rw [hr, Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hterm : ∀ j : ℕ, Real.exp (-((1 / θ - 8) * (a + j))) *
      (C₂ * ((a + j + 1) + 1) * Real.exp (c₂ * (a + j + 1))) ≤
      K * Real.exp (-a / (2 * θ)) * r ^ j := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpoly : a + j + 1 + 1 ≤ 2 * Real.exp (a + j) := by
      have := Real.add_one_le_exp (a + (j : ℝ))
      linarith
    have hrj : r ^ j = Real.exp (-(j : ℝ)) := by
      rw [hr, ← Real.exp_nat_mul]; ring_nf
    rw [hrj, hat, hK, ← ht]
    have hexp : (a + j) + (c₂ * (a + j + 1) + -((t - 8) * (a + j))) ≤
        c₂ + -(a * t / 2) + -(j : ℝ) := by
      have h1 : 0 ≤ (a + j) * (t / 2 - 9 - c₂) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ (j : ℝ) * (t / 2 - 1) := mul_nonneg hj0 (by linarith)
      nlinarith
    calc Real.exp (-((t - 8) * (a + j))) * (C₂ * ((a + j + 1) + 1) * Real.exp (c₂ * (a + j + 1)))
        ≤ Real.exp (-((t - 8) * (a + j))) * (C₂ * (2 * Real.exp (a + j)) *
            Real.exp (c₂ * (a + j + 1))) := by gcongr
      _ = 2 * C₂ * Real.exp ((a + j) + (c₂ * (a + j + 1) + -((t - 8) * (a + j)))) := by
          rw [Real.exp_add (a + j), Real.exp_add (c₂ * (a + j + 1))]; ring
      _ ≤ 2 * C₂ * Real.exp (c₂ + -(a * t / 2) + -(j : ℝ)) := by gcongr
      _ = 2 * C₂ * Real.exp c₂ * Real.exp (-(a * t / 2)) * Real.exp (-(j : ℝ)) := by
          rw [Real.exp_add (c₂ + -(a * t / 2)), Real.exp_add c₂]; ring
  have hgeom : ∑ j ∈ range J, r ^ j ≤ 2 := by
    rw [Finset.range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one hr0 hr1).trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]
    linarith
  have he0 : 0 ≤ Real.exp (-a / (2 * θ)) := (Real.exp_pos _).le
  calc ∑ j ∈ range J, Real.exp (-((1 / θ - 8) * (a + j))) *
        (C₂ * ((a + j + 1) + 1) * Real.exp (c₂ * (a + j + 1)))
      ≤ ∑ j ∈ range J, K * Real.exp (-a / (2 * θ)) * r ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ = K * Real.exp (-a / (2 * θ)) * ∑ j ∈ range J, r ^ j := by rw [Finset.mul_sum]
    _ ≤ K * Real.exp (-a / (2 * θ)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (2 * K + 1) * Real.exp (-a / (2 * θ)) := by nlinarith

/-- Gallagher 1970 page 338, the display after display 30, the part from zeros with
`7/8 ≤ β ≤ 1 - η`: the layer sum of `zero_sum_high` of `DensityLayer.lean` started at the
width `η` instead of at a fixed multiple of `1 / log P`. The bound is
`C exp (-(η log N) / 2)` with `C` independent of `η` and `θ`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem zero_sum_high_width1129 :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ η : ℝ, 0 < η →
      ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ, ZeroSetPlain1129 θ N S →
        (∀ k χ ρ, ρ ∈ S k χ → ρ.re ≤ 1 - η) →
        zsumP (fun β => 7 / 8 ≤ β) θ N S ≤ C * Real.exp (-(η * Real.log N) / 2) := by
  obtain ⟨c₂, C₂, hc₂, hC₂, hwc⟩ := weighted_count_width1129
  obtain ⟨C, θ₁, hC, hθ₁, hser⟩ := series_width1129 c₂ C₂ hc₂ hC₂
  refine ⟨C, min θ₁ (1 / 16), hC, lt_min hθ₁ (by norm_num), fun θ hθ hθle => ?_⟩
  have hθ16 : θ ≤ 1 / 16 := hθle.trans (min_le_right _ _)
  obtain ⟨N₂, hN₂⟩ := hwc θ hθ hθ16
  refine ⟨max N₂ 2, fun N hN η hη S hS hη' => ?_⟩
  have hNw := hN₂ N (le_trans (le_max_left _ _) hN) S hS
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  set n : ℝ := (N : ℝ) with hn
  have hn0 : 0 < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  set P : ℝ := n ^ θ with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hn0 _
  have hLdef : Real.log P = θ * Real.log n := Real.log_rpow hn0 θ
  set L : ℝ := Real.log P with hL
  have hL0 : 0 < L := by rw [hLdef]; positivity
  set x : ℝ := n / P ^ 8 with hx
  have hx0 : 0 < x := by positivity
  have hlx : Real.log x = (1 - 8 * θ) * Real.log n := by
    rw [hx, Real.log_div hn0.ne' (by positivity), Real.log_pow,
      show Real.log P = θ * Real.log n from Real.log_rpow hn0 θ]; push_cast; ring
  set lx : ℝ := Real.log x with hlxdef
  have hlx0 : 0 ≤ lx := by rw [hlx]; nlinarith
  have hΛ : lx / L = 1 / θ - 8 := by
    rw [hlx, hLdef]; field_simp
  set J : ℕ := ⌊L⌋₊ + 1 with hJ
  have hJL : L < J := by rw [hJ]; push_cast; exact Nat.lt_floor_add_one L
  -- the pointwise layer bound on each term
  have hterm : ∀ k ∈ range ⌊P⌋₊, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter
      (fun χ => χ.IsPrimitive), ∀ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re),
      (mult χ ρ : ℝ) * x ^ (ρ.re - 1) ≤ ∑ j ∈ range J,
        if 1 - ρ.re < η + (j + 1) * (1 / L)
        then (mult χ ρ : ℝ) * Real.exp (-(lx * (η + j * (1 / L)))) else 0 := by
    intro k hk χ hχ ρ hρ
    have hρS := (Finset.mem_filter.mp hρ).1
    have hρ78 := (Finset.mem_filter.mp hρ).2
    have hu0 : η ≤ 1 - ρ.re := by linarith [hη' k χ ρ hρS]
    have huJ : 1 - ρ.re < η + J * (1 / L) := by
      have h1 : 1 < J * (1 / L) := by rw [mul_one_div, lt_div_iff₀ hL0]; linarith
      have h2 : 0 < ρ.re := (hS k χ ρ hρS).2.1
      linarith
    have hlp := layer_point (1 - ρ.re) (η) (1 / L) lx J (by positivity) hlx0 hu0 huJ
    have hxr : x ^ (ρ.re - 1) = Real.exp (-(lx * (1 - ρ.re))) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [hxr]
    calc (mult χ ρ : ℝ) * Real.exp (-(lx * (1 - ρ.re)))
        ≤ (mult χ ρ : ℝ) * ∑ j ∈ range J, (if 1 - ρ.re < η + (j + 1) * (1 / L)
            then Real.exp (-(lx * (η + j * (1 / L)))) else 0) :=
          mul_le_mul_of_nonneg_left hlp (by positivity)
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
  have hstep1 : zsumP (fun β => 7 / 8 ≤ β) θ N S ≤ ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re), ∑ j ∈ range J,
          (if 1 - ρ.re < η + (j + 1) * (1 / L)
            then (mult χ ρ : ℝ) * Real.exp (-(lx * (η + j * (1 / L)))) else 0) := by
    unfold zsumP
    exact Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun χ hχ =>
      Finset.sum_le_sum fun ρ hρ => hterm k hk χ hχ ρ hρ
  have hswap : (∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re), ∑ j ∈ range J,
          (if 1 - ρ.re < η + (j + 1) * (1 / L)
            then (mult χ ρ : ℝ) * Real.exp (-(lx * (η + j * (1 / L)))) else 0)) =
      ∑ j ∈ range J, Real.exp (-(lx * (η + j * (1 / L)))) * ∑ k ∈ range ⌊P⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re ∧ 1 - ρ.re < η + (j + 1) * (1 / L)),
            (mult χ ρ : ℝ) := by
    have e1 : (∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re), ∑ j ∈ range J,
          (if 1 - ρ.re < η + (j + 1) * (1 / L)
            then (mult χ ρ : ℝ) * Real.exp (-(lx * (η + j * (1 / L)))) else 0)) =
        ∑ j ∈ range J, ∑ k ∈ range ⌊P⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            ∑ ρ ∈ (S k χ).filter (fun ρ => 7 / 8 ≤ ρ.re),
              (if 1 - ρ.re < η + (j + 1) * (1 / L)
                then (mult χ ρ : ℝ) * Real.exp (-(lx * (η + j * (1 / L)))) else 0) := by
      exact (Finset.sum_congr rfl fun k _ =>
        (Finset.sum_congr rfl fun χ _ => Finset.sum_comm).trans Finset.sum_comm).trans
          Finset.sum_comm
    rw [e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [hswap] at hstep1
  refine hstep1.trans ((Finset.sum_le_sum fun j _ => ?_).trans
    ((hser θ hθ (hθle.trans (min_le_left _ _)) (η * L) (by positivity) J).trans (le_of_eq ?_)))
  · have hv : 0 ≤ η + ((j : ℝ) + 1) * (1 / L) := by positivity
    have hM := hNw (η + ((j : ℝ) + 1) * (1 / L)) hv
    have hvL : (η + ((j : ℝ) + 1) * (1 / L)) * L = η * L + j + 1 := by field_simp; ring
    rw [hvL] at hM
    have he : lx * (η + (j : ℝ) * (1 / L)) = (1 / θ - 8) * (η * L + j) := by
      rw [← hΛ]; field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
  · congr 2
    rw [hLdef]; field_simp

/-- The size comparison behind `zero_sum_low_width1129`, as `low_asymp` of
`DensityLayer.lean` but ending at the power `N ^ (-1/16)`, which is what an explicit width
needs, Gallagher 1970 page 338, the term `x ^ (-1/2)` of the display after display 30.
Elementary real analysis. AI wrote the Lean code. Binary Goldbach is open. -/
theorem low_asymp_width1129 (A : ℝ) (hA : 0 ≤ A) (θ : ℝ) (hθ : 0 < θ) (hθle : θ ≤ 1 / 400)
    (N : ℕ) (hN : 1 ≤ N) :
      1 ≤ (N : ℝ) / ((N : ℝ) ^ θ) ^ 8 ∧ 1 ≤ (N : ℝ) ^ θ ∧
      ((N : ℝ) / ((N : ℝ) ^ θ) ^ 8) ^ (-1 / 8 : ℝ) * ((N : ℝ) ^ θ * ((N : ℝ) ^ θ *
        (A * ((((N : ℝ) ^ θ) ^ 10 + 1) *
          Real.log ((N : ℝ) ^ θ * (((N : ℝ) ^ θ) ^ 10 + 2)))))) ≤
        6 * A * (N : ℝ) ^ (-1 / 16 : ℝ) := by
  set n : ℝ := (N : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hN
  have hn0 : 0 ≤ n := by linarith
  set P : ℝ := n ^ θ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hn1 hθ.le
  have hPk : ∀ k : ℕ, P ^ k = n ^ (k * θ) := by
    intro k
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hn0, mul_comm]
  have hx : n / P ^ 8 = n ^ (1 - 8 * θ) := by
    rw [hPk 8, Real.rpow_sub' hn0 (by linarith), Real.rpow_one]
    norm_num
  refine ⟨?_, hP1, ?_⟩
  · rw [hx]; exact Real.one_le_rpow hn1 (by linarith)
  have hxe : (n / P ^ 8) ^ (-1 / 8 : ℝ) = n ^ ((1 - 8 * θ) * (-1 / 8)) := by
    rw [hx, ← Real.rpow_mul hn0]
  have hP10 : P ^ 10 + 1 ≤ 2 * P ^ 10 := by
    have : 1 ≤ P ^ 10 := one_le_pow₀ hP1
    linarith
  have hlog : Real.log (P * (P ^ 10 + 2)) ≤ 3 * P ^ 11 := by
    have h1 : 1 ≤ P ^ 10 := one_le_pow₀ hP1
    have h2 : P * (P ^ 10 + 2) ≤ 3 * P ^ 11 := by
      have : P ^ 11 = P * P ^ 10 := by ring
      nlinarith
    exact (Real.log_le_self (by positivity)).trans h2
  have hlog0 : 0 ≤ Real.log (P * (P ^ 10 + 2)) := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hP1])
  have hbig : P * (P * (A * ((P ^ 10 + 1) * Real.log (P * (P ^ 10 + 2))))) ≤ 6 * A * P ^ 23 := by
    have h3 : (P ^ 10 + 1) * Real.log (P * (P ^ 10 + 2)) ≤ (2 * P ^ 10) * (3 * P ^ 11) :=
      mul_le_mul hP10 hlog hlog0 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 hA
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ P * P)
    calc P * (P * (A * ((P ^ 10 + 1) * Real.log (P * (P ^ 10 + 2)))))
        = P * P * (A * ((P ^ 10 + 1) * Real.log (P * (P ^ 10 + 2)))) := by ring
      _ ≤ P * P * (A * ((2 * P ^ 10) * (3 * P ^ 11))) := h5
      _ = 6 * A * P ^ 23 := by ring
  have hxe0 : 0 ≤ (n / P ^ 8) ^ (-1 / 8 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hcomb : (n / P ^ 8) ^ (-1 / 8 : ℝ) * P ^ 23 ≤ n ^ (-1 / 16 : ℝ) := by
    rw [hxe, hPk 23, ← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    linarith
  calc (n / P ^ 8) ^ (-1 / 8 : ℝ) * (P * (P * (A * ((P ^ 10 + 1) * Real.log (P * (P ^ 10 + 2))))))
      ≤ (n / P ^ 8) ^ (-1 / 8 : ℝ) * (6 * A * P ^ 23) := mul_le_mul_of_nonneg_left hbig hxe0
    _ = 6 * A * ((n / P ^ 8) ^ (-1 / 8 : ℝ) * P ^ 23) := by ring
    _ ≤ 6 * A * n ^ (-1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Gallagher 1970 page 338, the display after display 30, the part from zeros with
`β < 7/8`, the term `x ^ (-1) ∑ ∑ N_χ(0, T)` there: as `zero_sum_low` of `DensityLayer.lean`
but with the bound `6 A N ^ (-1/16)` kept as a power of `N`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem zero_sum_low_width1129 :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 400 → ∀ N : ℕ, 1 ≤ N →
      ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ, ZeroSetPlain1129 θ N S →
        zsumP (fun β => β < 7 / 8) θ N S ≤ 6 * A * (N : ℝ) ^ (-1 / 16 : ℝ) := by
  obtain ⟨A, hA, hmult⟩ := mult_total_le
  refine ⟨A, hA, fun θ hθ hθle N hN S hS => ?_⟩
  obtain ⟨hx1, hP1, hfin⟩ := low_asymp_width1129 A hA θ hθ hθle N hN
  set P : ℝ := (N : ℝ) ^ θ with hP
  set x : ℝ := (N : ℝ) / P ^ 8 with hx
  set T : ℝ := P ^ 10 with hT
  set B : ℝ := A * ((T + 1) * Real.log (P * (T + 2))) with hB
  have hT0 : 0 ≤ T := by positivity
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (P * (T + 2)) := Real.log_nonneg (by nlinarith)
    positivity
  have hxe0 : 0 ≤ x ^ (-1 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
  -- each character contributes at most `x^(-1/8) B`
  have hchi : ∀ k ∈ range ⌊P⌋₊, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter
      (fun χ => χ.IsPrimitive),
      ∑ ρ ∈ (S k χ).filter (fun ρ => ρ.re < 7 / 8), (mult χ ρ : ℝ) * x ^ (ρ.re - 1)
        ≤ x ^ (-1 / 8 : ℝ) * B := by
    intro k hk χ hχ
    have hχp : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    have hkP : ((k + 1 : ℕ) : ℝ) ≤ P := by
      have h1 : k + 1 ≤ ⌊P⌋₊ := Finset.mem_range.mp hk
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by linarith))
    calc ∑ ρ ∈ (S k χ).filter (fun ρ => ρ.re < 7 / 8), (mult χ ρ : ℝ) * x ^ (ρ.re - 1)
        ≤ ∑ ρ ∈ (S k χ).filter (fun ρ => ρ.re < 7 / 8), x ^ (-1 / 8 : ℝ) * (mult χ ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hρr : ρ.re < 7 / 8 := (Finset.mem_filter.mp hρ).2
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ (-1 / 8 : ℝ) * ∑ ρ ∈ (S k χ).filter (fun ρ => ρ.re < 7 / 8), (mult χ ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ x ^ (-1 / 8 : ℝ) * B := by
          refine mul_le_mul_of_nonneg_left ?_ hxe0
          have h := hmult (k + 1) χ hχp T hT0 ((S k χ).filter (fun ρ => ρ.re < 7 / 8))
            (fun ρ hρ => by
              obtain ⟨a1, a2, a3, a4⟩ := hS k χ ρ (Finset.mem_filter.mp hρ).1
              exact ⟨a1, a2, a3, a4⟩)
          refine h.trans (mul_le_mul_of_nonneg_left ?_ hA)
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have hq0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hkP (by linarith))
  have hk : ∀ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (S k χ).filter (fun ρ => ρ.re < 7 / 8), (mult χ ρ : ℝ) * x ^ (ρ.re - 1)
        ≤ P * (x ^ (-1 / 8 : ℝ) * B) := by
    intro k hk
    have hkP : ((k + 1 : ℕ) : ℝ) ≤ P := by
      have h1 : k + 1 ≤ ⌊P⌋₊ := Finset.mem_range.mp hk
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by linarith))
    refine (Finset.sum_le_sum (hchi k hk)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((card_prim_le (k + 1)).trans hkP) (by positivity)
  have hsum : zsumP (fun β => β < 7 / 8) θ N S ≤ P * (P * (x ^ (-1 / 8 : ℝ) * B)) := by
    unfold zsumP
    refine (Finset.sum_le_sum hk).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
  refine hsum.trans (le_of_eq_of_le ?_ hfin)
  simp only [hB]
  ring

/-- Gallagher 1970 page 338, the display after display 30: "Using Theorem 6, and assuming
`T ^ c ≤ x ^ (1/2)`, this is ... `≪ x ^ (-η(T) / 2)`". The statement of the LEAF
`leaf_zero_sum_width_gallagher30_1129` of the parent file, PROVED here with `c = 1/16`.
For `η > 1` the zero sets are empty. The display was checked on the page image.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem zero_sum_width_gallagher30_1129 :
    leaf_zero_sum_width_gallagher30_1129_statement := by
  classical
  obtain ⟨Ch, θ₁, hCh, hθ₁, hhigh⟩ := zero_sum_high_width1129
  obtain ⟨A, hA, hlow⟩ := zero_sum_low_width1129
  refine ⟨1 / 16, Ch + 6 * A, min θ₁ (1 / 400), by norm_num,
    add_pos_of_pos_of_nonneg hCh (mul_nonneg (by norm_num) hA), lt_min hθ₁ (by norm_num),
    fun θ hθ hθle => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hhigh θ hθ (hθle.trans (min_le_left _ _))
  refine ⟨max N₁ 1, fun N hN η hη S hS => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn1
  by_cases hη1 : η ≤ 1
  · have hSp : ZeroSetPlain1129 θ N S := fun k χ ρ hρ => by
      obtain ⟨a1, a2, a3, a4, -⟩ := hS k χ ρ hρ
      exact ⟨a1, a2, a3, a4⟩
    have hSη : ∀ k χ ρ, ρ ∈ S k χ → ρ.re ≤ 1 - η := fun k χ ρ hρ => (hS k χ ρ hρ).2.2.2.2
    rw [zsum_split]
    have h1 := hN₁ N (le_of_max_le_left hN) η hη S hSp hSη
    have h2 := hlow θ hθ (hθle.trans (min_le_right _ _)) N hN1 S hSp
    have e1 : Real.exp (-(η * Real.log N) / 2) ≤ Real.exp (-(1 / 16) * η * Real.log N) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη.le hlog])
    have e2 : (N : ℝ) ^ (-1 / 16 : ℝ) ≤ Real.exp (-(1 / 16) * η * Real.log N) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hη1) hlog])
    have e3 := mul_le_mul_of_nonneg_left e1 hCh.le
    have e4 := mul_le_mul_of_nonneg_left e2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hA)
    rw [add_mul]
    linarith
  · have hempty : ∀ k χ, S k χ = ∅ := fun k χ =>
      Finset.eq_empty_of_forall_notMem fun ρ hρ => by
        have := hS k χ ρ hρ
        linarith [this.2.1, this.2.2.2.2]
    simp only [hempty, Finset.sum_empty, Finset.sum_const_zero]
    positivity

end LeanLab.ExceptionalSet.UpJ200.GallagherWidth1129
