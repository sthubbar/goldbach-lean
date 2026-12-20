module

public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_log_weight
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_window_partition
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
public import LeanLab.Linnik.ExplicitFormula.Assembly

@[expose] public section

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

open Finset
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (sharpSum)
open LeanLab.Linnik.ExplicitFormula

/-- LEAF. Class MEDIUM. Montgomery and Vaughan 1975 page 357, display 4.2,
and Gallagher 1970 page 337, the individual short interval bound used in display 30.
The corrected prime sum for a single primitive character is bounded by its zero
weight and a remainder. The prime range stays `P < n ≤ X`.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_absent_prime_window : ∃ C θ₀ : ℝ, 0 ≤ C ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 2 ≤ X ^ θ →
      let N := ⌈X⌉₊
      let P := X ^ θ
      let Q := (N : ℝ) ^ θ
      ∀ k < ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
        ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
          ‖sharpSum P X χ x h‖ ≤ C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) * (h + X / P) := by
  classical
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := window_corr_bound
  refine ⟨16 * C, min θ₁ (1 / 2), by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  have hθhalf : θ ≤ 1 / 2 := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hwindow θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max 16 N₀, ?_⟩
  intro X hX hP N P Q k hk χ hχ x h hx _ hh _
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXP : 0 < P := by linarith
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil _
  have hN : N₀ ≤ N := by exact_mod_cast (le_max_right (16 : ℝ) (N₀ : ℝ)).trans (hX.trans hXN)
  have hN0' : (0 : ℝ) < N := hX0.trans_le hXN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN2X : (N : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX0.le]
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ : 0 < Q := hXP.trans_le hPQ
  have hkQ : k < ⌊Q⌋₊ := hk.trans_le (Nat.floor_le_floor hPQ)
  have hQsqrt : Q ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hθhalf
  have hN16 : (16 : ℝ) ≤ N := hX16.trans hXN
  have hsqrt : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hN16
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hsq := Real.mul_self_sqrt hN0'.le
  let H : ℕ := ⌊(N : ℝ) / (2 * Q)⌋₊
  have hNH : (2 : ℝ) ≤ (N : ℝ) / (2 * Q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg N)]
  have hH2 : 2 ≤ H := Nat.le_floor hNH
  have hH0 : 0 < H := by omega
  have hHr : (N : ℝ) / Q ≤ 4 * (H : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((N : ℝ) / (2 * Q))
    have htwo : (N : ℝ) / Q = 2 * ((N : ℝ) / (2 * Q)) := by ring
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    change (N : ℝ) / (2 * Q) < (H : ℝ) + 1 at hfloor
    linarith
  have hHle : (H : ℝ) ≤ X / P := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (N : ℝ) / (2 * Q) ≤ (2 * X) / (2 * Q) :=
          div_le_div_of_nonneg_right hN2X (by positivity)
      _ = X / Q := by ring
      _ ≤ X / P := div_le_div_of_nonneg_left hX0.le hXP hPQ
  have hXP1 : 1 ≤ X / P := by
    have : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    linarith
  let W := asmZ k χ 0 0 N Q + Q⁻¹ ^ 3
  have hW : 0 ≤ W := by
    have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by positivity
    have := asmZ_nonneg k χ 0 0 (by intro h; omega) hY
    exact add_nonneg this (by positivity)
  let f : ℕ → ℂ := fun n => corrCoef χ 0 0 n * (Real.log n : ℂ)
  have hshort : ∀ l u : ℕ, l ≤ u → u ≤ N → u - l ≤ H →
      ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * H := by
    intro l u hlu hu hlen
    let M := C * ((N : ℝ) / Q) / Real.log N * W
    have hM : ∀ v ∈ Icc l u, ‖∑ n ∈ Ioc l v, corrCoef χ 0 0 n‖ ≤ M := by
      intro v hv
      obtain ⟨hlv, hvu⟩ := mem_Icc.mp hv
      have hvN : v ≤ 2 * N + 2 := by omega
      have hlen' : v - l ≤ H := by omega
      have hvLen : (v : ℝ) - l ≤ (N : ℝ) / (2 * Q) := by
        have hvNat : ((v - l : ℕ) : ℝ) ≤ H := by exact_mod_cast hlen'
        rw [Nat.cast_sub hlv] at hvNat
        exact hvNat.trans (Nat.floor_le (by positivity))
      simpa only [M, W, asmZ] using
        hN₀ N hN k hkQ χ hχ 0 0 (fun h => by omega) v l hlv hvN hvLen
    have hM0 : 0 ≤ M := by
      dsimp [M]
      positivity
    have hlog : Real.log u ≤ Real.log N := by
      cases u with
      | zero => simpa using hlogN.le
      | succ u => exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ 2 * M * Real.log u := leaf_absent_log_weight _ hlu hM
      _ ≤ 2 * M * Real.log N := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * C * W) * ((N : ℝ) / Q) := by dsimp [M]; field_simp
      _ ≤ (2 * C * W) * (4 * (H : ℝ)) := mul_le_mul_of_nonneg_left hHr (by positivity)
      _ = (8 * C * W) * H := by ring
  let l := max ⌊P⌋₊ ⌊x - h⌋₊
  let u := min ⌊X⌋₊ ⌊x⌋₊
  have hcut : (Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => x - h < (n : ℝ) ∧ (n : ℝ) ≤ x) =
      Ioc l u := by
    ext n
    simp only [mem_filter, mem_Ioc, l, u, max_lt_iff, le_min_iff]
    rw [Nat.le_floor_iff hx]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨⟨h₁, (Nat.floor_lt' (by omega)).2 h₃⟩, h₂, h₄⟩
    · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
      exact ⟨⟨h₁, h₂⟩, (Nat.floor_lt' (by omega)).1 h₃, h₄⟩
  have hχ1 : χ = 1 ↔ k + 1 = 1 := by
    have hcond : χ.conductor = k + 1 := hχ
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
  have hsum : sharpSum P X χ x h = ∑ n ∈ Ioc l u, f n := by
    unfold sharpSum
    rw [hcut]
    apply sum_congr rfl
    intro n hn
    have hnP : ⌊P⌋₊ < n := (le_max_left _ _).trans_lt (mem_Ioc.mp hn).1
    have hP1 : (1 : ℝ) ≤ P := by linarith
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hP1)
    have hn1 : 1 < n := hfloor1.trans_lt hnP
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
      one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
    simp only [f, corrCoef, hχ1, Nat.add_one_ne_zero, false_and, ite_false, add_zero, hn1,
      ite_true, sub_mul, ite_mul, zero_mul, hmul]
    split_ifs <;> ring
  rw [hsum]
  by_cases hlu : l ≤ u
  · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
    have hux : (u : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx)
    have hxl : x - h < (l : ℝ) + 1 := by
      have hfloor : (⌊x - h⌋₊ : ℝ) ≤ l := Nat.cast_le.mpr (le_max_right _ _)
      linarith [Nat.lt_floor_add_one (x - h)]
    have hlen : (u : ℝ) - l + H ≤ 2 * (h + X / P) := by linarith
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * ((u : ℝ) - l + H) :=
          leaf_absent_window_partition f hH0 (by positivity) hshort hlu hu
      _ ≤ (8 * C * W) * (2 * (h + X / P)) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = (16 * C) * W * (h + X / P) := by ring
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
    change 0 ≤ (16 * C) * W * (h + X / P)
    positivity

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
