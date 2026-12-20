module

public import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit
public import LeanLab.PNTPort.Gallagher.Basic

/-!
Montgomery and Vaughan 1975, page 357 Lemma 4.2 and page 366.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Real Finset MeasureTheory
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (Wchi Wnorm mvW Schi T)
open Lemma3MVSplit (WnormTilde mvWtilde Ttilde)

/-- P0015 page 357 Lemma 4.2 and page 366 first display of section 7.
A uniform bound on short sums controls the norm of the Fourier sum
on each arc. The coefficients are arbitrary complex numbers. -/
theorem gallagher_short_window731 {P X : ℝ} (hX : 16 ≤ X)
    (hP : 1 ≤ P) (hPX : P ^ 2 ≤ X) (r : ℕ) (hr : 1 ≤ r)
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ m ∈ range (⌊X⌋₊ + 1 + ⌊X / (2 * P)⌋₊),
      ‖win a (⌊X⌋₊ + 1) ⌊X / (2 * P)⌋₊ m‖ ≤ M * ((⌊X / (2 * P)⌋₊ : ℝ) + X / P)) :
    Real.sqrt (∫ η in (-(P / (r * X)))..(P / (r * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), a n * eC (η * n)‖ ^ 2) ≤
      10 * Real.pi * Real.sqrt X * M := by
  have hXp : 0 < X := by linarith
  have hPp : 0 < P := by linarith
  have h4P : 4 * P ≤ X := by
    by_cases h : P ≤ 4 <;> nlinarith
  set L : ℕ := ⌊X / (2 * P)⌋₊
  set N : ℕ := ⌊X⌋₊ + 1
  have hratio : 2 ≤ X / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hL : 0 < L := Nat.floor_pos.mpr (by linarith)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLle : (L : ℝ) ≤ X / (2 * P) := Nat.floor_le (by positivity)
  have hLlt : X / (2 * P) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hXL : X / P ≤ 4 * L := by
    rw [show X / P = 2 * (X / (2 * P)) by field_simp]
    linarith
  have hLX : (L : ℝ) ≤ X := by
    apply hLle.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcount : ((N + L : ℕ) : ℝ) ≤ 3 * X := by
    have hf := Nat.floor_le hXp.le
    dsimp [N]
    push_cast
    linarith
  have hnorm (m : ℕ) (hm : m ∈ range (N + L)) : ‖win a N L m‖ ≤ 5 * L * M :=
    (hw m hm).trans (by nlinarith [mul_le_mul_of_nonneg_left hXL hM])
  have hsum : ∑ m ∈ range (N + L), ‖win a N L m‖ ^ 2 ≤
      ((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ range (N + L), (5 * (L : ℝ) * M) ^ 2 :=
        sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hnorm m hm) 2
      _ = _ := by simp
  have hradius : P / ((r : ℝ) * X) ≤ 1 / (2 * L) := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ P / X := div_le_div_of_nonneg_left hPp.le hXp (by nlinarith)
      _ ≤ _ := by
        rw [div_le_div_iff₀ hXp (by positivity)]
        have h := (le_div_iff₀ (show 0 < 2 * P by positivity)).mp hLle
        nlinarith
  have hsign : 0 ≤ P / ((r : ℝ) * X) := by positivity
  let f : ℝ → ℝ := fun η => ‖∑ n ∈ range N, a n * eC (η * n)‖ ^ 2
  have hf : Continuous f := by dsimp [f]; unfold eC; fun_prop
  have hf₀ (η : ℝ) : 0 ≤ f η := sq_nonneg _
  have he (n : ℕ) (η : ℝ) : LeanLab.PNTPort.LargeSieve.e (n * η) = eC (η * n) := by
    unfold LeanLab.PNTPort.LargeSieve.e eC
    congr 1
    push_cast
    ring
  have hg := LeanLab.PNTPort.Gallagher.gallagher a N L hL
  simp_rw [he] at hg
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), f η :=
      intervalIntegral.integral_mono_interval (neg_le_neg hradius) (by linarith) hradius
        (Filter.Eventually.of_forall hf₀) (hf.intervalIntegrable _ _)
    _ ≤ (Real.pi / (2 * L)) ^ 2 * (((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2) :=
      hg.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = (25 / 4 : ℝ) * Real.pi ^ 2 * ((N + L : ℕ) : ℝ) * M ^ 2 := by
      field_simp
      ring
    _ ≤ (25 / 4 : ℝ) * Real.pi ^ 2 * (3 * X) * M ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hXp.le]
      nlinarith [show 0 ≤ Real.pi ^ 2 * X * M ^ 2 by positivity]

open Classical in
/-- P0015 pages 357 and 361, displays 4.2 and 6.2 tilde. The short
sum coefficient is the prime weight, with the principal model
subtracted and the selected exceptional model added. The cutoff is
the one used in the first display on page 366. -/
noncomputable def selectedShortCoefficient731 (P X β : ℝ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (q : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
    (if Nat.Prime n then (Real.log n : ℂ) * ψ (n : ZMod q) else 0) -
    (if ψ = 1 then 1 else 0) +
    (if q = r ∧ HEq ψ χ then (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0)
  else 0

open Classical in
/-- P0015 page 361. Summing the coefficients of display 4.2 against the
Fourier phase gives the ordinary remainder plus the exceptional
correction at the selected character only. -/
theorem selected_short_fourier731 (P X β η : ℝ) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (q : ℕ) (ψ : DirichletCharacter ℂ q) :
    (∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)) =
      Wchi P X ψ η - if q = r ∧ HEq ψ χ then Ttilde β P X η else 0 := by
  classical
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  have hsub : S ⊆ range (⌊X⌋₊ + 1) :=
    fun n hn => mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega)
  have hset := sum_subset hsub
    (f := fun n => selectedShortCoefficient731 P X β χ q ψ n * eC (η * n))
    (fun n _ h => by
      rw [selectedShortCoefficient731, if_neg (show n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ from h), zero_mul])
  rw [← hset]
  have hcut : (∑ n ∈ S, selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)) =
      ∑ n ∈ S, ((if Nat.Prime n then (Real.log n : ℂ) * ψ (n : ZMod q) else 0) -
        (if ψ = 1 then 1 else 0) +
        (if q = r ∧ HEq ψ χ then (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) else 0)) * eC (η * n) := by
    apply sum_congr rfl
    intro n hn
    simp only [selectedShortCoefficient731, if_pos (show n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ from hn)]
  rw [hcut]
  by_cases h : q = r ∧ HEq ψ χ
  · simp only [if_pos h]
    by_cases hψ : ψ = 1 <;>
      simp [Wchi, Schi, T, Ttilde, S, hψ, sum_filter, sum_add_distrib, sum_sub_distrib,
        sub_mul, add_mul, ite_mul]
  · simp only [if_neg h]
    by_cases hψ : ψ = 1 <;>
      simp [Wchi, Schi, T, S, hψ, sum_filter, sum_add_distrib, sum_sub_distrib,
        sub_mul, ite_mul]

/-- P0015 page 366. Summing the Fourier norms of the adjusted coefficients
replaces one primitive character summand by its exceptional norm. -/
theorem selected_remainder_sum731 {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive) {P X β : ℝ} (hP : 0 ≤ P)
    (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
      Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
        ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ.1 n * eC (η * n)‖ ^ 2)) =
      mvWtilde β P X χ := by
  classical
  have hrow (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
        Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
          ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ.1 n * eC (η * n)‖ ^ 2)) =
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, Wnorm P X ψ.1) +
        if q = r then WnormTilde β P X χ - Wnorm P X χ else 0 := by
    have hq1 := (mem_Icc.mp hq).1
    haveI : NeZero q := ⟨by omega⟩
    simp_rw [selected_short_fourier731]
    by_cases h : q = r
    · subst q
      have hu : (∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
          if ψ = ⟨χ, hp⟩ then WnormTilde β P X χ - Wnorm P X χ else 0) =
          WnormTilde β P X χ - Wnorm P X χ := by
        rw [finsum_eq_single _ ⟨χ, hp⟩ (fun ψ hs => by simp [hs])]
        simp
      rw [if_pos rfl, ← hu, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
      apply finsum_congr
      intro ψ
      by_cases hψ : ψ = ⟨χ, hp⟩
      · rcases hψ with rfl
        simp only [true_and, heq_iff_eq, eq_self, ite_true]
        change WnormTilde β P X χ = Wnorm P X χ + (WnormTilde β P X χ - Wnorm P X χ)
        abel
      · have hne : ψ.1 ≠ χ := fun h => hψ (Subtype.ext h)
        simp [hne, hψ, Wnorm]
    · simp [h, Wnorm]
  rw [sum_congr rfl hrow, sum_add_distrib, sum_ite_eq']
  have hrmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  simp only [hrmem, if_true, mvWtilde, mvW]
  abel

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
