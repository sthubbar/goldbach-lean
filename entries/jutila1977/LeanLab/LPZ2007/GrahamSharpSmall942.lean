module

public import LeanLab.LPZ2007.GrahamCoprime942
public import LeanLab.LPZ2007.GrahamDiagonal942
public import LeanLab.LPZ2007.GrahamFinite942
public import LeanLab.LPZ2007.GrahamMobiusSampling942

/-!
The sharp Möbius energy when the square of the cutoff is at most the sample
length. AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

/-- The sharp divisor-pair main term is at most the harmonic sum of
reciprocal Möbius squares. The totient diagonal groups each resulting
index by its squarefree kernel. This bounds the main term in display 1.1
of de la Bretèche, Dress and Tenenbaum. -/
theorem graham_sharp_diagonal_le_sample (t : ℕ) :
    (∑ d ∈ Ioc 0 t, ∑ e ∈ Ioc 0 t,
      (μ d : ℝ) * (μ e : ℝ) / (d.lcm e : ℝ)) ≤
      ∑ j ∈ Ioc 0 t, ‖grahamReciprocalMobius ((t : ℝ) / j)‖ ^ 2 / j := by
  classical
  rw [graham_bilinear_totient, min_self]
  let F (j : ℕ) := ‖grahamReciprocalMobius ((t : ℝ) / j)‖ ^ 2 / (j : ℝ)
  let A (r : ℕ) := ∑ d ∈ (Ioc 0 t).filter (r ∣ ·), (μ d : ℝ) / d
  let B (r : ℕ) := ∑ n ∈ (Ioc 0 (t / r)).filter (·.Coprime r), (μ n : ℝ) / n
  let S (r : ℕ) := (Ioc 0 (t / r)).filter (· ∈ Nat.factoredNumbers r.primeFactors)
  have hmultiples (r : ℕ) (hr : 0 < r) : A r = ((μ r : ℝ) / r) * B r := by
    dsimp only [A, B]
    rw [mul_sum]
    conv_rhs => rw [sum_filter]
    symm
    refine sum_bij (fun a _ ↦ r * a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha0, hat⟩ := mem_Ioc.mp ha
      have hprod := (Nat.le_div_iff_mul_le hr).mp hat
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hr ha0, by simpa [Nat.mul_comm] using hprod⟩,
        dvd_mul_right _ _⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hr hab
    · intro d hd
      obtain ⟨hdI, hddiv⟩ := mem_filter.mp hd
      obtain ⟨a, ha⟩ := hddiv
      have hd0 : 0 < r * a := ha ▸ (mem_Ioc.mp hdI).1
      have hdt : r * a ≤ t := ha ▸ (mem_Ioc.mp hdI).2
      have ha0 : 0 < a := Nat.pos_of_mul_pos_left hd0
      exact ⟨a, mem_Ioc.mpr ⟨ha0, (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hdt)⟩,
        ha.symm⟩
    · intro a _
      by_cases h : a.Coprime r
      · rw [ite_eq_left h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm,
          Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
      · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          (fun hs ↦ h (Nat.coprime_of_squarefree_mul hs).symm), Int.cast_zero, zero_div]
  have hlocal (r : ℕ) (hr : r ∈ Ioc 0 t) :
      (r.totient : ℝ) * A r * A r ≤
        if Squarefree r then ∑ a ∈ S r, F (r * a) else 0 := by
    have hr0 := (mem_Ioc.mp hr).1
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
    rw [hmultiples r hr0]
    by_cases hsf : Squarefree r
    · rw [ite_eq_left hsf]
      have hmu : (μ r : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      have hrew :
          (r.totient : ℝ) * ((μ r : ℝ) / r * B r) * ((μ r : ℝ) / r * B r) =
            (1 / (r : ℝ)) * (((r.totient : ℝ) / r) * B r ^ 2) := by
        calc
          _ = (r.totient : ℝ) * (μ r : ℝ) ^ 2 * B r ^ 2 / (r : ℝ) ^ 2 := by
            field_simp
          _ = _ := by rw [hmu, mul_one]; field_simp
      rw [hrew]
      have h := graham_coprime_reciprocal_sq_le hr0 (t / r)
      have heq : (∑ n ∈ (Ioc 0 (t / r)).filter (·.Coprime r), (μ n : ℂ) / n) =
          (B r : ℂ) := by
        dsimp only [B]
        push_cast
        rfl
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      have harg : grahamReciprocalMobius (((t / r : ℕ) : ℝ) / a) =
          grahamReciprocalMobius ((t : ℝ) / (r * a : ℕ)) := by
        simp only [grahamReciprocalMobius, Nat.floor_div_eq_div, Nat.div_div_eq_div_mul]
      rw [harg]
      dsimp only [F]
      push_cast
      ring
    · simp [hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  let T := ((Ioc 0 t).filter Squarefree).sigma S
  let p (x : Σ _ : ℕ, ℕ) := x.1 * x.2
  have hfac (x : Σ _ : ℕ, ℕ) (hx : x ∈ T) :
      x.1 = ∏ q ∈ (p x).primeFactors, q := by
    obtain ⟨hx₁, hx₂⟩ := mem_sigma.mp hx
    obtain ⟨hx₁', hsf⟩ := mem_filter.mp hx₁
    have hsubset := Nat.primeFactors_subset_of_mem_factoredNumbers (mem_filter.mp hx₂).2
    have hx₁0 := (mem_Ioc.mp hx₁').1.ne'
    have hx₂0 := (mem_Ioc.mp (mem_filter.mp hx₂).1).1.ne'
    change x.1 = ∏ q ∈ (x.1 * x.2).primeFactors, q
    rw [Nat.primeFactors_mul hx₁0 hx₂0, union_eq_left.mpr hsubset,
      Nat.prod_primeFactors_of_squarefree hsf]
  have hinj : Set.InjOn p (↑T : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    have h₁ : x.1 = y.1 := by
      rw [hfac x hx, hfac y hy, hxy]
    have hpos : 0 < x.1 := (mem_Ioc.mp (mem_filter.mp (mem_sigma.mp hx).1).1).1
    have h₂ : x.2 = y.2 := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      change p x = x.1 * y.2
      rw [hxy, h₁]
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have hsub : T.image p ⊆ Ioc 0 t := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain ⟨hx₁, hx₂⟩ := mem_sigma.mp hx
    have h₁ := (mem_Ioc.mp (mem_filter.mp hx₁).1).1
    obtain ⟨h₂, hdiv⟩ := mem_Ioc.mp (mem_filter.mp hx₂).1
    exact mem_Ioc.mpr ⟨Nat.mul_pos h₁ h₂, by
      simpa [p, Nat.mul_comm] using (Nat.le_div_iff_mul_le h₁).mp hdiv⟩
  change (∑ r ∈ Ioc 0 t, (r.totient : ℝ) * A r * A r) ≤ ∑ j ∈ Ioc 0 t, F j
  calc
    _ ≤ ∑ r ∈ Ioc 0 t, if Squarefree r then ∑ a ∈ S r, F (r * a) else 0 :=
      sum_le_sum hlocal
    _ = ∑ x ∈ T, F (p x) := by rw [← sum_filter, sum_sigma']
    _ = ∑ j ∈ T.image p, F j := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp [F]; positivity

/-- The sharp Möbius cutoff has a uniform second moment when the square
of the cutoff is at most the sample length. This is the small cutoff
portion of display 1.5 of de la Bretèche, Dress and Tenenbaum. -/
theorem graham_sharp_energy_small_product :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ m : ℕ, t ^ 2 ≤ m →
      (∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (· ≤ t), (μ d : ℝ)) ^ 2) ≤ C * (m : ℝ) := by
  let J : ℝ := ∫ v : ℝ, ‖grahamReciprocalMobius (Real.exp v)‖ ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨4 * J + 61, by linarith, ?_⟩
  intro t ht m htm
  let w (d : ℕ) : ℝ := μ d
  let M (n : ℕ) := ∑ d ∈ n.divisors.filter (· ≤ t), w d
  let S := ∑ d ∈ Ioc 0 t, ∑ e ∈ Ioc 0 t, w d * w e / (d.lcm e : ℝ)
  have hdiag : S ≤ 4 * J + 60 := by
    refine (graham_sharp_diagonal_le_sample t).trans ?_
    simpa only [Nat.floor_natCast] using
      graham_reciprocal_mobius_sample (Y := (t : ℝ)) (by exact_mod_cast ht)
  have hmR : (t : ℝ) ^ 2 ≤ m := by exact_mod_cast htm
  have hmass : ∑ d ∈ Ioc 0 t, |w d| ≤ t := by
    calc
      _ ≤ ∑ _d ∈ Ioc 0 t, (1 : ℝ) := sum_le_sum fun _ _ ↦ by
        dsimp only [w]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      _ = _ := by simp
  have hround := graham_bilinear_rounding_le m t t w w
  have hmain : (∑ d ∈ Ioc 0 t, ∑ e ∈ Ioc 0 t, w d * w e * ((m : ℝ) / d.lcm e)) =
      (m : ℝ) * S := by
    dsimp only [S]
    simp_rw [mul_sum]
    refine sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hmain] at hround
  have hR :
      (∑ n ∈ Ioc 0 m, M n ^ 2) ≤ (m : ℝ) * S + (t : ℝ) ^ 2 := by
    have hh := (le_abs_self _).trans hround
    have hmine := mul_le_mul hmass hmass (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    change (∑ n ∈ Ioc 0 m, M n * M n) - (m : ℝ) * S ≤ _ at hh
    simp only [pow_two]
    linarith
  change (∑ n ∈ Icc 2 m, M n ^ 2) ≤ _
  calc
    _ ≤ ∑ n ∈ Ioc 0 m, M n ^ 2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
      intro n hn
      exact mem_Ioc.mpr ⟨by have := (mem_Icc.mp hn).1; omega, (mem_Icc.mp hn).2⟩
    _ ≤ (m : ℝ) * S + (t : ℝ) ^ 2 := hR
    _ ≤ (m : ℝ) * (4 * J + 60) + m :=
      add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity)) hmR
    _ = _ := by ring

end LeanLab.LPZ2007.SplitDensity837
