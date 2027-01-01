module

public import LeanLab.LPZ2007.GrahamKernelBase942

/-!
A finite prime subset expansion of the squarefree kernel.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

/-- The finite weight of a subset is the product of reciprocal prime
factors on the subset and the complementary factors off it. This gives
a positive expansion of the squarefree density kernel in display 2.2. -/
noncomputable def grahamSubsetWeight (U L : Finset ℕ) : ℝ :=
  (∏ p ∈ L, ((p : ℝ) + 1)⁻¹) * ∏ p ∈ U \ L, (1 - ((p : ℝ) + 1)⁻¹)

/-- The finite Möbius sum over integers supported on a prime subset.
This is the cutoff sum in the squarefree kernel of display 2.2. -/
noncomputable def grahamSubsetMoebius (N : ℕ) (L : Finset ℕ) : ℝ :=
  ∑ d ∈ (Ioc 0 N).filter (fun d ↦ d.primeFactors ⊆ L), (μ d : ℝ)

/-- The sum of subset weights with prescribed active primes is the
product of the reciprocal density factors at those primes. This is
the positive expansion for the density kernel in display 2.2. -/
theorem graham_subset_weight_contains {U D : Finset ℕ} (hD : D ⊆ U) :
    (∑ L ∈ U.powerset, if D ⊆ L then grahamSubsetWeight U L else 0) =
      ∏ p ∈ D, ((p : ℝ) + 1)⁻¹ := by
  classical
  let g (p : ℕ) : ℝ := ((p : ℝ) + 1)⁻¹
  let h (p : ℕ) : ℝ := if p ∈ D then 0 else 1 - g p
  calc
    _ = ∑ L ∈ U.powerset, (∏ p ∈ L, g p) * ∏ p ∈ U \ L, h p := by
      apply sum_congr rfl
      intro L _
      by_cases hL : D ⊆ L
      · rw [ite_eq_left hL]
        dsimp only [grahamSubsetWeight, g]
        congr 1
        exact prod_congr rfl fun p hp ↦ by
          dsimp only [h]
          rw [ite_eq_right (fun hpD ↦ (mem_sdiff.mp hp).2 (hL hpD))]
      · rw [ite_eq_right hL]
        obtain ⟨p, hpD, hpL⟩ := not_subset.mp hL
        rw [prod_eq_zero (f := h) (mem_sdiff.mpr ⟨hD hpD, hpL⟩) (ite_eq_left hpD),
          mul_zero]
    _ = ∏ p ∈ U, (g p + h p) := (prod_add _ _ _).symm
    _ = _ := by
      rw [← prod_sdiff (f := fun p ↦ g p + h p) hD]
      have h₁ : (∏ p ∈ U \ D, (g p + h p)) = 1 := by
        exact prod_eq_one fun p hp ↦ by dsimp only [h]; rw [ite_eq_right (mem_sdiff.mp hp).2]; ring
      have h₂ : (∏ p ∈ D, (g p + h p)) = ∏ p ∈ D, g p := by
        exact prod_congr rfl fun p hp ↦ by dsimp only [h]; rw [ite_eq_left hp, add_zero]
      rw [h₁, h₂, one_mul]

/-- The squarefree kernel is the positive subset average of the square
of the cutoff sum, with the prime factors of the modulus forced to be
present. This is a finite expansion of display 2.2. -/
theorem graham_squarefree_kernel_subset_average (a N : ℕ) (U : Finset ℕ)
    (hU : ∀ d ∈ Ioc 0 N, d.primeFactors \ a.primeFactors ⊆ U) :
    grahamPsi a * grahamSquarefreeKernel a N =
      ∑ L ∈ U.powerset, grahamSubsetWeight U L *
        grahamSubsetMoebius N (a.primeFactors ∪ L) ^ 2 := by
  classical
  let S := Ioc 0 N
  let A := a.primeFactors
  let D (d e : ℕ) := (d.primeFactors ∪ e.primeFactors) \ A
  let W := grahamSubsetWeight U
  let M := grahamSubsetMoebius N
  have hDU (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) : D d e ⊆ U := by
    dsimp only [D, A]
    rw [union_sdiff_distrib]
    exact union_subset (hU d hd) (hU e he)
  have hM (L : Finset ℕ) : (M (A ∪ L)) ^ 2 =
      ∑ d ∈ S, ∑ e ∈ S, if D d e ⊆ L then (μ d : ℝ) * (μ e : ℝ) else 0 := by
    dsimp only [M, grahamSubsetMoebius, S]
    rw [pow_two, sum_filter, sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    have hmask : D d e ⊆ L ↔ d.primeFactors ⊆ A ∪ L ∧ e.primeFactors ⊆ A ∪ L := by
      dsimp only [D]
      rw [← Finset.coe_subset, Finset.coe_sdiff, Set.sdiff_subset_iff, ← Finset.coe_union,
        Finset.coe_subset, union_subset_iff]
    simp only [hmask]
    by_cases hd : d.primeFactors ⊆ A ∪ L <;> by_cases he : e.primeFactors ⊆ A ∪ L <;> simp [hd, he]
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S,
        ((μ d : ℝ) * (μ e : ℝ)) * ∏ p ∈ D d e, ((p : ℝ) + 1)⁻¹ := by
      dsimp only [grahamSquarefreeKernel, S]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      have hdn := (mem_Ioc.mp hd).1.ne'
      have hen := (mem_Ioc.mp he).1.ne'
      have hp : grahamPsi (((radical a).lcm d).lcm e) =
          (∏ p ∈ D d e, ((p : ℝ) + 1)) * grahamPsi a := by
        have hU' : A ⊆ A ∪ (d.primeFactors ∪ e.primeFactors) := subset_union_left
        rw [grahamPsi, grahamPsi, graham_primeFactors_lcm (Nat.lcm_ne_zero radical_ne_zero hdn) hen,
          graham_primeFactors_lcm radical_ne_zero hdn, Nat.primeFactors_radical, union_assoc]
        let f (p : ℕ) : ℝ := (p : ℝ) + 1
        change (∏ p ∈ A ∪ (d.primeFactors ∪ e.primeFactors), f p) =
          (∏ p ∈ D d e, f p) * (∏ p ∈ A, f p)
        rw [← prod_sdiff (f := f) hU', union_sdiff_left]
      rw [hp, prod_inv_distrib]
      have hψ : grahamPsi a ≠ 0 := (prod_pos (fun _ _ ↦ by positivity)).ne'
      field_simp
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ L ∈ U.powerset,
        W L * (if D d e ⊆ L then (μ d : ℝ) * (μ e : ℝ) else 0) := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      rw [← graham_subset_weight_contains (hDU d e hd he), mul_sum]
      apply sum_congr rfl
      intro L _
      by_cases h : D d e ⊆ L <;> simp [W, h, mul_comm]
    _ = _ := by
      simp_rw [sum_comm (s := S) (t := U.powerset)]
      apply sum_congr rfl
      intro L _
      simp_rw [← mul_sum]
      rw [← hM]

/-- On disjoint prime sets, the Möbius sum splits into the two factors
supported on the two sets. This applies to the primes forced by the
modulus in the squarefree kernel of display 2.2. -/
theorem graham_subset_moebius_split (a N : ℕ) (L : Finset ℕ)
    (hL : Disjoint a.primeFactors L) :
    grahamSubsetMoebius N (a.primeFactors ∪ L) =
      ∑ d ∈ (radical a).divisors, (μ d : ℝ) * grahamSubsetMoebius (N / d) L := by
  classical
  let A := a.primeFactors
  let R := radical a
  let M := grahamSubsetMoebius
  let w (d b : ℕ) : ℝ := if d ∣ R ∧ b.primeFactors ⊆ L then (μ d : ℝ) * (μ b : ℝ) else 0
  have hpoint (n : ℕ) (hn : n ≠ 0) :
      (if n.primeFactors ⊆ A ∪ L then (μ n : ℝ) else 0) =
        ∑ d ∈ n.divisors, w d (n / d) := by
    have hmask (d : ℕ) (hd : d ∈ n.divisors) (h : d ∣ R ∧ (n / d).primeFactors ⊆ L) :
        d = n.gcd R ∧ (μ d : ℝ) * (μ (n / d) : ℝ) = (μ n : ℝ) := by
      have hdn := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hB₀ : n / d ≠ 0 := by intro hb; rw [hb, mul_zero] at hmul; exact hn hmul.symm
      have hD₀ := (Nat.pos_of_mem_divisors hd).ne'
      have hDr : d.primeFactors ⊆ A := by
        have := Nat.primeFactors_mono h.1 (radical_ne_zero (a := a))
        simpa only [R, A, Nat.primeFactors_radical] using this
      have hc : d.Coprime (n / d) := by
        rw [← Nat.disjoint_primeFactors hD₀ hB₀]
        exact hL.mono hDr h.2
      have hpr : n.primeFactors = d.primeFactors ∪ (n / d).primeFactors := by
        nth_rw 1 [← hmul]
        rw [hc.primeFactors_mul]
      have hsfD : Squarefree d := squarefree_radical.squarefree_of_dvd h.1
      have hsfG : Squarefree (n.gcd R) :=
        squarefree_radical.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
      have hset : (n.gcd R).primeFactors = d.primeFactors := by
        rw [Nat.primeFactors_gcd hn radical_ne_zero, hpr]
        rw [Nat.primeFactors_radical]
        change (d.primeFactors ∪ (n / d).primeFactors) ∩ A = d.primeFactors
        ext p
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hp | hp, hpa⟩
          · exact hp
          · exact False.elim (disjoint_left.mp hL hpa (h.2 hp))
        · intro hp
          exact ⟨Or.inl hp, hDr hp⟩
      constructor
      · rw [← Nat.prod_primeFactors_of_squarefree hsfD,
          ← Nat.prod_primeFactors_of_squarefree hsfG, hset]
      · exact_mod_cast ((ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc).symm.trans
          (congrArg ArithmeticFunction.moebius hmul))
    have hg := Nat.gcd_dvd_left n R
    have hG : n.gcd R ∈ n.divisors := Nat.mem_divisors.mpr ⟨hg, hn⟩
    rw [sum_eq_single_of_mem _ hG]
    · by_cases hsf : Squarefree n
      · have hnorm : (n / n.gcd R).primeFactors = n.primeFactors \ A := by
          rw [Nat.primeFactors_div_gcd hsf radical_ne_zero]
          rw [Nat.primeFactors_radical]
        have hm : (n / n.gcd R).primeFactors ⊆ L ↔ n.primeFactors ⊆ A ∪ L := by
          rw [hnorm, ← Finset.coe_subset, Finset.coe_sdiff, Set.sdiff_subset_iff,
            ← Finset.coe_union, Finset.coe_subset]
        dsimp only [w]
        by_cases h : n.primeFactors ⊆ A ∪ L
        · rw [ite_eq_left h, ite_eq_left ⟨Nat.gcd_dvd_right _ _, hm.mpr h⟩]
          exact (hmask _ hG ⟨Nat.gcd_dvd_right _ _, hm.mpr h⟩).2.symm
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hm.mp h'.2))]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero]
        simp only [ite_self]
        dsimp only [w]
        split_ifs with h
        · rw [(hmask _ hG h).2, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero]
        · rfl
    · intro d hd hne
      exact ite_eq_right (fun hm ↦ hne (hmask d hd hm).1)
  change M N (A ∪ L) = _
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, w d (n / d) := by
      dsimp only [M, grahamSubsetMoebius]
      rw [sum_filter]
      exact sum_congr rfl fun n hn ↦ hpoint n (mem_Ioc.mp hn).1.ne'
    _ = ∑ d ∈ Ioc 0 N, if d ∣ R then (μ d : ℝ) * M (N / d) L else 0 := by
      rw [← graham_hyperbolic_sum]
      apply sum_congr rfl
      intro d _
      dsimp only [w, M, grahamSubsetMoebius]
      rw [sum_filter, mul_sum]
      by_cases hd : d ∣ R
      · simp only [hd, true_and, ite_true]
        exact sum_congr rfl fun b _ ↦ by split_ifs <;> simp
      · simp [hd]
    _ = _ := by
      rw [← sum_filter]
      apply sum_subset
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, radical_ne_zero⟩
      · intro d hd hd'
        have hlt : N < d := by
          by_contra! hh
          exact hd' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, hh⟩,
            Nat.dvd_of_mem_divisors hd⟩)
        rw [Nat.div_eq_of_lt hlt]
        simp [M, grahamSubsetMoebius]

/-- The conditioning factors in the subset expansion remove the
dependence on the modulus except for its squarefree divisor count and
its radical. This bounds the main term of display 2.2. -/
theorem graham_squarefree_kernel_radical_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ a N : ℕ, 0 ≤ grahamSquarefreeKernel a N ∧
      grahamSquarefreeKernel a N ≤
        C * (((radical a).divisors.card : ℝ) ^ 2 / (↑(radical a : ℕ) : ℝ)) := by
  classical
  obtain ⟨C, hC, hbase⟩ := graham_squarefree_kernel_one_uniform
  refine ⟨C, hC, ?_⟩
  intro a N
  let A := a.primeFactors
  let U := (Ioc 0 N).biUnion Nat.primeFactors ∪ A
  let V := U \ A
  let R := radical a
  let D := R.divisors
  let W := grahamSubsetWeight
  let M := grahamSubsetMoebius
  let G : ℝ := ∏ p ∈ A, (1 - ((p : ℝ) + 1)⁻¹)
  have hψ : 0 < grahamPsi a := prod_pos fun _ _ ↦ by positivity
  have hψG : grahamPsi a * G = (R : ℝ) := by
    dsimp only [R]
    rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod]
    dsimp only [grahamPsi, G, A]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hR : (0 : ℝ) < R := by dsimp only [R]; exact_mod_cast Nat.radical_pos a
  have hG : 0 < G := by
    have hh : 0 < grahamPsi a * G := by rwa [hψG]
    exact pos_of_mul_pos_right hh hψ.le
  have hWA (L : Finset ℕ) : 0 ≤ W U L := by
    apply mul_nonneg (prod_nonneg fun p _ ↦ by positivity)
    exact prod_nonneg fun p _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]))
  have hWV (L : Finset ℕ) : 0 ≤ W V L := by
    apply mul_nonneg (prod_nonneg fun p _ ↦ by positivity)
    exact prod_nonneg fun p _ ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p]))
  have hfac (L : Finset ℕ) (hL : L ⊆ V) : W U L = G * W V L := by
    have hAL : Disjoint A L := sdiff_disjoint.symm.mono_right hL
    have hset : U \ L = A ∪ (V \ L) := by
      dsimp only [V, U] at hL ⊢
      ext p
      simp only [mem_sdiff, mem_union]
      have hAL' : p ∈ A → p ∉ L := fun hp ↦ Finset.disjoint_left.mp hAL hp
      tauto
    have hdis : Disjoint A (V \ L) :=
      sdiff_disjoint.symm.mono_right sdiff_subset
    dsimp only [W, grahamSubsetWeight, G]
    rw [hset, prod_union hdis]
    ring
  have hV (d : ℕ) (hd : d ∈ Ioc 0 N) : d.primeFactors \ A ⊆ V :=
    sdiff_subset_sdiff_left A ((subset_biUnion_of_mem Nat.primeFactors hd).trans subset_union_left)
  have hAvg := graham_squarefree_kernel_subset_average a N V hV
  constructor
  · apply nonneg_of_mul_nonneg_right _ hψ
    rw [hAvg]
    exact sum_nonneg fun L _ ↦ mul_nonneg (hWV L) (sq_nonneg _)
  have hshort (d : ℕ) :
      G * ∑ L ∈ V.powerset, W V L * M (N / d) L ^ 2 ≤ C := by
    have hU (n : ℕ) (hn : n ∈ Ioc 0 (N / d)) : n.primeFactors \ (1 : ℕ).primeFactors ⊆ U :=
      sdiff_subset.trans ((subset_biUnion_of_mem Nat.primeFactors
        (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _)⟩)).trans
        subset_union_left)
    have hfull := graham_squarefree_kernel_subset_average 1 (N / d) U hU
    have hfull' : grahamSquarefreeKernel 1 (N / d) =
        ∑ L ∈ U.powerset, W U L * M (N / d) L ^ 2 := by
      simpa [grahamPsi, W, M] using hfull
    calc
      _ = ∑ L ∈ V.powerset, W U L * M (N / d) L ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun L hL ↦ by rw [hfac L (mem_powerset.mp hL)]; ring
      _ ≤ ∑ L ∈ U.powerset, W U L * M (N / d) L ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr sdiff_subset)
          (fun L _ _ ↦ mul_nonneg (hWA L) (sq_nonneg _))
      _ ≤ C := by rw [← hfull']; exact (hbase _).2
  have hcs (L : Finset ℕ) (hL : L ∈ V.powerset) :
      M N (A ∪ L) ^ 2 ≤ (D.card : ℝ) * ∑ d ∈ D, M (N / d) L ^ 2 := by
    have h : Disjoint A L := sdiff_disjoint.symm.mono_right (mem_powerset.mp hL)
    rw [show M N (A ∪ L) = ∑ d ∈ D, (μ d : ℝ) * M (N / d) L from
      graham_subset_moebius_split a N L h]
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ ↦ zero_le_one
    · exact fun _ _ ↦ sq_nonneg _
    · intro d hd
      have hμ : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (squarefree_radical.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
      rw [one_mul, mul_pow, hμ, one_mul]
  have hb : (R : ℝ) * grahamSquarefreeKernel a N ≤ C * (D.card : ℝ) ^ 2 := by
    calc
      _ = G * ∑ L ∈ V.powerset, W V L * M N (A ∪ L) ^ 2 := by
        rw [← hψG, mul_comm (grahamPsi a) G, mul_assoc, hAvg]
      _ ≤ G * ∑ L ∈ V.powerset, W V L * ((D.card : ℝ) * ∑ d ∈ D, M (N / d) L ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hG.le
        exact sum_le_sum fun L hL ↦ mul_le_mul_of_nonneg_left (hcs L hL) (hWV L)
      _ = (D.card : ℝ) * ∑ d ∈ D, G * ∑ L ∈ V.powerset, W V L * M (N / d) L ^ 2 := by
        simp_rw [mul_sum, sum_comm (s := V.powerset) (t := D)]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro L _
        ring
      _ ≤ (D.card : ℝ) * ∑ _d ∈ D, C :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun d _ ↦ hshort d) (Nat.cast_nonneg _)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  change grahamSquarefreeKernel a N ≤ C * ((D.card : ℝ) ^ 2 / (R : ℝ))
  rw [← mul_div_assoc, le_div_iff₀ hR]
  rwa [mul_comm]

end LeanLab.LPZ2007.SplitDensity837
