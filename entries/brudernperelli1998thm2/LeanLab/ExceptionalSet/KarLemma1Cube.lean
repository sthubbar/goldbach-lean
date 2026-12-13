module

public import LeanLab.ExceptionalSet.Feed1122LeafR1TrivialBound

/-! Unit cube orthogonality with integer frequencies. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open MeasureTheory

/-- The integer frequency character at a tuple of real coefficients. -/
noncomputable def cubeCharacter {n : ℕ} (α : Fin n → ℝ) : AddChar (Fin n → ℤ) ℂ where
  toFun v := eC (∑ j, α j * (v j : ℝ))
  map_zero_eq_one' := by simp [eC]
  map_add_eq_mul' x y := by simp [mul_add, Finset.sum_add_distrib, r1p_eC_add]

/-- Integer characters are orthogonal on the unit cube. -/
theorem cubeCharacter_integral {n : ℕ} (v : Fin n → ℤ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1), cubeCharacter α v =
      if v = 0 then 1 else 0 := by
  classical
  let E : AddChar ℝ ℂ := ⟨eC, by simp [eC], r1p_eC_add⟩
  have h (α : Fin n → ℝ) : cubeCharacter α v = ∏ j, eC (α j * v j) :=
    map_prod E.toMonoidHom (fun j => Multiplicative.ofAdd (α j * v j)) Finset.univ
  have hi (j : Fin n) : ∫ t in Set.Icc (0:ℝ) 1, eC (t * v j) = if v j = 0 then 1 else 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact r1p_integral_eC_int _
  simp only [h]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (f := fun j x => eC (x * (v j : ℝ)))]
  simp only [hi, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]

/-- The even moment for any finite family of integer frequencies counts
equal sums of b frequencies. Repetitions are allowed in the family. -/
theorem cube_moment_eq_collisions {n : ℕ} {X : Type*} [Fintype X] (V : X → Fin n → ℤ) (b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, cubeCharacter α (V x)‖^(2*b)) =
      ∑ u : Fin b → X, ∑ v : Fin b → X, if ∑ i, V (u i) = ∑ i, V (v i) then (1:ℝ) else 0 := by
  classical
  let box := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)
  let A (u : Fin b → X) := ∑ i, V (u i)
  have hpow (α : Fin n → ℝ) : (∑ x, cubeCharacter α (V x))^b =
      ∑ u : Fin b → X, cubeCharacter α (A u) := by
    rw [Fintype.sum_pow]
    exact Finset.sum_congr rfl fun u _ =>
      (map_prod (cubeCharacter α).toMonoidHom (fun i => Multiplicative.ofAdd (V (u i))) Finset.univ).symm
  have hpt (α : Fin n → ℝ) : ((‖∑ x, cubeCharacter α (V x)‖^(2*b) : ℝ) : ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X, cubeCharacter α (A u - A v) := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, hpow]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    congr 1
    change (starRingEnd ℂ) (eC _) = eC _
    rw [r1p_conj_eC]
    simp [← Finset.sum_neg_distrib]
  have hcompact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hint (w : Fin n → ℤ) : IntegrableOn (fun α => cubeCharacter α w) box := by
    apply ContinuousOn.integrableOn_compact hcompact
    apply Continuous.continuousOn
    change Continuous (fun α : Fin n → ℝ => eC (∑ j, α j * (w j : ℝ)))
    unfold eC
    fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ (fun u _ => integrable_finsetSum _ fun v _ => hint (A u - A v))]
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_finsetSum Finset.univ (fun v _ => hint (A u - A v))]
  apply Finset.sum_congr rfl
  intro v _
  rw [cubeCharacter_integral]
  simp only [sub_eq_zero, A]
  split_ifs <;> norm_num


end LeanLab.ExceptionalSet.U1539.KaracubaSplit
