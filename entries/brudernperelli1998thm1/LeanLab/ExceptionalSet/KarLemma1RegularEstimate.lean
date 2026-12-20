module

public import LeanLab.ExceptionalSet.KarLemma1Conditioning
public import LeanLab.ExceptionalSet.KarLemma1RegularBlock

/-! Regular contribution to the mean value induction. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- An injection preserving power sum equalities can only increase the collision
count when the target is extended to the whole larger domain. -/
private theorem collision_le_of_injection {X Y G G' : Type*} [Fintype X] [Fintype Y]
    [DecidableEq G] [DecidableEq G'] (e : X → Y) (he : Function.Injective e)
    (f : X → G) (g : Y → G') (hf : ∀ x y, f x = f y → g (e x) = g (e y)) :
    (∑ x, ∑ y, if f x = f y then (1:ℝ) else 0) ≤
      ∑ x, ∑ y, if g x = g y then (1:ℝ) else 0 := by
  classical
  have hs (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) : ∑ x, w (e x) ≤ ∑ y, w y := by
    calc
      _ = ∑ y ∈ Finset.univ.image e, w y := (Finset.sum_image he.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hw y)
  calc
    _ ≤ ∑ x : X, ∑ y : X, if g (e x) = g (e y) then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases h : f x = f y
      · simp [h, hf x y h]
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    _ ≤ ∑ x : X, ∑ y : Y, if g (e x) = g y then (1:ℝ) else 0 :=
      Finset.sum_le_sum fun x _ => hs (fun y => if g (e x) = g y then 1 else 0)
        (fun y => by split_ifs <;> norm_num)
    _ ≤ _ := hs (fun x => ∑ y, if g x = g y then 1 else 0)
      (fun x => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- One residue class of tails has length at most `P / p + 1`. The regular
head contribution is bounded by Linnik's count times the shorter moment. -/
theorem regular_residue_moment {p n P : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hP : P ≤ p ^ n) (s : Finset (Fin n → Fin P))
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u i).val : ZMod p))
    (r : Fin p) (b : ℕ) :
    let A (u : s) (j : Fin n) := ∑ i, ((u.val i).val) ^ (j.val + 1)
    let V (x : Fin P) (j : Fin n) := x.val ^ (j.val + 1)
    let M := P / p + 1
    let B (x : Fin b → Fin M) (j : Fin n) := ∑ i, ((x i).val : ℤ) ^ (j.val + 1)
    headTailMoment A V (Finset.univ.filter fun x => x.val % p = r.val) b ≤
      (P : ℝ)^n * ((n.factorial * p^(n*(n-1)/2) : ℕ) : ℝ) *
        ∑ x : Fin b → Fin M, ∑ y : Fin b → Fin M, if B x = B y then (1:ℝ) else 0 := by
  classical
  intro A V M B
  let t := Finset.univ.filter fun x : Fin P => x.val % p = r.val
  let div (x : t) : Fin M := ⟨x.val.val / p, Nat.lt_succ_of_le
    (Nat.div_le_div_right x.val.isLt.le)⟩
  have hrep (x : t) : ((x.val.val : ℕ) : ℤ) = (r.val : ℤ) + p * ((div x).val : ℤ) := by
    have hm := (Finset.mem_filter.mp x.property).2
    have hi := Nat.mod_add_div x.val.val p
    rw [hm] at hi
    exact_mod_cast hi.symm
  have hi : Function.Injective div := by
    intro x y h
    apply Subtype.ext
    apply Fin.ext
    exact_mod_cast (hrep x).trans ((congrArg (fun z : Fin M => (r.val : ℤ) + p * (z.val : ℤ)) h).trans (hrep y).symm)
  let e (z : s × (Fin b → t)) : s × (Fin b → Fin M) := (z.1, div ∘ z.2)
  have he : Function.Injective e := by
    intro z w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (funext fun i => hi (congrFun h₂ i))
  let F (z : s × (Fin b → t)) := A z.1 + ∑ i, V (z.2 i).val
  let head (u : Fin n → Fin P) (j : Fin n) := ∑ i, ((u i).val : ℤ) ^ (j.val + 1)
  let tail (x : Fin b → Fin M) (j : Fin n) := ∑ i, ((r.val : ℤ) + p * ((x i).val : ℤ)) ^ (j.val + 1)
  let F' (z : s × (Fin b → Fin M)) := head z.1.val + tail z.2
  have hF (z : s × (Fin b → t)) (j : Fin n) : F' (e z) j = (F z j : ℤ) := by
    simp only [F', F, head, tail, A, V, e, Function.comp_apply, Pi.add_apply,
      Finset.sum_apply, Nat.cast_add, Nat.cast_sum, Nat.cast_pow]
    simp_rw [hrep]
  refine (collision_le_of_injection e he F F' (fun z w h => funext fun j => by rw [hF, hF, h])).trans ?_
  have hcount := regular_progression_moment hn hP (r.val : ℤ) s hreg b M
  change (∑ u ∈ s, ∑ v ∈ s, ∑ x, ∑ y,
    if head u + tail y = head v + tail x then (1:ℝ) else 0) ≤ _ at hcount
  refine le_trans (le_of_eq ?_) hcount
  simp only [Fintype.sum_prod_type, F']
  simp_rw [← s.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]


/-- The regular contribution with unrestricted tails. This includes the full
Hölder cost and the exact count of the regular congruence fibers. -/
theorem regular_unrestricted_moment {p n P : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hP : P ≤ p ^ n) (s : Finset (Fin n → Fin P))
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u i).val : ZMod p))
    (b : ℕ) (hb : 0 < b) :
    let A (u : s) (j : Fin n) := ∑ i, ((u.val i).val) ^ (j.val + 1)
    let V (x : Fin P) (j : Fin n) := x.val ^ (j.val + 1)
    let M := P / p + 1
    let B (x : Fin b → Fin M) (j : Fin n) := ∑ i, ((x i).val : ℤ) ^ (j.val + 1)
    headTailMoment A V Finset.univ b ≤
      (p : ℝ)^(2*b) * ((P : ℝ)^n * ((n.factorial * p^(n*(n-1)/2) : ℕ) : ℝ) *
        ∑ x : Fin b → Fin M, ∑ y : Fin b → Fin M, if B x = B y then (1:ℝ) else 0) := by
  classical
  intro A V M B
  let color (x : Fin P) : Fin p := ⟨x.val % p, Nat.mod_lt _ hp.out.pos⟩
  have h := headTailMoment_partition_nat A V Finset.univ color b hb
  simp only [Fintype.card_fin] at h
  refine h.trans ?_
  let C := (P : ℝ)^n * ((n.factorial * p^(n*(n-1)/2) : ℕ) : ℝ) *
    ∑ x : Fin b → Fin M, ∑ y : Fin b → Fin M, if B x = B y then (1:ℝ) else 0
  have hr (r : Fin p) :
      headTailMoment A V (Finset.univ.filter fun x => color x = r) b ≤ C := by
    have hf : (Finset.univ.filter fun x : Fin P => color x = r) =
        (Finset.univ.filter fun x : Fin P => x.val % p = r.val) := by
      ext x
      simp [color, Fin.ext_iff]
    rw [hf]
    exact regular_residue_moment hn hP s hreg r b
  calc
    _ ≤ (p : ℝ)^(2*b-1) * ∑ _r : Fin p, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hr r) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ← pow_succ, show 2*b-1+1 = 2*b by omega]

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
