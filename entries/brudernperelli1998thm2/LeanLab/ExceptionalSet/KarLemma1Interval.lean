module

public import LeanLab.ExceptionalSet.KarLemma1RegularEstimate
public import LeanLab.ExceptionalSet.KarLemma1Cover
public import Batteries.Tactic.OpenPrivate
import all LeanLab.ExceptionalSet.KarLemma1RegularEstimate
import all LeanLab.ExceptionalSet.KarLemma1RegularBlock

/-! Single class moments in the Vinogradov induction. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open private collision_le_of_injection from LeanLab.ExceptionalSet.KarLemma1RegularEstimate
open private equal_moments_translate from LeanLab.ExceptionalSet.KarLemma1RegularBlock

/-- The j-th coordinate is the sum of powers of degree j plus one. -/
def powerSumVector {P : ℕ} {I : Type*} [Fintype I] (n : ℕ) (u : I → Fin P) (j : Fin n) : ℕ :=
  ∑ i, (u i).val ^ (j.val+1)

/-- Number of equal power sum pairs on the interval from zero to P minus one. -/
noncomputable def intervalPowerMoment (n P b : ℕ) : ℝ :=
  ∑ u : Fin b → Fin P, ∑ v : Fin b → Fin P,
    if powerSumVector n u = powerSumVector n v then 1 else 0

/-- All variables in the same residue class give at most the count for the
shortened interval. Translation and division preserve the equations. -/
theorem single_class_interval_moment {p n P : ℕ} (hp : 0 < p) (r : Fin p) (b : ℕ) :
    let V (x : Fin P) (j : Fin n) := x.val ^ (j.val+1)
    headTailMoment (fun _ : Unit => (0:Fin n → ℕ)) V
      (Finset.univ.filter fun x => x.val % p = r.val) b ≤ intervalPowerMoment n (P/p+1) b := by
  classical
  intro V
  let t := Finset.univ.filter fun x : Fin P => x.val % p = r.val
  let M := P/p+1
  let div (x : t) : Fin M := ⟨x.val.val / p, Nat.lt_succ_of_le
    (Nat.div_le_div_right x.val.isLt.le)⟩
  have hrep (x : t) : (x.val.val : ℤ) - r.val = p * ((div x).val : ℤ) := by
    have hm := (Finset.mem_filter.mp x.property).2
    have hi := Nat.mod_add_div x.val.val p
    rw [hm] at hi
    have h : (r.val:ℤ) + p * ((div x).val:ℤ) = x.val.val := by exact_mod_cast hi
    linarith
  have hi : Function.Injective div := by
    intro x y h
    apply Subtype.ext
    apply Fin.ext
    have he := congrArg (fun z : Fin M => (p:ℤ) * z.val) h
    rw [← hrep, ← hrep] at he
    exact_mod_cast (show (x.val.val : ℤ) = y.val.val by linarith)
  let e (u : Unit × (Fin b → t)) := div ∘ u.2
  have he : Function.Injective e := by
    intro x y h
    exact Prod.ext (Subsingleton.elim _ _) (funext fun i => hi (congrFun h i))
  let F (u : Unit × (Fin b → t)) := (0 : Fin n → ℕ) + ∑ i, V (u.2 i)
  apply collision_le_of_injection e he F (powerSumVector n)
  intro x y h
  funext j
  let X (i : Fin b) : ℤ := (x.2 i).val.val
  let Y (i : Fin b) : ℤ := (y.2 i).val.val
  have hm (k : ℕ) (hk : k ≤ j.val+1) : ∑ i, (X i)^k = ∑ i, (Y i)^k := by
    cases k with
    | zero => simp
    | succ k =>
      have h' := congrFun h (⟨k, by omega⟩ : Fin n)
      simp only [F, zero_add, Finset.sum_apply, V] at h'
      dsimp [X, Y]
      exact_mod_cast h'
  have hshift := equal_moments_translate X Y (-(r.val:ℤ)) _ hm
  simp only [X, Y, ← sub_eq_add_neg, hrep, mul_pow, ← Finset.mul_sum] at hshift
  have h' := mul_left_cancel₀ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne')) hshift
  exact_mod_cast h'

/-- Adding a coordinates on each side costs at most P to the power 2a. -/
theorem intervalPowerMoment_add_le (n P a b : ℕ) :
    intervalPowerMoment n P (a+b) ≤ (P : ℝ)^(2*a) * intervalPowerMoment n P b := by
  classical
  let H := Fin a → Fin P
  let X := Fin b → Fin P
  let e (u : Fin (a+b) → Fin P) : H × X :=
    (fun i => u (Fin.castAdd b i), fun i => u (Fin.natAdd a i))
  have he : Function.Injective e := by
    intro u v huv
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun (congrArg Prod.fst huv) j
    · exact congrFun (congrArg Prod.snd huv) j
  let F (u : H × X) := powerSumVector n u.1 + powerSumVector n u.2
  have hF (u : Fin (a+b) → Fin P) : F (e u) = powerSumVector n u := by
    funext j
    exact (Fin.sum_univ_add fun i => (u i).val^(j.val+1)).symm
  refine (collision_le_of_injection e he _ F (fun u v h => (hF u).trans (h.trans (hF v).symm))).trans ?_
  let t (u : H) : Finset (H × X) := {u} ×ˢ Finset.univ
  have hc (z : H × X) (_ : z ∈ Finset.univ) : ∃ h ∈ Finset.univ, z ∈ t h :=
    ⟨z.1, Finset.mem_univ _, by simp [t]⟩
  have hs (u : H) : (∑ x ∈ t u, ∑ y ∈ t u, if F x = F y then (1:ℝ) else 0) =
      intervalPowerMoment n P b := by
    simp only [t, Finset.sum_product, Finset.sum_singleton, F, add_right_inj, intervalPowerMoment, X]
  refine (collision_count_cover F Finset.univ Finset.univ t hc).trans ?_
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [H, Nat.mul_comm 2 a, pow_mul, pow_two, mul_assoc]

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
