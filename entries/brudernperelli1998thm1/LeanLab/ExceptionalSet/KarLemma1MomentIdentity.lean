module

public import LeanLab.ExceptionalSet.KarLemma1Interval
public import LeanLab.ExceptionalSet.KarLemma1Cube
public import Batteries.Tactic.OpenPrivate
import all LeanLab.ExceptionalSet.KarLemma1RegularBlock

/-! Translation between the printed interval and zero-based configurations.
AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open private equal_moments_translate from LeanLab.ExceptionalSet.KarLemma1RegularBlock

/-- The integral on the printed interval is exactly the zero-based count. -/
theorem integral_eq_intervalPowerMoment (n P b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1))‖^(2*b)) =
      intervalPowerMoment n P b := by
  classical
  let V (x : Fin P) (j : Fin n) : ℤ := ((x.val : ℤ)+1)^(j.val+1)
  have hsum (α : Fin n → ℝ) :
      ∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1)) =
        ∑ x : Fin P, cubeCharacter α (V x) := by
    symm
    refine Finset.sum_bij (fun x _ => x.val+1) ?_ ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x _ y _ he; apply Fin.ext; omega
    · intro y hy
      have := Finset.mem_Icc.mp hy
      exact ⟨⟨y-1,by omega⟩,Finset.mem_univ _,by dsimp; omega⟩
    · intro x _
      change eC _ = eC _
      simp [V]
  rw [show (fun α : Fin n → ℝ => ‖∑ x ∈ Finset.Icc 1 P,
    eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1))‖^(2*b)) =
    (fun α => ‖∑ x : Fin P, cubeCharacter α (V x)‖^(2*b)) from funext fun α => by rw [hsum]]
  rw [cube_moment_eq_collisions]
  unfold intervalPowerMoment
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let X (i : Fin b) : ℤ := (u i).val
  let Y (i : Fin b) : ℤ := (v i).val
  have translate (f g : Fin b → ℤ) (c : ℤ)
      (h : ∀ j : Fin n, ∑ i, f i^(j.val+1) = ∑ i, g i^(j.val+1)) (j : Fin n) :
      ∑ i, (f i+c)^(j.val+1) = ∑ i, (g i+c)^(j.val+1) := by
    apply equal_moments_translate
    intro t ht
    cases t with
    | zero => simp
    | succ t => exact h ⟨t,by omega⟩
  have iff' : (∑ i, V (u i)) = (∑ i, V (v i)) ↔ powerSumVector n u = powerSumVector n v := by
    constructor
    · intro h
      have h' (j : Fin n) : ∑ i, (X i+1)^(j.val+1) = ∑ i, (Y i+1)^(j.val+1) := by
        simpa [V, X, Y, Finset.sum_apply] using congrFun h j
      funext j
      have hs := translate _ _ (-1) h' j
      simp only [add_neg_cancel, add_assoc, add_zero] at hs
      unfold powerSumVector
      dsimp only [X,Y] at hs
      exact_mod_cast hs
    · intro h
      have h' (j : Fin n) : ∑ i, (X i)^(j.val+1) = ∑ i, (Y i)^(j.val+1) := by
        dsimp only [X,Y]
        exact_mod_cast congrFun h j
      funext j
      simpa [V,X,Y,Finset.sum_apply] using translate _ _ 1 h' j
  by_cases h : powerSumVector n u = powerSumVector n v
  · rw [ite_eq_left (iff'.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt iff'.mp h), ite_eq_right h]

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
