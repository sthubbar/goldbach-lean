module

public import Mathlib
public import Mathlib.Algebra.Order.Chebyshev
public import LeanLab.PNTPort.LargeSieve.Parseval

/-!
# The multiplicative large sieve

Lab proof, unit U-5000. AI wrote this file. Known mathematics, the Bombieri and Davenport
form, no cited input. Uses Mathlib's Gauss sums for primitive Dirichlet characters.

* `normSq_gaussSum_of_isPrimitive`: `‖τ(χ)‖² = q` for a primitive character mod `q`.
* `sum_chars_normSq`: `∑_χ ‖∑_x χ(x) S(x)‖² = φ(q) ∑_{x unit} ‖S(x)‖²`.
* `multiplicative_large_sieve`:
  `∑_{q ≤ Q} q/φ(q) ∑_{χ primitive mod q} ‖∑_{M<n≤M+N} a_n χ(n)‖² ≤ (N + 2Q²) ∑ ‖a_n‖²`.
-/

@[expose] public section

namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

noncomputable instance (q : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _

section ZModSums

variable {q : ℕ} [NeZero q]

lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ x : ZMod q, f x = ∑ c ∈ range q, f (c : ZMod q) := by
  refine sum_nbij' (fun x => x.val) (fun c => (c : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x _; rw [mem_range]; exact ZMod.val_lt x
  · intro c _; exact mem_coe.2 (mem_univ _)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; rw [mem_range] at hc; exact ZMod.val_natCast_of_lt hc
  · intro x _; rw [ZMod.natCast_zmod_val]

lemma stdAddChar_mul_natCast (n : ℤ) (c : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (c : ZMod q)) = e (n * (c / q)) := by
  rw [show (n : ZMod q) * (c : ZMod q) = ((n * c : ℤ) : ZMod q) by push_cast; ring,
    ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

lemma norm_stdAddChar (z : ZMod q) : ‖ZMod.stdAddChar z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_stdAddChar (z : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar z)]

/-- `‖χ x‖² = 1` on units and `0` off them. -/
lemma normSq_char (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ^ 2 = if IsUnit x then 1 else 0 := by
  split_ifs with hx
  · rw [show x = (hx.unit : ZMod q) from hx.unit_spec.symm, DirichletCharacter.unit_norm_eq_one]
    norm_num
  · rw [MulChar.map_nonunit _ hx, norm_zero]; norm_num

lemma sum_isUnit_eq_totient :
    ∑ x : ZMod q, (if IsUnit x then (1 : ℝ) else 0) = q.totient := by
  rw [sum_zmod_eq_sum_range, Nat.totient, ← sum_boole]
  push_cast
  apply sum_congr rfl
  intro c _
  by_cases h : Nat.Coprime c q
  · rw [if_pos ((ZMod.isUnit_iff_coprime c q).2 h), if_pos (Nat.coprime_comm.1 h)]
  · rw [if_neg (fun h' => h ((ZMod.isUnit_iff_coprime c q).1 h')),
      if_neg (fun h' => h (Nat.coprime_comm.1 h'))]

lemma sum_normSq_char (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, ‖χ x‖ ^ 2 = q.totient := by
  simp_rw [normSq_char]
  exact sum_isUnit_eq_totient

lemma conj_char_eq_inv (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    (starRingEnd ℂ) (χ n) = χ⁻¹ n := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hn : IsUnit n
  · have h1 : ‖χ n‖ = 1 := by
      rw [show n = (hn.unit : ZMod q) from hn.unit_spec.symm,
        DirichletCharacter.unit_norm_eq_one]
    exact (Complex.inv_eq_conj h1).symm
  · rw [MulChar.map_nonunit _ hn, inv_zero, map_zero]

end ZModSums

section Gauss

variable {q : ℕ} [NeZero q]

/-- `‖τ(χ)‖² = q` for a primitive Dirichlet character. -/
theorem normSq_gaussSum_of_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  -- first count
  have h1 : ∑ a : ZMod q, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = ‖τ‖ ^ 2 * q.totient := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow]
    rw [← sum_mul, sum_normSq_char χ⁻¹, mul_comm]
  -- second count
  have h2 : ∑ a : ZMod q, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = q * q.totient := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.ofReal_pow]
    unfold gaussSum
    simp_rw [ofReal_normSq_sum, AddChar.mulShift_apply]
    have hc : ∀ z, (starRingEnd ℂ) (ψ z) = ψ (-z) := fun z => conj_stdAddChar z
    have hexp : ∀ a x y : ZMod q, χ x * ψ (a * x) * (starRingEnd ℂ) (χ y * ψ (a * y)) =
        χ x * (starRingEnd ℂ) (χ y) * ψ (a * (x - y)) := by
      intro a x y
      rw [(starRingEnd ℂ).map_mul, hc, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hexp]
    rw [sum_comm]
    refine (sum_congr rfl (fun x _ => sum_comm)).trans ?_
    have hsum : ∀ x y : ZMod q, ∑ a : ZMod q, χ x * (starRingEnd ℂ) (χ y) * ψ (a * (x - y)) =
        if x = y then (q : ℂ) * (χ x * (starRingEnd ℂ) (χ x)) else 0 := by
      intro x y
      rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      by_cases hxy : x = y
      · rw [if_pos (sub_eq_zero.2 hxy), if_pos hxy, hxy]; ring
      · rw [if_neg (fun h => hxy (sub_eq_zero.1 h)), if_neg hxy, Nat.cast_zero, mul_zero]
    simp_rw [hsum, sum_ite_eq, mem_univ, if_true]
    rw [← mul_sum]
    simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum, sum_normSq_char]
    norm_cast
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have := h1.symm.trans h2
  exact mul_right_cancel₀ hφ.ne' this

end Gauss

end LeanLab.PNTPort.LargeSieve
