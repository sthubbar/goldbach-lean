module

public import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Remainder66Split

/-!
Montgomery and Vaughan 1975, pages 361 and 362, displays 6.2 and 6.4.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open Lemma2MVSplit (rem66_cchi rem66_continuous_eC rem66_eC_split rem66_coprime_sum rem66_cs_complex)

open Classical in
/-- P0015 page 361 display 6.2. The Gauss transform from character
polynomials to an arc at a reduced residue. -/
noncomputable def characterArc731 (q a : ℕ) (f : DirichletCharacter ℂ q → ℝ → ℂ) (η : ℝ) : ℂ :=
  (1 / (q.totient : ℂ)) * ∑ ξ : DirichletCharacter ℂ q,
    ξ (a : ZMod q) * rem66_cchi ξ⁻¹ 1 * f ξ η

open Classical in
/-- P0015 page 362 display 6.4. Integrating the product of two Gauss
transforms and summing reduced residues gives the bilinear character kernel. -/
theorem character_arc_integral731 (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
      characterArc731 q a f η * characterArc731 q a g η *
        eC (-(((a : ℝ) / q + η) * n))) =
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1 /
          (q.totient : ℂ) ^ 2) * (∫ η in (-t)..t, f ξ η * g ψ η * eC (-(η * n))) := by
  let A := (range q).filter (fun a => a.Coprime q)
  let E (a : ℕ) := eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q)
  let G (a : ℕ) (ξ ψ : DirichletCharacter ℂ q) :=
    ((ξ * ψ) (a : ZMod q) * E a) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1 /
      (q.totient : ℂ) ^ 2
  have hpt (a : ℕ) (η : ℝ) :
      characterArc731 q a f η * characterArc731 q a g η * eC (-(((a : ℝ) / q + η) * n)) =
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
          G a ξ ψ * (f ξ η * g ψ η * eC (-(η * n))) := by
    rw [characterArc731, characterArc731, rem66_eC_split]
    have h (u v : ℂ) : ((1 / (q.totient : ℂ)) * u) * ((1 / (q.totient : ℂ)) * v) =
        (1 / (q.totient : ℂ)) ^ 2 * (u * v) := by ring
    rw [h, sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl (fun ξ _ => ?_)
    rw [mul_sum, sum_mul]
    refine sum_congr rfl (fun ψ _ => ?_)
    simp only [G, E, MulChar.mul_apply]
    ring
  have he := rem66_continuous_eC
  have hint (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume (-t) t :=
    hu.intervalIntegrable _ _
  have hI (a : ℕ) : (∫ η in (-t)..t, characterArc731 q a f η * characterArc731 q a g η *
        eC (-(((a : ℝ) / q + η) * n))) =
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        G a ξ ψ * (∫ η in (-t)..t, f ξ η * g ψ η * eC (-(η * n))) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun ξ _ => hint _ (by fun_prop))]
    refine sum_congr rfl (fun ξ _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun ψ _ => hint _ (by fun_prop))]
    simp_rw [intervalIntegral.integral_const_mul]
  change (∑ a ∈ A, _) = _
  simp_rw [hI]
  rw [sum_comm]
  refine sum_congr rfl (fun ξ _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun ψ _ => ?_)
  rw [← sum_mul]
  congr 1
  simp only [G, div_eq_mul_inv, ← sum_mul]
  rw [show (∑ a ∈ A, (ξ * ψ) (a : ZMod q) * E a) = rem66_cchi (ξ * ψ) (-(n : ℤ)) from
    rem66_coprime_sum (ξ * ψ) (-(n : ℤ))]

open Classical in
/-- P0015 page 362 display 6.6. Apply Cauchy Schwarz to each entry of
the bilinear character integral. -/
theorem norm_character_arc_integral731 (q n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ))
    (F G : DirichletCharacter ℂ q → ℝ)
    (hF : ∀ ξ, Real.sqrt (∫ η in (-t)..t, ‖f ξ η‖ ^ 2) ≤ F ξ)
    (hG : ∀ ξ, Real.sqrt (∫ η in (-t)..t, ‖g ξ η‖ ^ 2) ≤ G ξ) :
    ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
      characterArc731 q a f η * characterArc731 q a g η * eC (-(((a : ℝ) / q + η) * n))‖ ≤
      ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
        (‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
            (q.totient : ℝ) ^ 2) * F ξ * G ψ := by
  rw [character_arc_integral731 q n t f g hf hg]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun ξ _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun ψ _ => ?_))
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have h := rem66_cs_complex (-t) t (by linarith) (f ξ) (g ψ) (hf ξ) (hg ψ) n
  have hK : 0 ≤ ‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2 := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.trans (mul_le_mul (hF ξ) (hG ψ)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hF ξ)))) hK

open Lemma2MVSplit (rem66_eC_add rem66_eC_conj rem66_eC_int)
open Lemma3MVSplit (Ttilde)

/-- P0015 page 363 display 6.7 tilde. Orthogonality bounds the
exceptional model energy on an arc of radius at most one half by X. -/
theorem norm_Ttilde_L2_arc731 (β P X : ℝ) (hβ : β ≤ 1) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ η in (-t)..t, ‖Ttilde β P X η‖ ^ 2) ≤ X := by
  let S := Ioc ⌊P⌋₊ ⌊X⌋₊
  let a (k : ℕ) : ℂ := -(((k : ℝ) ^ (β - 1) : ℝ) : ℂ)
  let f (η : ℝ) := ∑ k ∈ S, a k * eC (η * k)
  have hf (η : ℝ) : Ttilde β P X η = f η := Lemma3MV617Integral.Ttilde_eq β P X η
  have hcont : Continuous f := by
    have he := rem66_continuous_eC
    dsimp [f]
    fun_prop
  have hper : Function.Periodic (fun η => ‖f η‖ ^ 2) 1 := by
    intro η
    have h (k : ℕ) : eC ((η + 1) * k) = eC (η * k) := by
      rw [add_mul, one_mul, rem66_eC_add]
      rw [show eC (k : ℝ) = 1 from by exact_mod_cast rem66_eC_int (k : ℤ), mul_one]
    simp only [f, h]
  have heq (η : ℝ) : ((‖f η‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, a j * starRingEnd ℂ (a k) * eC (η * (((j : ℤ) - k : ℤ) : ℝ)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [f, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_))
    rw [map_mul, rem66_eC_conj]
    have he : eC (η * j) * eC (-(η * k)) = eC (η * (((j : ℤ) - k : ℤ) : ℝ)) := by
      rw [← rem66_eC_add]
      congr 1
      push_cast
      ring
    rw [← he]
    ring
  have hfull : (∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2) = ∑ k ∈ S, ‖a k‖ ^ 2 := by
    have hcast : ((∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ((‖a k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [heq]
      have he := rem66_continuous_eC
      have hi (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume 0 1 :=
        hu.intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hi _ (by fun_prop))]
      refine sum_congr rfl (fun j hj => ?_)
      rw [intervalIntegral.integral_finsetSum (fun k _ => hi _ (by fun_prop))]
      simp_rw [intervalIntegral.integral_const_mul, Lemma3MV617Integral.int01_eC]
      have hdiag (k : ℕ) : ((j : ℤ) - k : ℤ) = 0 ↔ j = k := by omega
      simp only [hdiag, mul_ite, mul_zero, mul_one]
      rw [sum_ite_eq S j]
      simp only [hj, ite_true, Complex.mul_conj', Complex.ofReal_pow]
    exact_mod_cast hcast
  simp_rw [hf]
  calc
    _ ≤ ∫ η in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖f η‖ ^ 2 := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) ht'
        (Filter.Eventually.of_forall (fun _ => by positivity)) ((hcont.norm.pow _).intervalIntegrable _ _)
    _ = ∫ η in (0 : ℝ)..1, ‖f η‖ ^ 2 := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] using
        hper.intervalIntegral_add_eq (-1 / 2) 0
    _ = ∑ k ∈ S, ‖a k‖ ^ 2 := hfull
    _ ≤ (S.card : ℝ) := by
      calc
        _ ≤ ∑ _k ∈ S, (1 : ℝ) := sum_le_sum fun k hk => by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (Lemma3MV617Integral.coef_le β P X hβ k hk) 2
        _ = _ := by simp
    _ ≤ X := Lemma3MV617Integral.card_le P X hX

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
