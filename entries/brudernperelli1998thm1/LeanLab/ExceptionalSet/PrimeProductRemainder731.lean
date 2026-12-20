module

public import LeanLab.ExceptionalSet.PrimeProductBilinear731
public import LeanLab.ExceptionalSet.PrimeProductGroups731
public import LeanLab.ExceptionalSet.PrimeProductGallagher731

/-!
Montgomery and Vaughan 1975, pages 361 to 364, display 6.8.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC R1)
open Lemma2MVSplit (T Wchi Wnorm rem66_T_L2 rem66_cchi rem66_expand_62 rem66_tau_principal rem66_wchi_primitive rem66_wchi_cont rem66_T_cont rem66_arc_decomp ramanujan mainWeight arcIntegral rem66_arcSum rem66_two_P_le)
open Lemma3MVSplit (Ttilde WnormTilde mvWtilde)
open Lemma3MV617Integral (excWeight crossWeight ramanujanInd tauInd arcTt arcTTt)

private theorem induced_eq_iff_sigma {r q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (ξ : DirichletCharacter ℂ q) :
    (∃ hd : r ∣ q, ξ = changeLevel hd χ) ↔
      (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ := by
  constructor
  · rintro ⟨hd, rfl⟩
    have key (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q) : s = r →
        changeLevel hs ψ = changeLevel hd χ →
          (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ := by
      rintro rfl he
      rw [changeLevel_injective hd he]
    exact key _ _ _ (by rw [conductor_changeLevel]; exact hp)
      (changeLevel hd χ).changeLevel_primitiveCharacter
  · intro h
    have hs := congrArg Sigma.fst h
    change ξ.conductor = r at hs
    have hd : r ∣ q := hs ▸ ξ.conductor_dvd_level
    refine ⟨hd, ?_⟩
    have key (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q) :
        (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ →
          changeLevel hs ψ = changeLevel hd χ := by
      simp only [Sigma.mk.inj_iff]
      rintro ⟨rfl, hψ⟩
      rw [eq_of_heq hψ]
    exact ξ.changeLevel_primitiveCharacter.symm.trans (key _ _ _ h)

open Classical in
private noncomputable def exceptional_model {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) (η : ℝ) : ℂ :=
  if (⟨s, ψ⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ then Ttilde β P X η else 0

open Classical in
private noncomputable def principal_model (P X : ℝ) (s : ℕ) (η : ℝ) : ℂ :=
  if s = 1 then T P X η else 0

private theorem continuous_Ttilde_model (β P X : ℝ) : Continuous (Ttilde β P X) := by
  unfold Ttilde eC
  fun_prop

private theorem exceptional_model_quotient {r q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (β P X : ℝ) (ξ : DirichletCharacter ℂ q) (η : ℝ) :
    exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η =
      if h : r ∣ q then if ξ = changeLevel h χ then Ttilde β P X η else 0 else 0 := by
  classical
  by_cases h : r ∣ q
  · by_cases hξ : ξ = changeLevel h χ
    · have hsel := (induced_eq_iff_sigma χ hp ξ).mp ⟨h, hξ⟩
      simp [exceptional_model, h, hξ, hsel]
    · have hsel : ¬ (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ :=
        fun he => let ⟨_, h'⟩ := (induced_eq_iff_sigma χ hp ξ).mpr he; hξ h'
      simp [exceptional_model, h, hξ, hsel]
  · have hsel : ¬ (⟨ξ.conductor, ξ.primitiveCharacter⟩ : Σ s : ℕ, DirichletCharacter ℂ s) = ⟨r, χ⟩ :=
      fun he => let ⟨hrq, _⟩ := (induced_eq_iff_sigma χ hp ξ).mpr he; h hrq
    simp [exceptional_model, h, hsel]

private theorem principal_model_quotient {q : ℕ} [NeZero q] (P X : ℝ)
    (ξ : DirichletCharacter ℂ q) (η : ℝ) :
    principal_model P X ξ.conductor η = if ξ = 1 then T P X η else 0 := by
  classical
  by_cases h : ξ = 1
  · simp [principal_model, h, conductor_one]
  · have hc : ξ.conductor ≠ 1 := fun hc => h (ξ.eq_one_iff_conductor_eq_one.mpr hc)
    simp [principal_model, h, hc]

private theorem rem66_eC_ramanujan_one {q : ℕ} (n : ℤ) :
    rem66_cchi (1 : DirichletCharacter ℂ q) n = ramanujan q n := by
  rw [← Lemma2MVSplit.rem66_coprime_sum]
  unfold ramanujan
  apply sum_congr rfl
  intro a ha
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2), one_mul]

private theorem quadratic_inv {q : ℕ} (ξ : DirichletCharacter ℂ q) (h : ξ ^ 2 = 1) : ξ⁻¹ = ξ := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using h

private theorem char_model_integral {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hr : r ≠ 1) (β P X : ℝ) (q n : ℕ) (hq : 0 < q) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-(P / (q * X)))..(P / (q * X)),
      characterArc731 q a f η * characterArc731 q a f η *
        eC (-(((a : ℝ) / q + η) * n))) =
      mainWeight q n * arcIntegral P X q n + excWeight χ q n * arcTt β P X q n +
        2 * crossWeight χ q n * arcTTt β P X q n := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  dsimp only
  set t := P / (q * X)
  have hT := rem66_T_cont P X
  have hE := continuous_Ttilde_model β P X
  have hf (ξ : DirichletCharacter ℂ q) : Continuous (fun η =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η) := by
    simp_rw [principal_model_quotient, exceptional_model_quotient χ hp]
    apply Continuous.add
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  rw [character_arc_integral731 q n t _ _ hf hf]
  simp_rw [principal_model_quotient, exceptional_model_quotient χ hp]
  by_cases hd : r ∣ q
  · let ψ := changeLevel hd χ
    have hψ : ψ ^ 2 = 1 := by dsimp [ψ]; rw [← map_pow, hχ, map_one]
    have hψinv := quadratic_inv ψ hψ
    have hτ : tauInd χ q = rem66_cchi ψ 1 := by
      rw [tauInd, dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hd, hq.ne'⟩)]
      exact (Lemma2MVSplit.rem66_cchi_one_eq_gaussSum ψ).symm
    have hc : ramanujanInd χ q n = rem66_cchi ψ (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos hd, rem66_cchi]
      refine sum_congr rfl (fun a _ => ?_)
      congr 2
      push_cast
      ring
    have hne : ψ ≠ 1 := by
      intro he
      have hh : ψ.conductor = r := (conductor_changeLevel χ hd).trans hp
      rw [he, conductor_one] at hh
      exact hr hh.symm
    have J (ξ ω : DirichletCharacter ℂ q) :
        (∫ η in (-t)..t,
          ((if ξ = 1 then T P X η else 0) + (if ξ = ψ then Ttilde β P X η else 0)) *
          ((if ω = 1 then T P X η else 0) + (if ω = ψ then Ttilde β P X η else 0)) * eC (-(η * n))) =
          (if ξ = 1 then (if ω = 1 then arcIntegral P X q n else 0) +
            (if ω = ψ then arcTTt β P X q n else 0) else 0) +
          (if ξ = ψ then (if ω = 1 then arcTTt β P X q n else 0) +
            (if ω = ψ then arcTt β P X q n else 0) else 0) := by
      by_cases hξ : ξ = 1
      · subst ξ
        by_cases hω : ω = 1
        · subst ω
          simp [hne, Ne.symm hne, arcIntegral, t, pow_two]
        · by_cases hw : ω = ψ <;> simp [hω, hw, hne, Ne.symm hne, arcTTt, t]
      · by_cases hξ' : ξ = ψ
        · by_cases hω : ω = 1
          · subst ω
            simp [hξ, hξ', hne, Ne.symm hne, arcTTt, t, mul_comm (Ttilde β P X _)]
          · by_cases hw : ω = ψ <;> simp [hω, hw, hξ, hξ', hne, arcTt, t, pow_two]
        · simp [hξ, hξ']
    simp only [dif_pos hd, show changeLevel hd χ = ψ from rfl]
    simp_rw [J]
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [hψinv, one_mul, mul_one, ← pow_two ψ, hψ, rem66_eC_ramanujan_one,
      rem66_tau_principal q hq, mainWeight, excWeight, crossWeight, hτ, hc]
    push_cast
    ring
  · simp only [dif_neg hd, add_zero]
    rw [Lemma3MV617Integral.excWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hd),
      Lemma3MV617Integral.crossWeight_of_tau χ n (Lemma3MV617Integral.tauInd_of_not_dvd χ hd)]
    simp only [mul_zero, zero_mul, add_zero]
    have J (ξ ω : DirichletCharacter ℂ q) :
        (∫ η in (-t)..t, (if ξ = 1 then T P X η else 0) *
          (if ω = 1 then T P X η else 0) * eC (-(η * n))) =
          if ξ = 1 then if ω = 1 then arcIntegral P X q n else 0 else 0 := by
      by_cases hξ : ξ = 1 <;> by_cases hω : ω = 1 <;> simp [hξ, hω, arcIntegral, t, pow_two]
    simp_rw [J]
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [mul_one, rem66_eC_ramanujan_one, rem66_tau_principal q hq, mainWeight]
    push_cast
    ring


private theorem continuous_exceptional_model {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) :
    Continuous (exceptional_model χ β P X s ψ) := by
  classical
  unfold exceptional_model
  have := continuous_Ttilde_model β P X
  split_ifs <;> fun_prop

private theorem continuous_principal_model (P X : ℝ) (s : ℕ) :
    Continuous (principal_model P X s) := by
  unfold principal_model
  have := rem66_T_cont P X
  split_ifs <;> fun_prop

open Classical in
private noncomputable def model_norm_weight {r : ℕ} (χ : DirichletCharacter ℂ r)
    (X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) : ℝ :=
  (if s = 1 then Real.sqrt X else 0) +
    (if (⟨s, ψ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ then Real.sqrt X else 0)

private noncomputable def remainder_norm_weight {r : ℕ} (χ : DirichletCharacter ℂ r)
    (β P X : ℝ) (s : ℕ) (ψ : DirichletCharacter ℂ s) : ℝ :=
  Real.sqrt (∫ η in (-(P / (s * X)))..(P / (s * X)),
    ‖Wchi P X ψ η - exceptional_model χ β P X s ψ η‖ ^ 2)

private theorem model_norm_le {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hr : r ≠ 1) {β P X : ℝ} (hβ : β ≤ 1) (hP : 0 ≤ P) (hX : 0 < X)
    (hPX : 2 * P ≤ X) (q : ℕ) (hq : 1 ≤ q) (s : ℕ) (ψ : DirichletCharacter ℂ s) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖principal_model P X s η + exceptional_model χ β P X s ψ η‖ ^ 2) ≤
        model_norm_weight χ X s ψ := by
  classical
  let t := P / (q * X)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hq' hX.le]
  by_cases hsel : (⟨s, ψ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩
  · have hs : s ≠ 1 := fun h => hr ((congrArg Sigma.fst hsel).symm.trans h)
    simpa only [model_norm_weight, exceptional_model, principal_model, if_pos hsel, if_neg hs, zero_add]
      using Real.sqrt_le_sqrt (norm_Ttilde_L2_arc731 β P X hβ hX.le ht ht')
  · by_cases hs : s = 1
    · simpa only [model_norm_weight, exceptional_model, principal_model, if_neg hsel, if_pos hs, add_zero]
        using Real.sqrt_le_sqrt (rem66_T_L2 P X q hq hP hX hPX)
    · simp [model_norm_weight, exceptional_model, principal_model, hsel, hs]

private theorem remainder_norm_le {r q : ℕ} (χ : DirichletCharacter ℂ r)
    {β P X : ℝ} (hP : 0 ≤ P) (hX : 0 < X) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
    (ξ : DirichletCharacter ℂ q) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η‖ ^ 2) ≤
        remainder_norm_weight χ β P X ξ.conductor ξ.primitiveCharacter := by
  letI : NeZero q := ⟨by omega⟩
  have hξ0 : 0 < ξ.conductor := Nat.pos_of_ne_zero ξ.conductor_ne_zero
  have hξq : ξ.conductor ≤ q := Nat.le_of_dvd (by omega) ξ.conductor_dvd_level
  have hξq' : (ξ.conductor : ℝ) ≤ q := by exact_mod_cast hξq
  have hden : 0 < (ξ.conductor : ℝ) * X := by positivity
  have hradius : P / (q * X) ≤ P / (ξ.conductor * X) :=
    div_le_div_of_nonneg_left hP hden (mul_le_mul_of_nonneg_right hξq' hX.le)
  have hrad₀ : 0 ≤ P / (q * X) := by positivity
  have hcont : Continuous (fun η =>
      ‖Wchi P X ξ.primitiveCharacter η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η‖ ^ 2) :=
    ((rem66_wchi_cont P X _).sub (continuous_exceptional_model _ _ _ _ _ _)).norm.pow _
  apply Real.sqrt_le_sqrt
  simp_rw [rem66_wchi_primitive P X hq hqP ξ]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hradius
    (Filter.Eventually.of_forall (fun _ => by positivity)) (hcont.intervalIntegrable _ _)

open Classical in
private theorem model_norm_sum {r : ℕ} (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    {P X : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ s ∈ Icc 1 ⌊P⌋₊, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      model_norm_weight χ X s ψ.1) = 2 * Real.sqrt X := by
  simp only [model_norm_weight, sum_add_distrib]
  have hone : 1 ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hP)⟩
  have hrmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  have hp' (s : ℕ) : (∑ _ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      if s = 1 then Real.sqrt X else 0) = if s = 1 then Real.sqrt X else 0 := by
    by_cases hs : s = 1
    · subst s
      let I := {ψ : DirichletCharacter ℂ 1 // ψ.IsPrimitive}
      letI : Inhabited I := ⟨⟨1, isPrimitive_one_level_one⟩⟩
      letI : Unique I := Unique.mk' I
      have hc : Fintype.card I = 1 := Fintype.card_unique
      simp [show Fintype.card {ψ : DirichletCharacter ℂ 1 // ψ.IsPrimitive} = 1 from hc]
    · simp [hs]
  have he' (s : ℕ) : (∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      if (⟨s, ψ.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ then Real.sqrt X else 0) =
        if s = r then Real.sqrt X else 0 := by
    by_cases hs : s = r
    · subst s
      have hσ (ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}) :
          (⟨r, ψ.1⟩ : Σ q : ℕ, DirichletCharacter ℂ q) = ⟨r, χ⟩ ↔ ψ = ⟨χ, hp⟩ := by
        constructor
        · intro he
          exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
        · rintro rfl
          rfl
      simp_rw [hσ, ite_true]
      simpa only [mem_univ, ite_true] using
        (sum_ite_eq' (b := fun _ => Real.sqrt X) univ (⟨χ, hp⟩ : {ψ // ψ.IsPrimitive}))
    · simp [Sigma.mk.inj_iff, hs]
  rw [sum_congr rfl (fun s _ => hp' s), sum_congr rfl (fun s _ => he' s), sum_ite_eq', sum_ite_eq']
  simp [hone, hrmem, two_mul]

open Classical in
private theorem remainder_norm_sum {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    {β P X : ℝ} (hP : 0 ≤ P) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) :
    (∑ s ∈ Icc 1 ⌊P⌋₊, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive},
      remainder_norm_weight χ β P X s ψ.1) = mvWtilde β P X χ := by
  rw [← selected_remainder_sum731 χ hp (β := β) (X := X) hP hr hrP]
  simp_rw [finsum_eq_sum_of_fintype, selected_short_fourier731, remainder_norm_weight,
    exceptional_model, Sigma.mk.inj_iff]


open Classical in
private noncomputable def character_arc_pair (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ η in (-t)..t,
    characterArc731 q a f η * characterArc731 q a g η * eC (-(((a : ℝ) / q + η) * n))

private theorem character_arc_add (q a : ℕ) (f g : DirichletCharacter ℂ q → ℝ → ℂ) (η : ℝ) :
    characterArc731 q a (f + g) η = characterArc731 q a f η + characterArc731 q a g η := by
  classical
  simp only [characterArc731, Pi.add_apply, mul_add, sum_add_distrib]

private theorem character_arc_cont (q a : ℕ) (f : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) : Continuous (characterArc731 q a f) := by
  classical
  unfold characterArc731
  fun_prop

private theorem character_arc_pair_sub (q n : ℕ) (t : ℝ)
    (f g : DirichletCharacter ℂ q → ℝ → ℂ)
    (hf : ∀ ξ, Continuous (f ξ)) (hg : ∀ ξ, Continuous (g ξ)) :
    character_arc_pair q n t (f + g) (f + g) - character_arc_pair q n t f f =
      character_arc_pair q n t f g + character_arc_pair q n t g f + character_arc_pair q n t g g := by
  unfold character_arc_pair
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  let E (η : ℝ) := eC (-(((a : ℝ) / q + η) * n))
  let F := characterArc731 q a f
  let G := characterArc731 q a g
  have hF : Continuous F := character_arc_cont q a f hf
  have hG : Continuous G := character_arc_cont q a g hg
  have hE : Continuous E := by dsimp [E]; unfold eC; fun_prop
  simp_rw [character_arc_add]
  change (∫ η in (-t)..t, (F η + G η) * (F η + G η) * E η) -
      (∫ η in (-t)..t, F η * F η * E η) = _
  rw [intervalIntegral.integral_congr (fun η _ => show _ =
    (F η * F η * E η + F η * G η * E η + G η * F η * E η) + G η * G η * E η by ring)]
  have hi (u : ℝ → ℂ) (hu : Continuous u) : IntervalIntegrable u volume (-t) t :=
    hu.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  dsimp [E, F, G]
  abel

private theorem character_arc_prime_model {r q : ℕ} (χ : DirichletCharacter ℂ r) (β P X : ℝ)
    (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ) (ha : a.Coprime q) (η : ℝ) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let g := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    characterArc731 q a (f + g) η = Sp P X ((a : ℝ) / q + η) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  dsimp only
  have hf (ξ : DirichletCharacter ℂ q) :
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η +
        (Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η) =
          (if ξ = 1 then T P X η else 0) + Wchi P X ξ η := by
    rw [← principal_model_quotient]
    abel
  rw [rem66_expand_62 P X q hq hqP a ha η, finsum_eq_sum_of_fintype]
  simp_rw [characterArc731, Pi.add_apply, hf, mul_add, sum_add_distrib]
  have h0 : (∑ ξ : DirichletCharacter ℂ q,
      ξ (a : ZMod q) * rem66_cchi ξ⁻¹ 1 * (if ξ = 1 then T P X η else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * T P X η := by
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr ha), one_mul, rem66_tau_principal q hq]
  rw [h0]
  ring

open Classical in
private theorem remainder_arc_pointwise {r q : ℕ} (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive)
    (hχ : χ ^ 2 = 1) (hr : r ≠ 1) (β P X : ℝ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (n : ℕ) :
    let f := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let g := fun (ξ : DirichletCharacter ℂ q) (η : ℝ) =>
      Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let t := P / (q * X)
    rem66_arcSum P X q n - (mainWeight q n * arcIntegral P X q n +
      excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n) =
      character_arc_pair q n t f g + character_arc_pair q n t g f + character_arc_pair q n t g g := by
  intro f g t
  have hcF (ξ : DirichletCharacter ℂ q) : Continuous (f ξ) :=
    (continuous_principal_model P X _).add (continuous_exceptional_model χ β P X _ _)
  have hcG (ξ : DirichletCharacter ℂ q) : Continuous (g ξ) :=
    (rem66_wchi_cont P X ξ).sub (continuous_exceptional_model χ β P X _ _)
  have hmodel : character_arc_pair q n t f f = _ :=
    char_model_integral χ hp hχ hr β P X q n hq
  have hsum : character_arc_pair q n t (f + g) (f + g) = rem66_arcSum P X q n := by
    unfold character_arc_pair rem66_arcSum
    refine sum_congr rfl (fun a ha => ?_)
    refine intervalIntegral.integral_congr (fun η _ => ?_)
    rw [show characterArc731 q a (f + g) η = Sp P X ((a : ℝ) / q + η) from
      character_arc_prime_model χ β P X hq hqP a (mem_filter.mp ha).2 η, pow_two]
  rw [← hsum, ← hmodel]
  exact character_arc_pair_sub q n t f g hcF hcG


set_option maxHeartbeats 700000 in
/-- P0015 pages 361 to 364, display 6.8 with the exceptional polynomial.
Separate the two model polynomials, apply Cauchy Schwarz on each arc
and group the two remainder characters using Lemma 5.5. -/
theorem mv_64_tilde_remainder_proved731 (h55 : Lemma2MVSplit.rem66_lemma55_statement) :
    Lemma3MV617Integral.mv_64_tilde_remainder_statement := by
  classical
  obtain ⟨C, hC, hgroup⟩ := weighted_character_group_bound731 h55
  refine fun _ _ => ⟨4 * C, by positivity, ?_⟩
  intro θ hθ hθ₁
  let δ := θ / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1 / 100 := by dsimp [δ]; linarith
  have hθδ : 6 * δ = θ := by dsimp [δ]; ring
  obtain ⟨XA, hA⟩ := rem66_arc_decomp δ hδ hδ₁
  rw [hθδ] at hA
  refine ⟨(max XA 4) ^ θ, ?_⟩
  intro X hX hPX₀ r hr hrne hrP _ hrz χ β hp hχ _ _ hβ _ n hn _
  letI : NeZero r := hrz
  have hXB : max XA 4 ≤ X := by
    by_contra! h
    exact not_lt.mpr hPX₀ (Real.rpow_lt_rpow hX.le h hθ)
  have hXA := (le_max_left XA 4).trans hXB
  have hX4 := (le_max_right XA 4).trans hXB
  set P := X ^ θ
  have hP₁ : 1 ≤ P := Real.one_le_rpow (by linarith) hθ.le
  have hP : 0 ≤ P := zero_le_one.trans hP₁
  have hPX : 2 * P ≤ X := by
    have h := rem66_two_P_le δ X hδ hδ₁ hX4
    rwa [hθδ] at h
  set S := Icc 1 ⌊P⌋₊
  set W := mvWtilde β P X χ
  let ρ := (n : ℝ) / (n.totient : ℝ)
  let M := model_norm_weight χ X
  let H := remainder_norm_weight χ β P X
  have hM (s : ℕ) (ψ : DirichletCharacter ℂ s) : 0 ≤ M s ψ := by
    dsimp [M, model_norm_weight]
    split_ifs <;> positivity
  have hH (s : ℕ) (ψ : DirichletCharacter ℂ s) : 0 ≤ H s ψ := Real.sqrt_nonneg _
  have hMsum : (∑ s ∈ S, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive}, M s ψ.1) =
      2 * Real.sqrt X := model_norm_sum χ hp hP₁ hr hrP
  have hHsum : (∑ s ∈ S, ∑ ψ : {ψ : DirichletCharacter ℂ s // ψ.IsPrimitive}, H s ψ.1) = W :=
    remainder_norm_sum χ hp hP hr hrP
  let K (q : ℕ) (F G : (s : ℕ) → DirichletCharacter ℂ s → ℝ) :=
    ∑ ξ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ q,
      (‖rem66_cchi (ξ * ψ) (-(n : ℤ)) * rem66_cchi ξ⁻¹ 1 * rem66_cchi ψ⁻¹ 1‖ /
      (q.totient : ℝ) ^ 2) * F ξ.conductor ξ.primitiveCharacter * G ψ.conductor ψ.primitiveCharacter
  let A (q : ℕ) := mainWeight q n * arcIntegral P X q n +
    excWeight χ q n * arcTt β P X q n + 2 * crossWeight χ q n * arcTTt β P X q n
  have hterm (q : ℕ) (hq : q ∈ S) : ‖rem66_arcSum P X q n - A q‖ ≤ K q M H + K q H M + K q H H := by
    have hq1 := (mem_Icc.mp hq).1
    have hqP := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hP)
    set t := P / (q * X)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let f (ξ : DirichletCharacter ℂ q) (η : ℝ) :=
      principal_model P X ξ.conductor η + exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    let g (ξ : DirichletCharacter ℂ q) (η : ℝ) :=
      Wchi P X ξ η - exceptional_model χ β P X ξ.conductor ξ.primitiveCharacter η
    have hf (ξ : DirichletCharacter ℂ q) : Continuous (f ξ) :=
      (continuous_principal_model P X _).add (continuous_exceptional_model χ β P X _ _)
    have hg (ξ : DirichletCharacter ℂ q) : Continuous (g ξ) :=
      (rem66_wchi_cont P X ξ).sub (continuous_exceptional_model χ β P X _ _)
    have hF (ξ : DirichletCharacter ℂ q) := model_norm_le χ hrne hβ.le hP hX hPX q hq1
      ξ.conductor ξ.primitiveCharacter
    have hG (ξ : DirichletCharacter ℂ q) := remainder_norm_le χ (β := β) hP hX hq1 hqP ξ
    have heq : rem66_arcSum P X q n - A q =
        character_arc_pair q n t f g + character_arc_pair q n t g f + character_arc_pair q n t g g :=
      remainder_arc_pointwise χ hp hχ hrne β P X hq1 hqP n
    rw [heq]
    exact norm_add₃_le.trans (add_le_add (add_le_add
      (norm_character_arc_integral731 q n ht f g hf hg _ _ hF hG)
      (norm_character_arc_integral731 q n ht g f hg hf _ _ hG hF))
      (norm_character_arc_integral731 q n ht g g hg hg _ _ hG hG))
  have h1 := hgroup ⌊P⌋₊ n hn M H hM hH
  have h2 := hgroup ⌊P⌋₊ n hn H M hH hM
  have h3 := hgroup ⌊P⌋₊ n hn H H hH hH
  rw [hMsum, hHsum] at h1 h2
  rw [hHsum] at h3
  change ‖R1 P X (n : ℤ) - ∑ q ∈ S, A q‖ ≤ 4 * C * ρ * (W * Real.sqrt X + W ^ 2)
  rw [hA X hXA n, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, sum_add_distrib]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have h := mul_nonneg (mul_nonneg hC.le hρ) (sq_nonneg W)
  nlinarith only [h]

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
