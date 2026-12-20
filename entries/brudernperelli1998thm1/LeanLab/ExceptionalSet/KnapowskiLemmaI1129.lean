module

public import LeanLab.ExceptionalSet.KnapowskiTuran1129

/-!
Knapowski 1962 page 170, lemma (i), displays (2.3) and (2.4), PROVED as
`knapowski_lemma_i1129`, of type `type_of% @leaf_knapowski_lemma_i_1129`.

Source: S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178, page 170.

The printed proof is followed: starting from `ρ₀`, if the rectangle
`β + 1/(α L) ≤ σ ≤ 2`, `|t - γ| ≤ e^(4α)` holds a zero, move to it. Each move
raises the real part by at least `1/(α L)` and moves the ordinate by at most
`e^(4α)`; zeros of `f` have real part below 1, by Mathlib's
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`, so after fewer than
`(1 - β₀) α L + 1` moves the iteration stops, with total ordinate shift at
most `(1 - β₀) α L e^(4α) ≤ e^(5α) (1 - β₀) L`, using `α ≤ e^α`. Finiteness of
zeros is not needed in this form: the induction is on the number of moves.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129

open Real DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

/-- Knapowski 1962 page 170: zeros of `f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with
`χ ≠ 1` and `β₁ < 1` have real part below 1. PROVED from Mathlib.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ : χ ≠ 1) (s : ℂ)
    (hf : χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0) :
    s.re < 1 := by
  by_contra h
  push_neg at h
  have h1 : χ.LFunction s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
  have hre : 1 ≤ (s + ((1 - β₁ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hne1 : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  have h2 := LFunction_ne_zero_of_one_le_re (χ * χ₁) (.inr hne1) hre
  exact mul_ne_zero h1 h2 hf

/-- Knapowski 1962 page 170, lemma (i), displays (2.3) and (2.4), by the
printed iteration over rectangles. PROVED, of the exact type of the LEAF
`KnapowskiTuran1129.leaf_knapowski_lemma_i_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_lemma_i1129 : leaf_knapowski_lemma_i_1129_statement := by
  intro α hα m _ χ₁ χ β₁ hβ1 hχ₁ _hquad _hz hχ ρ₀ _hre hne hf
  set L := Real.log (m * (1 + |ρ₀.im|)) with hLdef
  set f : ℂ → ℂ := fun s =>
    χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) with hfdef
  have hm2 : (2 : ℝ) ≤ m := by
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hχ₁ (DirichletCharacter.level_one χ₁)
    have : 2 ≤ m := by
      have := NeZero.ne m
      omega
    exact_mod_cast this
  have hLpos : 0 < L := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ 1 + |ρ₀.im| := by linarith [abs_nonneg ρ₀.im]
    nlinarith
  have hαpos : 0 < α := by linarith
  set δ := 1 / (α * L) with hδdef
  have hδpos : 0 < δ := by positivity
  set E := Real.exp (4 * α) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hβ0 : ρ₀.re < 1 := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ₀ hf
  set X := (1 - ρ₀.re) * α * L with hXdef
  have hXnn : 0 ≤ X := by
    have : 0 < 1 - ρ₀.re := by linarith
    positivity
  have hαE : α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have h5 : Real.exp (5 * α) = Real.exp α * E := by
    rw [hEdef, ← Real.exp_add]; ring_nf
  by_contra H
  push_neg at H
  have step : ∀ n : ℕ, (n : ℝ) < X + 1 → ∃ ρ : ℂ, ρ ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re + n * δ ≤ ρ.re ∧ |ρ.im - ρ₀.im| ≤ n * E := by
    intro n
    induction n with
    | zero => intro _; exact ⟨ρ₀, hne, hf, by simp, by simp⟩
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨ρ, hρne, hρf, hρre, hρim⟩ := ih (by linarith)
      have hnX : (n : ℝ) < X := by linarith
      have hshift : |ρ.im - ρ₀.im| ≤
          Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) := by
        refine hρim.trans ?_
        rw [h5, ← hLdef]
        have : (n : ℝ) * E ≤ X * E := by nlinarith
        refine this.trans ?_
        rw [hXdef]
        have h1 : 0 ≤ (1 - ρ₀.re) * L := by
          have : 0 < 1 - ρ₀.re := by linarith
          positivity
        have : (1 - ρ₀.re) * α * L * E = α * E * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        have : Real.exp α * E * ((1 - ρ₀.re) * L) =
            (Real.exp α * E) * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_right hαE hEpos.le
      have hn0 : (0 : ℝ) ≤ n * δ := by positivity
      obtain ⟨s, hs1, _hs2, hs3, hs4, hs5⟩ :=
        H ρ hρne hρf (by linarith) hshift
      refine ⟨s, hs4, hs5, ?_, ?_⟩
      · have h' : ρ.re + δ ≤ s.re := hs1
        have : ρ₀.re + ((n : ℝ) + 1) * δ = ρ₀.re + n * δ + δ := by ring
        push_cast
        linarith
      · have h' : |s.im - ρ.im| ≤ E := hs3
        have := abs_sub_le s.im ρ.im ρ₀.im
        have : ((n : ℝ) + 1) * E = n * E + E := by ring
        push_cast
        linarith
  obtain ⟨ρ, _, hρf, hρre, _⟩ := step ⌈X⌉₊ (Nat.ceil_lt_add_one hXnn)
  have hc : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hXδ : X * δ = 1 - ρ₀.re := by
    rw [hXdef, hδdef]; field_simp
  have : 1 ≤ ρ.re := by
    have : X * δ ≤ (⌈X⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right hc hδpos.le
    linarith
  have := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ hρf
  linarith

end LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129
