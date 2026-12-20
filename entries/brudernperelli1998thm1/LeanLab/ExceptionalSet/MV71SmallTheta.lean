module

public import LeanLab.ExceptionalSet.SPLIT_leaf_prime_product_mv_short731
public import LeanLab.ExceptionalSet.SPLIT_leaf_absent_gallagher
public import LeanLab.ExceptionalSet.Wire1122Lemma55
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Gallagher42Core

/-!
# Small theta twin of Montgomery and Vaughan display (7.1 tilde)

Burst fable-20261129, session S2, unit mv71_small, track T1.

Source P0015, Montgomery and Vaughan 1975, page 366 display (7.1 tilde), page 357 Lemma 4.3,
page 361 for `T̃(η)`.

The open leaf `Lemma3MVSplit.mv_71_tilde` asks for every `a > 0` and every `θ < 6/100`. The paper
proves the display only for small `θ`. This file proves the small `θ` twin, for EVERY `a > 0`,
CONDITIONAL ON the one open leaf `PrimeProduct731.leaf_prime_product_mv_short_sums731`, the
exceptional case of P0015 Lemma 4.3, taken as the hypothesis `hShort`.

Proof.
* `a ≤ b₀`, or the zero inside the `b₀` strip: `prime_product_mv_density_of_short731`.
* `a > b₀` and the zero outside the `b₀` strip: then no real zero lies in the `b₀` strip at all,
  so the no exception bound (7.1) of P0015 holds for `mvW`, proved in the lab from
  `absent_gallagher_43`. The exceptional summand differs from the plain one by `T̃`, whose `L²`
  norm over the unit period is, by Parseval, at most `X^{1/2} exp(-b₀/(2θ))` up to a constant,
  because `(1 - β) log X > b₀/θ`. Since `(1 - β) log P > b₀` the factor `(1 - β) log P` of
  (7.1 tilde) costs only a constant.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.MV71SmallTheta

open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC)
open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (NoExceptionalReal)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Wchi Wnorm mvW rem66_wchi_cont mv_71_of_walls)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde WnormTilde mvWtilde)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MV (gall42_continuous_eC gall42_parseval)

/-- P0082 page 358 display 9, used on P0015 page 366. If the selected zero datum holds for the
strip constant `a` with exceptional modulus `r ≠ 1`, and `β` is a zero of the primitive `χ` mod
`r` in the `a` strip, then for `b ≤ a`: either `β` lies in the `b` strip and the datum holds for
`b`, or `β` lies outside and there is no real zero in the `b` strip. -/
theorem selected_restrict {a b P : ℝ} {r : ℕ} (hb : b ≤ a) (hlog : 0 < Real.log P)
    (hsel : SelectedRealZero a P r) (hr1 : r ≠ 1) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P)
    [hrz : NeZero r] (χ : DirichletCharacter ℂ r) (β : ℝ) (hp : χ.IsPrimitive)
    (hβa : 1 - a / Real.log P ≤ β) (hβ1 : β < 1) (hz : χ.LFunction β = 0) :
    (1 - b / Real.log P ≤ β → SelectedRealZero b P r) ∧
    (β < 1 - b / Real.log P → NoExceptionalReal b P) := by
  have hmono : 1 - a / Real.log P ≤ 1 - b / Real.log P := by
    have := div_le_div_of_nonneg_right hb hlog.le
    linarith
  rcases hsel with ⟨h1, _⟩ | ⟨hrz', χ', β', hp', hsq', hne', hβ0', hβa', hβ1', hz', huniq⟩
  · exact absurd h1 hr1
  · obtain ⟨-, -, hββ⟩ := huniq r hrz χ hr hrP hp β hβa hβ1 hz
    subst hββ
    constructor
    · intro hβb
      exact Or.inr ⟨hrz', χ', β, hp', hsq', hne', hβ0', hβb, hβ1', hz',
        fun q hq ψ hq1 hqP hψ σ hσ hσ1 hσz =>
          huniq q hq ψ hq1 hqP hψ σ (hmono.trans hσ) hσ1 hσz⟩
    · intro hβb q hq ψ hq1 hqP hψ σ hσ hσ1 hσz
      obtain ⟨-, -, hσβ⟩ := huniq q hq ψ hq1 hqP hψ σ (hmono.trans hσ) hσ1 hσz
      linarith

/-- P0015 display (6.9), page 362: one summand `W(χ)` of a primitive `χ` of modulus `r ≤ P` is
at most the whole sum `W`. -/
theorem wnorm_le_mvW {r : ℕ} [NeZero r] (P X : ℝ) (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hr : 1 ≤ r) (hrP : (r : ℝ) ≤ P) : Wnorm P X χ ≤ mvW P X := by
  have hnn : ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), 0 ≤ Wnorm P X ψ := fun q ψ =>
    Real.sqrt_nonneg _
  have hmem : r ∈ Icc 1 ⌊P⌋₊ := mem_Icc.mpr ⟨hr, Nat.le_floor hrP⟩
  have h1 : Wnorm P X χ ≤
      ∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wnorm P X ψ.1 := by
    let g : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive} → ℝ := fun ψ => Wnorm P X ψ.1
    have hfin : Function.HasFiniteSupport g := Set.toFinite _
    have hg : ∀ j, 0 ≤ g j := fun ψ => hnn r ψ.1
    exact single_le_finsum (⟨χ, hp⟩ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}) hfin hg
  have h2 : (∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wnorm P X ψ.1) ≤
      ∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, Wnorm P X ψ.1 :=
    single_le_sum
      (f := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, Wnorm P X ψ.1)
      (fun q _ => finsum_nonneg fun ψ => hnn q ψ.1) hmem
  rw [mvW]
  exact h1.trans h2

/-- P0015 page 361, `T̃(η) = -Σ_{P<n≤X} n^{β̃-1} e(nη)`: its mean square over an arc inside the
unit period is, by Parseval, at most `Σ_{P<n≤X} n^{2β̃-2}`, and splitting the sum at `Y` gives
the bound `Y + X Y^{2β̃-2}`. -/
theorem ttilde_sq_integral_le {β P X A Y : ℝ} (hβ1 : β ≤ 1) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 2)
    (hY : 0 < Y) (hX : 0 ≤ X) :
    ∫ η in (-A)..A, ‖Ttilde β P X η‖ ^ 2 ≤ Y + X * (Y ^ (β - 1)) ^ 2 := by
  have hcont : Continuous (fun η : ℝ => ‖Ttilde β P X η‖ ^ 2) := by
    unfold Ttilde
    have := gall42_continuous_eC
    fun_prop
  have h1 : ∫ η in (-A)..A, ‖Ttilde β P X η‖ ^ 2 ≤
      ∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖Ttilde β P X η‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hA
      (Filter.Eventually.of_forall fun η => by positivity) (hcont.intervalIntegrable _ _)
  have h2 : ∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖Ttilde β P X η‖ ^ 2 =
      ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ‖(((n : ℝ) ^ (β - 1) : ℝ) : ℂ)‖ ^ 2 := by
    have := gall42_parseval (Ioc ⌊P⌋₊ ⌊X⌋₊) (fun n => (((n : ℝ) ^ (β - 1) : ℝ) : ℂ))
    simpa only [Ttilde, norm_neg] using this
  rw [h2] at h1
  refine h1.trans ?_
  have hterm : ∀ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ‖(((n : ℝ) ^ (β - 1) : ℝ) : ℂ)‖ ^ 2 ≤
      (if (n : ℝ) ≤ Y then (1 : ℝ) else 0) + (Y ^ (β - 1)) ^ 2 := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hpos : 0 ≤ (n : ℝ) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
    rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    split_ifs with h
    · have h3 : (n : ℝ) ^ (β - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
      nlinarith [sq_nonneg (Y ^ (β - 1))]
    · have h3 : (n : ℝ) ^ (β - 1) ≤ Y ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hY (by linarith) (by linarith)
      have h4 : ((n : ℝ) ^ (β - 1)) ^ 2 ≤ (Y ^ (β - 1)) ^ 2 := pow_le_pow_left₀ hpos h3 2
      linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hc1 : (∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (if (n : ℝ) ≤ Y then (1 : ℝ) else 0)) ≤ Y := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ Y) ⊆ Ioc 0 ⌊Y⌋₊ := by
      intro n hn
      rw [mem_filter] at hn
      exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn.1).1; omega, Nat.le_floor hn.2⟩
    calc (((Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ Y)).card : ℝ)
        ≤ ((Ioc 0 ⌊Y⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = (⌊Y⌋₊ : ℝ) := by simp
      _ ≤ Y := Nat.floor_le hY.le
  have hc2 : ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) ≤ X := by
    have h5 : (Ioc ⌊P⌋₊ ⌊X⌋₊).card ≤ ⌊X⌋₊ := by simp
    exact (by exact_mod_cast h5 : ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
      (Nat.floor_le hX)
  nlinarith [sq_nonneg (Y ^ (β - 1))]

/-- P0015 page 361: the exceptional `W(χ̃,η) = S(χ̃,η) - T̃(η)`, so its `L²` norm over the arc,
the lab's `WnormTilde`, is at most twice the plain `W(χ̃)` plus twice any bound `K` for the `L²`
norm of `T̃` over the arc. -/
theorem wnormTilde_le {r : ℕ} (β P X : ℝ) (χ : DirichletCharacter ℂ r) {A K : ℝ}
    (hA : A = P / (r * X)) (hA0 : 0 ≤ A) (hK0 : 0 ≤ K)
    (hT : ∫ η in (-A)..A, ‖Ttilde β P X η‖ ^ 2 ≤ K ^ 2) :
    WnormTilde β P X χ ≤ 2 * Wnorm P X χ + 2 * K := by
  unfold WnormTilde Wnorm
  rw [← hA]
  have hIw0 : 0 ≤ ∫ η in (-A)..A, ‖Wchi P X χ η‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun η _ => by positivity)
  have hcW := rem66_wchi_cont P X χ
  have hcT : Continuous (fun η => Ttilde β P X η) := by
    unfold Ttilde
    have := gall42_continuous_eC
    fun_prop
  have hle : ∫ η in (-A)..A, ‖Wchi P X χ η - Ttilde β P X η‖ ^ 2 ≤
      2 * (∫ η in (-A)..A, ‖Wchi P X χ η‖ ^ 2) + 2 * K ^ 2 := by
    calc ∫ η in (-A)..A, ‖Wchi P X χ η - Ttilde β P X η‖ ^ 2
        ≤ ∫ η in (-A)..A, (2 * ‖Wchi P X χ η‖ ^ 2 + 2 * ‖Ttilde β P X η‖ ^ 2) := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          intro η _
          have h1 := norm_sub_le (Wchi P X χ η) (Ttilde β P X η)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖Wchi P X χ η‖ - ‖Ttilde β P X η‖)]
      _ = 2 * (∫ η in (-A)..A, ‖Wchi P X χ η‖ ^ 2) +
          2 * ∫ η in (-A)..A, ‖Ttilde β P X η‖ ^ 2 := by
          rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul] <;>
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      _ ≤ _ := by linarith
  have hs := Real.sq_sqrt hIw0
  have hs0 := Real.sqrt_nonneg (∫ η in (-A)..A, ‖Wchi P X χ η‖ ^ 2)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, hle.trans ?_⟩
  nlinarith [mul_nonneg hs0 hK0]

/-- P0015 page 366 display (7.1 tilde), for a strip constant `b` up to the constant `b₀` of
Lemma 4.1, in the `θ` form of `Lemma3MVSplit.mv_71_tilde`, without the hypothesis `0 < β`.
CONDITIONAL ON `hShort`, the exceptional case of P0015 Lemma 4.3 pages 357 and 358. -/
theorem mv71_near
    (hShort : PrimeProduct731.leaf_prime_product_mv_short_sums731_statement) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ B c θ₀ : ℝ, 0 < B ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero b (X ^ θ) r →
      ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - b / Real.log (X ^ θ) ≤ β → β < 1 →
        χ.LFunction β = 0 →
          |mvWtilde β (X ^ θ) X χ| ≤
            B * Real.sqrt X * (1 - β) * Real.exp (-(c / θ)) * Real.log (X ^ θ) := by
  obtain ⟨b₀, hb₀, h⟩ := PrimeProduct731.prime_product_mv_density_of_short731 hShort
  refine ⟨b₀, hb₀, fun b hb hbb => ?_⟩
  obtain ⟨B, c, δ₀, hB, hc, hδ₀, h⟩ := h b hb hbb
  refine ⟨B, c, min (6 * δ₀) (6 / 100), hB, hc, lt_min (by positivity) (by norm_num),
    min_le_right _ _, fun θ hθ hθ₀ => ?_⟩
  have hθδ : θ / 6 < δ₀ := by
    have := hθ₀.trans_le (min_le_left _ _)
    linarith
  obtain ⟨X₀, h⟩ := h (θ / 6) (by positivity) hθδ
  have h6 : 6 * (θ / 6) = θ := by ring
  rw [h6] at h
  refine ⟨max ((max X₀ 2) ^ θ) (Real.exp (b + 1)), ?_⟩
  intro X hX hP r hr hr1 hrP hsel hrz χ β hp hsq hne hβ hβ1 hz
  obtain ⟨hP1, hP2⟩ := max_le_iff.mp hP
  have hm0 : (0 : ℝ) ≤ max X₀ 2 := le_trans (by norm_num) (le_max_right _ _)
  have hXX : max X₀ 2 ≤ X := (Real.rpow_le_rpow_iff hm0 hX.le hθ).mp hP1
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hXX
  have hPpos : 0 < X ^ θ := Real.rpow_pos_of_pos hX θ
  have hlog : b + 1 ≤ Real.log (X ^ θ) := (Real.le_log_iff_exp_le hPpos).mpr hP2
  have hβ0 : 0 < β := by
    have : b / Real.log (X ^ θ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hfin := h X ((le_max_left _ _).trans hXX) (by linarith) r hr hr1 hrP hsel hrz χ β hp hsq
    hne hβ0 hβ hβ1 hz
  calc |mvWtilde β (X ^ θ) X χ|
      ≤ B * Real.sqrt X * (((1 - β) * Real.log (X ^ θ)) * Real.exp (-(c / θ))) := hfin
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- P0015 page 366 display (7.1 tilde), the small `θ` twin of the open leaf
`Lemma3MVSplit.mv_71_tilde`: for EVERY strip constant `a > 0` there are `B`, `c₆` and a
threshold `θ₀ ≤ 6/100` such that for `0 < θ < θ₀` and `P = X^θ` large, if the exceptional
character `χ̃` of modulus `r̃ ≤ P` occurs with zero `β̃`, then
`W ≪ X^{1/2} (1 - β̃) exp(-c₆ / θ) log P`.
CONDITIONAL ON `hShort`, the exceptional case of P0015 Lemma 4.3 pages 357 and 358, the open
leaf `PrimeProduct731.leaf_prime_product_mv_short_sums731`. The only change from `mv_71_tilde`
is the range of `θ`: `θ < θ₀` in place of `θ < 6/100`. -/
theorem mv_71_tilde_small
    (hShort : PrimeProduct731.leaf_prime_product_mv_short_sums731_statement) :
    ∀ a : ℝ, 0 < a → ∃ B c₆ θ₀ : ℝ, 0 < B ∧ 0 < c₆ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        |mvWtilde β (X ^ θ) X χ| ≤
          B * Real.sqrt X * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨b₀, hb₀, hnear⟩ := mv71_near hShort
  by_cases hab : a ≤ b₀
  · exact hnear a ha hab
  rw [not_le] at hab
  obtain ⟨B₁, c₁, θ₁, hB₁, hc₁, hθ₁, hθ₁6, hN⟩ := hnear b₀ hb₀ le_rfl
  obtain ⟨c₂, B₂, δ₂, hc₂, hB₂, hδ₂, hF⟩ :=
    mv_71_of_walls AbsentSelected732.absent_gallagher_43 b₀ hb₀
  have hc : 0 < min c₁ (min c₂ (b₀ / 2)) := lt_min hc₁ (lt_min hc₂ (by positivity))
  refine ⟨B₁ + (3 * B₂ + 4) / b₀, min c₁ (min c₂ (b₀ / 2)), min θ₁ (6 * δ₂), by positivity, hc,
    lt_min hθ₁ (by positivity), (min_le_left _ _).trans hθ₁6, fun θ hθ hθ₀ => ?_⟩
  obtain ⟨P₁, hN⟩ := hN θ hθ (hθ₀.trans_le (min_le_left _ _))
  have hθδ : θ / 6 < δ₂ := by
    have := hθ₀.trans_le (min_le_right _ _)
    linarith
  obtain ⟨X₂, hF⟩ := hF (θ / 6) (by positivity) hθδ
  have h6 : 6 * (θ / 6) = θ := by ring
  rw [h6] at hF
  have hθ1 : θ ≤ 1 := by
    have := hθ₀.trans_le ((min_le_left _ _).trans hθ₁6)
    linarith
  refine ⟨max P₁ (max ((max X₂ 2) ^ θ) (Real.exp (2 * a + 1))), ?_⟩
  intro X hX hP r hr hr1 hrP hsel hrz χ β hp hsq hne hβ hβ1 hz
  obtain ⟨hP1, hP'⟩ := max_le_iff.mp hP
  obtain ⟨hP2, hP3⟩ := max_le_iff.mp hP'
  have hm0 : (0 : ℝ) ≤ max X₂ 2 := le_trans (by norm_num) (le_max_right _ _)
  have hXX : max X₂ 2 ≤ X := (Real.rpow_le_rpow_iff hm0 hX.le hθ).mp hP2
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hXX
  have hPpos : 0 < X ^ θ := Real.rpow_pos_of_pos hX θ
  have hlogP : 2 * a + 1 ≤ Real.log (X ^ θ) := (Real.le_log_iff_exp_le hPpos).mpr hP3
  have hlogpos : 0 < Real.log (X ^ θ) := by linarith
  have hLP : Real.log (X ^ θ) = θ * Real.log X := Real.log_rpow hX θ
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨hnearcase, hfarcase⟩ :=
    selected_restrict hab.le hlogpos hsel hr1 hr hrP χ β hp hβ hβ1 hz
  have hD : 0 < (3 * B₂ + 4) / b₀ := by positivity
  have hcθ : ∀ c' : ℝ, min c₁ (min c₂ (b₀ / 2)) ≤ c' →
      Real.exp (-(c' / θ)) ≤ Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ)) := by
    intro c' hc'
    apply Real.exp_le_exp.mpr
    have := div_le_div_of_nonneg_right hc' hθ.le
    linarith
  by_cases hcase : 1 - b₀ / Real.log (X ^ θ) ≤ β
  · have h := hN X hX hP1 r hr hr1 hrP (hnearcase hcase) hrz χ β hp hsq hne hcase hβ1 hz
    refine h.trans ?_
    have hfac : 0 ≤ Real.sqrt X * (1 - β) * Real.log (X ^ θ) := by positivity
    calc B₁ * Real.sqrt X * (1 - β) * Real.exp (-(c₁ / θ)) * Real.log (X ^ θ)
        = B₁ * Real.exp (-(c₁ / θ)) * (Real.sqrt X * (1 - β) * Real.log (X ^ θ)) := by ring
      _ ≤ (B₁ + (3 * B₂ + 4) / b₀) * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ)) *
            (Real.sqrt X * (1 - β) * Real.log (X ^ θ)) := by
          apply mul_le_mul_of_nonneg_right _ hfac
          exact mul_le_mul (by linarith) (hcθ c₁ (min_le_left _ _)) (Real.exp_pos _).le
            (by positivity)
      _ = _ := by ring
  · rw [not_le] at hcase
    have hno : NoExceptionalReal b₀ (X ^ θ) := hfarcase hcase
    have hmvW := hF X ((le_max_left _ _).trans hXX) hno
    have hexpo : c₂ * Real.log X / Real.log (X ^ θ) = c₂ / θ := by
      rw [hLP]
      field_simp
    rw [hexpo] at hmvW
    -- `(1 - β) log P > b₀`
    have hu : b₀ < (1 - β) * Real.log (X ^ θ) := by
      have : b₀ / Real.log (X ^ θ) < 1 - β := by linarith
      rwa [div_lt_iff₀ hlogpos] at this
    have hq : b₀ / θ < (1 - β) * Real.log X := by
      rw [div_lt_iff₀ hθ]
      rw [hLP] at hu
      linarith
    -- the arc
    have hr2 : (2 : ℝ) ≤ r := by
      have : 2 ≤ r := by omega
      exact_mod_cast this
    have hPX : X ^ θ ≤ X := by
      calc X ^ θ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
        _ = X := Real.rpow_one X
    have hrX : 0 < (r : ℝ) * X := by positivity
    have hA0 : 0 ≤ X ^ θ / (r * X) := by positivity
    have hA : X ^ θ / (r * X) ≤ 1 / 2 := by
      rw [div_le_iff₀ hrX]
      linarith [mul_nonneg (sub_nonneg.mpr hr2) hX.le]
    have hT := ttilde_sq_integral_le (β := β) (P := X ^ θ) (X := X) hβ1.le hA0 hA hs hX.le
    -- `E = exp(-b₀/(2θ))`
    have hsexp : Real.sqrt X = Real.exp (Real.log X / 2) := by
      rw [← Real.log_sqrt hX.le, Real.exp_log hs]
    have hy : Real.sqrt X ^ (β - 1) ≤ Real.exp (-(b₀ / 2 / θ)) := by
      rw [Real.rpow_def_of_pos hs, Real.log_sqrt hX.le]
      apply Real.exp_le_exp.mpr
      have : b₀ / 2 / θ = b₀ / θ / 2 := by ring
      rw [this]
      linarith
    have hy0 : 0 ≤ Real.sqrt X ^ (β - 1) := Real.rpow_nonneg hs.le _
    have hE0 : 0 < Real.exp (-(b₀ / 2 / θ)) := Real.exp_pos _
    have hsE : 1 ≤ Real.sqrt X * (Real.exp (-(b₀ / 2 / θ)) * Real.exp (-(b₀ / 2 / θ))) := by
      rw [hsexp, ← Real.exp_add, ← Real.exp_add]
      apply Real.one_le_exp
      have h7 : b₀ / θ ≤ Real.log X / 2 := by
        rw [div_le_iff₀ hθ]
        rw [hLP] at hlogP
        linarith
      have h8 : b₀ / 2 / θ = b₀ / θ / 2 := by ring
      rw [h8]
      linarith
    have hXs : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
    have hT2 : ∫ η in (-(X ^ θ / (r * X)))..(X ^ θ / (r * X)), ‖Ttilde β (X ^ θ) X η‖ ^ 2 ≤
        (2 * Real.sqrt X * Real.exp (-(b₀ / 2 / θ))) ^ 2 := by
      refine hT.trans ?_
      have h9 : (Real.sqrt X ^ (β - 1)) ^ 2 ≤ Real.exp (-(b₀ / 2 / θ)) ^ 2 :=
        pow_le_pow_left₀ hy0 hy 2
      have h10 : Real.sqrt X ≤ X * Real.exp (-(b₀ / 2 / θ)) ^ 2 := by
        calc Real.sqrt X = Real.sqrt X * 1 := (mul_one _).symm
          _ ≤ Real.sqrt X *
              (Real.sqrt X * (Real.exp (-(b₀ / 2 / θ)) * Real.exp (-(b₀ / 2 / θ)))) :=
            mul_le_mul_of_nonneg_left hsE hs.le
          _ = (Real.sqrt X * Real.sqrt X) * Real.exp (-(b₀ / 2 / θ)) ^ 2 := by ring
          _ = _ := by rw [hXs]
      have h11 : X * (Real.sqrt X ^ (β - 1)) ^ 2 ≤ X * Real.exp (-(b₀ / 2 / θ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h9 hX.le
      calc Real.sqrt X + X * (Real.sqrt X ^ (β - 1)) ^ 2
          ≤ 2 * (X * Real.exp (-(b₀ / 2 / θ)) ^ 2) := by linarith
        _ = 2 * ((Real.sqrt X * Real.sqrt X) * Real.exp (-(b₀ / 2 / θ)) ^ 2) := by rw [hXs]
        _ ≤ (2 * Real.sqrt X * Real.exp (-(b₀ / 2 / θ))) ^ 2 := by
            have h14 : (2 * Real.sqrt X * Real.exp (-(b₀ / 2 / θ))) ^ 2 =
                4 * ((Real.sqrt X * Real.sqrt X) * Real.exp (-(b₀ / 2 / θ)) ^ 2) := by ring
            have h15 := mul_pos (mul_pos hs hs) (pow_pos hE0 2)
            linarith
    have hWT := wnormTilde_le β (X ^ θ) X χ (A := X ^ θ / (r * X)) rfl hA0
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt X * Real.exp (-(b₀ / 2 / θ))) hT2
    have hWn := wnorm_le_mvW (X ^ θ) X χ hp hr hrP
    have hWn0 : 0 ≤ Wnorm (X ^ θ) X χ := Real.sqrt_nonneg _
    have hWT0 : 0 ≤ WnormTilde β (X ^ θ) X χ := Real.sqrt_nonneg _
    have hdef : mvWtilde β (X ^ θ) X χ =
        mvW (X ^ θ) X - Wnorm (X ^ θ) X χ + WnormTilde β (X ^ θ) X χ := rfl
    rw [abs_of_nonneg (by rw [hdef]; linarith)]
    -- collect
    have he₂ := hcθ c₂ ((min_le_right _ _).trans (min_le_left _ _))
    have heE := hcθ (b₀ / 2) ((min_le_right _ _).trans (min_le_right _ _))
    have hstep : mvWtilde β (X ^ θ) X χ ≤
        (3 * B₂ + 4) * (Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ))) := by
      have h12 : B₂ * Real.sqrt X * Real.exp (-(c₂ / θ)) ≤
          B₂ * Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ)) :=
        mul_le_mul_of_nonneg_left he₂ (by positivity)
      have h13 : Real.sqrt X * Real.exp (-(b₀ / 2 / θ)) ≤
          Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ)) :=
        mul_le_mul_of_nonneg_left heE hs.le
      rw [hdef]
      linarith
    refine hstep.trans ?_
    have hse : 0 ≤ Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ)) := by positivity
    have hDb : (3 * B₂ + 4) / b₀ * b₀ = 3 * B₂ + 4 := div_mul_cancel₀ _ hb₀.ne'
    calc (3 * B₂ + 4) * (Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ)))
        = (3 * B₂ + 4) / b₀ * b₀ *
            (Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ))) := by rw [hDb]
      _ ≤ (B₁ + (3 * B₂ + 4) / b₀) * ((1 - β) * Real.log (X ^ θ)) *
            (Real.sqrt X * Real.exp (-(min c₁ (min c₂ (b₀ / 2)) / θ))) := by
          apply mul_le_mul_of_nonneg_right _ hse
          exact mul_le_mul (by linarith) hu.le hb₀.le (by positivity)
      _ = _ := by ring

end LeanLab.ExceptionalSet.MV71SmallTheta
