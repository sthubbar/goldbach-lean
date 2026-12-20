module

public import LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
public import LeanLab.ExceptionalSet.UpJ200.Lemma3MVItildeEval
public import LeanLab.ExceptionalSet.GammaTail465
public import LeanLab.ExceptionalSet.Lu2010GaussBound
public import LeanLab.ExceptionalSet.SPLIT_near_zero_tail_integral728
public import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise

/-!
# Re split of the LEAF `mv_617_tilde_integral` of `Lemma3MV617Split`

Burst burst-20261122, unit mv617, step mv617tilde_split-integral, run by a Claude cloud session.

Source P0015, Montgomery and Vaughan 1975, read from the page images of `papers/P0015.pdf`,
journal pages 361 to 365. The parent leaf is display (6.1̃7) with `Ĩ(n)` the integral of page 364.
The split follows MV's order of work in the exceptional case.

* DEFINITIONS, each a display of P0015: `tauInd`, the Gauss sum `τ(χ̃χ₀)` of the character mod `q`
  induced by `χ̃`, page 361 and (6.2̃); `ramanujanInd`, the twisted sum `c_{χ̃χ₀}(-n)` of (6.4̃);
  `excWeight` and `crossWeight`, the coefficients of the first two terms of (6.4̃); `arcTt` and
  `arcTTt`, the arc integrals of (6.4̃); `ItildeInt` and `Jtilde`, the integrals `Ĩ(n)`, `J̃(n)` of
  page 364.
* LEAF `mv_64_tilde_remainder`, HARD: (6.1) to (6.9) with (6.2̃), (6.4̃), (6.6̃), (6.7̃): `R₁(n)`
  is the sum over `q ≤ P` of the three main arc terms, up to `n φ(n)⁻¹ (X^{1/2} W + W²)`.
* LEAF `mv_610_tilde_sq` and `mv_610_tilde_cross`, MEDIUM: (6.1̃0), the arc integrals of `T̃²` and
  `T T̃` are `Ĩ(n) + O(qQ)` and `J̃(n) + O(qQ)`.
* PROVED `mv_618_tilde`, formerly LEAF EASY: (6.18), `|Ĩ(n)| ≤ X`, `|J̃(n)| ≤ X`, by orthogonality.
* LEAF `mv_619_weights`, MEDIUM: the termwise bound behind (6.19) and the display after it,
  `|τ(χ̃χ₀)² φ(q)⁻² c_q(-n)| + |μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻²| ≪ r̃ φ(q)⁻¹ φ(q/(q,n))⁻¹`.
* LEAF `mv_616_tilde`, MEDIUM: (6.1̃6), the exceptional singular series.
* LEAF `mv_620`, MEDIUM: (6.20), the cross singular series.
* LEAF `mv_615_absorbed`, HARD, carrying a QUESTION: the non exceptional errors (6.13) and (6.14),
  which MV bound by `X^{1+δ} P⁻¹`, absorbed in the envelope of the parent leaf. See the notes file.
* REUSED, PROVED: `Lemma2MVSplit.mv_arc_main_611` for (6.11), `Lemma2MVSplit.mv_singular_series_616`
  for (6.16), `Lemma2MVSplit.norm_sum_sub_tsum_le`, `Supply465.gammaTwo_summable`.
* PROVED from these: `mv_617_tilde_integral_of_steps`, whose type is checked equal
  to `type_of% @Lemma3MV617Split.mv_617_tilde_integral`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected (singularSeries)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (T mainWeight arcIntegral ramanujan mv_arc_main_611 mv_singular_series_616 norm_sum_sub_tsum_le mainWeight_zero)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (Ttilde mvWtilde)

/-! ### Definitions, each a display of P0015 -/

/-- P0015 page 361 and display (6.2̃): the Gauss sum `τ(χ̃χ₀) = Σ_{a mod q} χ̃χ₀(a) e(a/q)` of the
character mod `q` induced by `χ̃` mod `r̃`, defined when `r̃ ∣ q`; zero otherwise, so that the
exceptional terms of (6.2̃) and (6.4̃) are absent when `r̃ ∤ q`. -/
noncomputable def tauInd {r : ℕ} (χ : DirichletCharacter ℂ r) (q : ℕ) : ℂ :=
  if h : r ∣ q ∧ q ≠ 0 then
    haveI : NeZero q := ⟨h.2⟩
    gaussSum (DirichletCharacter.changeLevel h.1 χ) ZMod.stdAddChar
  else 0

/-- P0015 display (6.4̃), second term: `c_{χ̃χ₀}(-n) = Σ_{a mod q} χ̃χ₀(a) e(-an/q)`, defined when
`r̃ ∣ q`. -/
noncomputable def ramanujanInd {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  if h : r ∣ q then
    ∑ a ∈ range q, DirichletCharacter.changeLevel h χ (a : ZMod q) * eC (-((a : ℝ) * n / q))
  else 0

/-- P0015 display (6.4̃), first term coefficient: `τ(χ̃χ₀)² φ(q)⁻² c_q(-n)`. -/
noncomputable def excWeight {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  tauInd χ q ^ 2 / (q.totient : ℂ) ^ 2 * ramanujan q (-(n : ℤ))

/-- P0015 display (6.4̃), second term coefficient without the factor 2:
`μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻²`. -/
noncomputable def crossWeight {r : ℕ} (χ : DirichletCharacter ℂ r) (q n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) * ramanujanInd χ q n * tauInd χ q /
    (q.totient : ℂ) ^ 2

/-- P0015 display (6.4̃), first integral: `∫_{-1/qQ}^{1/qQ} T̃(η)² e(-nη) dη`, `1/qQ = P/(qX)`. -/
noncomputable def arcTt (β P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), Ttilde β P X η ^ 2 * eC (-(η * n))

/-- P0015 display (6.4̃), second integral: `∫_{-1/qQ}^{1/qQ} T(η) T̃(η) e(-nη) dη`. -/
noncomputable def arcTTt (β P X : ℝ) (q n : ℕ) : ℂ :=
  ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Ttilde β P X η * eC (-(η * n))

/-- P0015 page 364: `Ĩ(n) = ∫_0^1 T̃(η)² e(-nη) dη`. -/
noncomputable def ItildeInt (β P X : ℝ) (n : ℕ) : ℂ :=
  ∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * n))

/-- P0015 page 364: `J̃(n) = ∫_0^1 T(η) T̃(η) e(-nη) dη`. -/
noncomputable def Jtilde (β P X : ℝ) (n : ℕ) : ℂ :=
  ∫ η in (0 : ℝ)..1, T P X η * Ttilde β P X η * eC (-(η * n))

/-! ### Elementary facts about the definitions, PROVED -/

lemma tauInd_of_not_dvd {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (h : ¬ r ∣ q) :
    tauInd χ q = 0 := dif_neg (fun h' => h h'.1)

lemma tauInd_zero {r : ℕ} (χ : DirichletCharacter ℂ r) : tauInd χ 0 = 0 :=
  dif_neg (fun h' => h'.2 rfl)

lemma excWeight_of_tau {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (n : ℕ)
    (h : tauInd χ q = 0) : excWeight χ q n = 0 := by
  simp [excWeight, h]

lemma crossWeight_of_tau {r : ℕ} (χ : DirichletCharacter ℂ r) {q : ℕ} (n : ℕ)
    (h : tauInd χ q = 0) : crossWeight χ q n = 0 := by
  simp [crossWeight, h]

lemma singSeries_natCast (n : ℕ) : singSeries (n : ℤ) = singularSeries n := by
  unfold singSeries singularSeries
  congr 1
  funext p
  simp only [Int.natCast_dvd_natCast]

/-! ### Orthogonality on `[0,1]`, PROVED, used for (6.18) -/

/-- P0015 page 364: `e` is additive. PROVED. -/
theorem eC_add (a b : ℝ) : eC a * eC b = eC (a + b) := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Continuity of `η ↦ e(ηc)`. PROVED. -/
theorem cont_eC (c : ℝ) : Continuous fun η : ℝ => eC (η * c) := by
  unfold eC; fun_prop

/-- Orthogonality of `e(kη)` on `[0,1]`. PROVED. -/
theorem int01_eC (k : ℤ) :
    ∫ η in (0 : ℝ)..1, eC (η * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, hpi, this]
    have hfun : (fun η : ℝ => eC (η * k)) =
        fun η : ℝ => Complex.exp ((2 * π * Complex.I * k) * η) := by
      funext η; unfold eC; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

/-- P0015 page 364, as in (6.7): orthogonality for a product of two weighted sums. PROVED. -/
theorem int01_prod (S S' : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ) :
    ∫ η in (0 : ℝ)..1, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
        eC (-(η * n)) =
      ∑ k ∈ S, ∑ l ∈ S', a k * b l * (if k + l = n then 1 else 0) := by
  have hexp : ∀ η : ℝ, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
      eC (-(η * n)) = ∑ k ∈ S, ∑ l ∈ S', a k * b l * eC (η * (((k : ℤ) + l - n : ℤ) : ℝ)) := by
    intro η
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : eC (η * k) * eC (η * l) * eC (-(η * n)) = eC (η * (((k : ℤ) + l - n : ℤ) : ℝ)) := by
      rw [eC_add, eC_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (cont_eC _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro j _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (cont_eC _)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_const_mul, int01_eC]
  congr 2; apply propext; omega

/-- With coefficients of size at most one, the integral is at most `#S`. PROVED. -/
theorem norm_int01_prod_le (S S' : Finset ℕ) (a b : ℕ → ℂ) (n : ℕ)
    (ha : ∀ k ∈ S, ‖a k‖ ≤ 1) (hb : ∀ l ∈ S', ‖b l‖ ≤ 1) :
    ‖∫ η in (0 : ℝ)..1, (∑ k ∈ S, a k * eC (η * k)) * (∑ l ∈ S', b l * eC (η * l)) *
        eC (-(η * n))‖ ≤ S.card := by
  rw [int01_prod]
  refine (norm_sum_le _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun k hk => ?_
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ l ∈ S', ‖a k * b l * (if k + l = n then (1 : ℂ) else 0)‖ ≤
      if l = n - k ∧ k ≤ n then 1 else 0 := by
    intro l hl
    by_cases h : k + l = n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, mul_one, norm_mul]
      calc ‖a k‖ * ‖b l‖ ≤ 1 * 1 :=
            mul_le_mul (ha k hk) (hb l hl) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    · rw [if_neg h, mul_zero, norm_zero]; split_ifs <;> norm_num
  refine (sum_le_sum h1).trans ?_
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  push_cast
  have : (S'.filter (fun l => l = n - k ∧ k ≤ n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [mem_filter] at hx hy
    omega
  exact_mod_cast this

/-- `T̃` as a weighted sum, page 361. PROVED. -/
theorem Ttilde_eq (β P X η : ℝ) : Ttilde β P X η =
    ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (-(((k : ℝ) ^ (β - 1) : ℝ) : ℂ)) * eC (η * k) := by
  simp [Ttilde, neg_mul, sum_neg_distrib]

/-- `T` as a weighted sum, page 361. PROVED. -/
theorem T_eq (P X η : ℝ) : T P X η = ∑ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, (1 : ℂ) * eC (η * k) := by
  simp [T]

/-- The coefficients `n^{β̃-1}` lie in `[0,1]` for `β̃ ≤ 1`. PROVED. -/
theorem coef_le (β P X : ℝ) (hβ : β ≤ 1) :
    ∀ k ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, ‖(-(((k : ℝ) ^ (β - 1) : ℝ) : ℂ))‖ ≤ 1 := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := (mem_Ioc.mp hk).1; omega)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)

/-- `#(P, X] ≤ X`. PROVED. -/
theorem card_le (P X : ℝ) (hX : 0 ≤ X) : ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) ≤ X := by
  rw [Nat.card_Ioc]
  exact le_trans (by exact_mod_cast Nat.sub_le _ _) (Nat.floor_le hX)


/-! ### Transplanted block from the PrimeProduct*731 modules (same namespace, verbatim
bodies with the local `def`s beta-reduced textually, since no new `def` is allowed; the
modules cycle on this file, so the one-import exception does not apply). -/

namespace PrimeProduct731

open Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (ramanujan rem66_cchi mv_lemma54_case1)
open Lemma3MV617Integral (excWeight crossWeight ramanujanInd tauInd crossWeight_of_tau tauInd_of_not_dvd)

end PrimeProduct731

namespace PrimeProduct731

open Finset DirichletCharacter
open Lemma2MVSplit (rem66_cchi rem66_group_sum)

end PrimeProduct731

namespace PrimeProduct731

open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open Lemma2MVSplit (rem66_cchi rem66_continuous_eC rem66_eC_split rem66_coprime_sum rem66_cs_complex)

open Lemma2MVSplit (rem66_eC_add rem66_eC_conj rem66_eC_int)
open Lemma3MVSplit (Ttilde)

end PrimeProduct731

namespace PrimeProduct731

open Real Finset MeasureTheory
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.U1539 (eC)
open Lemma2MVSplit (Wchi Wnorm mvW Schi T)
open Lemma3MVSplit (WnormTilde mvWtilde Ttilde)

end PrimeProduct731

namespace PrimeProduct731

open Finset MeasureTheory DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (Sp eC R1)
open Lemma2MVSplit (T Wchi Wnorm rem66_T_L2 rem66_cchi rem66_expand_62 rem66_tau_principal rem66_wchi_primitive rem66_wchi_cont rem66_T_cont rem66_arc_decomp ramanujan mainWeight arcIntegral rem66_arcSum rem66_two_P_le)
open Lemma3MVSplit (Ttilde WnormTilde mvWtilde)
open Lemma3MV617Integral (excWeight crossWeight ramanujanInd tauInd arcTt arcTTt)

end PrimeProduct731

/-! ### Leaves -/

/-- The statement of the lab lemma `mv_64_tilde_remainder` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: P0015 displays (6.1) to (6.9) with the exceptional additions (6.2̃), (6.4̃), (6.6̃) and
(6.7̃), pages 361 to 364, class HARD. For `α ∈ 𝔐(q,a)` expand `S(α)` by characters, (6.1), with
`S(χ̃χ₀,η) = T̃(η) + W(χ̃χ₀,η)`, page 361; square and integrate over the arcs of modulus `q`, (6.4)
augmented by (6.4̃). The main terms are `μ(q)² φ(q)⁻² c_q(-n) ∫T²e`, `τ(χ̃χ₀)² φ(q)⁻² c_q(-n) ∫T̃²e`
and `2μ(q) c_{χ̃χ₀}(-n) τ(χ̃χ₀) φ(q)⁻² ∫T T̃ e`; all terms with a factor `W(χ,η)` are bounded by
Cauchy Schwarz with (6.7) and (6.7̃), (6.6) and (6.6̃), and Lemma 5.5, giving (6.8) with the `W`
of the exceptional case, the lab's `mvWtilde`. The integrals over arcs are not yet evaluated. -/
abbrev mv_64_tilde_remainder_statement : Prop :=
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖R1 (X ^ θ) X (n : ℤ) - ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊,
            (mainWeight q n * arcIntegral (X ^ θ) X q n +
              excWeight χ q n * arcTt β (X ^ θ) X q n +
              2 * crossWeight χ q n * arcTTt β (X ^ θ) X q n)‖ ≤
          C * ((n : ℝ) / (n.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2)

/-- LEAF: P0015 display (6.1̃0), page 364, first integral, class MEDIUM. By partial summation
`T̃(η) ≪ ‖η‖⁻¹`, since the coefficients `n^{β̃-1}` lie in `(0,1]` and decrease for `β̃ ≤ 1`; so
`∫_{1/qQ}^{1/2} |T̃|² ≪ qQ` and the arc integral of `T̃² e(-nη)` is `Ĩ(n) + O(qQ)`, `qQ = qX/P`. -/
theorem mv_610_tilde_sq : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTt β (X ^ θ) X q n - ItildeInt β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  classical
  refine ⟨1, by norm_num, fun θ hθ hθ6 => ⟨4, fun X hX β hβ q hq hqP n hn hnX => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hθ.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP2 : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have hPX : 2 * P ≤ X := by nlinarith [sq_nonneg (X - 2 * P)]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (k : ℤ) (η : ℝ) : eC ((η + 1) * k) = eC (η * k) := by
    rw [add_mul, one_mul, ← Lemma2MV.arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      congr 1
      push_cast
      ring
    rw [hk, mul_one]
  have hpt : Function.Periodic (Ttilde β P X) 1 := by
    intro η
    unfold Ttilde
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he' : eC ((η + 1) * (k : ℝ)) = eC (η * k) := by
      exact_mod_cast he (k : ℤ) η
    rw [he']
  let f : ℝ → ℂ := fun η => Ttilde β P X η ^ 2 * eC (-(η * n))
  have hfc : Continuous f := by
    dsimp [f, Ttilde, eC]
    fun_prop
  have hfp : Function.Periodic f 1 := by
    intro η
    dsimp [f]
    rw [hpt η]
    have he' : eC (-((η + 1) * n)) = eC (-(η * n)) := by
      simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using he (-(n : ℤ)) η
    rw [he']
  have hbound (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ) := by
    have hT := NearZeroAbel728.tilde_pointwise728 β P X η hβ h0 h1
    have heN : ‖eC (-(η * n))‖ = 1 := by
      unfold eC
      rw [show (2 * π * Complex.I * ((-(η * n) : ℝ) : ℂ)) =
        ((2 * π * -(η * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp [f]
    rw [norm_mul, norm_pow, heN, mul_one]
    have hh : 1 / 4 * η ^ (-2 : ℤ) = (1 / (2 * |η|)) ^ 2 := by
      rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
      field_simp
      norm_num
    rw [hh]
    exact pow_le_pow_left₀ (norm_nonneg _) hT 2
  have hb := NearZeroTail728.arc_difference728 f hfc hfp hbound r hr0 hr1
  change ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ _
  refine hb.trans ?_
  have hri : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
  rw [hri]
  dsimp [P]
  have : 0 ≤ (q : ℝ) * (X / X ^ θ) := by positivity
  nlinarith

/-- LEAF: P0015 display (6.1̃0), page 364, second integral, class MEDIUM. With `T(η) ≪ ‖η‖⁻¹` and
`T̃(η) ≪ ‖η‖⁻¹`, `∫_{1/qQ}^{1/2} |T T̃| ≪ qQ`, so the arc integral of `T T̃ e(-nη)` is
`J̃(n) + O(qQ)`. -/
theorem mv_610_tilde_cross : ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ, 0 < θ → θ < 6 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ β : ℝ, β ≤ 1 →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ θ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcTTt β (X ^ θ) X q n - Jtilde β (X ^ θ) X n‖ ≤ C * q * (X / X ^ θ) := by
  classical
  refine ⟨1, by norm_num, fun θ hθ hθ6 => ⟨4, fun X hX β hβ q hq hqP n hn hnX => ?_⟩⟩
  let P := X ^ θ
  let r := P / (q * X)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hθ.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP2 : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hX0.le]
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have hPX : 2 * P ≤ X := by nlinarith [sq_nonneg (X - 2 * P)]
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have he (k : ℤ) (η : ℝ) : eC ((η + 1) * k) = eC (η * k) := by
    rw [add_mul, one_mul, ← Lemma2MV.arc611_eC_add]
    have hk : eC (k : ℝ) = 1 := by
      unfold eC
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      congr 1
      push_cast
      ring
    rw [hk, mul_one]
  have hpt : Function.Periodic (Ttilde β P X) 1 := by
    intro η
    unfold Ttilde
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have he' : eC ((η + 1) * (k : ℝ)) = eC (η * k) := by
      exact_mod_cast he (k : ℤ) η
    rw [he']
  have hpT : Function.Periodic (T P X) 1 := by
    intro η
    unfold T
    apply Finset.sum_congr rfl
    intro k hk
    exact_mod_cast he (k : ℤ) η
  let f : ℝ → ℂ := fun η => T P X η * Ttilde β P X η * eC (-(η * n))
  have hfc : Continuous f := by
    dsimp [f, T, Ttilde, eC]
    fun_prop
  have hfp : Function.Periodic f 1 := by
    intro η
    dsimp [f]
    rw [hpT η, hpt η]
    have he' : eC (-((η + 1) * n)) = eC (-(η * n)) := by
      simpa only [Int.cast_neg, Int.cast_natCast, mul_neg] using he (-(n : ℤ)) η
    rw [he']
  have hbound (η : ℝ) (h0 : 0 < |η|) (h1 : |η| ≤ 1 / 2) :
      ‖f η‖ ≤ 1 / 4 * η ^ (-2 : ℤ) := by
    have hTt := NearZeroAbel728.tilde_pointwise728 β P X η hβ h0 h1
    have hAB : ⌊P⌋₊ ≤ ⌊X⌋₊ := Nat.floor_le_floor (by linarith)
    have hT : ‖T P X η‖ ≤ 1 / (2 * |η|) :=
      Lemma2MV.arc611_T_bound ⌊P⌋₊ ⌊X⌋₊ hAB η h0 h1
    have heN : ‖eC (-(η * n))‖ = 1 := by
      unfold eC
      rw [show (2 * π * Complex.I * ((-(η * n) : ℝ) : ℂ)) =
        ((2 * π * -(η * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp [f]
    rw [norm_mul, norm_mul, heN, mul_one]
    have hh : 1 / 4 * η ^ (-2 : ℤ) = (1 / (2 * |η|)) ^ 2 := by
      rw [zpow_neg, zpow_two, div_pow, mul_pow, sq_abs]
      field_simp
      norm_num
    rw [hh, pow_two]
    exact mul_le_mul hT hTt (norm_nonneg _) (by positivity)
  have hb := NearZeroTail728.arc_difference728 f hfc hfp hbound r hr0 hr1
  change ‖(∫ η in (-r)..r, f η) - ∫ η in (0 : ℝ)..1, f η‖ ≤ _
  refine hb.trans ?_
  have hri : r⁻¹ = q * (X / P) := by dsimp [r]; rw [inv_div]; ring
  rw [hri]
  dsimp [P]
  have : 0 ≤ (q : ℝ) * (X / X ^ θ) := by positivity
  nlinarith

/-- PROVED, formerly a LEAF of class EASY: P0015 display (6.18), page 364. "As in (6.7)": by
orthogonality `∫_0^1 T̃² e(-nη) = Σ_{k+l=n} k^{β̃-1} l^{β̃-1}` and
`∫_0^1 T T̃ e(-nη) = -Σ_{k+l=n} l^{β̃-1}`, sums over `P < k, l ≤ X`, with at most `X` terms of
size at most one, for `β̃ ≤ 1`. -/
theorem mv_618_tilde : ∀ β P X : ℝ, β ≤ 1 → 0 ≤ X → ∀ n : ℕ,
    ‖ItildeInt β P X n‖ ≤ X ∧ ‖Jtilde β P X n‖ ≤ X := by
  intro β P X hβ hX n
  constructor
  · unfold ItildeInt
    simp_rw [sq, Ttilde_eq]
    exact (norm_int01_prod_le _ _ _ _ n (coef_le β P X hβ) (coef_le β P X hβ)).trans
      (card_le P X hX)
  · unfold Jtilde
    simp_rw [Ttilde_eq, T_eq]
    exact (norm_int01_prod_le _ _ _ _ n (fun k _ => by simp) (coef_le β P X hβ)).trans
      (card_le P X hX)

/-- LEAF: the termwise bound used in P0015 display (6.19) and in the display after it, page 365,
class MEDIUM. For `r̃ ∣ q`: `|τ(χ̃χ₀)|² ≤ r̃` by Lemma 5.2, `|c_q(-n)| ≤ φ(q) φ(q/(q,n))⁻¹` by
(5.2), and for squarefree `q` the same bound times `r̃^{1/2}` for `c_{χ̃χ₀}(-n)`; MV "treat these
as in (6.13)". -/
theorem mv_619_weights : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ q n : ℕ, 1 ≤ q → r ∣ q → 1 ≤ n →
        ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤
          C * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro r hr χ hχ hχ2 q n hq hrq hn
  letI : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have htau : ‖tauInd χ q‖ ^ 2 ≤ (r : ℝ) := by
    unfold tauInd
    rw [dif_pos (show r ∣ q ∧ q ≠ 0 from ⟨hrq, by omega⟩)]
    exact
      Lu2010GaussBound.induced_gauss_norm_sq_le χ hχ hrq
  have hram : ‖ramanujan q (-(n : ℤ))‖ ≤
      (q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient := by
    have heq (m : ℤ) : ramanujan q m =
        LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
      unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
      apply Finset.sum_congr rfl
      intro a _
      unfold eC LeanLab.Perelli1996.Kernel.e
      congr 1
      push_cast
      ring
    rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q _ hq0]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast, Int.gcd_natCast_natCast,
      Nat.gcd_comm] using LeanLab.Perelli1996.Ramanujan400.norm_ramanujanSum_le q n hq0
  have hc : ‖ramanujanInd χ q n‖ ≤
      Real.sqrt r * ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient) := by
    have heq : ramanujanInd χ q n =
        Lemma2MVSplit.rem66_cchi (DirichletCharacter.changeLevel hrq χ) (-(n : ℤ)) := by
      rw [ramanujanInd, dif_pos hrq]
      unfold Lemma2MVSplit.rem66_cchi
      apply Finset.sum_congr rfl
      intro a _
      congr 2
      push_cast
      ring
    rw [heq]
    have hb := Lemma2MVSplit.mv_cchi_bound Lemma2MVSplit.mv_lemma52 q (DirichletCharacter.changeLevel hrq χ) hq (-(n : ℤ))
    rw [DirichletCharacter.conductor_changeLevel, hχ] at hb
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    have hg : Nat.gcd q n = Int.gcd (n : ℤ) q := by
      simp [Int.gcd_natCast_natCast, Nat.gcd_comm]
    rw [hg] at hb
    exact hb.trans (by split_ifs; exact le_rfl; positivity)
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hroot : ‖tauInd χ q‖ ≤ Real.sqrt r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ),
      norm_nonneg (tauInd χ q)]
  have hE : ‖excWeight χ q n‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := by
    rw [excWeight, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    calc _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 *
        ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient) := by gcongr
      _ = _ := by field_simp
  have hK : ‖crossWeight χ q n‖ ≤
      (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := by
    rw [crossWeight, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ 1 * (Real.sqrt r *
        ((q.totient : ℝ) / (q / Int.gcd (n : ℤ) q).totient)) * Real.sqrt r /
          (q.totient : ℝ) ^ 2 := by gcongr
      _ = _ := by
        rw [one_mul]
        have hs := Real.sq_sqrt (Nat.cast_nonneg r)
        field_simp
        simp_all only [Real.sq_sqrt]
  calc _ ≤ (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) +
        (r : ℝ) / ((q.totient : ℝ) * (q / Int.gcd (n : ℤ) q).totient) := add_le_add hE hK
    _ = _ := by ring

/-! ### Transplanted helpers from the SPLIT_near_zero_*728 cluster (private; proofs copied
verbatim from those modules, names prefixed `t728_`; all their other dependencies already lie
in this file's import closure). -/

/-- The statement of the lab lemma `mv_620` as a `Prop`, used below as a hypothesis or goal type;
no proof is claimed at this point. The lab's note: LEAF: P0015 display (6.20), page 365, class MEDIUM:
`Σ_{q ≥ 1, r̃ ∣ q} μ(q) τ(χ̃χ₀) c_{χ̃χ₀}(-n) φ(q)⁻² = μ(r̃) χ̃(n) r̃ φ(r̃)⁻² ∏ ∏
  ≪ χ̃(n)² r̃ φ(r̃)⁻² n φ(n)⁻¹`, the series absolutely convergent. -/
abbrev mv_620_statement : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖crossWeight χ q n‖) ∧
        ‖∑' q : ℕ, crossWeight χ q n‖ ≤
          C * ‖χ ((n : ℤ) : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((n : ℝ) / (n.totient : ℝ))

/-! ### Arithmetic helpers, PROVED -/

/-- The infinite tail of a weight bounded as in `mv_619_weights` is bounded by the second
envelope of `divisorError`, P0015 page 365 the display after (6.19). PROVED. -/
lemma tail_weight_le (f : ℕ → ℂ) (r : ℕ) (P : ℝ) (hP : 0 ≤ P) (n : ℕ) (hn : 1 ≤ n)
    (Cw : ℝ) (hCw : 0 ≤ Cw) (hf0 : f 0 = 0) (hfz : ∀ q, ¬ r ∣ q → f q = 0)
    (hfb : ∀ q, 1 ≤ q → r ∣ q →
      ‖f q‖ ≤ Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))))
    (hs : Summable (fun q => ‖f q‖)) :
    ∑' q : ℕ, (if q ∈ Icc 1 ⌊P⌋₊ then 0 else ‖f q‖) ≤
      Cw * ((r : ℝ) * ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hg := LeanLab.ExceptionalSet.Supply465.gammaTwo_summable r P (n : ℤ) hn0
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun q => ?_) ?_ ((hg.mul_left (r : ℝ)).mul_left Cw)
  · have hg0 : 0 ≤ (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0) := by
      split_ifs <;> positivity
    have hR0 : 0 ≤ Cw * ((r : ℝ) * (if P < (q : ℝ) ∧ r ∣ q then
        1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) else 0)) := by
      positivity
    by_cases hq0 : q = 0
    · subst hq0; simp [hf0]
    by_cases hqs : q ∈ Icc 1 ⌊P⌋₊
    · rw [if_pos hqs]; exact hR0
    rw [if_neg hqs]
    have hPq : P < (q : ℝ) := by
      by_contra h
      push_neg at h
      exact hqs (mem_Icc.mpr ⟨by omega, Nat.le_floor h⟩)
    by_cases hrq : r ∣ q
    · rw [if_pos ⟨hPq, hrq⟩]; exact hfb q (by omega) hrq
    · rw [hfz q hrq, norm_zero]; exact hR0
  · exact hs.of_nonneg_of_le (fun q => by split_ifs <;> simp)
      (fun q => by split_ifs <;> simp)

/-- The finite sum over the arcs of a weight bounded as in `mv_619_weights` is bounded by the
first envelope of `divisorError`, P0015 display (6.19). PROVED. -/
lemma fin_weight_le (f : ℕ → ℝ) (r : ℕ) (P X : ℝ) (hP : 0 ≤ P) (hX : 0 ≤ X) (n : ℕ)
    (Cw : ℝ) (hfz : ∀ q ∈ Icc 1 ⌊P⌋₊, ¬ r ∣ q → f q = 0)
    (hfb : ∀ q ∈ Icc 1 ⌊P⌋₊, r ∣ q →
      f q ≤ Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))))) :
    (X / P) * ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤
      Cw * X * ((r : ℝ) / P * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))) := by
  have h1 : ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, (if r ∣ q then
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) * q
      else 0) := by
    refine sum_le_sum (fun q hq => ?_)
    by_cases hrq : r ∣ q
    · rw [if_pos hrq]
      exact mul_le_mul_of_nonneg_right (hfb q hq hrq) (Nat.cast_nonneg _)
    · rw [if_neg hrq, hfz q hq hrq, zero_mul]
  rw [← sum_filter] at h1
  have h2 : ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      Cw * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) * q =
      Cw * (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
        (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  rw [h2] at h1
  calc (X / P) * ∑ q ∈ Icc 1 ⌊P⌋₊, f q * q ≤ (X / P) * (Cw * (r : ℝ) *
        ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
          (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hX hP)
    _ = _ := by ring

lemma norm_add7_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g : E) :
    ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  refine (norm_add_le _ _).trans ?_; gcongr
  exact norm_add_le _ _

/-! ### Assembly, PROVED -/

/-- Real arithmetic for the assembly: the arc errors (6.1̃0) summed by (6.19). PROVED. -/
lemma arith_three (C5 C6 Cw A B U x y : ℝ) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hx : x ≤ C5 * A) (hy : y ≤ 2 * C6 * B) (hA : A ≤ Cw * U) (hB : B ≤ Cw * U) :
    x + y ≤ (C5 + 2 * C6) * Cw * U := by
  nlinarith [mul_le_mul_of_nonneg_left hA hC5, mul_le_mul_of_nonneg_left hB hC6]

end LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
