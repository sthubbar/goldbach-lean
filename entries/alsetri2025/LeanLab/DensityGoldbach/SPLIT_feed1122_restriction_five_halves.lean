module

public import LeanLab.DensityGoldbach.Decomp408a
public import LeanLab.DensityGoldbach.Profiles408
public import LeanLab.DensityGoldbach.U1502Final

/-!
Split of `Decomp408b.restriction_five_halves`, burst-20261122 feed1122, session S89.

Source: Shao, arXiv 1206.6139v2, page 17, Lemma 4.6 at q = 5/2, which cites
B. Green, Roth's theorem in the primes, arXiv math/0302311, Lemma 6.6, whose proof rests on
the Bourgain style large spectrum estimate `#{r : |f^(r)| ≥ δ} ≪_ε δ^{-2-ε}` for
`0 ≤ f ≤ ν_b`, followed by a dyadic summation over the levels `δ`.

Structure:
* `large_spectrum_mid_nine_quarters`: the large spectrum estimate at the exponent
  `q = 9/4`, only for levels `δ < δ₀` that lie above the Parseval line
  `K δ^{-9/4} < 2 log(z# N) δ^{-2}`. Proved below. This is exactly the window where Bourgain's argument with
  Green's enveloping sieve is needed. The lab's proved bound `U1502.greenLargeSpec` is at
  exponent `q = 3`, and its eighth moment core gives `8/3`; both exceed `5/2`, so a higher
  moment of the Ramanujan majorant is required here.
* `small_nine_quarters`: the very small levels by Parseval, copied from
  `U1494.small_of_mid` with the exponent kept explicit.
* `largeSpec_nine_quarters`: the large levels `δ ≥ δ₀` by TT* and `U1484.green62`,
  copied from `U1494.largeSpec_of_small` with the exponent kept explicit.
* `restriction_five_halves_split`: `U1488.dyadic_sum` with `q = 9/4 < p = 5/2`.

AI-written Lean code, Claude, 2026-11-23. Binary Goldbach is OPEN.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace LeanLab.DensityGoldbach.Decomp408b

open LeanLab.DensityGoldbach.U1446 LeanLab.DensityGoldbach.U1494
open LeanLab.DensityGoldbach.U1478 LeanLab.DensityGoldbach.U1481 LeanLab.DensityGoldbach.U1484 LeanLab.DensityGoldbach.U1502

set_option maxHeartbeats 1600000 in
private theorem moment17 (T L : ℕ) :
    ∑ m ∈ Ico 1 L, ((3 : ℝ) ^ (Bset T m).card) ^ 17 ≤
      L * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p) := by
  set f : Finset ℕ → ℝ := fun A => (129140162 : ℝ) ^ A.card
  have hexp : ∀ m, ((3 : ℝ) ^ (Bset T m).card) ^ 17 =
      ∑ A ∈ (PT T).powerset, if A ⊆ Bset T m then f A else 0 := by
    intro m
    rw [← pow_mul, mul_comm, pow_mul, show (3 : ℝ) ^ 17 = 129140162 + 1 by norm_num]
    rw [← sum_pow_mul_eq_add_pow (129140162 : ℝ) 1 (Bset T m)]
    simp only [one_pow, mul_one]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext A
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h; exact ⟨h.trans (Bset_sub_PT T m), h⟩
    · intro h; exact h.2
  simp_rw [hexp]
  rw [sum_comm]
  have hA : ∀ A ∈ (PT T).powerset,
      ∑ m ∈ Ico 1 L, (if A ⊆ Bset T m then f A else 0) ≤ L * ∏ p ∈ A, ((129140162 : ℝ) / p) := by
    intro A hAP
    rw [mem_powerset] at hAP
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hprime : ∀ p ∈ A, p.Prime := fun p hp => by
      have := hAP hp; simp only [PT, mem_filter] at this; exact this.2
    set d := ∏ p ∈ A, p
    have hd1 : 1 ≤ d := by
      apply Nat.one_le_iff_ne_zero.2
      rw [Finset.prod_ne_zero_iff]; intro p hp; exact (hprime p hp).ne_zero
    have hsub : (Ico 1 L).filter (fun m => A ⊆ Bset T m) ⊆ (Ico 1 L).filter (fun m => d ∣ m) := by
      intro m hm
      simp only [mem_filter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      apply Finset.prod_primes_dvd
      · intro p hp; exact (hprime p hp).prime
      · intro p hp
        have := hm.2 hp
        simp only [Bset, mem_filter] at this
        exact this.2.2
    have hc : (((Ico 1 L).filter (fun m => A ⊆ Bset T m)).card : ℝ) ≤ (L : ℝ) / d :=
      le_trans (by exact_mod_cast card_le_card hsub) (card_dvd_Ico_le L d hd1)
    have hf0 : 0 ≤ f A := by simp only [f]; positivity
    have he : (L : ℝ) / d * f A = L * ∏ p ∈ A, ((129140162 : ℝ) / p) := by
      simp only [f, d]
      rw [prod_div_distrib, prod_const]
      push_cast
      ring
    calc (((Ico 1 L).filter (fun m => A ⊆ Bset T m)).card : ℝ) * f A ≤ (L : ℝ) / d * f A :=
          mul_le_mul_of_nonneg_right hc hf0
      _ = _ := he
  calc ∑ A ∈ (PT T).powerset, ∑ m ∈ Ico 1 L, (if A ⊆ Bset T m then f A else 0)
      ≤ ∑ A ∈ (PT T).powerset, L * ∏ p ∈ A, ((129140162 : ℝ) / p) := sum_le_sum hA
    _ = L * ∏ p ∈ PT T, ((129140162 : ℝ) / p + 1) := by
        rw [← mul_sum, prod_add]
        simp only [prod_const_one, mul_one]
    _ ≤ L * ∏ p ∈ PT T, Real.exp ((129140162 : ℝ) / p) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply prod_le_prod₀
        · intro p _; positivity
        · intro p _; have := Real.add_one_le_exp ((129140162 : ℝ) / p); linarith
    _ = L * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p) := by
        rw [← Real.exp_sum, mul_sum]
        congr 2
        refine sum_congr rfl fun p _ => ?_
        ring


set_option maxHeartbeats 1600000 in
private theorem MT_gen_le_sqrt (m A : ℕ) (hmA : 0 < m + A) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ T : ℕ, 3 ≤ T →
      (U1502.ST T * Real.exp 1) ^ m * Real.exp ((A : ℝ) * ∑ p ∈ PT T, (1 : ℝ) / p) ≤
        C₂ * Real.sqrt T := by
  obtain ⟨C, hC, hS⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  have hnNat : 0 < 2 * (m + A) := by omega
  have hnR : (0 : ℝ) < (2 * (m + A) : ℕ) := by exact_mod_cast hnNat
  set ε : ℝ := 1 / ((2 * (m + A) : ℕ) : ℝ) with hε
  have hε0 : 0 < ε := by dsimp [ε]; exact div_pos zero_lt_one hnR
  refine ⟨(2 * C * Real.exp 1) ^ m * Real.exp ((A : ℝ) * 12) * (1 / ε) ^ (m + A),
    by positivity, fun T hT => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlog0 : 0 < Real.log T := by linarith
  have hST : U1502.ST T ≤ 2 * C * Real.log T := by
    have := hS T
    unfold U1502.ST
    nlinarith
  have hST0 := U1502.ST_nonneg T
  have hM : ∑ p ∈ PT T, (1 : ℝ) / p ≤ Real.log (Real.log T) + 12 := by
    have := LeanLab.PNTSieve.Mertens.sum_inv_primes_le T (by omega)
    unfold PT
    exact this
  have hexp : Real.exp ((A : ℝ) * ∑ p ∈ PT T, (1 : ℝ) / p) ≤
      Real.exp ((A : ℝ) * 12) * Real.log T ^ A := by
    have h1 : Real.exp ((A : ℝ) * ∑ p ∈ PT T, (1 : ℝ) / p) ≤
        Real.exp ((A : ℝ) * (Real.log (Real.log T) + 12)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg A)])
    have h2 : Real.exp ((A : ℝ) * (Real.log (Real.log T) + 12)) =
        Real.exp ((A : ℝ) * 12) * Real.log T ^ A := by
      rw [show (A : ℝ) * (Real.log (Real.log T) + 12) =
        (A : ℝ) * 12 + (A : ℝ) * Real.log (Real.log T) by ring, Real.exp_add]
      congr 1
      rw [← Real.log_rpow hlog0, Real.exp_log (by positivity)]
      norm_cast
    exact le_of_le_of_eq h1 h2
  have hlogε : Real.log T ≤ (T : ℝ) ^ ε / ε := Real.log_le_rpow_div hT0.le hε0
  have hpow : Real.log T ^ (m + A) ≤ (1 / ε) ^ (m + A) * Real.sqrt T := by
    have h1 : Real.log T ^ (m + A) ≤ ((T : ℝ) ^ ε / ε) ^ (m + A) :=
      pow_le_pow_left₀ hlog0.le hlogε (m + A)
    have h2 : ((T : ℝ) ^ ε / ε) ^ (m + A) = (1 / ε) ^ (m + A) * Real.sqrt T := by
      rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ ε), ← Real.rpow_mul hT0.le]
      have he : ε * ((m + A : ℕ) : ℝ) = 1 / 2 := by
        dsimp [ε]
        field_simp [ne_of_gt hnR]
        push_cast
        ring
      rw [he, Real.sqrt_eq_rpow]
      have hinv : (1 / ε : ℝ) = ε⁻¹ := one_div ε
      rw [hinv, inv_pow]
      ring
    exact le_of_le_of_eq h1 h2
  have hSTm : (U1502.ST T * Real.exp 1) ^ m ≤ (2 * C * Real.exp 1) ^ m * Real.log T ^ m := by
    calc
      (U1502.ST T * Real.exp 1) ^ m ≤ (2 * C * Real.log T * Real.exp 1) ^ m := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right hST (Real.exp_pos 1).le
      _ = (2 * C * Real.exp 1) ^ m * Real.log T ^ m := by ring
  calc
    (U1502.ST T * Real.exp 1) ^ m * Real.exp ((A : ℝ) * ∑ p ∈ PT T, (1 : ℝ) / p)
        ≤ ((2 * C * Real.exp 1) ^ m * Real.log T ^ m) *
          (Real.exp ((A : ℝ) * 12) * Real.log T ^ A) :=
      mul_le_mul hSTm hexp (by positivity) (by positivity)
    _ = (2 * C * Real.exp 1) ^ m * Real.exp ((A : ℝ) * 12) * Real.log T ^ (m + A) := by
      rw [pow_add]
      ring
    _ ≤ (2 * C * Real.exp 1) ^ m * Real.exp ((A : ℝ) * 12) *
        ((1 / ε) ^ (m + A) * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * C * Real.exp 1) ^ m * Real.exp ((A : ℝ) * 12) * (1 / ε) ^ (m + A) *
        Real.sqrt T := by ring

private theorem MT17_le_sqrt : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ T : ℕ, 3 ≤ T →
    (U1502.ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p) ≤
      C₂ * Real.sqrt T := by
  simpa using MT_gen_le_sqrt 17 129140162 (by omega)

set_option maxHeartbeats 1600000 in
private theorem cs_chain17 {ι : Type*} (I : Finset ι) (g p : ι → ℝ) (hg : ∀ i ∈ I, 0 ≤ g i)
    (hp : ∀ i ∈ I, 0 ≤ p i) (k : ℝ) (hpk : ∀ i ∈ I, p i ≤ k) :
    (∑ i ∈ I, g i * p i ^ 2) ^ 17 ≤
      (∑ i ∈ I, g i ^ 17) * k ^ 2 * (∑ i ∈ I, p i ^ 2) ^ 16 := by
  have hpq : (17 : ℝ).HolderConjugate (17 / 16) := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := I) (f := g) (g := fun i => p i ^ 2)
    hpq hg (fun i _ => sq_nonneg (p i))
  simp only [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  set X := ∑ i ∈ I, g i * p i ^ 2
  set S := ∑ i ∈ I, g i ^ 17
  set Q := ∑ i ∈ I, (p i ^ 2) ^ (17 / 16 : ℝ)
  set P2 := ∑ i ∈ I, p i ^ 2
  have hX0 : 0 ≤ X := sum_nonneg fun i hi => mul_nonneg (hg i hi) (sq_nonneg _)
  have hS0 : 0 ≤ S := sum_nonneg fun i hi => pow_nonneg (hg i hi) 17
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _
  have hP20 : 0 ≤ P2 := sum_nonneg fun i _ => by positivity
  change X ≤ S ^ (1 / (17 : ℝ)) * Q ^ (1 / (17 / 16 : ℝ)) at h
  have hSpow : (S ^ (1 / (17 : ℝ))) ^ 17 = S := by
    rw [← Real.rpow_natCast (S ^ (1 / (17 : ℝ))), ← Real.rpow_mul hS0]
    norm_num
  have hQpow : (Q ^ (1 / (17 / 16 : ℝ))) ^ 17 = Q ^ 16 := by
    rw [← Real.rpow_natCast (Q ^ (1 / (17 / 16 : ℝ))), ← Real.rpow_mul hQ0]
    norm_num
  let u := (k ^ 2) ^ (1 / 16 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg (sq_nonneg k) _
  have huPow : u ^ 16 = k ^ 2 := by
    dsimp [u]
    rw [← Real.rpow_natCast ((k ^ 2) ^ (1 / 16 : ℝ)), ← Real.rpow_mul (sq_nonneg k)]
    norm_num
  have hQbound : Q ≤ u * P2 := by
    dsimp [Q, P2, u]
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hpi : p i ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (hp i hi) (hpk i hi) 2
    have hroot : (p i ^ 2) ^ (1 / 16 : ℝ) ≤ (k ^ 2) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hpi (by norm_num)
    rw [show (17 / 16 : ℝ) = 1 + 1 / 16 by norm_num,
      Real.rpow_add_of_nonneg (sq_nonneg (p i)) (by norm_num) (by norm_num), Real.rpow_one]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hroot (sq_nonneg (p i))
  have hpow := pow_le_pow_left₀ hX0 h 17
  rw [mul_pow, hSpow, hQpow] at hpow
  have hQ16 := pow_le_pow_left₀ hQ0 hQbound 16
  rw [mul_pow, huPow] at hQ16
  calc
    X ^ 17 ≤ S * Q ^ 16 := hpow
    _ ≤ S * (k ^ 2 * P2 ^ 16) := mul_le_mul_of_nonneg_left hQ16 hS0
    _ = S * k ^ 2 * P2 ^ 16 := by ring

set_option maxHeartbeats 1600000 in
private theorem major_err_le32 {W X q : ℕ} {K c' β : ℝ} (hK : 0 ≤ K) (hq : 1 ≤ q)
    (hqP : (q : ℝ) ≤ ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ)) (hβ : |β| ≤ 1 / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1)) :
    (7 * Real.sqrt X + q * K * X * Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
      Real.log q / Real.log 2 * Real.log X) * (1 + 2 * Real.pi * |β| * X) ≤ ((7 * Real.sqrt X + ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X *
        Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
        Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X) *
        (1 + 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1))) := by
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hlX := Real.log_natCast_nonneg X
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hex := (Real.exp_pos (-c' * Real.sqrt (Real.log X / 2))).le
  have h1 : (q : ℝ) * K * X * Real.exp (-c' * Real.sqrt (Real.log X / 2)) ≤
      ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X * Real.exp (-c' * Real.sqrt (Real.log X / 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hqP hK) hX0) hex
  have h2 : Real.log q / Real.log 2 * Real.log X ≤
      Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.log_le_log hq0 hqP) hl2.le) hlX
  have h3 : 1 + 2 * Real.pi * |β| * X ≤ 1 + 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1) := by
    have : 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1) = 2 * Real.pi * (1 / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1)) * X := by ring
    rw [this]; gcongr
  have hn : 0 ≤ 7 * Real.sqrt X + ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X *
      Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
      Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X := by
    have := Real.log_natCast_nonneg (W * ⌈Real.log X ^ 32⌉₊)
    have : 0 ≤ ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
    positivity
  exact mul_le_mul (by linarith) h3 (by positivity) hn


set_option maxHeartbeats 1600000 in
private theorem pointwise32 {W X : ℕ} (hW : 1 ≤ W) {K c' K' : ℝ} (hK : 0 ≤ K) (hK' : 0 < K')
    (hℓ : max (max (4 : ℝ) (2 * W)) (max (14400 * W) (54 * W ^ 2 * K * K' + 1)) ≤ Real.log X)
    (hA : 2 * Real.log X ^ 32 ≤ X)
    (hB : Real.log X ^ 16 ≤ (X : ℝ) ^ ((1 : ℝ) / 5))
    (hC : 189 * W * Real.log X ^ 41 ≤ Real.sqrt X)
    (hD : 108 * W ^ 2 * Real.log X ^ 74 ≤ X)
    (hex : Real.exp (-c' * Real.sqrt (Real.log X / 2)) ≤ K' / Real.log X ^ 75) :
    1 ≤ ⌈Real.log X ^ 32⌉₊ ∧ 2 ≤ ⌊(X : ℝ) / Real.log X ^ 32⌋₊ ∧ ⌊(X : ℝ) / Real.log X ^ 32⌋₊ ≤ X ∧ Real.exp 4 ≤ X ∧
      ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) ≤ Real.log X ^ (33 : ℝ) ∧
      (W : ℝ) * Mb X (⌈Real.log X ^ 32⌉₊) (⌊(X : ℝ) / Real.log X ^ 32⌋₊) ≤ X / Real.log X ^ 9 ∧ 0 ≤ ((7 * Real.sqrt X + ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X *
        Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
        Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X) *
        (1 + 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1))) ∧
      (W : ℝ) * ((7 * Real.sqrt X + ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X *
        Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
        Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X) *
        (1 + 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1))) ≤ X / Real.log X ^ 9 := by
  let P2 : ℕ → ℕ := fun X => ⌈Real.log X ^ 32⌉₊
  let Q2 : ℕ → ℕ := fun X => ⌊(X : ℝ) / Real.log X ^ 32⌋₊
  let Emaj2 : ℕ → ℕ → ℝ → ℝ → ℝ := fun W X K c' =>
    (7 * Real.sqrt X + ((W * P2 X : ℕ) : ℝ) * K * X * Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
      Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * Real.log X) *
      (1 + 2 * Real.pi * X / ((Q2 X : ℝ) + 1))
  set ℓ := Real.log X with hℓdef
  set x : ℝ := (X : ℝ) with hxdef
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hℓ4 : 4 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ
  have hℓW : 2 * (W : ℝ) ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ
  have hℓa : 14400 * (W : ℝ) ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓb : 54 * (W : ℝ) ^ 2 * K * K' + 1 ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos X with h | h
    · exfalso
      have h0 : x = 0 := by rw [hxdef, h]; simp
      rw [hℓdef, h0, Real.log_zero] at hℓ4; linarith
    · have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast h
      exact this
  have hxe : Real.exp ℓ = x := Real.exp_log hx0
  have hL20 : 1 ≤ ℓ ^ 32 := one_le_pow₀ hℓ1
  have hL20p : 0 < ℓ ^ 32 := by positivity
  -- levels
  have hP1 : ℓ ^ 32 ≤ (P2 X : ℝ) := Nat.le_ceil _
  have hP2 : (P2 X : ℝ) ≤ 2 * ℓ ^ 32 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ℓ ^ 32 by positivity); unfold P2; linarith
  have hPc : 1 ≤ P2 X := Nat.one_le_ceil_iff.2 (by positivity)
  have hQ1 : (Q2 X : ℝ) ≤ x / ℓ ^ 32 := Nat.floor_le (by positivity)
  have hQ2 : x / ℓ ^ 32 < (Q2 X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQc : 2 ≤ Q2 X := by
    apply Nat.le_floor
    rw [le_div_iff₀ hL20p]; push_cast; linarith
  have hQX : Q2 X ≤ X := by
    have : (Q2 X : ℝ) ≤ (X : ℝ) := hQ1.trans (div_le_self hx0.le hL20)
    exact_mod_cast this
  have he4 : Real.exp 4 ≤ x := by rw [← hxe]; exact Real.exp_le_exp.2 hℓ4
  have hWP : ((W * P2 X : ℕ) : ℝ) ≤ ℓ ^ (33 : ℝ) := by
    rw [show (33 : ℝ) = ((33 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    calc (W : ℝ) * P2 X ≤ W * (2 * ℓ ^ 32) := mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = 2 * W * ℓ ^ 32 := by ring
      _ ≤ ℓ * ℓ ^ 32 := mul_le_mul_of_nonneg_right hℓW (by positivity)
      _ = ℓ ^ 33 := by ring
  -- the minor arc bound
  have hsP : ℓ ^ 16 ≤ Real.sqrt (P2 X) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    calc (ℓ ^ 16) ^ 2 = ℓ ^ 32 := by ring
      _ ≤ _ := hP1
  have hm1 : x / Real.sqrt (P2 X) ≤ x / ℓ ^ 16 :=
    div_le_div_of_nonneg_left hx0.le (by positivity) hsP
  have hm2 : x ^ ((4 : ℝ) / 5) ≤ x / ℓ ^ 16 := by
    have e : x = x ^ ((4 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc x ^ ((4 : ℝ) / 5) * ℓ ^ 16 ≤ x ^ ((4 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = x := e.symm
  have hm3 : Real.sqrt (x * Q2 X) ≤ x / ℓ ^ 16 := by
    have : x * Q2 X ≤ (x / ℓ ^ 16) ^ 2 := by
      calc x * Q2 X ≤ x * (x / ℓ ^ 32) := mul_le_mul_of_nonneg_left hQ1 hx0.le
        _ = (x / ℓ ^ 16) ^ 2 := by field_simp
    calc Real.sqrt (x * Q2 X) ≤ Real.sqrt ((x / ℓ ^ 16) ^ 2) := Real.sqrt_le_sqrt this
      _ = x / ℓ ^ 16 := Real.sqrt_sq (by positivity)
  have hl4 : (1 + ℓ) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have : 1 + ℓ ≤ 2 * ℓ := by linarith
    calc (1 + ℓ) ^ 4 ≤ (2 * ℓ) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
      _ = 16 * ℓ ^ 4 := by ring
  have hMb : (W : ℝ) * Mb X (P2 X) (Q2 X) ≤ x / ℓ ^ 9 := by
    unfold Mb
    have hsum : x / Real.sqrt (P2 X) + x ^ ((4 : ℝ) / 5) + Real.sqrt (x * Q2 X) ≤ 3 * (x / ℓ ^ 16) := by
      linarith
    have h0 : 0 ≤ x / Real.sqrt (P2 X) + x ^ ((4 : ℝ) / 5) + Real.sqrt (x * Q2 X) := by positivity
    have h1 : (W : ℝ) * (300 * (x / Real.sqrt (P2 X) + x ^ ((4 : ℝ) / 5) + Real.sqrt (x * Q2 X)) *
        (1 + ℓ) ^ 4) ≤ W * (300 * (3 * (x / ℓ ^ 16)) * (16 * ℓ ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num)) hl4 (by positivity)
        (by positivity)
    have h2 : (W : ℝ) * (300 * (3 * (x / ℓ ^ 16)) * (16 * ℓ ^ 4)) = 14400 * W * (x / ℓ ^ 12) := by
      field_simp <;> ring
    have h3 : 14400 * (W : ℝ) * (x / ℓ ^ 12) ≤ x / ℓ ^ 9 := by
      have hℓ3 : 14400 * (W : ℝ) ≤ ℓ ^ 3 := by
        have : ℓ ≤ ℓ ^ 3 := by
          calc ℓ = ℓ * 1 := by ring
            _ ≤ ℓ * ℓ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hℓ1) hℓ0.le
            _ = ℓ ^ 3 := by ring
        linarith
      rw [show x / ℓ ^ 9 = ℓ ^ 3 * (x / ℓ ^ 12) by field_simp <;> ring]
      exact mul_le_mul_of_nonneg_right hℓ3 (by positivity)
    rw [hxdef] at h1 h2 h3 ⊢
    linarith
  -- the major arc error
  have hF : 1 + 2 * Real.pi * x / ((Q2 X : ℝ) + 1) ≤ 9 * ℓ ^ 32 := by
    have hQp : (0 : ℝ) < (Q2 X : ℝ) + 1 := by positivity
    have h1 : x / ((Q2 X : ℝ) + 1) ≤ ℓ ^ 32 := by
      rw [div_le_iff₀ hQp]
      rw [div_lt_iff₀ hL20p] at hQ2; nlinarith
    have h2 : 2 * Real.pi * x / ((Q2 X : ℝ) + 1) = 2 * Real.pi * (x / ((Q2 X : ℝ) + 1)) := by ring
    rw [h2]
    calc
      1 + 2 * Real.pi * (x / ((Q2 X : ℝ) + 1)) ≤ 1 + 2 * Real.pi * ℓ ^ 32 :=
        add_le_add_right (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)) 1
      _ ≤ 1 + 8 * ℓ ^ 32 := by
        have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hpi (by positivity : 0 ≤ ℓ ^ 32)) 1
      _ ≤ 9 * ℓ ^ 32 := by linarith [hL20]
  have hWPr : ((W * P2 X : ℕ) : ℝ) ≤ 2 * W * ℓ ^ 32 := by
    push_cast; nlinarith
  have hWP1 : (1 : ℝ) ≤ ((W * P2 X : ℕ) : ℝ) := by
    push_cast; nlinarith [(show (1 : ℝ) ≤ P2 X by exact_mod_cast hPc)]
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogWP : Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * ℓ ≤ 4 * W * ℓ ^ 33 := by
    have h1 : Real.log ((W * P2 X : ℕ) : ℝ) ≤ ((W * P2 X : ℕ) : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((W * P2 X : ℕ) : ℝ) by linarith)
      linarith
    have hlw0 : 0 ≤ Real.log ((W * P2 X : ℕ) : ℝ) := Real.log_nonneg hWP1
    have h2 : Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 ≤ 2 * Real.log ((W * P2 X : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * ℓ ≤ 2 * Real.log ((W * P2 X : ℕ) : ℝ) * ℓ :=
          mul_le_mul_of_nonneg_right h2 hℓ0.le
      _ ≤ 2 * (2 * W * ℓ ^ 32) * ℓ := by
          apply mul_le_mul_of_nonneg_right _ hℓ0.le; linarith
      _ = 4 * W * ℓ ^ 33 := by ring
  have hexp0 := (Real.exp_pos (-c' * Real.sqrt (ℓ / 2))).le
  have hterm2 : ((W * P2 X : ℕ) : ℝ) * K * x * Real.exp (-c' * Real.sqrt (ℓ / 2)) ≤
      2 * W * K * K' * x / ℓ ^ 43 := by
    have hL45 : 0 < ℓ ^ 75 := by positivity
    calc ((W * P2 X : ℕ) : ℝ) * K * x * Real.exp (-c' * Real.sqrt (ℓ / 2))
        ≤ (2 * W * ℓ ^ 32) * K * x * (K' / ℓ ^ 75) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWPr hK)
            hx0.le) hex hexp0 (by positivity)
      _ = 2 * W * K * K' * x / ℓ ^ 43 := by field_simp <;> ring
  have hinner : 0 ≤ 7 * Real.sqrt x + ((W * P2 X : ℕ) : ℝ) * K * x *
      Real.exp (-c' * Real.sqrt (ℓ / 2)) + Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * ℓ := by
    have := Real.log_nonneg hWP1
    have : 0 ≤ ((W * P2 X : ℕ) : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
    have : 0 < Real.log 2 := by linarith
    positivity
  have hF0 : 0 ≤ 1 + 2 * Real.pi * x / ((Q2 X : ℝ) + 1) := by
    apply add_nonneg zero_le_one
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) hx0.le
  have hEn : 0 ≤ Emaj2 W X K c' := by
    unfold Emaj2
    rw [← hℓdef, ← hxdef]
    exact mul_nonneg hinner hF0
  have hE : (W : ℝ) * Emaj2 W X K c' ≤ x / ℓ ^ 9 := by
    unfold Emaj2
    rw [← hℓdef, ← hxdef]
    have hb1 : 7 * Real.sqrt x + ((W * P2 X : ℕ) : ℝ) * K * x * Real.exp (-c' * Real.sqrt (ℓ / 2)) +
        Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * ℓ ≤
        7 * Real.sqrt x + 2 * W * K * K' * x / ℓ ^ 43 + 4 * W * ℓ ^ 33 := by linarith
    have hstep : (W : ℝ) * ((7 * Real.sqrt x + ((W * P2 X : ℕ) : ℝ) * K * x *
        Real.exp (-c' * Real.sqrt (ℓ / 2)) + Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * ℓ) *
        (1 + 2 * Real.pi * x / ((Q2 X : ℝ) + 1))) ≤
        W * ((7 * Real.sqrt x + 2 * W * K * K' * x / ℓ ^ 43 + 4 * W * ℓ ^ 33) * (9 * ℓ ^ 32)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hB0 : 0 ≤ 7 * Real.sqrt x + 2 * W * K * K' * x / ℓ ^ 43 + 4 * W * ℓ ^ 33 := by
        positivity
      exact mul_le_mul hb1 hF hF0 hB0
    have e : (W : ℝ) * ((7 * Real.sqrt x + 2 * W * K * K' * x / ℓ ^ 43 + 4 * W * ℓ ^ 33) *
        (9 * ℓ ^ 32)) = 63 * W * ℓ ^ 32 * Real.sqrt x + 18 * W ^ 2 * K * K' * x / ℓ ^ 11 +
          36 * W ^ 2 * ℓ ^ 65 := by
      field_simp <;> ring
    -- three pieces, each at most a third
    have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have p1 : 63 * W * ℓ ^ 32 * Real.sqrt x ≤ x / (3 * ℓ ^ 9) := by
      rw [le_div_iff₀ (by positivity)]
      have : 189 * W * ℓ ^ 41 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hC hsx0
      nlinarith
    have p2 : 18 * (W : ℝ) ^ 2 * K * K' * x / ℓ ^ 11 ≤ x / (3 * ℓ ^ 9) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hb : 54 * (W : ℝ) ^ 2 * K * K' ≤ ℓ ^ 2 := by nlinarith
      have : 18 * (W : ℝ) ^ 2 * K * K' * x * (3 * ℓ ^ 9) = (54 * W ^ 2 * K * K') * (x * ℓ ^ 9) := by
        ring
      rw [this]
      have : x * ℓ ^ 11 = ℓ ^ 2 * (x * ℓ ^ 9) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    have p3 : 36 * (W : ℝ) ^ 2 * ℓ ^ 65 ≤ x / (3 * ℓ ^ 9) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : x / (3 * ℓ ^ 9) + x / (3 * ℓ ^ 9) + x / (3 * ℓ ^ 9) = x / ℓ ^ 9 := by field_simp <;> ring
    linarith
  exact ⟨hPc, hQc, hQX, he4, hWP, hMb, hEn, hE⟩


set_option maxHeartbeats 1600000 in
private theorem asymp32 {W : ℕ} (hW : 1 ≤ W) {c' K : ℝ} (hc' : 0 < c') (hK : 0 ≤ K) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 ≤ ⌈Real.log X ^ 32⌉₊ ∧ 2 ≤ ⌊(X : ℝ) / Real.log X ^ 32⌋₊ ∧ ⌊(X : ℝ) / Real.log X ^ 32⌋₊ ≤ X ∧ Real.exp 4 ≤ X ∧
      ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) ≤ Real.log X ^ (33 : ℝ) ∧
      (W : ℝ) * Mb X (⌈Real.log X ^ 32⌉₊) (⌊(X : ℝ) / Real.log X ^ 32⌋₊) ≤ X / Real.log X ^ 9 ∧ 0 ≤ ((7 * Real.sqrt X + ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X *
        Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
        Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X) *
        (1 + 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1))) ∧
      (W : ℝ) * ((7 * Real.sqrt X + ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) * K * X *
        Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
        Real.log ((W * ⌈Real.log X ^ 32⌉₊ : ℕ) : ℝ) / Real.log 2 * Real.log X) *
        (1 + 2 * Real.pi * X / ((⌊(X : ℝ) / Real.log X ^ 32⌋₊ : ℝ) + 1))) ≤ X / Real.log X ^ 9 := by
  let P2 : ℕ → ℕ := fun X => ⌈Real.log X ^ 32⌉₊
  let Q2 : ℕ → ℕ := fun X => ⌊(X : ℝ) / Real.log X ^ 32⌋₊
  let Emaj2 : ℕ → ℕ → ℝ → ℝ → ℝ := fun W X K c' =>
    (7 * Real.sqrt X + ((W * P2 X : ℕ) : ℝ) * K * X * Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
      Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * Real.log X) *
      (1 + 2 * Real.pi * X / ((Q2 X : ℝ) + 1))
  obtain ⟨K', hK', hexp⟩ :=
    LeanLab.PNTPort.BV.exp_neg_sqrt_log_le (c' / Real.sqrt 2) (by positivity) 75
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have e1 := Real.tendsto_log_atTop.eventually_ge_atTop
    (max (max (4 : ℝ) (2 * W)) (max (14400 * W) (54 * W ^ 2 * K * K' + 1)))
  have e2 := ev_logpow 32 (s := 1) one_pos (show (0 : ℝ) < 2 by norm_num)
  have e3 := ev_logpow 16 (s := 1 / 5) (by norm_num) (show (0 : ℝ) < 1 by norm_num)
  have e4 := ev_logpow 41 (s := 1 / 2) (by norm_num) (show 0 < 189 * (W : ℝ) by positivity)
  have e5 := ev_logpow 74 (s := 1) one_pos (show 0 < 108 * (W : ℝ) ^ 2 by positivity)
  have e6 := Filter.eventually_ge_atTop (2 : ℝ)
  obtain ⟨x₀, hx₀⟩ := (e1.and (e2.and (e3.and (e4.and (e5.and e6))))).exists_forall_of_atTop
  refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
  have hxX : x₀ ≤ (X : ℝ) := Nat.ceil_le.1 hX
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx₀ X hxX
  rw [Real.rpow_one] at h2 h5
  rw [one_mul] at h3
  rw [← Real.sqrt_eq_rpow] at h4
  have hex : Real.exp (-c' * Real.sqrt (Real.log X / 2)) ≤ K' / Real.log X ^ 75 := by
    have := hexp X h6
    rw [show (75 : ℝ) = ((75 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have e : -c' * Real.sqrt (Real.log X / 2) =
        -(c' / Real.sqrt 2) * Real.sqrt (Real.log X) := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [e]; exact this
  exact pointwise32 hW hK hK' h1 h2 h3 h4 h5 hex


set_option maxHeartbeats 1600000 in
private theorem nuMajorant_unbounded8 :
    ∃ C : ℝ, 0 < C ∧ ∃ z₁ : ℕ, ∀ z : ℕ, z₁ ≤ z → ∀ b : ℕ, b < primorial z →
      Nat.Coprime b (primorial z) → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ [NeZero N], N.Prime → N₀ ≤ N →
        ∀ T : ℕ, 1 ≤ T → ∀ s : ZMod N, s ≠ 0 →
          ‖hatE N (nuW (primorial z) b N) s‖ ≤
            1 / Real.log N ^ 8 + C / Real.sqrt T + C * PhiT N T s := by
  obtain ⟨c', hc', K, hK, hmajA⟩ := LeanLab.PNTPort.Vinogradov.major_arc 33 (by norm_num)
  obtain ⟨C₀, hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set C := max C₀ 1 with hCdef
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2, by norm_num, 2, fun z hz b hb hcop => ?_⟩
  set W := primorial z with hWdef
  have hW2 : 2 ≤ W := two_le_primorial hz
  have hW1 : 1 ≤ W := by omega
  have hW : 0 < W := by omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hb1 : 1 ≤ b := one_le_b hW2 hcop
  have hz1 : 1 ≤ z := by omega
  let P2 : ℕ → ℕ := fun X => ⌈Real.log X ^ 32⌉₊
  let Q2 : ℕ → ℕ := fun X => ⌊(X : ℝ) / Real.log X ^ 32⌋₊
  let Emaj2 : ℕ → ℕ → ℝ → ℝ → ℝ := fun W X K c' =>
    (7 * Real.sqrt X + ((W * P2 X : ℕ) : ℝ) * K * X * Real.exp (-c' * Real.sqrt (Real.log X / 2)) +
      Real.log ((W * P2 X : ℕ) : ℝ) / Real.log 2 * Real.log X) *
      (1 + 2 * Real.pi * X / ((Q2 X : ℝ) + 1))
  obtain ⟨X₀, hX₀⟩ := asymp32 (W := W) hW1 hc' hK
  have e7 := ev_logpow 16 (s := 1) one_pos (show 0 < 16 * C ^ 2 * (W : ℝ) by positivity)
  obtain ⟨x₁, hx₁⟩ := (e7.and (Filter.eventually_ge_atTop (Real.exp 4))).exists_forall_of_atTop
  refine ⟨max X₀ (max ⌈x₁⌉₊ 2), fun N _ hNp hN T hT1 s hs => ?_⟩
  have hNX₀ : X₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNx₁ : x₁ ≤ (N : ℝ) := Nat.ceil_le.1 (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) hN)
  have hN1 : 1 ≤ N := hNp.one_lt.le
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hlogpow, he4N⟩ := hx₁ N hNx₁
  rw [Real.rpow_one] at hlogpow
  set lN := Real.log N with hlN
  have hlN4 : 4 ≤ lN := by
    rw [hlN, ← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) he4N
  have hlN0 : 0 < lN := by linarith
  -- the point `r = s.val`
  set r := s.val with hrdef
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact absurd ((ZMod.val_eq_zero s).1 h) hs
    · exact h
  have hrN : r < N := ZMod.val_lt s
  -- the length `X ≥ N`
  set X := Xc W b N with hXdef
  have hNX : N ≤ X := by
    have : 1 * (N - 1) ≤ W * (N - 1) := Nat.mul_le_mul_right _ hW1
    simp only [X, Xc]; omega
  have hXr : (N : ℝ) ≤ X := by exact_mod_cast hNX
  have hXle : (X : ℝ) ≤ W * N := Xc_le hb hN1
  obtain ⟨hP1, hQ2, hQX, he4, hWP, hMb, hEn, hE⟩ := hX₀ X (le_trans hNX₀ hNX)
  set ℓ := Real.log X with hℓ
  have hℓN : lN ≤ ℓ := Real.log_le_log hNr hXr
  have hℓ0 : 0 < ℓ := by linarith
  -- uniform major arc error
  have hmaj' : ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ W * P2 X → IsCoprime a (q : ℤ) →
      ∀ β : ℝ, |β| ≤ 1 / ((Q2 X : ℝ) + 1) →
        ‖LeanLab.PNTPort.Vinogradov.S X (a / q + β) - gμ q * LeanLab.PNTPort.Vinogradov.V X β‖ ≤ Emaj2 W X K c' := by
    intro a q hq hqP hcop' β hβ
    have hqr : (q : ℝ) ≤ ((W * P2 X : ℕ) : ℝ) := by exact_mod_cast hqP
    exact (hmajA _ he4 q hq (hqr.trans hWP) a hcop' β).trans (major_err_le32 hK hq hqr hβ)
  have hcases := twS_cases (z := z) (b := b) (N := N) (r := r) hz1 hcop hP1 (by omega) hQX
    hmaj' hEn
  -- the normalisation `A₀ = φ(W)/(W² N)`
  have hφ : (0 : ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.2 hW
  have hφW := totient_le_real W
  set A₀ := (Nat.totient W : ℝ) / (W ^ 2 * N) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hW1r : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hAX1 : A₀ * X ≤ 1 := by
    rw [hA₀, div_mul_eq_mul_div, div_le_one (by positivity)]
    calc (Nat.totient W : ℝ) * X ≤ W * (W * N) :=
          mul_le_mul hφW hXle (Nat.cast_nonneg _) hWr.le
      _ = W ^ 2 * N := by ring
  have hX3 : A₀ * (X / ℓ ^ 9) ≤ 1 / ℓ ^ 9 := by
    rw [show A₀ * (X / ℓ ^ 9) = A₀ * X * (1 / ℓ ^ 9) by ring]
    exact mul_le_of_le_one_left (by positivity) hAX1
  have hPhi0 := PhiT_nonneg (N := N) T s
  have hT0 : 0 ≤ 2 / Real.sqrt T := by positivity
  -- the twisted term
  have htw : A₀ * ‖twS W b N r‖ ≤ 2 / ℓ ^ 9 + (2 / Real.sqrt T + PhiT N T s) := by
    rcases hcases with hmin | ⟨ρ2, β, t, hcp, hβ, hrel, hbd⟩
    · have : A₀ * ‖twS W b N r‖ ≤ A₀ * (X / ℓ ^ 9) + A₀ * (X / ℓ ^ 9) := by
        have := mul_le_mul_of_nonneg_left hmin hA₀0
        have h1 : A₀ * (W * Mb X (P2 X) (Q2 X)) ≤ A₀ * (X / ℓ ^ 9) :=
          mul_le_mul_of_nonneg_left hMb hA₀0
        have h2 : A₀ * (W * Emaj2 W X K c') ≤ A₀ * (X / ℓ ^ 9) :=
          mul_le_mul_of_nonneg_left hE hA₀0
        linarith
      have : 2 / ℓ ^ 9 = 1 / ℓ ^ 9 + 1 / ℓ ^ 9 := by ring
      linarith
    · -- the Farey point and the geometric sum
      have hrel' : -((r : ℝ) / N) = (W : ℝ) * (ρ2 : ℝ) + t + W * β := by
        have hWne : (primorial z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos z).ne'
        rw [← hrel]; field_simp
      obtain ⟨a, ha, hd⟩ := farey_point ρ2 W hcp ((r : ℝ) / N) β t hrel'
      have hQr : (2 : ℝ) ≤ Q2 X := by exact_mod_cast hQ2
      have hβ2 : |β| < 1 / 2 := by
        calc |β| ≤ 1 / ((Q2 X : ℝ) + 1) := hβ
          _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          _ < 1 / 2 := by norm_num
      have hV := V_div_le_psi X W N hW hN1 hXle β ((r : ℝ) / N - (a : ℝ) / ρ2.den) hβ2 hd
      have hg := gmu_psi_le T hT1 s ρ2.den a ρ2.pos ha
      have hth : thetaN N s = (r : ℝ) / N := rfl
      rw [hth] at hg
      have hmain : A₀ * ((W : ℝ) / Nat.totient W * ‖gμ ρ2.den‖ * ‖LeanLab.PNTPort.Vinogradov.V X β‖) =
          ‖gμ ρ2.den‖ * (‖LeanLab.PNTPort.Vinogradov.V X β‖ / (W * N)) := by
        rw [hA₀]; field_simp
      have h1 : A₀ * ((W : ℝ) / Nat.totient W * ‖gμ ρ2.den‖ * ‖LeanLab.PNTPort.Vinogradov.V X β‖) ≤
          2 / Real.sqrt T + PhiT N T s := by
        rw [hmain]
        exact (mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans hg
      have h2 : A₀ * (W * Emaj2 W X K c') ≤ 1 / ℓ ^ 9 :=
        (mul_le_mul_of_nonneg_left hE hA₀0).trans hX3
      have h3 : 0 ≤ 1 / ℓ ^ 9 := by positivity
      calc A₀ * ‖twS W b N r‖
          ≤ A₀ * ((W : ℝ) / Nat.totient W * ‖gμ ρ2.den‖ * ‖LeanLab.PNTPort.Vinogradov.V X β‖ + W * Emaj2 W X K c') :=
            mul_le_mul_of_nonneg_left hbd hA₀0
        _ = A₀ * ((W : ℝ) / Nat.totient W * ‖gμ ρ2.den‖ * ‖LeanLab.PNTPort.Vinogradov.V X β‖) +
              A₀ * (W * Emaj2 W X K c') := mul_add _ _ _
        _ ≤ (2 / Real.sqrt T + PhiT N T s) + 1 / ℓ ^ 9 := add_le_add h1 h2
        _ ≤ 2 / ℓ ^ 9 + (2 / Real.sqrt T + PhiT N T s) := by
            have : 2 / ℓ ^ 9 = 1 / ℓ ^ 9 + 1 / ℓ ^ 9 := by ring
            linarith
  -- the `ψ - θ` term
  have hpsi : (Nat.totient W : ℝ) / (W * N) * (Chebyshev.psi X - Chebyshev.theta X) ≤
      1 / (4 * lN ^ 8) := by
    have hε : 0 < 1 / (4 * lN ^ 8) := by positivity
    have hNc : C ^ 2 * W / (1 / (4 * lN ^ 8)) ^ 2 ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc C ^ 2 * W = 16 * C ^ 2 * W * lN ^ 16 * (1 / (4 * lN ^ 8)) ^ 2 := by field_simp; ring
        _ ≤ N * (1 / (4 * lN ^ 8)) ^ 2 :=
            mul_le_mul_of_nonneg_right hlogpow (by positivity)
    have hsq := sqrt_err hC hε W N hNc
    have hpt : Chebyshev.psi X - Chebyshev.theta X ≤ C * Real.sqrt (W * N) := by
      refine (hC₀ _).trans ?_
      have hs : Real.sqrt X ≤ Real.sqrt (W * N) := Real.sqrt_le_sqrt hXle
      have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
      rcases le_or_gt C₀ 0 with h0 | h0
      · nlinarith [Real.sqrt_nonneg ((W : ℝ) * N)]
      · calc C₀ * Real.sqrt X ≤ C * Real.sqrt X :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
          _ ≤ C * Real.sqrt (W * N) := mul_le_mul_of_nonneg_left hs hC.le
    have hfac : (Nat.totient W : ℝ) / (W * N) ≤ 1 / N := by
      rw [div_le_div_iff₀ (by positivity) hNr]; nlinarith
    have hpt0 : 0 ≤ Chebyshev.psi X - Chebyshev.theta X := sub_nonneg.2 (Chebyshev.theta_le_psi _)
    calc (Nat.totient W : ℝ) / (W * N) * (Chebyshev.psi X - Chebyshev.theta X)
        ≤ 1 / N * (C * Real.sqrt (W * N)) := mul_le_mul hfac hpt hpt0 (by positivity)
      _ ≤ 1 / N * (1 / (4 * lN ^ 8) * N) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / (4 * lN ^ 8) := by field_simp
  -- assemble
  have hhat := hat_vs_twS hW hb hb1 s
  have hup := (abs_le.1 hhat).2
  have hℓ3 : 2 / ℓ ^ 9 ≤ 1 / (2 * lN ^ 8) := by
    have h1 : 2 / ℓ ^ 9 ≤ 2 / lN ^ 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hlN0.le hℓN 9)
    have h2 : 2 / lN ^ 9 ≤ 1 / (2 * lN ^ 8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h9 : lN ^ 9 = lN ^ 8 * lN := by ring
      rw [h9]
      nlinarith [pow_pos hlN0 8, hlN4]
    linarith
  have e1 : 1 / Real.log N ^ 8 = 1 / (2 * lN ^ 8) + 1 / (4 * lN ^ 8) + 1 / (4 * lN ^ 8) := by
    rw [← hlN]; field_simp; ring
  rw [e1]
  have : ‖hatE N (nuW W b N) s‖ ≤ A₀ * ‖twS W b N r‖ +
      (Nat.totient W : ℝ) / (W * N) * (Chebyshev.psi X - Chebyshev.theta X) := by
    rw [hA₀]; linarith
  have h14 : 0 ≤ 1 / (4 * lN ^ 8) := by positivity
  linarith

set_option maxHeartbeats 1600000 in
private theorem level17_X_bound {N : ℕ} [NeZero N] (R : Finset (ZMod N)) (T i : ℕ) (hi : 2 ^ i ≤ N) :
    (∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ * ‖Pz R (m : ℤ)‖ ^ 2) ^ 17 ≤
      ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) *
        (2 : ℝ) ^ i * (N : ℝ) ^ 16 * (R.card : ℝ) ^ 18 := by
  set k := (R.card : ℝ)
  have hcs := cs_chain17 (Ico 1 (2 ^ i)) (fun m : ℕ => ‖GT T m‖) (fun m : ℕ => ‖Pz R m‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) k (fun m _ => norm_Pz_le R m)
  have hG17 : ∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ ^ 17 ≤
      ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) *
        (2 : ℝ) ^ i := by
    have hpt : ∀ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ ^ 17 ≤
        (ST T * Real.exp 1) ^ 17 * ((3 : ℝ) ^ (Bset T m).card) ^ 17 := by
      intro m _
      have h := GT_le_omega T m
      have : ‖GT T (m : ℤ)‖ ^ 17 ≤ (ST T * (Real.exp 1 * 3 ^ (Bset T m).card)) ^ 17 :=
        pow_le_pow_left₀ (norm_nonneg _) h 17
      calc ‖GT T (m : ℤ)‖ ^ 17 ≤ (ST T * (Real.exp 1 * 3 ^ (Bset T m).card)) ^ 17 := this
        _ = (ST T * Real.exp 1) ^ 17 * ((3 : ℝ) ^ (Bset T m).card) ^ 17 := by ring
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]
    have hm := moment17 T (2 ^ i)
    have hc : 0 ≤ (ST T * Real.exp 1) ^ 17 := by have := ST_nonneg T; positivity
    calc (ST T * Real.exp 1) ^ 17 * ∑ m ∈ Ico 1 (2 ^ i), ((3 : ℝ) ^ (Bset T m).card) ^ 17
        ≤ (ST T * Real.exp 1) ^ 17 * (((2 ^ i : ℕ) : ℝ) * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hm hc
      _ = ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) *
            (2 : ℝ) ^ i := by push_cast; ring
  have hP := sum_Pz_sq_le R (2 ^ i) hi
  have hP0 : 0 ≤ ∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖Pz R (m : ℤ)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hG0 : 0 ≤ ∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ ^ 17 := sum_nonneg fun _ _ => by positivity
  have hM0 : 0 ≤ ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) *
      (2 : ℝ) ^ i := by
    have := ST_nonneg T; positivity
  calc (∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ * ‖Pz R (m : ℤ)‖ ^ 2) ^ 17
      ≤ (∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ ^ 17) * k ^ 2 *
          (∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖Pz R (m : ℤ)‖ ^ 2) ^ 16 := hcs
    _ ≤ (((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) * (2 : ℝ) ^ i) *
          k ^ 2 * ((N : ℝ) * k) ^ 16 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hG17 (sq_nonneg k))
          (pow_le_pow_left₀ hP0 hP 16) (by positivity) (by positivity)
    _ = ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) *
          (2 : ℝ) ^ i * (N : ℝ) ^ 16 * k ^ 18 := by ring

private lemma le_of_pow_le_pow17 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 17 ≤ y ^ 17) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy (by norm_num : (17 : ℕ) ≠ 0)).1 h

private theorem dyadic_geom17 (J : ℕ) (Nr Wc : ℝ) (hN0 : 0 ≤ Nr) (hN : Nr ≤ 4 * 2 ^ J)
    (hW : 0 ≤ Wc) (X : ℕ → ℝ) (hX0 : ∀ i, 0 ≤ X i)
    (hX : ∀ i ≤ J, X i ^ 17 ≤ Wc * 2 ^ i * Nr ^ 16) :
    (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1), 2 * X i ≤ 300 * Wc ^ ((1 : ℝ) / 17) := by
  set ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 17) with hρ
  have hρlo : (26 / 25 : ℝ) ≤ ρ := by
    have h : ((26 / 25 : ℝ) ^ 17) ≤ ρ ^ 17 := by
      rw [hρ, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 17)), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 h
  have hρ17 : ρ ^ 17 = 2 := by
    rw [hρ, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 17)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hρ0 : 0 < ρ := by linarith
  set Z : ℝ := Wc ^ ((1 : ℝ) / 17) with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hW _
  have hZ17 : Z ^ 17 = Wc := by
    rw [hZ, ← Real.rpow_natCast, ← Real.rpow_mul hW]; norm_num
  have hbase : (4 * 2 ^ J : ℝ) ^ ((16 : ℝ) / 17) = 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    have hleft : ((2 : ℝ) ^ J) ^ ((16 : ℝ) / 17) = (2 : ℝ) ^ ((16 : ℝ) / 17 * J) := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    have hright : ρ ^ (16 * J) = (2 : ℝ) ^ ((16 : ℝ) / 17 * J) := by
      rw [hρ, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 17)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hleft, hright]
  have hXi : ∀ i ≤ J, X i ≤ Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ρ ^ i := by
    intro i hi
    have hNr16 : Nr ^ 16 ≤ (4 * 2 ^ J : ℝ) ^ 16 := pow_le_pow_left₀ hN0 hN 16
    have hpow : (Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ρ ^ i) ^ 17 =
        Wc * 2 ^ i * (4 * 2 ^ J : ℝ) ^ 16 := by
      have hρp : (ρ ^ i) ^ 17 = (2 : ℝ) ^ i := by
        rw [← pow_mul, mul_comm, pow_mul, hρ17]
      have hρJ : (ρ ^ (16 * J)) ^ 17 = (2 : ℝ) ^ (16 * J) := by
        rw [← pow_mul, mul_comm, pow_mul, hρ17]
      have hr : (4 ^ ((16 : ℝ) / 17)) ^ 17 = (4 : ℝ) ^ 16 := by
        rw [← Real.rpow_natCast (4 ^ ((16 : ℝ) / 17)), ← Real.rpow_mul (by norm_num)]
        norm_num
      have hsplit : (Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ρ ^ i) ^ 17 =
          Z ^ 17 * (4 ^ ((16 : ℝ) / 17)) ^ 17 * (ρ ^ (16 * J)) ^ 17 * (ρ ^ i) ^ 17 := by
        rw [mul_pow, mul_pow, mul_pow]
      have hR : (4 * 2 ^ J : ℝ) ^ 16 = 4 ^ 16 * (2 : ℝ) ^ (16 * J) := by
        rw [mul_pow, ← pow_mul]
        have : J * 16 = 16 * J := by omega
        rw [this]
      rw [hsplit, hZ17, hr, hρJ, hρp, hR]
      ring
    have hBle : Wc * 2 ^ i * Nr ^ 16 ≤
        (Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ρ ^ i) ^ 17 := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hNr16 (by positivity)
    exact le_of_pow_le_pow17 (hX0 i) (by positivity) ((hX i hi).trans hBle)
  have hsum : ∑ i ∈ range (J + 1), 2 * X i ≤
      2 * Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ∑ i ∈ range (J + 1), ρ ^ i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hiJ : i ≤ J := by rw [mem_range] at hi; omega
    have := hXi i hiJ
    calc 2 * X i ≤ 2 * (Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ρ ^ i) := by linarith
      _ = 2 * Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * ρ ^ i := by ring
  have hgeom : ∑ i ∈ range (J + 1), ρ ^ i ≤ 25 * ρ ^ (J + 1) := by
    have hρne : ρ ≠ 1 := by intro h; rw [h] at hρ17; norm_num at hρ17
    rw [geom_sum_eq hρne (J + 1)]
    have hd : 0 < ρ - 1 := by linarith
    rw [div_le_iff₀ hd]
    have h25 : (25 : ℝ) * (ρ - 1) ≥ 1 := by nlinarith [hρlo]
    have hpos : 0 ≤ ρ ^ (J + 1) := by positivity
    nlinarith [mul_nonneg hpos (sub_nonneg.2 h25)]
  have hfin : ∑ i ∈ range (J + 1), 2 * X i ≤
      50 * Z * 4 ^ ((16 : ℝ) / 17) * (ρ ^ 17) ^ J * ρ := by
    calc ∑ i ∈ range (J + 1), 2 * X i
        ≤ 2 * Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * (25 * ρ ^ (J + 1)) := by
          exact hsum.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = 50 * Z * 4 ^ ((16 : ℝ) / 17) * (ρ ^ 17) ^ J * ρ := by
          have hexp : 16 * J + (J + 1) = 17 * J + 1 := by omega
          calc 2 * Z * 4 ^ ((16 : ℝ) / 17) * ρ ^ (16 * J) * (25 * ρ ^ (J + 1))
              = 50 * Z * 4 ^ ((16 : ℝ) / 17) * (ρ ^ (16 * J) * ρ ^ (J + 1)) := by ring
            _ = 50 * Z * 4 ^ ((16 : ℝ) / 17) * (ρ ^ (17 * J + 1)) := by rw [← pow_add, hexp]
            _ = 50 * Z * 4 ^ ((16 : ℝ) / 17) * ((ρ ^ 17) ^ J * ρ) := by
                rw [pow_add, pow_one, pow_mul]
            _ = _ := by ring
  calc (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1), 2 * X i
      ≤ (1 / (2 : ℝ) ^ J) * (50 * Z * 4 ^ ((16 : ℝ) / 17) * (ρ ^ 17) ^ J * ρ) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 50 * Z * 4 ^ ((16 : ℝ) / 17) * ρ := by
        rw [hρ17]
        have h2J : (0 : ℝ) < 2 ^ J := by positivity
        field_simp
    _ ≤ 50 * Z * 4 * (6 / 5) := by
        have hρhi : ρ ≤ (6 / 5 : ℝ) := by
          have h : ρ ^ 17 ≤ ((6 / 5 : ℝ) ^ 17) := by
            rw [hρ, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 17)), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h
        have h4 : (4 : ℝ) ^ ((16 : ℝ) / 17) ≤ 4 := by
          have h1 : (4 : ℝ) ^ ((16 : ℝ) / 17) ≤ (4 : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            norm_num
          simpa using h1
        calc 50 * Z * 4 ^ ((16 : ℝ) / 17) * ρ
            ≤ 50 * Z * 4 * ρ := by
              apply mul_le_mul_of_nonneg_right _ hρ0.le
              exact mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ 50 * Z * 4 * (6 / 5) := by
              apply mul_le_mul_of_nonneg_left hρhi
              positivity
    _ = 240 * Z := by ring
    _ ≤ 300 * Wc ^ ((1 : ℝ) / 17) := by
        rw [hZ]
        nlinarith [hZ0]

set_option maxHeartbeats 1600000 in
private theorem pair_sum_PhiT17 {N : ℕ} [NeZero N] (R : Finset (ZMod N)) (hN : 4 ≤ N) (T : ℕ) :
    ∑ r ∈ R, ∑ r' ∈ R, PhiT N T (r - r') ≤
      32 * (((Jn N + 1 : ℕ) : ℝ) * T * (R.card : ℝ) ^ 2 / 2 ^ Jn N +
            300 * (((ST T * Real.exp 1) ^ 17 *
              Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) * (R.card : ℝ) ^ 18) ^ ((1 : ℝ) / 17)) +
        8 * T * (R.card : ℝ) ^ 2 / N := by
  obtain ⟨hJ1, hJ2⟩ := Jn_spec N hN
  set J := Jn N
  set k := (R.card : ℝ)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpt : ∀ s : ZMod N, PhiT N T s ≤
      32 * ∑ j ∈ Fs T, wF j * Kd N (thetaN N s - bF j) + 8 * T / N := by
    intro s
    unfold PhiT
    have h1 : ∑ j ∈ Fs T, wF j * psiN N (thetaN N s - bF j) ≤
        ∑ j ∈ Fs T, wF j * (32 * Kd N (thetaN N s - bF j) + 8 / N) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (psi_le_Kd N hN _) (wF_nonneg j)
    have h2 : ∑ j ∈ Fs T, wF j * (32 * Kd N (thetaN N s - bF j) + 8 / N) =
        32 * ∑ j ∈ Fs T, wF j * Kd N (thetaN N s - bF j) + (8 / N) * ∑ j ∈ Fs T, wF j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h3 : (8 / (N : ℝ)) * ∑ j ∈ Fs T, wF j ≤ 8 * T / N := by
      rw [div_mul_eq_mul_div, mul_comm]
      apply div_le_div_of_nonneg_right _ hNr.le
      nlinarith [sum_wF_le T]
    linarith
  have hKd : ∑ r ∈ R, ∑ r' ∈ R, ∑ j ∈ Fs T, wF j * Kd N (thetaN N (r - r') - bF j) =
      (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1),
        ∑ j ∈ Fs T, wF j * ∑ r ∈ R, ∑ r' ∈ R, fej (2 ^ i) (thetaN N (r - r') - bF j) := by
    unfold Kd
    simp only [mul_sum]
    rw [sum4_comm, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun r' _ => ?_
    ring
  set X : ℕ → ℝ := fun i => ∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ * ‖Pz R (m : ℤ)‖ ^ 2 with hXdef
  have hX0 : ∀ i, 0 ≤ X i := fun i => sum_nonneg fun _ _ => by positivity
  have hlev : ∑ i ∈ range (J + 1),
      ∑ j ∈ Fs T, wF j * ∑ r ∈ R, ∑ r' ∈ R, fej (2 ^ i) (thetaN N (r - r') - bF j) ≤
      ∑ i ∈ range (J + 1), (T * k ^ 2 + 2 * X i) :=
    sum_le_sum fun i _ => level_bound R T i
  have hgeo : (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1), 2 * X i ≤
      300 * (((ST T * Real.exp 1) ^ 17 *
        Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) * k ^ 18) ^ ((1 : ℝ) / 17) := by
    apply dyadic_geom17 J N (((ST T * Real.exp 1) ^ 17 *
        Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) * k ^ 18) (Nat.cast_nonneg _)
      (by have : (N : ℝ) < 2 ^ (J + 2) := by exact_mod_cast hJ2
          rw [pow_add] at this; linarith)
      (by have := ST_nonneg T; positivity) X hX0
    intro i hi
    have h2i : 2 ^ i ≤ N := by
      have : 2 ^ i ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h := level17_X_bound R T i h2i
    simp only [X]
    calc (∑ m ∈ Ico (1 : ℕ) (2 ^ i), ‖GT T (m : ℤ)‖ * ‖Pz R (m : ℤ)‖ ^ 2) ^ 17
        ≤ ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) *
            (2 : ℝ) ^ i * (N : ℝ) ^ 16 * (R.card : ℝ) ^ 18 := h
      _ = (((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) * k ^ 18) *
            (2 : ℝ) ^ i * (N : ℝ) ^ 16 := by ring
  have hsplit : ∑ i ∈ range (J + 1), (T * k ^ 2 + 2 * X i) =
      ((J + 1 : ℕ) : ℝ) * T * k ^ 2 + ∑ i ∈ range (J + 1), 2 * X i := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have hKdb : ∑ r ∈ R, ∑ r' ∈ R, ∑ j ∈ Fs T, wF j * Kd N (thetaN N (r - r') - bF j) ≤
      ((J + 1 : ℕ) : ℝ) * T * k ^ 2 / 2 ^ J +
        300 * (((ST T * Real.exp 1) ^ 17 *
          Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) * k ^ 18) ^ ((1 : ℝ) / 17) := by
    rw [hKd]
    calc (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1),
          ∑ j ∈ Fs T, wF j * ∑ r ∈ R, ∑ r' ∈ R, fej (2 ^ i) (thetaN N (r - r') - bF j)
        ≤ (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1), (T * k ^ 2 + 2 * X i) :=
          mul_le_mul_of_nonneg_left hlev (by positivity)
      _ = ((J + 1 : ℕ) : ℝ) * T * k ^ 2 / 2 ^ J +
            (1 / (2 : ℝ) ^ J) * ∑ i ∈ range (J + 1), 2 * X i := by
          rw [hsplit]; ring
      _ ≤ _ := by linarith
  calc ∑ r ∈ R, ∑ r' ∈ R, PhiT N T (r - r')
      ≤ ∑ r ∈ R, ∑ r' ∈ R, (32 * ∑ j ∈ Fs T, wF j * Kd N (thetaN N (r - r') - bF j) +
          8 * T / N) := sum_le_sum fun r _ => sum_le_sum fun r' _ => hpt _
    _ = 32 * ∑ r ∈ R, ∑ r' ∈ R, ∑ j ∈ Fs T, wF j * Kd N (thetaN N (r - r') - bF j) +
          8 * T * k ^ 2 / N := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1600000 in
private theorem dichotomy17 (k δ A C Z M E : ℝ) (hk : 0 ≤ k) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hZ0 : 0 ≤ Z) (hZ17 : Z ^ 17 = M * k ^ 18)
    (h : (k * δ) ^ 2 ≤ A ^ 2 * k + A * k ^ 2 * E + 9600 * A * C * Z)
    (hE : A * E ≤ δ ^ 2 / 4) :
    k * δ ^ 2 ≤ 4 * A ^ 2 ∨ k ^ 16 * δ ^ 34 ≤ (25600 * A * C) ^ 17 * M := by
  have hk2 : A * k ^ 2 * E ≤ k ^ 2 * (δ ^ 2 / 4) := by
    have := mul_le_mul_of_nonneg_left hE (sq_nonneg k)
    nlinarith
  have h' : 3 / 4 * (k ^ 2 * δ ^ 2) ≤ A ^ 2 * k + 9600 * A * C * Z := by nlinarith
  rcases le_or_gt (9600 * A * C * Z) (A ^ 2 * k) with h1 | h1
  · left
    rcases hk.eq_or_lt with h0 | hpos
    · rw [← h0]; simp; positivity
    · have : 3 / 4 * (k ^ 2 * δ ^ 2) ≤ 2 * A ^ 2 * k := by linarith
      have : k * (3 / 4 * (k * δ ^ 2)) ≤ k * (2 * A ^ 2) := by nlinarith
      have := le_of_mul_le_mul_left this hpos
      nlinarith
  · right
    set c₀ := 19200 * A * C
    have h2 : 3 / 4 * (k ^ 2 * δ ^ 2) ≤ c₀ * Z := by simp only [c₀]; linarith
    have hc0 : 0 ≤ c₀ := by positivity
    have h3 : (3 / 4 * (k ^ 2 * δ ^ 2)) ^ 17 ≤ (c₀ * Z) ^ 17 :=
      pow_le_pow_left₀ (by positivity) h2 17
    rw [show (c₀ * Z) ^ 17 = c₀ ^ 17 * (M * k ^ 18) by rw [mul_pow, hZ17]] at h3
    rcases hk.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
      have : 0 ≤ M := by
        by_contra hM; push Not at hM
        have hZ : Z = 0 := by
          have : Z ^ 17 = 0 := by rw [hZ17, ← h0]; ring
          exact pow_eq_zero_iff (by norm_num) |>.1 this
        rw [hZ, ← h0] at h1; simp at h1
      positivity
    · have hk18 : 0 < k ^ 18 := by positivity
      have e1 : (3 / 4 * (k ^ 2 * δ ^ 2)) ^ 17 =
          (3 / 4) ^ 17 * k ^ 18 * (k ^ 16 * δ ^ 34) := by ring
      have e2 : c₀ ^ 17 * (M * k ^ 18) = k ^ 18 * (c₀ ^ 17 * M) := by ring
      rw [e1, e2] at h3
      have h4 : (3 / 4) ^ 17 * (k ^ 16 * δ ^ 34) ≤ c₀ ^ 17 * M := by
        have : k ^ 18 * ((3 / 4) ^ 17 * (k ^ 16 * δ ^ 34)) ≤ k ^ 18 * (c₀ ^ 17 * M) := by
          linarith
        exact le_of_mul_le_mul_left this hk18
      have e3 : (25600 * A * C) ^ 17 = (4 / 3) ^ 17 * c₀ ^ 17 := by
        simp only [c₀]; rw [← mul_pow]; ring
      rw [e3]
      have : (4 / 3 : ℝ) ^ 17 * ((3 / 4) ^ 17 * (k ^ 16 * δ ^ 34)) = k ^ 16 * δ ^ 34 := by ring
      nlinarith [pow_pos (show (0 : ℝ) < 4 / 3 by norm_num) 17]

set_option maxHeartbeats 1600000 in
private theorem spec_dichotomy17 {N : ℕ} [NeZero N] (hN : 4 ≤ N) (R : Finset (ZMod N))
    (F : ZMod N → ℝ) (A C η δ : ℝ) (T : ℕ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hδ : 0 < δ) (hF0 : F 0 ≤ A)
    (hmaj : ∀ s : ZMod N, s ≠ 0 → F s ≤ η + C * PhiT N T s)
    (htt : ((R.card : ℝ) * δ) ^ 2 ≤ A * ∑ r ∈ R, ∑ r' ∈ R, F (r - r'))
    (hE : A * (η + C * (32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N)) ≤ δ ^ 2 / 4) :
    (R.card : ℝ) * δ ^ 2 ≤ 4 * A ^ 2 ∨
      (R.card : ℝ) ^ 16 * δ ^ 34 ≤ (25600 * A * C) ^ 17 *
        ((ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)) := by
  set k := (R.card : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hpt : ∀ r ∈ R, ∀ r' ∈ R,
      F (r - r') ≤ (if r = r' then A else 0) + (η + C * PhiT N T (r - r')) := by
    intro r _ r' _
    by_cases h : r = r'
    · subst h
      rw [sub_self, if_pos rfl]
      have : 0 ≤ η + C * PhiT N T 0 := add_nonneg hη (mul_nonneg hC (PhiT_nonneg T 0))
      linarith
    · rw [if_neg h, zero_add]; exact hmaj _ (sub_ne_zero.2 h)
  have hsumF : ∑ r ∈ R, ∑ r' ∈ R, F (r - r') ≤
      k * A + k ^ 2 * η + C * ∑ r ∈ R, ∑ r' ∈ R, PhiT N T (r - r') := by
    calc ∑ r ∈ R, ∑ r' ∈ R, F (r - r')
        ≤ ∑ r ∈ R, ∑ r' ∈ R, ((if r = r' then A else 0) + (η + C * PhiT N T (r - r'))) :=
          sum_le_sum fun r hr => sum_le_sum fun r' hr' => hpt r hr r' hr'
      _ = ∑ r ∈ R, (A + (k * η + C * ∑ r' ∈ R, PhiT N T (r - r'))) := by
          refine sum_congr rfl fun r hr => ?_
          rw [sum_add_distrib, sum_ite_eq R r (fun _ => A), if_pos hr, sum_add_distrib,
            sum_const, nsmul_eq_mul, mul_sum]
      _ = k * A + k ^ 2 * η + C * ∑ r ∈ R, ∑ r' ∈ R, PhiT N T (r - r') := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_const,
            nsmul_eq_mul, ← mul_sum]
          ring
  have hPhi := pair_sum_PhiT17 R hN T
  set M17 := (ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p)
  set Z := (M17 * k ^ 18) ^ ((1 : ℝ) / 17) with hZ
  have hM0 : 0 ≤ M17 := by have := ST_nonneg T; positivity
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg (by positivity) _
  have hZ17 : Z ^ 17 = M17 * k ^ 18 := by
    rw [hZ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set E := η + C * (32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N)
  have hmain : (k * δ) ^ 2 ≤ A ^ 2 * k + A * k ^ 2 * E + 9600 * A * C * Z := by
    have h1 : A * ∑ r ∈ R, ∑ r' ∈ R, F (r - r') ≤
        A * (k * A + k ^ 2 * η + C * (32 * (((Jn N + 1 : ℕ) : ℝ) * T * k ^ 2 / 2 ^ Jn N +
          300 * Z) + 8 * T * k ^ 2 / N)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      refine hsumF.trans ?_
      have := mul_le_mul_of_nonneg_left hPhi hC
      linarith
    have e : A * (k * A + k ^ 2 * η + C * (32 * (((Jn N + 1 : ℕ) : ℝ) * T * k ^ 2 / 2 ^ Jn N +
          300 * Z) + 8 * T * k ^ 2 / N)) = A ^ 2 * k + A * k ^ 2 * E + 9600 * A * C * Z := by
      simp only [E]; ring
    linarith
  exact dichotomy17 k δ A C Z M17 E hk hδ hA hC hZ0 hZ17 hmain hE

private lemma eventually_log25_div (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Real.log N ^ 25 / N ≤ ε := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 25 one_ne_zero
  have h2 := h.comp tendsto_natCast_atTop_atTop
  have h3 := (h2.eventually (gt_mem_nhds hε))
  rw [Filter.eventually_atTop] at h3
  obtain ⟨N₀, hN₀⟩ := h3
  refine ⟨N₀, fun N hN => ?_⟩
  have := hN₀ N hN
  simp only [Function.comp, one_mul, add_zero] at this
  exact this.le

set_option maxHeartbeats 1600000 in
private theorem large_spectrum_mid_nine_quarters_proof :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ z₁ : ℕ, ∀ z : ℕ, z₁ ≤ z →
      ∀ b : ℕ, b < primorial z → Nat.Coprime b (primorial z) → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ [NeZero N],
        N.Prime → N₀ ≤ N → ∀ f : ZMod N → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n) →
          ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            K * δ ^ (-(9 / 4 : ℝ)) < 2 * Real.log ((primorial z : ℝ) * N) * δ ^ (-(2 : ℝ)) →
            ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
  obtain ⟨C, hC, z₁, hmaj⟩ := nuMajorant_unbounded8
  obtain ⟨C₂, hC₂, hMT⟩ := MT17_le_sqrt
  set c₁ : ℝ := 1024 * C ^ 2 + 4 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set D : ℝ := (25600 * 2 * C) ^ 17 * C₂ * Real.sqrt c₁ with hDdef
  have hD0 : 0 < D := by positivity
  set K : ℝ := 16 + D ^ ((1 : ℝ) / 16) with hKdef
  have hK16 : (16 : ℝ) ≤ K := by
    rw [hKdef]; have : 0 ≤ D ^ ((1 : ℝ) / 16) := Real.rpow_nonneg hD0.le _; linarith
  have hK0 : 0 < K := by linarith
  have hKD : D ^ ((1 : ℝ) / 16) ≤ K := by rw [hKdef]; linarith
  refine ⟨1, one_pos, K, hK0, max z₁ 2, fun z hz b hb hcop => ?_⟩
  have hz1 : z₁ ≤ z := le_trans (le_max_left _ _) hz
  have hz2 : 2 ≤ z := le_trans (le_max_right _ _) hz
  set W := primorial z with hW
  obtain ⟨Na, hNa⟩ := hmaj z hz1 b hb hcop
  obtain ⟨Nc, hNc⟩ := nu_avg_close W b hb hcop 1 one_pos
  obtain ⟨Nd, hNd⟩ := eventually_log25_div (1 / (C * c₁ * 4 ^ 16 * 256)) (by positivity)
  refine ⟨max (max Na Nc) (max Nd (max W 4)), fun N _ hNp hN f hf δ hδ hδ₀ hwin => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNc' : Nc ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNd' : Nd ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNW : W ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  set ν := nuW W b N with hν
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hNr0 : (0 : ℝ) < N := by linarith
  have hW1 : 1 ≤ W := primorial_pos z
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hWN : (W : ℝ) ≤ N := by exact_mod_cast hNW
  set lN := Real.log N with hlN
  have hlN1 : 1 ≤ lN := by
    rw [hlN, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hlN0 : 0 < lN := by linarith
  set L := Real.log ((W : ℝ) * N) with hL
  have hL0 : 0 < L := Real.log_pos (by nlinarith)
  have hL2 : L ≤ 2 * lN := by
    rw [hL, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) hWN
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  -- window gives `K/(4 log N) < δ^{1/4}`
  have hwin' : K * δ ^ (-(1 / 4 : ℝ)) < 2 * L := by
    have e : δ ^ (-(9 / 4 : ℝ)) = δ ^ (-(2 : ℝ)) * δ ^ (-(1 / 4 : ℝ)) := by
      rw [show -(9 / 4 : ℝ) = -(2 : ℝ) + -(1 / 4 : ℝ) by norm_num, Real.rpow_add hδ]
    have hpos2 : 0 < δ ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hδ _
    have h := hwin
    rw [e] at h
    have h' : (K * δ ^ (-(1 / 4 : ℝ))) * δ ^ (-(2 : ℝ)) < (2 * L) * δ ^ (-(2 : ℝ)) := by
      calc (K * δ ^ (-(1 / 4 : ℝ))) * δ ^ (-(2 : ℝ))
          = K * (δ ^ (-(2 : ℝ)) * δ ^ (-(1 / 4 : ℝ))) := by ring
        _ < 2 * L * δ ^ (-(2 : ℝ)) := h
        _ = (2 * L) * δ ^ (-(2 : ℝ)) := by ring
    exact lt_of_mul_lt_mul_right h' hpos2.le
  have hδ14 : K / (2 * L) < δ ^ ((1 : ℝ) / 4) := by
    have hpos14 : 0 < δ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hδ _
    have h2L : 0 < 2 * L := by linarith
    have h := mul_lt_mul_of_pos_right hwin' hpos14
    have h1 : δ ^ (-(1 / 4 : ℝ)) * δ ^ ((1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hδ]; norm_num
    have hKlt : K < 2 * L * δ ^ ((1 : ℝ) / 4) := by
      calc K = K * (δ ^ (-(1 / 4 : ℝ)) * δ ^ ((1 : ℝ) / 4)) := by rw [h1, mul_one]
        _ = (K * δ ^ (-(1 / 4 : ℝ))) * δ ^ ((1 : ℝ) / 4) := by ring
        _ < (2 * L) * δ ^ ((1 : ℝ) / 4) := h
    rw [div_lt_iff₀ h2L]
    linarith
  have hδlow4 : (K / (4 * lN)) ^ 4 < δ := by
    have hden : 2 * L ≤ 4 * lN := by linarith
    have hle : K / (4 * lN) ≤ K / (2 * L) :=
      div_le_div_of_nonneg_left hK0.le (by positivity) hden
    have hlt : K / (4 * lN) < δ ^ ((1 : ℝ) / 4) := lt_of_le_of_lt hle hδ14
    have h4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    have hδpow : (δ ^ ((1 : ℝ) / 4)) ^ 4 = δ := by
      rw [← Real.rpow_natCast (δ ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hδ.le]
      norm_num
    have h4' : (K / (4 * lN)) ^ 4 < δ := by
      have := h4
      rwa [hδpow] at this
    exact h4'
  have hδ2low : 64 / lN ^ 8 ≤ δ ^ 2 := by
    have h2 : (K / (4 * lN)) ^ 8 < δ ^ 2 := by
      have hsq := pow_lt_pow_left₀ hδlow4 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
      rwa [show ((K / (4 * lN)) ^ 4) ^ 2 = (K / (4 * lN)) ^ 8 by ring] at hsq
    have h4eq : (K / (4 * lN)) ^ 8 = K ^ 8 / (4 ^ 8 * lN ^ 8) := by
      rw [div_pow, mul_pow]
    rw [h4eq] at h2
    have hK8 : (16 : ℝ) ^ 8 ≤ K ^ 8 := pow_le_pow_left₀ (by norm_num) hK16 8
    have hposden : (0 : ℝ) < 4 ^ 8 * lN ^ 8 := by positivity
    have h5 : (16 : ℝ) ^ 8 / (4 ^ 8 * lN ^ 8) ≤ K ^ 8 / (4 ^ 8 * lN ^ 8) :=
      div_le_div_of_nonneg_right hK8 hposden.le
    have h6 : (16 : ℝ) ^ 8 / (4 ^ 8 * lN ^ 8) = 65536 / lN ^ 8 := by
      have hl8 : (0 : ℝ) < lN ^ 8 := by positivity
      field_simp
      norm_num
    rw [h6] at h5
    have hl8 : (0 : ℝ) < lN ^ 8 := by positivity
    have h7 : 65536 / lN ^ 8 < δ ^ 2 := lt_of_le_of_lt h5 h2
    have h64 : (64 : ℝ) / lN ^ 8 ≤ 65536 / lN ^ 8 :=
      div_le_div_of_nonneg_right (by norm_num) hl8.le
    linarith
  -- the majorant error and the choice of `T`
  set η := 1 / lN ^ 8 + C / Real.sqrt (⌈1024 * C ^ 2 / δ ^ 4⌉₊ + 3) with hη
  set T : ℕ := ⌈1024 * C ^ 2 / δ ^ 4⌉₊ + 3 with hT
  have hηdef : η = 1 / lN ^ 8 + C / Real.sqrt T := by rw [hη, hT]; push_cast; ring
  have hT3 : 3 ≤ T := by omega
  have hT1 : 1 ≤ T := by omega
  have hδ4 : 0 < δ ^ 4 := by positivity
  have hTlow : 1024 * C ^ 2 / δ ^ 4 ≤ (T : ℝ) := by
    have := Nat.le_ceil (1024 * C ^ 2 / δ ^ 4)
    simp only [T]; push_cast; linarith
  have hTup : (T : ℝ) ≤ c₁ / δ ^ 4 := by
    have h1 : (⌈1024 * C ^ 2 / δ ^ 4⌉₊ : ℝ) < 1024 * C ^ 2 / δ ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 : ℝ) ≤ 4 / δ ^ 4 := by
      rw [le_div_iff₀ hδ4]
      have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
      linarith
    simp only [T]; push_cast
    rw [hc₁, add_div]
    linarith
  have hη0 : 0 ≤ η := by
    rw [hηdef]; positivity
  have hE1 : 2 * (1 / lN ^ 8) ≤ δ ^ 2 / 16 := by
    have h64 := hδ2low
    have hp : (0 : ℝ) < lN ^ 8 := by positivity
    have h1 : 2 * (1 / lN ^ 8) = (2 / 64) * (64 / lN ^ 8) := by ring
    rw [h1]
    calc (2 / 64 : ℝ) * (64 / lN ^ 8) ≤ (2 / 64 : ℝ) * δ ^ 2 :=
          mul_le_mul_of_nonneg_left h64 (by norm_num)
      _ ≤ δ ^ 2 / 16 := by nlinarith [sq_nonneg δ]
  have hE2 : 2 * (C / Real.sqrt T) ≤ δ ^ 2 / 16 := by
    have hsq : 32 * C / δ ^ 2 ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      calc (32 * C / δ ^ 2) ^ 2 = 1024 * C ^ 2 / δ ^ 4 := by ring
        _ ≤ (T : ℝ) := hTlow
    have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 (by positivity)
    have : C / Real.sqrt T ≤ δ ^ 2 / 32 := by
      rw [div_le_iff₀ hsT]
      have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ δ ^ 2 / 32 by positivity)
      have e : δ ^ 2 / 32 * (32 * C / δ ^ 2) = C := by field_simp
      linarith
    linarith
  -- `1/δ^4` bound
  have hδinv4 : 1 / δ ^ 4 ≤ 4 ^ 16 * lN ^ 16 := by
    have hpos1 : 0 < (K / (4 * lN)) ^ 4 := by positivity
    have hinv : 1 / δ < 1 / ((K / (4 * lN)) ^ 4) := one_div_lt_one_div_of_lt hpos1 hδlow4
    have hinv' : 1 / ((K / (4 * lN)) ^ 4) = (4 * lN / K) ^ 4 := by
      simp only [div_pow]
      field_simp
    have h14 : 1 / δ ^ 4 < ((4 * lN / K) ^ 4) ^ 4 := by
      have := pow_lt_pow_left₀ hinv (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
      have e : (1 / δ) ^ 4 = 1 / δ ^ 4 := by rw [div_pow, one_pow]
      rwa [e, hinv'] at this
    have hle : ((4 * lN / K) ^ 4) ^ 4 ≤ 4 ^ 16 * lN ^ 16 := by
      have hKeq : ((4 * lN / K) ^ 4) ^ 4 = (4 * lN) ^ 16 / K ^ 16 := by
        rw [← pow_mul, div_pow]
      rw [hKeq]
      have hK16' : (1 : ℝ) ≤ K ^ 16 := one_le_pow₀ (by linarith)
      have hden : 1 ≤ K ^ 16 := hK16'
      calc (4 * lN) ^ 16 / K ^ 16 ≤ (4 * lN) ^ 16 / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 4 ^ 16 * lN ^ 16 := by rw [mul_pow]; ring
    linarith
  have hTbound : (T : ℝ) ≤ c₁ * 4 ^ 16 * lN ^ 16 := by
    calc (T : ℝ) ≤ c₁ / δ ^ 4 := hTup
      _ = c₁ * (1 / δ ^ 4) := by ring
      _ ≤ c₁ * (4 ^ 16 * lN ^ 16) := mul_le_mul_of_nonneg_left hδinv4 hc₁0.le
      _ = c₁ * 4 ^ 16 * lN ^ 16 := by ring
  obtain ⟨_, hJ2⟩ := Jn_spec N hN4
  have hJ2r : (N : ℝ) < 4 * 2 ^ Jn N := by
    have : (N : ℝ) < 2 ^ (Jn N + 2) := by exact_mod_cast hJ2
    rw [pow_add] at this; linarith
  have h2J0 : (0 : ℝ) < 2 ^ Jn N := by positivity
  have hJlog := Jn_succ_le_log N hN4
  have hE3 : 2 * (C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N))) ≤ δ ^ 2 / 8 := by
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hinv : 1 / (2 : ℝ) ^ Jn N ≤ 4 / N := by
      rw [div_le_div_iff₀ h2J0 hNr0]; linarith
    have ha : ((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N ≤ 8 * c₁ * 4 ^ 16 * lN ^ 17 / N := by
      calc ((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N
          = ((Jn N + 1 : ℕ) : ℝ) * T * (1 / 2 ^ Jn N) := by ring
        _ ≤ (2 * lN) * (c₁ * 4 ^ 16 * lN ^ 16) * (4 / N) := by
            apply mul_le_mul (mul_le_mul hJlog hTbound hT0 (by positivity)) hinv (by positivity)
              (by positivity)
        _ = 8 * c₁ * 4 ^ 16 * lN ^ 17 / N := by ring
    have hb : 8 * (T : ℝ) / N ≤ 8 * c₁ * 4 ^ 16 * lN ^ 17 / N := by
      apply div_le_div_of_nonneg_right _ hNr0.le
      have h17 : lN ^ 16 ≤ lN ^ 17 := by
        calc lN ^ 16 = lN ^ 16 * 1 := by ring
          _ ≤ lN ^ 16 * lN := mul_le_mul_of_nonneg_left hlN1 (by positivity)
          _ = lN ^ 17 := by ring
      calc 8 * (T : ℝ) ≤ 8 * (c₁ * 4 ^ 16 * lN ^ 16) :=
            mul_le_mul_of_nonneg_left hTbound (by norm_num)
        _ = 8 * c₁ * 4 ^ 16 * lN ^ 16 := by ring
        _ ≤ 8 * c₁ * 4 ^ 16 * lN ^ 17 := by
            apply mul_le_mul_of_nonneg_left h17 (by positivity)
    have hsum : ((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N + 8 * T / N ≤
        16 * c₁ * 4 ^ 16 * lN ^ 17 / N := by
      have e : 8 * c₁ * 4 ^ 16 * lN ^ 17 / N + 8 * c₁ * 4 ^ 16 * lN ^ 17 / N =
          16 * c₁ * 4 ^ 16 * lN ^ 17 / N := by ring
      linarith
    have hNd25 := hNd N hNd'
    have hd25 : C * c₁ * 4 ^ 16 * 256 * (lN ^ 25 / N) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hNd25 (by positivity : 0 ≤ C * c₁ * 4 ^ 16 * 256)
      have e : C * c₁ * 4 ^ 16 * 256 * (1 / (C * c₁ * 4 ^ 16 * 256)) = 1 := by
        field_simp
      linarith
    have hbound : C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N)) ≤
        4 / lN ^ 8 := by
      have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ C * 32)
      have e1 : C * (32 * (16 * c₁ * 4 ^ 16 * lN ^ 17 / N)) =
          512 * (C * c₁ * 4 ^ 16 * 256) * (lN ^ 25 / N) / (256 * lN ^ 8) := by
        field_simp; ring
      have hpos : (0 : ℝ) < lN ^ 8 := by positivity
      have h2 : C * (32 * (16 * c₁ * 4 ^ 16 * lN ^ 17 / N)) ≤
          4 / lN ^ 8 := by
        rw [e1]
        have hmul : (C * c₁ * 4 ^ 16 * 256) * (lN ^ 25 / N) ≤ 1 := by linarith
        have hnum : 512 * ((C * c₁ * 4 ^ 16 * 256) * (lN ^ 25 / N)) ≤ 512 := by
          simpa using mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 512)
        rw [show 512 * (C * c₁ * 4 ^ 16 * 256) * (lN ^ 25 / N) =
            512 * ((C * c₁ * 4 ^ 16 * 256) * (lN ^ 25 / N)) by ring]
        rw [div_le_iff₀ (show (0 : ℝ) < 256 * lN ^ 8 by positivity)]
        have hrhs : 4 / lN ^ 8 * (256 * lN ^ 8) = 1024 := by field_simp; norm_num
        rw [hrhs]
        linarith
      have hsum' : 32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N ≤
          32 * (16 * c₁ * 4 ^ 16 * lN ^ 17 / N) := by
        have hY0 : 0 ≤ (8 * (T : ℝ) / N) := by positivity
        have hone : 8 * (T : ℝ) / N ≤ 32 * (8 * (T : ℝ) / N) := by nlinarith [hY0]
        calc 32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N
            ≤ 32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 32 * (8 * (T : ℝ) / N) := by
              linarith
          _ = 32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N + 8 * (T : ℝ) / N) := by ring
          _ ≤ 32 * (16 * c₁ * 4 ^ 16 * lN ^ 17 / N) :=
              mul_le_mul_of_nonneg_left hsum (by norm_num)
      calc C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N))
          ≤ C * (32 * (16 * c₁ * 4 ^ 16 * lN ^ 17 / N)) :=
            mul_le_mul_of_nonneg_left hsum' hC.le
        _ ≤ 4 / lN ^ 8 := h2
    have hδ2ge : 8 / lN ^ 8 ≤ δ ^ 2 / 8 := by
      have h64 := hδ2low
      have h1 : 8 / lN ^ 8 = (1 / 8 : ℝ) * (64 / lN ^ 8) := by ring
      rw [h1]
      calc (1 / 8 : ℝ) * (64 / lN ^ 8) ≤ (1 / 8 : ℝ) * δ ^ 2 :=
            mul_le_mul_of_nonneg_left h64 (by norm_num)
        _ = δ ^ 2 / 8 := by ring
    have hfinal : 2 * (C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N))) ≤
        8 / lN ^ 8 := by
      calc 2 * (C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N)))
          ≤ 2 * (4 / lN ^ 8) := mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = 8 / lN ^ 8 := by ring
    linarith
  have hE : 2 * (η + C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N))) ≤ δ ^ 2 / 4 := by
    have hηeq : η = 1 / lN ^ 8 + C / Real.sqrt T := hηdef
    have h2η : 2 * η ≤ δ ^ 2 / 8 := by
      rw [hηeq]; linarith [hE1, hE2]
    have hrest : 2 * (C * ((32 * (((Jn N + 1 : ℕ) : ℝ) * T / 2 ^ Jn N) + 8 * T / N))) ≤ δ ^ 2 / 8 := hE3
    linarith
  -- the average and the majorant
  have hA : avg N ν ≤ 2 := by
    have := hNc N hNc'
    linarith [(abs_le.1 this).2]
  have hmajN := hNa N hNp hNa' T hT1
  set S := univ.filter (fun r : ZMod N => δ ≤ ‖hatE N f r‖) with hSdef
  have htt := tt_pairs f ν hf 2 hA δ hδ S (fun r hr => (mem_filter.1 hr).2)
  have havg0 : 0 ≤ avg N ν := by
    unfold avg
    exact mul_nonneg (by positivity) (sum_nonneg fun n _ => nuW_nonneg _ _ _ n)
  have hF0 : ‖hatE N ν 0‖ ≤ 2 := by
    rw [hatE_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg havg0]
    exact hA
  have hmaj' : ∀ s : ZMod N, s ≠ 0 → ‖hatE N ν s‖ ≤ η + C * PhiT N T s := by
    intro s hs
    simpa only [hηdef] using hmajN s hs
  have hdich := spec_dichotomy17 hN4 S (fun s => ‖hatE N ν s‖) 2 C η δ T (by norm_num) hC.le hη0 hδ
    hF0 hmaj' htt hE
  set k := (S.card : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  rw [hk]
  rcases hdich with h1 | h2
  · -- `k δ² ≤ 16`
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hk16 : k ≤ 16 / δ ^ 2 := by
      rw [le_div_iff₀ hδ2]; nlinarith
    have hpow : δ ^ (-(2 : ℝ)) ≤ δ ^ (-(9 / 4 : ℝ)) := by
      have e1 : δ ^ (-(2 : ℝ)) = 1 / δ ^ 2 := by rw [Real.rpow_neg hδ.le]; norm_cast; ring
      have e2 : δ ^ (-(9 / 4 : ℝ)) = δ ^ (-(2 : ℝ)) * δ ^ (-(1 / 4 : ℝ)) := by
        rw [show -(9 / 4 : ℝ) = -(2 : ℝ) + -(1 / 4 : ℝ) by norm_num, Real.rpow_add hδ]
      have hge : 1 ≤ δ ^ (-(1 / 4 : ℝ)) := by
        have hpos : 0 < δ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hδ _
        have hle : δ ^ ((1 : ℝ) / 4) ≤ 1 := by
          have := Real.rpow_le_rpow hδ.le hδ1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          simpa using this
        rw [Real.rpow_neg hδ.le, inv_eq_one_div, one_le_div hpos]
        exact hle
      rw [e2]
      calc δ ^ (-(2 : ℝ)) = δ ^ (-(2 : ℝ)) * 1 := by ring
        _ ≤ δ ^ (-(2 : ℝ)) * δ ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hδ.le _)
    have hle : 16 / δ ^ 2 ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
      have e : 16 / δ ^ 2 = 16 * δ ^ (-(2 : ℝ)) := by
        have hpow : δ ^ (2 : ℝ) = δ ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [Real.rpow_neg hδ.le, hpow, div_eq_mul_inv]
      rw [e]
      calc 16 * δ ^ (-(2 : ℝ)) ≤ 16 * δ ^ (-(9 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hδ.le _)
            exact hK16
    linarith
  · -- `k^16 δ^34 ≤ D / δ^2`
    set M17 := (ST T * Real.exp 1) ^ 17 * Real.exp (129140162 * ∑ p ∈ PT T, (1 : ℝ) / p) with hM17
    have hM0 : 0 ≤ M17 := by have := ST_nonneg T; positivity
    have hMbound : M17 ≤ C₂ * Real.sqrt T := hMT T hT3
    have hsqrt : Real.sqrt T ≤ Real.sqrt c₁ / δ ^ 2 := by
      have := Real.sqrt_le_sqrt hTup
      rw [Real.sqrt_div' _ hδ4.le, show δ ^ 4 = (δ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at this
      exact this
    have hB : (25600 * 2 * C) ^ 17 * M17 ≤ D / δ ^ 2 := by
      calc (25600 * 2 * C) ^ 17 * M17
          ≤ (25600 * 2 * C) ^ 17 * (C₂ * Real.sqrt T) :=
            mul_le_mul_of_nonneg_left hMbound (by positivity)
        _ ≤ (25600 * 2 * C) ^ 17 * (C₂ * (Real.sqrt c₁ / δ ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsqrt hC₂.le
        _ = D / δ ^ 2 := by rw [hDdef]; ring
    have h2' : k ^ 16 * δ ^ 34 ≤ D / δ ^ 2 := h2.trans hB
    have h3 : k ^ 16 * δ ^ 36 ≤ D := by
      rw [le_div_iff₀ (by positivity : 0 < δ ^ 2)] at h2'
      calc k ^ 16 * δ ^ 36 = (k ^ 16 * δ ^ 34) * δ ^ 2 := by ring
        _ ≤ D := h2'
    have hroot : k ≤ D ^ ((1 : ℝ) / 16) * δ ^ (-(9 / 4 : ℝ)) := by
      have hy0' : 0 ≤ D ^ ((1 : ℝ) / 16) * δ ^ (-(9 / 4 : ℝ)) := by positivity
      have hpow := (pow_le_pow_iff_left₀ hk0 hy0' (by norm_num : (16 : ℕ) ≠ 0)).1
      apply hpow
      have hY16 : (D ^ ((1 : ℝ) / 16) * δ ^ (-(9 / 4 : ℝ))) ^ 16 = D / δ ^ 36 := by
        rw [mul_pow]
        have h1 : (D ^ ((1 : ℝ) / 16)) ^ 16 = D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
        have h2 : (δ ^ (-(9 / 4 : ℝ))) ^ 16 = δ ^ (-(36 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
        have h3 : δ ^ (-(36 : ℝ)) = 1 / δ ^ 36 := by
          have hpow : δ ^ (36 : ℝ) = δ ^ 36 := by
            rw [show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [Real.rpow_neg hδ.le, hpow, one_div]
        rw [h1, h2, h3]; ring
      rw [hY16, le_div_iff₀ (by positivity : 0 < δ ^ 36)]
      exact h3
    have hle : D ^ ((1 : ℝ) / 16) * δ ^ (-(9 / 4 : ℝ)) ≤ K * δ ^ (-(9 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hKD (Real.rpow_nonneg hδ.le _)
    linarith

/-- Green math/0302311 Section 6, proof of Lemma 6.6, the Bourgain large spectrum
estimate `#{r : |f^(r)| ≥ δ} ≪_ε δ^{-2-ε}` for `0 ≤ f ≤ ν_b`, taken at `ε = 1/4`, and only in
the middle window `δ < δ₀` above the Parseval line. -/
theorem large_spectrum_mid_nine_quarters :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ z₁ : ℕ, ∀ z : ℕ, z₁ ≤ z →
      ∀ b : ℕ, b < primorial z → Nat.Coprime b (primorial z) → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ [NeZero N],
        N.Prime → N₀ ≤ N → ∀ f : ZMod N → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n) →
          ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            K * δ ^ (-(9 / 4 : ℝ)) < 2 * Real.log ((primorial z : ℝ) * N) * δ ^ (-(2 : ℝ)) →
            ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
  exact large_spectrum_mid_nine_quarters_proof

/-- The large spectrum bound at exponent `9/4` for all levels `δ < δ₀`: Parseval handles the
levels below the Parseval line. Same proof as `U1494.small_of_mid`. -/
theorem small_nine_quarters :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ z₁ : ℕ, ∀ z : ℕ, z₁ ≤ z →
      ∀ b : ℕ, b < primorial z → Nat.Coprime b (primorial z) → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ [NeZero N],
        N.Prime → N₀ ≤ N → ∀ f : ZMod N → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n) →
          ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, K, hK, z₁, hG⟩ := large_spectrum_mid_nine_quarters
  refine ⟨δ₀, hδ₀, K, hK, z₁, fun z hz b hb hcop => ?_⟩
  obtain ⟨Na, hNa⟩ := hG z hz b hb hcop
  obtain ⟨Nc, hNc⟩ := nu_avg_close (primorial z) b hb hcop 1 one_pos
  refine ⟨max Na Nc, fun N _ hNp hN f hf δ hδ hδ₀' => ?_⟩
  set ν := nuW (primorial z) b N
  set L := Real.log ((primorial z : ℝ) * N)
  rcases lt_or_ge (K * δ ^ (-(9 / 4 : ℝ))) (2 * L * δ ^ (-(2 : ℝ))) with hw | hp
  · exact hNa N hNp (le_of_max_le_left hN) f hf δ hδ hδ₀' hw
  · have hA : avg N ν ≤ 2 := by
      have := hNc N (le_of_max_le_right hN)
      linarith [(abs_le.1 this).2]
    have hc := parseval_count f ν hf L (nuW_le_log _ b N hb) δ hδ
    have hd2 : δ ^ (-(2 : ℝ)) = (δ ^ 2)⁻¹ := by
      rw [Real.rpow_neg hδ.le]; norm_cast
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hL0 : 0 ≤ L := (nuW_nonneg _ _ _ 0).trans (nuW_le_log _ b N hb 0)
    have : ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ 2 * L * δ ^ (-(2 : ℝ)) := by
      rw [hd2, ← div_eq_mul_inv, le_div_iff₀ hδ2]
      nlinarith
    linarith

/-- The large spectrum bound at exponent `9/4` at every level: TT* with `U1484.green62` handles
the levels `δ ≥ δ₀`. Same proof as `U1494.largeSpec_of_small`. -/
theorem largeSpec_nine_quarters :
    ∃ K : ℝ, 0 < K ∧ ∃ z₁ : ℕ, ∀ z : ℕ, z₁ ≤ z → ∀ b : ℕ,
      b < primorial z → Nat.Coprime b (primorial z) → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ [NeZero N],
        N.Prime → N₀ ≤ N → ∀ f : ZMod N → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n) →
          ∀ δ : ℝ, 0 < δ →
            ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, K, hK, z₁, hG⟩ := small_nine_quarters
  set q : ℝ := 9 / 4 with hqdef
  have hq : 0 < q := by norm_num [hqdef]
  set c : ℝ := δ₀ ^ 2 / 4 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨z₀, hz₀⟩ := LeanLab.DensityGoldbach.U1484.green62 c hc
  set K' : ℝ := K + 8 * 2 ^ q / δ₀ ^ 2
  have hK' : 0 < K' := by positivity
  refine ⟨K', hK', max z₁ z₀, fun z hz b hb hcop => ?_⟩
  obtain ⟨Na, hNa⟩ := hG z (le_of_max_le_left hz) b hb hcop
  obtain ⟨Nb, hNb⟩ := hz₀ z (le_of_max_le_right hz) b hb hcop
  obtain ⟨Nc, hNc⟩ := nu_avg_close (primorial z) b hb hcop 1 one_pos
  refine ⟨max Na (max Nb Nc), fun N _ hNp hN f hf δ hδ => ?_⟩
  set ν := nuW (primorial z) b N
  have hA : avg N ν ≤ 2 := by
    have := hNc N (le_of_max_le_right (le_of_max_le_right hN))
    linarith [(abs_le.1 this).2]
  have hqpos : 0 < δ ^ (-q) := Real.rpow_pos_of_pos hδ _
  set S := univ.filter (fun r : ZMod N => δ ≤ ‖hatE N f r‖)
  rcases lt_or_ge δ δ₀ with hsm | hlg
  · have := hNa N hNp (le_of_max_le_left hN) f hf δ hδ hsm
    have : K * δ ^ (-q) ≤ K' * δ ^ (-q) := by
      apply mul_le_mul_of_nonneg_right _ hqpos.le
      simp only [K']; have : 0 ≤ 8 * 2 ^ q / δ₀ ^ 2 := by positivity
      linarith
    linarith
  rcases lt_or_ge 2 δ with hbig | hmid
  · have hS : S.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr
      have h1 := LeanLab.DensityGoldbach.U1467.norm_hatE_le f (fun n => (hf n).1) r
      have h2 := LeanLab.DensityGoldbach.U1467.avg_mono f ν (fun n => (hf n).2)
      linarith
    rw [hS, Nat.cast_zero]; positivity
  · have hcnt := tt_star_count f ν hf 2 c hA hc.le
      (fun s hs => hNb N hNp (le_of_max_le_left (le_of_max_le_right hN)) s hs) δ hδ
      (by
        have : δ₀ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ₀.le hlg 2
        simp only [hcdef]; linarith)
      S (fun r hr => (mem_filter.1 hr).2)
    have hS8 : (S.card : ℝ) ≤ 8 / δ₀ ^ 2 := by
      have h2 : δ₀ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ₀.le hlg 2
      rw [le_div_iff₀ (by positivity)]
      have : (S.card : ℝ) * δ₀ ^ 2 ≤ (S.card : ℝ) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      linarith
    have hone : 1 ≤ 2 ^ q * δ ^ (-q) := by
      rw [Real.rpow_neg hδ.le, ← div_eq_mul_inv, ← Real.div_rpow zero_le_two hδ.le]
      exact Real.one_le_rpow (by rw [le_div_iff₀ hδ]; linarith) hq.le
    have : 8 / δ₀ ^ 2 ≤ K' * δ ^ (-q) := by
      have e : 8 / δ₀ ^ 2 * (2 ^ q * δ ^ (-q)) = 8 * 2 ^ q / δ₀ ^ 2 * δ ^ (-q) := by ring
      have h1 : 8 / δ₀ ^ 2 ≤ 8 / δ₀ ^ 2 * (2 ^ q * δ ^ (-q)) :=
        le_mul_of_one_le_right (by positivity) hone
      have h2 : 8 * 2 ^ q / δ₀ ^ 2 * δ ^ (-q) ≤ K' * δ ^ (-q) := by
        apply mul_le_mul_of_nonneg_right _ hqpos.le
        simp only [K']; linarith
      linarith
    linarith

/-- Split of `restriction_five_halves`: the dyadic summation `U1488.dyadic_sum` with the weak
exponent `9/4` below the strong exponent `5/2`, from `largeSpec_nine_quarters`. -/
theorem restriction_five_halves_split : U1488.Green66p (5 / 2) := by
  obtain ⟨K, hK, z₁, hG⟩ := largeSpec_nine_quarters
  set q : ℝ := 9 / 4 with hqdef
  set p : ℝ := 5 / 2 with hpdef
  have hq : 0 < q := by norm_num [hqdef]
  have hqp : q < p := by norm_num [hqdef, hpdef]
  have hp0 : 0 < p := by norm_num [hpdef]
  set B := 1 + K * 2 ^ q * (K ^ (1 / q)) ^ (p - q) / (1 - (1 / 2 : ℝ) ^ (p - q))
  have hρ1 : (1 / 2 : ℝ) ^ (p - q) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hB : 0 < B := by
    have : 0 < 1 - (1 / 2 : ℝ) ^ (p - q) := by linarith
    positivity
  refine ⟨B ^ (1 / p), by positivity, z₁, fun z hz b hb hcop => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hG z hz b hb hcop
  refine ⟨N₀, fun N _ hNp hN f hf => ?_⟩
  have hs := U1488.dyadic_sum (fun r => ‖hatE N f r‖) (fun r => norm_nonneg _) q p K hq hqp hK
    (hN₀ N hNp hN f hf)
  unfold lpHat
  exact Real.rpow_le_rpow (sum_nonneg fun r _ => by positivity) hs (by positivity)

end LeanLab.DensityGoldbach.Decomp408b
