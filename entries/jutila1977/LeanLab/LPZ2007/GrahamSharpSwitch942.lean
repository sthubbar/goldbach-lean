module

public import LeanLab.LPZ2007.GrahamFinite942
public import Mathlib.RingTheory.Radical.NatInt

/-!
The radical decomposition and divisor switch for the sharp cutoff.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The sharp Möbius sum depends only on the squarefree radical of the
integer. This is the identity used before display 2.7 on page 4. -/
theorem graham_sharp_sum_radical {n : ℕ} (hn : n ≠ 0) (t : ℕ) :
    (∑ d ∈ n.divisors.filter (· ≤ t), (μ d : ℝ)) =
      ∑ d ∈ (radical n).divisors.filter (· ≤ t), (μ d : ℝ) := by
  classical
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hdD, hdT⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hdD).trans radical_dvd_self, hn⟩, hdT⟩
  · intro d hd hd'
    have hnsq : ¬ Squarefree d := by
      intro hsq
      obtain ⟨hdD, hdT⟩ := mem_filter.mp hd
      have hdiv := (dvd_radical_iff hsq.isRadical hn).mpr (Nat.dvd_of_mem_divisors hdD)
      exact hd' (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, radical_ne_zero⟩, hdT⟩)
    exact_mod_cast moebius_eq_zero_of_not_squarefree hnsq

/-- For a squarefree integer above one, the sharp cutoff square equals
the square of the sum over divisors whose product with the cutoff is
strictly smaller than the integer. This is the switch in display 2.7. -/
theorem graham_sharp_squarefree_switch {k : ℕ} (hk : 2 ≤ k) (hsq : Squarefree k)
    (t : ℕ) :
    (∑ d ∈ k.divisors.filter (· ≤ t), (μ d : ℝ)) ^ 2 =
      (∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ d : ℝ)) ^ 2 := by
  rw [graham_sharp_cutoff_complement hk]
  have hfilter : k.divisors.filter (fun d ↦ t < k / d) =
      k.divisors.filter (fun d ↦ t * d < k) := by
    ext d
    simp only [mem_filter]
    refine and_congr_right fun hd ↦ ?_
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdk := Nat.dvd_of_mem_divisors hd
    have hmul : k / d * d = k := Nat.div_mul_cancel hdk
    exact ⟨fun h ↦ hmul ▸ Nat.mul_lt_mul_of_pos_right h hd0,
      fun h ↦ lt_of_not_ge (fun hge ↦ (not_le_of_gt h) (hmul ▸ Nat.mul_le_mul_right d hge))⟩
  rw [hfilter]
  have hμ (d : ℕ) (hd : d ∈ k.divisors.filter (fun d ↦ t * d < k)) :
      (μ (k / d) : ℝ) = (μ k : ℝ) * (μ d : ℝ) := by
    have hdk := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have hmul : (k / d) * d = k := Nat.div_mul_cancel hdk
    have hsq' : Squarefree ((k / d) * d) := by rwa [hmul]
    have hcop := Nat.coprime_of_squarefree_mul hsq'
    have hμd : (μ d : ℝ) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree (hsq.squarefree_of_dvd hdk)
    conv_rhs => rw [← hmul, isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
    calc
      _ = (μ (k / d) : ℝ) * (μ d : ℝ) ^ 2 := by rw [hμd, mul_one]
      _ = _ := by rw [pow_two, mul_assoc]
  have hsum :
      (∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ (k / d) : ℝ)) =
        (μ k : ℝ) * ∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ d : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl hμ
  have hμk : (μ k : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hsq
  rw [hsum, neg_sq, mul_pow, hμk, one_mul]

/-- Reindexing the sharp cutoff energy by the radical and its cofactor
gives the first sum in display 2.7 on page 4. -/
theorem graham_sharp_energy_radical_decomposition (m t : ℕ) (ht : 1 ≤ t) :
    (∑ n ∈ Icc 2 m, (∑ d ∈ n.divisors.filter (· ≤ t), (μ d : ℝ)) ^ 2) =
      ∑ a ∈ Ioc 0 (m / t), ∑ k ∈ (Ioc t (m / a)).filter (fun k ↦
          Squarefree k ∧ radical a ∣ k),
        (∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ d : ℝ)) ^ 2 := by
  classical
  let S := (Icc 2 m).filter (fun n ↦ t < radical n)
  let K (a : ℕ) := (Ioc t (m / a)).filter (fun k ↦ Squarefree k ∧ radical a ∣ k)
  let T := (Ioc 0 (m / t)).sigma K
  let P (p : Σ _ : ℕ, ℕ) := p.1 * p.2
  let E (n : ℕ) := (∑ d ∈ n.divisors.filter (· ≤ t), (μ d : ℝ)) ^ 2
  have hrad {a k : ℕ} (ha : a ≠ 0) (hks : Squarefree k) (hak : radical a ∣ k) :
      radical (a * k) = k := by
    have hsubset := (Nat.radical_dvd_iff hks.ne_zero).mp hak
    rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul ha hks.ne_zero,
      union_eq_right.mpr hsubset, Nat.prod_primeFactors_of_squarefree hks]
  have hmem (p : Σ _ : ℕ, ℕ) (hp : p ∈ T) :
      0 < p.1 ∧ t < p.2 ∧ p.2 ≤ m / p.1 ∧ Squarefree p.2 ∧ radical p.1 ∣ p.2 := by
    obtain ⟨ha, hk⟩ := mem_sigma.mp hp
    obtain ⟨hI, hs, hd⟩ := mem_filter.mp hk
    exact ⟨(mem_Ioc.mp ha).1, (mem_Ioc.mp hI).1, (mem_Ioc.mp hI).2, hs, hd⟩
  have hP (p : Σ _ : ℕ, ℕ) (hp : p ∈ T) : P p ∈ S := by
    obtain ⟨ha, hk, hkm, hs, hd⟩ := hmem p hp
    have h₂ : 2 ≤ p.2 := by omega
    have ha₁ : 1 ≤ p.1 := ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa [P] using Nat.mul_le_mul ha₁ h₂
    · simpa [P, Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hkm
    · simpa [P, hrad ha.ne' hs hd] using hk
  have hpre (n : ℕ) (hn : n ∈ S) : ∃ p ∈ T, P p = n := by
    obtain ⟨hnm, hnt⟩ := mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hnm).1; omega
    let a := n / radical n
    let k := radical n
    have hprod : a * k = n := Nat.div_mul_cancel radical_dvd_self
    have ha : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, zero_mul] at hprod
      exact hn0 hprod.symm
    have hkm : k * a ≤ m := by rw [mul_comm, hprod]; exact (mem_Icc.mp hnm).2
    have hat : a ≤ m / t := (Nat.le_div_iff_mul_le ht).mpr
      ((Nat.mul_le_mul_left _ hnt.le).trans (by rw [hprod]; exact (mem_Icc.mp hnm).2))
    have hdiv : radical a ∣ k := by
      change radical a ∣ radical n
      exact radical_dvd_radical (show a ∣ n from ⟨k, hprod.symm⟩) hn0
    exact ⟨⟨a, k⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨ha, hat⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnt, (Nat.le_div_iff_mul_le ha).mpr hkm⟩,
        squarefree_radical, hdiv⟩⟩, hprod⟩
  have hinj : Set.InjOn P (↑T : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq hpq
    obtain ⟨ha, _, _, hs, hd⟩ := hmem p hp
    obtain ⟨ha', _, _, hs', hd'⟩ := hmem q hq
    have h₂ : p.2 = q.2 := by
      rw [← hrad ha.ne' hs hd, ← hrad ha'.ne' hs' hd']
      exact congrArg radical hpq
    have h₁ : p.1 = q.1 := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs.ne_zero)
      simpa [P, h₂] using hpq
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have himage : T.image P = S := by
    ext n
    exact ⟨fun h ↦ by obtain ⟨p, hp, rfl⟩ := mem_image.mp h; exact hP p hp,
      fun h ↦ mem_image.mpr (hpre n h)⟩
  change (∑ n ∈ Icc 2 m, E n) = _
  calc
    _ = ∑ n ∈ S, E n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hn'
      have hn₂ := (mem_Icc.mp hn).1
      have hnt : radical n ≤ t := le_of_not_gt (fun h ↦ hn' (mem_filter.mpr ⟨hn, h⟩))
      have hnr : 2 ≤ radical n := Nat.two_le_radical_iff.mpr hn₂
      dsimp only [E]
      rw [graham_sharp_sum_radical (by omega) t, graham_sharp_squarefree_switch hnr squarefree_radical]
      have hfilter : (radical n).divisors.filter (fun d ↦ t * d < radical n) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨hD, hlt⟩ := mem_filter.mp hd
        have htd : t ≤ t * d := by
          simpa using (Nat.mul_le_mul_left t (Nat.pos_of_mem_divisors hD))
        exact (not_le_of_gt hlt) (hnt.trans htd)
      simp [hfilter]
    _ = ∑ p ∈ T, E (P p) := by rw [← himage, sum_image hinj]
    _ = _ := by
      rw [sum_sigma']
      apply sum_congr rfl
      intro p hp
      obtain ⟨ha, hk, _, hs, hd⟩ := hmem p hp
      have hk₂ : 2 ≤ p.2 := by omega
      dsimp only [E, P]
      rw [graham_sharp_sum_radical (mul_ne_zero ha.ne' hs.ne_zero) t,
        hrad ha.ne' hs hd, graham_sharp_squarefree_switch hk₂ hs]

/-- A squarefree multiple of H is H times a squarefree cofactor coprime
to H. This gives the interval after factoring H in display 2.7. -/
theorem graham_squarefree_multiple_interval (A B : ℕ) {H : ℕ} (hH : Squarefree H) :
    (((Ioc A B).filter (fun k ↦ Squarefree k ∧ H ∣ k)).card : ℝ) =
      ∑ l ∈ (Ioc (A / H) (B / H)).filter (·.Coprime H), |(μ l : ℝ)| := by
  classical
  let S := (Ioc A B).filter (fun k ↦ Squarefree k ∧ H ∣ k)
  let T := (Ioc (A / H) (B / H)).filter (·.Coprime H)
  have hH0 := Nat.pos_of_ne_zero hH.ne_zero
  change (S.card : ℝ) = ∑ l ∈ T, _
  rw [card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  symm
  rw [show (∑ l ∈ T, |(μ l : ℝ)|) = ∑ l ∈ T, if Squarefree l then 1 else 0 by
    apply sum_congr rfl
    intro l _
    exact_mod_cast (abs_moebius (n := l)), ← sum_filter]
  refine sum_bij (fun l _ ↦ l * H) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro l hl
    obtain ⟨hT, hsf⟩ := mem_filter.mp hl
    obtain ⟨hlI, hcop⟩ := mem_filter.mp hT
    obtain ⟨hlA, hlB⟩ := mem_Ioc.mp hlI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hH0).mp hlA,
      (Nat.le_div_iff_mul_le hH0).mp hlB⟩, (Nat.squarefree_mul hcop).mpr ⟨hsf, hH⟩,
        dvd_mul_left _ _⟩
  · intro l _ l' _ he
    exact Nat.eq_of_mul_eq_mul_right hH0 he
  · intro k hk
    obtain ⟨hkI, hs, hd⟩ := mem_filter.mp hk
    obtain ⟨l, hl⟩ := hd
    have hl' : l * H = k := by rw [mul_comm, ← hl]
    have hs' : Squarefree (l * H) := by rwa [hl']
    obtain ⟨hcop, hls, _⟩ := Nat.squarefree_mul_iff.mp hs'
    have hlA : A / H < l := (Nat.div_lt_iff_lt_mul hH0).mpr (hl' ▸ (mem_Ioc.mp hkI).1)
    have hlB : l ≤ B / H := (Nat.le_div_iff_mul_le hH0).mpr (hl' ▸ (mem_Ioc.mp hkI).2)
    exact ⟨l, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlA, hlB⟩, hcop⟩, hls⟩, hl'⟩

/-- Two squarefree divisors in the complementary square impose one least
common multiple divisibility condition on the squarefree radical. This
is the inner finite expansion in display 2.7. -/
theorem graham_sharp_complement_pairs (a b t : ℕ) (ht : 1 ≤ t) :
    (∑ k ∈ (Ioc t b).filter (fun k ↦ Squarefree k ∧ radical a ∣ k),
        (∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ d : ℝ)) ^ 2) =
      ∑ d ∈ (Ioc 0 (b / t)).filter Squarefree,
        ∑ e ∈ (Ioc 0 (b / t)).filter Squarefree,
          (μ d : ℝ) * (μ e : ℝ) *
            (((Ioc (t * max d e) b).filter (fun k ↦
              Squarefree k ∧ ((radical a).lcm d).lcm e ∣ k)).card : ℝ) := by
  classical
  let S := (Ioc t b).filter (fun k ↦ Squarefree k ∧ radical a ∣ k)
  let D := (Ioc 0 (b / t)).filter Squarefree
  let w (k d : ℕ) : ℝ := if d ∣ k ∧ t * d < k then (μ d : ℝ) else 0
  have hw (k : ℕ) (hk : k ∈ S) :
      (∑ d ∈ k.divisors.filter (fun d ↦ t * d < k), (μ d : ℝ)) = ∑ d ∈ D, w k d := by
    have hI := (mem_filter.mp hk).1
    have hk0 := (Nat.zero_le t).trans_lt (mem_Ioc.mp hI).1
    have hks := (mem_filter.mp hk).2.1
    rw [show k.divisors.filter (fun d ↦ t * d < k) =
        D.filter (fun d ↦ d ∣ k ∧ t * d < k) by
      ext d
      simp only [D, mem_filter, Nat.mem_divisors, mem_Ioc]
      constructor
      · rintro ⟨⟨hd, _⟩, hlt⟩
        have hdt : d * t ≤ b := by rw [mul_comm]; exact hlt.le.trans (mem_Ioc.mp hI).2
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hk0, (Nat.le_div_iff_mul_le ht).mpr hdt⟩,
          hks.squarefree_of_dvd hd⟩, hd, hlt⟩
      · rintro ⟨_, hd, hlt⟩
        exact ⟨⟨hd, hk0.ne'⟩, hlt⟩, sum_filter]
  change (∑ k ∈ S, _) = ∑ d ∈ D, ∑ e ∈ D, _
  calc
    _ = ∑ k ∈ S, ∑ d ∈ D, ∑ e ∈ D, w k d * w k e := by
      apply sum_congr rfl
      intro k hk
      rw [hw k hk, pow_two, sum_mul]
      exact sum_congr rfl fun d _ ↦ mul_sum _ _ _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      have hsets : S.filter (fun k ↦ (d ∣ k ∧ t * d < k) ∧ (e ∣ k ∧ t * e < k)) =
          (Ioc (t * max d e) b).filter (fun k ↦ Squarefree k ∧ ((radical a).lcm d).lcm e ∣ k) := by
        ext k
        simp only [S, mem_filter, mem_Ioc, Nat.lcm_dvd_iff]
        rw [← Nat.mul_max_mul_left, max_lt_iff]
        have hd₀ := (mem_Ioc.mp (mem_filter.mp hd).1).1
        have htd : t ≤ t * d := by simpa using (Nat.mul_le_mul_left t hd₀)
        constructor
        · rintro ⟨⟨⟨_, hkb⟩, hks, hka⟩, ⟨hkd, htdk⟩, hke, htek⟩
          exact ⟨⟨⟨htdk, htek⟩, hkb⟩, hks, ⟨hka, hkd⟩, hke⟩
        · rintro ⟨⟨⟨htdk, htek⟩, hkb⟩, hks, ⟨hka, hkd⟩, hke⟩
          exact ⟨⟨⟨htd.trans_lt htdk, hkb⟩, hks, hka⟩, ⟨hkd, htdk⟩, hke, htek⟩
      conv_rhs => rw [← hsets, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
      apply sum_congr rfl
      intro k _
      dsimp only [w]
      by_cases h₁ : d ∣ k ∧ t * d < k <;> by_cases h₂ : e ∣ k ∧ t * e < k <;> simp [h₁, h₂]

end LeanLab.LPZ2007.SplitDensity837
