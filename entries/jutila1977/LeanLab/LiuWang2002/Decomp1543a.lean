module

public import Mathlib
public import LeanLab.PNTPort.LargeSieve.Basic

/-!
Elementary counts from the decomposition of Proposition 6.1 of M.-C. Liu and T. Wang 2002,
Acta Arith. 105, pages 133 to 175. This copy keeps only the squarefree counting lemmas that the
Jutila entry uses. AI wrote this Lean code, Claude and Codex. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LiuWang2002.U1543

open Real Finset ArithmeticFunction

/-- The squarefree indicator identity in page 173, display 6.20. -/
theorem task181_squarefree_indicator (n : ℕ) (hn : 1 ≤ n) :
    |(moebius n : ℤ)| = ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), moebius d := by
  classical
  obtain ⟨b, a, hb, ha, he, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have han : a ∣ n := by rw [← he, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right a a) b
  have hsub : a.divisors ⊆ n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    intro d hd
    have hda := Nat.dvd_of_mem_divisors hd
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hda.trans han, by omega⟩, ?_⟩
    rw [← he]
    exact (pow_dvd_pow_of_dvd hda 2).trans (dvd_mul_right _ _)
  have hsum : (∑ d ∈ a.divisors, moebius d) =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), moebius d := by
    apply sum_subset hsub
    intro d hd hnot
    by_contra hmu
    have hdsf := moebius_ne_zero_iff_squarefree.mp hmu
    have hsq := (mem_filter.mp hd).2
    rw [← he, sq] at hsq
    have hda2 : d ∣ a * a :=
      hsf.dvd_of_squarefree_of_mul_dvd_mul_left (by simpa only [pow_two] using hsq)
    have hda : d ∣ a := (hdsf.dvd_pow_iff_dvd two_ne_zero).mp (by simpa only [sq] using hda2)
    exact hnot (Nat.mem_divisors.mpr ⟨hda, by omega⟩)
  have hsfiff : Squarefree n ↔ a = 1 := by
    constructor
    · intro h
      have hsq : a * a ∣ n := by rw [← he, sq]; exact dvd_mul_right _ _
      exact Nat.isUnit_iff.mp (h a hsq)
    · intro h
      rw [← he, h]
      simpa using hsf
  have hm := congrArg (fun f : ArithmeticFunction ℤ => f a) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  rw [← hsum, abs_moebius, hm]
  simp only [hsfiff]

/-- Counting multiples in a natural interval for page 173, display 6.20. -/
theorem task181_count_multiples (A B d : ℕ) (hAB : A ≤ B) :
    (((Ioc A B).filter (fun t => d ∣ t)).card : ℝ) = (B / d : ℕ) - (A / d : ℕ) := by
  classical
  have hs : (Ioc A B).filter (fun t => d ∣ t) =
      ((Ioc 0 B).filter (fun t => d ∣ t)) \ ((Ioc 0 A).filter (fun t => d ∣ t)) := by
    ext t
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  have hsub : (Ioc 0 A).filter (fun t => d ∣ t) ⊆ (Ioc 0 B).filter (fun t => d ∣ t) := by
    intro t ht
    obtain ⟨htI, htd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp htI).1, (mem_Ioc.mp htI).2.trans hAB⟩, htd⟩
  rw [hs, card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.cast_sub (Nat.div_le_div_right hAB)]

/-! ### Assembly -/

/-! ### Vacuity instances -/

end LeanLab.LiuWang2002.U1543
