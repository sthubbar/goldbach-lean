module

public import LeanLab.ExceptionalSet.KarLemma1Interval
public import LeanLab.ExceptionalSet.KarLemma1Restricted
public import Batteries.Tactic.OpenPrivate
import all LeanLab.ExceptionalSet.KarLemma1RegularEstimate

/-! Bounds for specified positions in a tuple. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open private collision_le_of_injection from LeanLab.ExceptionalSet.KarLemma1RegularEstimate

/-- Any specified n positions with distinct residues supply the regular bound. -/
theorem selected_regular_moment {p n P b : ℕ} [hp : Fact p.Prime] (hn : n < p)
    (hP : P ≤ p^n) (hb : 0 < b) (f : Fin n → Fin (n+b)) (hf : Function.Injective f)
    (s : Finset (Fin (n+b) → Fin P))
    (hreg : ∀ u ∈ s, Function.Injective fun i => ((u (f i)).val : ZMod p)) :
    (∑ u ∈ s, ∑ v ∈ s, if powerSumVector n u = powerSumVector n v then (1:ℝ) else 0) ≤
      (p : ℝ)^(2*b) * ((P : ℝ)^n * ((n.factorial * p^(n*(n-1)/2) : ℕ) : ℝ) *
        intervalPowerMoment n (P/p+1) b) := by
  classical
  let H := Finset.univ.filter fun u : Fin n → Fin P => Function.Injective fun i => ((u i).val : ZMod p)
  let t : Finset (Fin P) := Finset.univ
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd b) f (Fin.castAdd_injective n b) hf
  let e (u : s) : H × (Fin b → t) :=
    (⟨u.val ∘ f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg u u.property⟩⟩,
      fun i => ⟨u.val (σ (Fin.natAdd n i)), Finset.mem_univ _⟩)
  have he : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · rw [hσ]
      exact congrFun (congrArg (fun z : H × (Fin b → t) => z.1.val) huv) a
    · exact congrArg Subtype.val (congrFun (congrArg Prod.snd huv) a)
  let A (h : H) := powerSumVector n h.val
  let V (x : Fin P) (j : Fin n) := x.val^(j.val+1)
  let F (z : H × (Fin b → t)) := A z.1 + ∑ i, V (z.2 i)
  have hF (u : s) : F (e u) = powerSumVector n u.val := by
    funext j
    have hsum := Equiv.sum_comp σ (fun i => (u.val i).val^(j.val+1))
    rw [Fin.sum_univ_add] at hsum
    simpa only [F, e, A, V, Pi.add_apply, Finset.sum_apply, powerSumVector, Function.comp_apply,
      hσ] using hsum
  have hinj := collision_le_of_injection e he (fun u : s => powerSumVector n u.val) F
    (fun u v h => (hF u).trans (h.trans (hF v).symm))
  simp_rw [← s.sum_coe_sort]
  refine hinj.trans ?_
  have h := regular_unrestricted_moment hn hP H (fun u hu => (Finset.mem_filter.mp hu).2) b hb
  let M := P/p+1
  have hi (u v : Fin b → Fin M) :
      (fun j : Fin n => ∑ i, ((u i).val : ℤ)^(j.val+1)) =
      (fun j : Fin n => ∑ i, ((v i).val : ℤ)^(j.val+1)) ↔ powerSumVector n u = powerSumVector n v := by
    constructor <;> intro huv <;> funext j
    · exact_mod_cast congrFun huv j
    · exact_mod_cast congrFun huv j
  change headTailMoment A V t b ≤ _
  refine h.trans (le_of_eq ?_)
  congr 2
  change (∑ x : Fin b → Fin M, ∑ y : Fin b → Fin M,
    if (fun j : Fin n => ∑ i, ((x i).val : ℤ)^(j.val+1)) =
      (fun j : Fin n => ∑ i, ((y i).val : ℤ)^(j.val+1)) then (1:ℝ) else 0) = _
  unfold intervalPowerMoment
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases heq : powerSumVector n x = powerSumVector n y
  · rw [ite_eq_left ((hi x y).mpr heq), ite_eq_left heq]
  · rw [ite_eq_right (mt (hi x y).mp heq), ite_eq_right heq]

/-- If the first m positions have colors in a prescribed set, the resulting
moment is controlled by the one shortened interval for every color. -/
theorem selected_restricted_moment {p n P m k : ℕ} (hp : 0 < p) (T : Finset (Fin p))
    (s : Finset (Fin (m+k) → Fin P))
    (hT : ∀ u ∈ s, ∀ i : Fin m, (⟨(u (Fin.castAdd k i)).val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T) :
    (∑ u ∈ s, ∑ v ∈ s, if powerSumVector n u = powerSumVector n v then (1:ℝ) else 0) ≤
      (T.card : ℝ)^(2*m) * (p : ℝ)^(2*k) *
        (p * intervalPowerMoment n (P/p+1) (m+k)) := by
  classical
  have : NeZero p := ⟨hp.ne'⟩
  let c (x : Fin P) : Fin p := ⟨x.val % p, Nat.mod_lt _ hp⟩
  let U : Finset (Fin P) := Finset.univ
  let t := U.filter fun x => c x ∈ T
  let V (x : Fin P) (j : Fin n) := x.val^(j.val+1)
  let e (u : s) : (Fin m → t) × (Fin k → U) :=
    (fun i => ⟨u.val (Fin.castAdd k i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT u u.property i⟩⟩,
      fun i => ⟨u.val (Fin.natAdd m i), Finset.mem_univ _⟩)
  have he : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst huv) a)
    · exact congrArg Subtype.val (congrFun (congrArg Prod.snd huv) a)
  let F (z : (Fin m → t) × (Fin k → U)) := (∑ i, V (z.1 i)) + ∑ i, V (z.2 i)
  have hF (u : s) : F (e u) = powerSumVector n u.val := by
    funext j
    simpa only [F, e, V, Pi.add_apply, Finset.sum_apply, powerSumVector] using
      (Fin.sum_univ_add fun i => (u.val i).val^(j.val+1)).symm
  have hinj := collision_le_of_injection e he (fun u : s => powerSumVector n u.val) F
    (fun u v h => (hF u).trans (h.trans (hF v).symm))
  simp_rw [← s.sum_coe_sort]
  refine hinj.trans ((restricted_classes_moment_nat U c T V m k).trans ?_)
  simp only [Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _r : Fin p, intervalPowerMoment n (P/p+1) (m+k) := by
      apply Finset.sum_le_sum
      intro r _
      have h := single_class_interval_moment (n := n) (P := P) hp r (m+k)
      simpa only [U, c, Fin.ext_iff] using h
    _ = _ := by simp


end LeanLab.ExceptionalSet.U1539.KaracubaSplit
