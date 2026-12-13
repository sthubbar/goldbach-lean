module

public import LeanLab.ExceptionalSet.KarLemma1ResidueCover
public import LeanLab.ExceptionalSet.KarLemma1Selections

/-! Fixed-prime recurrence for the power sum count. AI wrote the Lean code. -/

@[expose] public section


namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- The full mean value at one induction step in terms of the previous mean
value on the shortened interval. Both regular and singular terms are explicit. -/
theorem intervalPowerMoment_recurrence {p n P F k : ℕ} [hp : Fact p.Prime]
    (hn : 0 < n) (hnp : n < p) (hP : P ≤ p^n) (hb : 0 < F+k) :
    let m := n+F
    let b := F+k
    let M := P/p+1
    let J := intervalPowerMoment n M b
    intervalPowerMoment n P (m+k) ≤ 2 * (
      (m:ℝ)^(2*n) * ((p:ℝ)^(2*b) * ((P:ℝ)^n * ((n.factorial * p^(n*(n-1)/2) : ℕ) : ℝ) * J)) +
      (p:ℝ)^(2*(n-1)) * (((n-1:ℕ):ℝ)^(2*m) * (p:ℝ)^(2*k) * (p * ((M:ℝ)^(2*n) * J)))) := by
  classical
  intro m b M J
  let A := @powerSumVector P (Fin (m+k)) _ n
  let color (u : Fin (m+k) → Fin P) (i : Fin m) : Fin p :=
    ⟨(u (Fin.castAdd k i)).val % p, Nat.mod_lt _ hp.out.pos⟩
  let G := (p:ℝ)^(2*b) * ((P:ℝ)^n * ((n.factorial * p^(n*(n-1)/2) : ℕ) : ℝ) * J)
  let B := ((n-1:ℕ):ℝ)^(2*m) * (p:ℝ)^(2*k) * (p * ((M:ℝ)^(2*n) * J))
  have hJ : 0 ≤ J := by dsimp [J,intervalPowerMoment]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have len : m+k = n+b := by dsimp [m,b]; omega
  apply residue_cover_estimate hn (by omega) Finset.univ A color G B hG hB
  · intro f t hgood
    let pos (i : Fin n) := Fin.castAdd k (f i)
    have hpos : Function.Injective pos := (Fin.castAdd_injective m k).comp f.injective
    have hr (u : Fin (m+k) → Fin P) (hu : u ∈ t) :
        Function.Injective fun i => ((u (pos i)).val : ZMod p) := by
      intro i j h
      apply hgood u hu
      apply Fin.ext
      simpa only [Function.comp_apply, color, pos, ZMod.val_natCast] using congrArg ZMod.val h
    have rearrange {L : ℕ} (hL : L = n+b) (q : Fin n → Fin L) (hq : Function.Injective q)
        (s : Finset (Fin L → Fin P))
        (hs : ∀ u ∈ s, Function.Injective fun i => ((u (q i)).val : ZMod p)) :
        (∑ x ∈ s, ∑ y ∈ s, if powerSumVector n x = powerSumVector n y then (1:ℝ) else 0) ≤ G := by
      subst L
      exact selected_regular_moment hnp hP hb q hq s hs
    exact rearrange len pos hpos t hr
  · intro T hT t ht
    have h := selected_restricted_moment (n := n) hp.out.pos T t ht
    rw [hT] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    rw [len]
    exact intervalPowerMoment_add_le n M n b

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
