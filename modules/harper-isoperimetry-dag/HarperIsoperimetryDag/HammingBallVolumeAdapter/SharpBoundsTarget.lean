import HarperIsoperimetryDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace HarperIsoperimetryDag.HammingBallVolumeAdapter
open HarperIsoperimetryDag.Specs
open scoped Classical

private def support {d : ℕ} (x : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i = true)

private def indicator {d : ℕ} (S : Finset (Fin d)) (i : Fin d) : Bool := decide (i ∈ S)

private theorem support_indicator {d : ℕ} (S : Finset (Fin d)) : support (indicator S) = S := by
  ext i
  simp [support, indicator]

private theorem indicator_support {d : ℕ} (x : Fin d → Bool) : indicator (support x) = x := by
  funext i
  cases h : x i <;> simp [support, indicator, h]

private theorem ball_card (d r : ℕ) (hr : r ≤ d) :
    (hammingBall d r).card = ∑ j ∈ Finset.range (r+1), Nat.choose d j := by
  let all := (Finset.univ : Finset (Fin d)).powerset
  let bounded := all.filter fun s => s.card ≤ r
  have hc : (hammingBall d r).card = bounded.card := by
    apply Finset.card_bij' (fun x _ => support x) (fun s _ => indicator s)
    · intro x hx
      have hw := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hw⟩
    · intro s hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (support (indicator s)).card ≤ r
      rw [support_indicator]
      exact (Finset.mem_filter.mp hs).2
    · intro x hx
      exact indicator_support x
    · intro s hs
      exact support_indicator s
  rw [hc]
  calc
    bounded.card = ∑ s ∈ all, if s.card ≤ r then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp [bounded]
    _ = ∑ j ∈ Finset.range (d+1), if j ≤ r then Nat.choose d j else 0 := by
      unfold all
      rw [Finset.sum_powerset]
      simp only [Finset.card_univ, Fintype.card_fin]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_powersetCard j (Finset.univ : Finset (Fin d))
        (fun k => if k ≤ r then (1 : ℕ) else 0)]
      split <;> simp
    _ = ∑ j ∈ Finset.range (r+1), Nat.choose d j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega

private theorem codeBound : ∀ {d : ℕ} (x : Fin d → Bool), revLexCode x < 2 ^ d
  | 0, x => by simp [revLexCode]
  | d + 1, x => by
    have htail := codeBound (Fin.tail x)
    have he : revLexCode x = (if x 0 = false then 2 ^ d else 0) + revLexCode (Fin.tail x) := by
      unfold revLexCode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.tail]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, show d - (i.val + 1) = d - 1 - i.val by omega] <;> rfl
    rw [he, pow_succ]
    split <;> omega

private theorem ball_init (d r : ℕ) : isSimplicialInit (hammingBall d r) := by
  intro x hx y hy
  have hw := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans ?_ hw⟩
  change hammingWeight y ≤ hammingWeight x
  by_contra h
  have hlt : hammingWeight x + 1 ≤ hammingWeight y := by omega
  have hxy := Nat.mul_le_mul_right (2 ^ d) hlt
  rw [Nat.add_mul, one_mul] at hxy
  have hbound := codeBound x
  unfold simpRank at hy
  omega

private theorem ball_subset_neighborhood (d r : ℕ) :
    hammingBall d (r+1) ⊆ closedNeighborhood (hammingBall d r) := by
  intro y hy
  have hlarge : (support y).card ≤ r+1 := (Finset.mem_filter.mp hy).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases hy₀ : (support y).card ≤ r
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (support y).card by omega)
  have hyi : y i = true := (Finset.mem_filter.mp hi).2
  let x := Function.update y i false
  have hs : support x = (support y).erase i := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [support, x]
    · simp [support, x, Function.update_of_ne hji, hji]
  have hcard : (support x).card ≤ r := by
    rw [hs, Finset.card_erase_of_mem hi]
    omega
  refine Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, ?_⟩
  have hdist : Finset.univ.filter (fun j => x j ≠ y j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [x, hyi]
    · simp [x, Function.update_of_ne hji, hji]
  rw [hdist, Finset.card_singleton]

theorem hamming_ball_volume_ok : HammingBallVolumeAdapterSpec := by
  intro d r hr
  refine ⟨ball_card d r hr.le, ball_init d r, ?_⟩
  rw [← ball_card d (r+1) hr]
  exact Finset.card_le_card (ball_subset_neighborhood d r)

#print axioms hamming_ball_volume_ok
end HarperIsoperimetryDag.HammingBallVolumeAdapter
