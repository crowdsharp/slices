import TwinJacobsthal.Pass160SweepTransfer

namespace TwinJacobsthal.Pass160
noncomputable section
set_option maxHeartbeats 4500000

/-- Integer data for a sweep on a finite subinterval of a mesh. -/
def sweepWeightNat (indices cost : ℕ → ℕ) (t : ℕ) : ℕ :=
  (indices (t+1))^2 * cost t

def absSub (a b : ℕ) : ℕ := (a-b)+(b-a)

def sweepMassNat (indices cost : ℕ → ℕ) (t : ℕ) : ℕ :=
  Pass139.roundUp (2 * sweepWeightNat indices cost t * (indices (t+1)-indices t)) (indices t)

def sweepVariationNat (indices cost : ℕ → ℕ) (n : ℕ) : ℕ :=
  sweepWeightNat indices cost 0 + sweepWeightNat indices cost n +
    ∑ t ∈ Finset.range n, absSub (sweepWeightNat indices cost (t+1)) (sweepWeightNat indices cost t)

def sweepNumerator (indices cost : ℕ → ℕ) (n terminal : ℕ) : ℕ :=
  125001*(125000*(indices (n+1)^2*terminal +
    ∑ t ∈ Finset.range (n+1), sweepMassNat indices cost t) + sweepVariationNat indices cost n)

private theorem abs_sub_real (a b : ℕ) : |(a:ℝ)-(b:ℝ)| = (absSub a b:ℝ) := by
  unfold absSub
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
    exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))

private theorem cast_sweep_weight (indices cost : ℕ → ℕ) (t : ℕ) :
    (sweepWeightNat indices cost t:ℝ) = sweepWeight indices cost t := by
  simp [sweepWeightNat,sweepWeight]

private theorem sweep_variation_eq (indices cost : ℕ → ℕ) (n : ℕ) :
    (sweepVariationNat indices cost n:ℝ) = Pass126.variationCost (sweepWeight indices cost) n := by
  unfold sweepVariationNat Pass126.variationCost
  push_cast
  rw [←cast_sweep_weight,←cast_sweep_weight,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [←cast_sweep_weight,←cast_sweep_weight,abs_sub_real]

private theorem sweep_mass_bound (indices cost : ℕ → ℕ) (t : ℕ)
    (hpos : 0 < indices t) (hstep : indices t ≤ indices (t+1)) :
    sweepWeight indices cost t * (2*((indices (t+1):ℝ)/indices t-1)) ≤
      (sweepMassNat indices cost t:ℝ) := by
  have hposR : (0:ℝ) < indices t := by exact_mod_cast hpos
  have hNat := Pass139.le_roundUp_mul
    (2 * sweepWeightNat indices cost t * (indices (t+1)-indices t)) hpos
  change _ ≤ sweepMassNat indices cost t * indices t at hNat
  have hR : 2*(sweepWeightNat indices cost t:ℝ)*((indices (t+1)-indices t:ℕ):ℝ) ≤
      (sweepMassNat indices cost t:ℝ)*(indices t:ℝ) := by exact_mod_cast hNat
  rw [Nat.cast_sub hstep, cast_sweep_weight] at hR
  calc
    _ = 2*sweepWeight indices cost t*((indices (t+1):ℝ)-indices t)/indices t := by
      field_simp [ne_of_gt hposR]
      ring
    _ ≤ _ := (div_le_iff₀ hposR).mpr hR

/-- A checked integer inequality is sufficient for the analytic sweep bound. -/
theorem sweep_cost_le_of_numerator (indices cost : ℕ → ℕ) (n terminal i bound : ℕ)
    (hpos : ∀ t ≤ n, 0 < indices t)
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (boundCheck : sweepNumerator indices cost n terminal ≤ 125000^2*i^2*bound) :
    sweepCost indices cost n terminal ≤ (i:ℝ)^2*bound := by
  have hs : (∑ t ∈ Finset.range (n+1), sweepWeight indices cost t *
      (2*((indices (t+1):ℝ)/indices t-1))) ≤
      ∑ t ∈ Finset.range (n+1), (sweepMassNat indices cost t:ℝ) := by
    apply Finset.sum_le_sum
    intro t ht
    have hle : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    exact sweep_mass_bound indices cost t (hpos t hle) (hstep t hle)
  have hR : (sweepNumerator indices cost n terminal:ℝ) ≤ ((125000^2*i^2*bound:ℕ):ℝ) := by
    exact_mod_cast boundCheck
  unfold sweepNumerator at hR
  push_cast at hR
  rw [sweep_variation_eq] at hR
  unfold sweepCost
  linarith only [hR,hs]

end
end TwinJacobsthal.Pass160
