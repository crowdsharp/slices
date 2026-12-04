import TwinJacobsthal.Pass173RungMass

namespace TwinJacobsthal.Pass173
open scoped BigOperators
noncomputable section

noncomputable def roundingSum (N : ℕ) : ℝ :=
  ∑ p ∈ (N+1).primesBelow, ((N:ℝ)/p-(N/p:ℕ))*Real.log p

noncomputable def rungTheta (N d : ℕ) : ℝ :=
  Pass100.primeLogBefore (⌊rungCut N d⌋₊+1)

noncomputable def rungLowerSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 48,
    ((∑ j ∈ Finset.Icc 1 63, rungTheta N (64*k+j)) - 63*rungTheta N (64*(k+1)))

/-- Exchange the weighted fractional-part bounds with the finite
Chebyshev sums at the cutoffs of the rung grid. -/
theorem weighted_rounding_bounds (N : ℕ) :
    rungLowerSum N/64 ≤ roundingSum N ∧
    roundingSum N ≤ (rungLowerSum N+Pass100.primeLogBefore (N+1)+
      63*rungTheta N (64*49))/64 := by
  let P := (N+1).primesBelow
  let grid (p : ℕ) := ⌊64*((N:ℝ)/p)⌋₊
  let f (d p : ℕ) : ℝ := if d≤grid p then 1 else 0
  let A (p : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 48, lowerRungBlock (grid p) k
  have hterm (p : ℕ) (hp : p ∈ P) :
      A p/64*Real.log p ≤ ((N:ℝ)/p-(N/p:ℕ))*Real.log p ∧
      ((N:ℝ)/p-(N/p:ℕ))*Real.log p ≤
        (A p+1+63*f (64*49) p)/64*Real.log p := by
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hle := Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1
    have hx : (1:ℝ) ≤ (N:ℝ)/p := (le_div_iff₀ (by exact_mod_cast hpr.pos)).mpr
      (by simpa using (show (p:ℝ) ≤ N by exact_mod_cast hle))
    have hln := Real.log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ) ≤ p)
    have h := rounding_rungs hx
    dsimp only at h
    rw [Nat.floor_div_natCast,Nat.floor_natCast] at h
    exact ⟨mul_le_mul_of_nonneg_right h.1 hln,mul_le_mul_of_nonneg_right h.2 hln⟩
  have hi (d : ℕ) (hd : 64 ≤ d) :
      (∑ p ∈ P, f d p * Real.log p) = rungTheta N d := rung_indicator_sum hd
  have hsum : (∑ p ∈ P, A p * Real.log p) = rungLowerSum N := by
    simp only [A,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hk₀ := (Finset.mem_Icc.mp hk).1
    simp only [lowerRungBlock,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,
      mul_assoc,← Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ j ∈ Finset.Icc 1 63, ∑ p ∈ P, f (64*k+j) p * Real.log p) -
      63*(∑ p ∈ P, f (64*(k+1)) p * Real.log p) = _
    rw [hi _ (by omega)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hi _ (by omega))
  have hL := Finset.sum_le_sum (fun p hp => (hterm p hp).1)
  have hU := Finset.sum_le_sum (fun p hp => (hterm p hp).2)
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at hL hU
  rw [hsum] at hL
  simp only [add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at hU
  rw [hsum,hi _ (by decide : 64 ≤ 64*49)] at hU
  exact ⟨hL,hU⟩

end
end TwinJacobsthal.Pass173
