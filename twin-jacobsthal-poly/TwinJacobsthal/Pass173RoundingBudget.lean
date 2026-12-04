import TwinJacobsthal.Pass173WeightedRungs
import Mathlib.Data.Rat.BigOperators

namespace TwinJacobsthal.Pass173
open scoped BigOperators
noncomputable section
set_option maxRecDepth 40000

noncomputable def rungTermQ (upper : Bool) (k : ℕ) : ℚ :=
  (∑ j ∈ Finset.Icc 1 63,
    (if upper then (10157143/10000000:ℚ) else (393713/400000:ℚ))*64/(64*k+j:ℕ)) -
    if upper && decide (k=48) then 0 else
      63*(if upper then (393713/400000:ℚ) else (10157143/10000000:ℚ))*64/(64*(k+1):ℕ)

noncomputable def roundingCapQ (upper : Bool) : ℚ :=
  ((∑ k ∈ Finset.Icc 1 48, rungTermQ upper k) +
    if upper then (10157143/10000000:ℚ) else 0)/64

private theorem lower_term {N k : ℕ} (hN : 812 ≤ Real.log (N:ℝ)) (hk : k∈Finset.Icc 1 48) :
    (N:ℝ)*(rungTermQ false k:ℝ)-63 ≤
      (∑ j ∈ Finset.Icc 1 63, rungTheta N (64*k+j)) - 63*rungTheta N (64*(k+1)) := by
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  have hθ := (rung_mass_enclosure (d:=64*(k+1)) hN (by omega) (by omega)).2
  have h := Finset.sum_le_sum (s:=Finset.Icc 1 63) (fun j hj =>
    (rung_mass_enclosure (d:=64*k+j) hN (by omega) (by
      have := (Finset.mem_Icc.mp hj).2; omega)).1)
  rw [Finset.sum_sub_distrib] at h
  norm_num at h
  have hv : (N:ℝ)*(rungTermQ false k:ℝ)=
      (∑ j ∈ Finset.Icc 1 63,(393713/400000:ℝ)*rungCut N (64*k+j)) -
        63*(10157143/10000000:ℝ)*rungCut N (64*(k+1)) := by
    simp only [rungTermQ,Bool.false_and,Bool.false_eq_true,if_false, Rat.cast_sub, Rat.cast_sum,
      Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,mul_sub,Finset.mul_sum,rungCut]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
    · ring
  simp only [rungTheta] at *
  rw [hv]
  linarith only [h,hθ]

private theorem upper_term {N k : ℕ} (hN : 812 ≤ Real.log (N:ℝ)) (hk : k∈Finset.Icc 1 48) :
    (∑ j ∈ Finset.Icc 1 63, rungTheta N (64*k+j)) -
      (if k=48 then 0 else 63*rungTheta N (64*(k+1))) ≤
      (N:ℝ)*(rungTermQ true k:ℝ)+63 := by
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  have hθ := (rung_mass_enclosure (d:=64*(k+1)) hN (by omega) (by omega)).1
  have h := Finset.sum_le_sum (s:=Finset.Icc 1 63) (fun j hj =>
    (rung_mass_enclosure (d:=64*k+j) hN (by omega) (by
      have := (Finset.mem_Icc.mp hj).2; omega)).2)
  have hv : (N:ℝ)*(rungTermQ true k:ℝ)=
      (∑ j ∈ Finset.Icc 1 63,(10157143/10000000:ℝ)*rungCut N (64*k+j)) -
        (if k=48 then 0 else 63*(393713/400000:ℝ)*rungCut N (64*(k+1))) := by
    simp only [rungTermQ,Bool.true_and,if_true, decide_eq_true_eq,Rat.cast_sub,Rat.cast_sum,
      Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,mul_sub,Finset.mul_sum,rungCut]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
    · split_ifs <;> simp only [Rat.cast_zero,mul_zero,Rat.cast_div,Rat.cast_mul,
        Rat.cast_ofNat,Rat.cast_natCast] <;> ring
  rw [hv]
  simp only [rungTheta]
  split_ifs <;> linarith only [h,hθ]

/-- Convert the exact Chebyshev sums to the rational 48-rung budgets.
The additive 48 on each side covers all integer-floor endpoints. -/
theorem rounding_budget_bounds {N : ℕ} (hN : 812 ≤ Real.log (N:ℝ)) :
    (roundingCapQ false:ℝ)*N-48 ≤ roundingSum N ∧
        roundingSum N ≤ (roundingCapQ true:ℝ)*N+48 := by
  let K := Finset.Icc 1 48
  have hl := Finset.sum_le_sum (s:=K) (fun k hk => lower_term hN hk)
  have hu := Finset.sum_le_sum (s:=K) (fun k hk => upper_term hN hk)
  have hcut (k : ℕ) :
      (if k=48 then 0 else 63*rungTheta N (64*(k+1))) =
      63*rungTheta N (64*(k+1)) - if k=48 then 63*rungTheta N (64*49) else 0 := by
    by_cases h : k=48 <;> simp [h]
  simp_rw [hcut] at hu
  have hx (k : ℕ) :
      (∑ j ∈ Finset.Icc 1 63, rungTheta N (64*k+j)) -
        (63*rungTheta N (64*(k+1)) - if k=48 then 63*rungTheta N (64*49) else 0) =
          ((∑ j ∈ Finset.Icc 1 63, rungTheta N (64*k+j)) - 63*rungTheta N (64*(k+1))) +
            if k=48 then 63*rungTheta N (64*49) else 0 := by ring
  simp_rw [hx] at hu
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_ite_eq',K,Finset.mem_Icc,
    le_refl,and_true,show (1:ℕ)≤48 by decide,if_true] at hu
  have hc : (∑ _ ∈ K,(63:ℝ)) = 48*63 := by norm_num [K]
  rw [hc] at hl
  rw [show (∑ _ ∈ Finset.Icc (1:ℕ) 48,(63:ℝ))=48*63 from hc] at hu
  have hθ := (chebyshev_enclosure (N:=N) (by linarith only [hN])).2
  obtain ⟨hlo,hhi⟩ := weighted_rounding_bounds N
  have hN₀ := Nat.cast_nonneg (α:=ℝ) N
  simp only [roundingCapQ,Bool.false_eq_true,if_false,if_true]
  push_cast
  have hL : (N:ℝ)*(∑ k ∈ K, (rungTermQ false k:ℝ))-48*63 ≤ rungLowerSum N := by
    simpa only [rungLowerSum,Finset.sum_sub_distrib,← Finset.mul_sum] using hl
  have hU : rungLowerSum N+63*rungTheta N (64*49) ≤
      (N:ℝ)*(∑ k ∈ K, (rungTermQ true k:ℝ))+48*63 := hu
  dsimp only [K] at hL hU
  constructor
  · linarith only [hL,hlo]
  · linarith only [hU,hhi,hθ]

end
end TwinJacobsthal.Pass173
