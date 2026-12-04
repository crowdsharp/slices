import TwinJacobsthal.Pass109Columns
import TwinJacobsthal.Pass105VTail
namespace TwinJacobsthal.Pass109
open Pass100
noncomputable section

private theorem budget_sum (N : ℕ) :
    Real.log (N.factorial:ℝ)+(∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),column N k j)/64 ≤
      (N:ℝ)*∑ p ∈ (N+1).primesBelow,Real.log (p:ℝ)/((p:ℝ)-1) := by
  let P := (N+1).primesBelow
  let B (k j p : ℕ) := (if inBand N k j p then (1:ℝ) else 0)*Real.log p
  have hp (p : ℕ) (h : p∈P) :
      ((N.factorial).factorization p:ℝ)*Real.log p +
      (∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),B k j p)/64 ≤
      (N:ℝ)*(Real.log p/((p:ℝ)-1)) := by
    have pr := Nat.prime_of_mem_primesBelow h
    have H := mul_le_mul_of_nonneg_right (fraction_budget N p pr)
      (Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast pr.one_lt.le))
    simp only [add_mul,div_mul_eq_mul_div,Finset.sum_mul] at H
    dsimp [B]; convert H using 1 <;> ring
  have h := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum] at h
  have swap : (∑ p ∈ P,∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),B k j p)=
      ∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),column N k j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]; rfl
  rw [swap] at h; rw [log_factorial_eq_prime_factorization]; exact h

theorem prime_log_mass_lower {N : ℕ} (hN : 100000000000000≤N) :
    Real.log N-16337/10000 ≤ ∑ p ∈ (N+1).primesBelow,Real.log (p:ℝ)/p := by
  have hn : 1≤N := by omega
  have h := budget_sum N
  have H : Real.log N-878/1000 ≤ ∑ p ∈ (N+1).primesBelow,Real.log (p:ℝ)/((p:ℝ)-1) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by exact_mod_cast (show 0<N by omega))
    linarith only [h,log_factorial_lower hn,total_rounding_lower hN]
  have hc := Pass100Replay.prime_log_denominator_correction_sum_le_series (N+1).primesBelow
    (fun _ hp => Nat.prime_of_mem_primesBelow hp)
  linarith only [H,hc,gPrimeLogSum_enclosure.2,Real.log_two_lt_d9,log_three_enclosure_pass34.2]

end
end TwinJacobsthal.Pass109
