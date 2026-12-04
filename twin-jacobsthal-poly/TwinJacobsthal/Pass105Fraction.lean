import TwinJacobsthal.Pass100Prime
import TwinJacobsthal.Pass105Theta

open scoped BigOperators
namespace TwinJacobsthal.Pass105
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

def cutoff (N i : ℕ) : ℝ := 64*(N:ℝ)/(64+(i:ℝ))
def roundBound (N p : ℕ) : ℝ :=
  (∑ i ∈ Finset.range 64, if (p:ℝ)≤cutoff N i then (1:ℝ) else 0)/64

/-- Bound the fractional part of N/p by a sum of nested prime cutoffs. -/
theorem first_floor (N p : ℕ) (hp : 0<p) (hN : p≤N) :
    (N:ℝ)/p ≤ (N/p:ℕ) + roundBound N p := by
  let y := 64*((N:ℝ)/p-(N/p:ℕ))
  let k := ⌈y⌉₊
  have hr := Pass100.real_div_le_nat_div_add_one N p hp
  have hk : k≤64 := Nat.ceil_le.mpr (by dsimp [y]; push_cast; linarith)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hd : (1:ℝ)≤(N/p:ℕ) := by exact_mod_cast (Nat.div_pos hN hp)
  have hcut (i : ℕ) (hi : i∈Finset.range k) : (p:ℝ)≤cutoff N i := by
    have hy := Nat.lt_ceil.mp (Finset.mem_range.mp hi : i<k)
    change (i:ℝ)<64*((N:ℝ)/p-(N/p:ℕ)) at hy
    unfold cutoff
    apply (le_div_iff₀ (by positivity)).mpr
    have hy' : 64+(i:ℝ) ≤ 64*((N:ℝ)/p) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hy' hp'.le
    field_simp [hp'.ne'] at hmul
    nlinarith only [hmul]
  let f := fun i : ℕ => if (p:ℝ)≤cutoff N i then (1:ℝ) else 0
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) (Finset.range_mono hk)
    (fun i _ _ => by dsimp [f]; split_ifs <;> norm_num)
  have he : (∑ i ∈ Finset.range k,f i)=(k:ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi => if_pos (hcut i hi) : ∀ i∈Finset.range k, f i=1)]
    simp
  rw [he] at hsub
  have hh := (Nat.le_ceil y).trans hsub
  change 64*((N:ℝ)/p-(N/p:ℕ)) ≤ _ at hh
  change _ ≤ _ + (∑ i ∈ Finset.range 64, f i)/64
  linarith only [hh]

theorem weighted_rounding {N : ℕ} (hN : 4000000≤N) :
    (∑ p ∈ (N+1).primesBelow,roundBound N p*Real.log p) ≤ (774/1000)*(N:ℝ) := by
  let P := (N+1).primesBelow
  have hNR : (4000000:ℝ)≤N := by exact_mod_cast hN
  have hc (i : ℕ) (hi : i∈Finset.range 64) :
      (∑ p ∈ P,(if (p:ℝ)≤cutoff N i then (1:ℝ) else 0)*Real.log p)
        ≤ (111/100)*cutoff N i := by
    let r := cutoff N i
    have hden : 0<64+(i:ℝ) := by positivity
    have hi' : (i:ℝ)≤64 := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hr : 2000000≤r := (le_div_iff₀ hden).mpr (by linarith)
    let M := ⌊r⌋₊
    have hM : 2000000≤M := Nat.le_floor (by exact_mod_cast hr)
    have hMN : M≤N := by
      have h' : r≤(N:ℝ) := (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) i)])
      exact_mod_cast (Nat.floor_le (by linarith : 0≤r)).trans h'
    have he : P.filter (fun p : ℕ => (p:ℝ)≤cutoff N i)=(M+1).primesBelow := by
      ext p
      simp only [Finset.mem_filter,Nat.mem_primesBelow,P,Nat.lt_succ_iff]
      have hf : (p:ℝ)≤r ↔ p≤M := (Nat.le_floor_iff (by linarith : 0≤r)).symm
      change (p≤N ∧ p.Prime) ∧ (p:ℝ)≤r ↔ p≤M ∧ p.Prime
      rw [hf]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hMN,h.2⟩,h.1⟩⟩
    simp only [ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter,he]
    exact (Pass105.theta_upper hM).trans (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by linarith : 0≤r)) (by norm_num))
  have hs := Finset.sum_le_sum hc
  have he : (∑ p ∈ P, roundBound N p*Real.log p) =
      (∑ i ∈ Finset.range 64, ∑ p ∈ P,
        (if (p:ℝ)≤cutoff N i then (1:ℝ) else 0)*Real.log p)/64 := by
    simp_rw [roundBound,div_mul_eq_mul_div,Finset.sum_mul]
    rw [← Finset.sum_div,Finset.sum_comm]
  change (∑ p ∈ P,_) ≤ _
  rw [he]
  refine ((div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ)≤64))).trans ?_
  norm_num [cutoff,Finset.sum_range_succ]
  linarith only [hNR]
  
end
end TwinJacobsthal.Pass105
