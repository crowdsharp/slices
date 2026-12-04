import TwinJacobsthal.Pass109Theta
import TwinJacobsthal.Pass109Rungs
namespace TwinJacobsthal.Pass109
open Pass100
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def column (N k j : ℕ) := ∑ p ∈ (N+1).primesBelow,
  (if inBand N k j p then (1:ℝ) else 0)*Real.log p

private theorem cutoff_sum (N a : ℕ) (ha : a≤N) :
    primeLogBefore (a+1)=∑ p ∈ (N+1).primesBelow,if p≤a then Real.log p else 0 := by
  rw [←Finset.sum_filter]
  have he : ((N+1).primesBelow.filter (fun p => p≤a))=(a+1).primesBelow := by
    ext p; simp only [Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ha,h.2⟩,h.1⟩⟩
  rw [he]; rfl

theorem interval_column {N k j : ℕ} (hk : 1≤k) : primeLogBefore (hiCut N k j+1)≤
    primeLogBefore (loCut N k+1)+column N k j := by
  have hden : 64≤64*k+(j+1) := by omega
  have hu : hiCut N k j≤N := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<64*k+(j+1))).mpr
    nlinarith only [Nat.mul_le_mul_left N hden,hden]
  rw [cutoff_sum _ _ hu,cutoff_sum N (loCut N k) (Nat.div_le_self N (k+1)),column,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro p hp
  have hl := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)
  by_cases h : p≤loCut N k
  · have hp' : ¬loCut N k<p := not_lt_of_ge h
    by_cases u : p≤hiCut N k j <;> simp [inBand,h,u,hp',hl]
  · have hp' : loCut N k<p := Nat.lt_of_not_ge h
    by_cases u : p≤hiCut N k j <;> simp [inBand,h,u,hp',hl]

def rate (k j : ℕ) : ℝ := (9207/10000)*64/(64*(k:ℝ)+((j:ℝ)+1))-(111/100)/((k:ℝ)+1)

theorem column_lower {N k j : ℕ} (hN : 100000000000000≤N)
    (hk : 1≤k) (hu : k≤4) (hj : j<steps k) : (N:ℝ)*rate k j-1≤column N k j := by
  have hJ : j<64 := by interval_cases k <;> simp [steps] at hj <;> omega
  let d := 64*k+(j+1)
  have hd : 0<d := by dsimp [d]; omega
  have hdm : d≤320 := by dsimp [d]; omega
  have hhi : 2000000000000≤hiCut N k j :=
    (Nat.le_div_iff_mul_le hd).mpr (by change _*d≤_; omega)
  have hlo : 2000000≤loCut N k :=
    (Nat.le_div_iff_mul_le (by omega : 0<k+1)).mpr (by nlinarith only [hN,hu])
  have hh := theta_lower hhi
  have hl := Pass105.theta_upper hlo
  have hcol := interval_column (N:=N) (j:=j) hk
  have ha : (64*(N:ℝ))/((d:ℕ):ℝ)-1≤(hiCut N k j:ℝ) := by
    have h := Pass100.real_div_le_nat_div_add_one (64*N) d hd
    push_cast at h; exact sub_le_iff_le_add.mpr (by simpa [hiCut,d] using h)
  have hb : (loCut N k:ℝ)≤(N:ℝ)/((k:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self N (k+1)
  have he : (N:ℝ)*rate k j=(9207/10000)*(64*(N:ℝ)/(d:ℝ))-(111/100)*((N:ℝ)/((k:ℝ)+1)) := by
    unfold rate; dsimp [d]; push_cast; ring
  rw [he]; linarith only [ha,hb,hh,hl,hcol]

theorem total_rounding_lower {N : ℕ} (hN : 100000000000000≤N) :
    (122/1000)*(N:ℝ)≤(∑ k ∈ Finset.range 5,∑ j ∈ Finset.range (steps k),column N k j)/64 := by
  have h := Finset.sum_le_sum (s:=Finset.range 5) (fun k hk => Finset.sum_le_sum (s:=Finset.range (steps k)) (fun j hj =>
    column_lower hN (k:=k) (j:=j) (by
      by_contra h
      have e : k=0 := by omega
      rw [e] at hj
      simp [steps] at hj)
      (by have := Finset.mem_range.mp hk; omega) (Finset.mem_range.mp hj)))
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  have hNR : (100000000000000:ℝ)≤N := by exact_mod_cast hN
  have rate_sum : (7812/1000:ℝ)≤∑ k ∈ Finset.range 5, ∑ j ∈ Finset.range (steps k),rate k j := by
    norm_num [steps,rate,Finset.sum_range_succ]
  have card_sum : (∑ k ∈ Finset.range 5,((steps k):ℝ))=102 := by norm_num [steps,Finset.sum_range_succ]
  rw [card_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left rate_sum (Nat.cast_nonneg (α:=ℝ) N),hNR]

end
end TwinJacobsthal.Pass109
