import TwinJacobsthal.Pass160SweepArithmetic

namespace TwinJacobsthal.Pass160
open Pass126 Pass127 Pass128 Pass138 Pass139
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

/-- The lower endpoint index of a bin leaves a full tick margin exactly
when the divided level has enough room for the corresponding child. -/
theorem divided_level_from_cut {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hk : 1024 ≤ k) (hp : 1 < p) (hcut : (p:ℝ) < meshCut z i k) :
    (p:ℝ)^(((k-1024:ℕ):ℝ)/1024) ≤ dividedLevel z i p := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hz0 : 0 < z := by linarith
  have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog := Real.log_lt_log hp0 hcut
  rw [meshCut,Real.log_rpow hz0] at hlog
  have hb : (k:ℝ) ≤ (i:ℝ)*Real.log z/Real.log (p:ℝ) := by
    apply (le_div_iff₀ (Real.log_pos hpR)).mpr
    have h := (lt_div_iff₀ hkR).mp (show Real.log (p:ℝ) < (i:ℝ)*Real.log z/(k:ℝ) by
      simpa only [div_mul_eq_mul_div] using hlog)
    linarith only [h]
  unfold dividedLevel
  rw [divided_level_eq_branch hz0 i hp]
  apply Real.rpow_le_rpow_of_exponent_le hpR.le
  rw [Nat.cast_sub hk]
  calc
    _ = (k:ℝ)/1024-1 := by norm_num; ring
    _ ≤ ((i:ℝ)*Real.log z/Real.log (p:ℝ))/1024-1 := by linarith only [hb]
    _ = _ := by unfold branchExponent; ring

/-- One outward-rounded sweep calculation also bounds the full divisor norm
when each anchor and child is charged at its allowed level. -/
theorem full_norm_le_of_sweep {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlast : ∀ t ≤ n+1, indices t ≤ 32768)
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (σ : ℝ) (hσ : 0 < σ) (terminal bound : ℕ)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (ha : 5 ≤ meshCut z i (indices (n+1))) (haz : meshCut z i (indices (n+1)) ≤ z)
    (hterminal : fullNorm (meshCut z i (indices (n+1))) anchor ≤
      σ*sieveV (meshCut z i (indices (n+1)))*terminal)
    (hchild : ∀ t < n+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)) →
      fullNorm p (child p) ≤ (σ*sieveV p/(p:ℝ))*cost t)
    (hcheck : sweepNumerator indices cost n terminal ≤ 125000^2*i^2*bound) :
    fullNorm z (primeChain (meshCut z i (indices (n+1))) z anchor child) ≤
      σ*sieveV z*bound := by
  let a := meshCut z i (indices (n+1))
  let E := fullNorm a anchor/(σ*sieveV a)
  let F (p : ℕ) := fullNorm p (child p)*(p:ℝ)/(σ*sieveV p)
  have hE : E ≤ terminal := (div_le_iff₀ (mul_pos hσ (sieveV_pos a))).mpr
    (hterminal.trans_eq (mul_comm _ _))
  have hF (t : ℕ) (ht : t < n+1) (p : ℕ)
      (hp : p ∈ primeBin (meshCut z i (indices (t+1))) (meshCut z i (indices t))) : F p ≤ cost t := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.pos
    have hh := mul_le_mul_of_nonneg_right (hchild t ht p hp) hp0.le
    apply (div_le_iff₀ (mul_pos hσ (sieveV_pos p))).mpr
    convert hh using 1
    field_simp [ne_of_gt hp0]
    ring
  have he := sweep_cost_bound hz hlog hi indices cost hfirst hpos hlast hstep terminal E hE F hF
  have hb := sweep_cost_le_of_numerator indices cost n terminal i bound
    (fun t ht => hpos t (by omega)) hstep hcheck
  have hI : (0:ℝ) < (i:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast (by omega : 0 < i))
  have h := le_of_mul_le_mul_left (he.trans hb) hI
  change (sieveV a/sieveV z)*E+∑ p ∈ primeBin a z, ((2/(p:ℝ))*(sieveV p/sieveV z))*F p ≤ _ at h
  have hh := mul_le_mul_of_nonneg_left h (mul_pos hσ (sieveV_pos z)).le
  apply le_trans _ hh
  rw [full_primeChain_norm ha haz, mul_add, Finset.mul_sum]
  have hA : σ*sieveV z*(sieveV a/sieveV z*E) = fullNorm a anchor := by
    unfold E
    field_simp [hσ.ne', (sieveV_pos a).ne', (sieveV_pos z).ne']
    ring
  rw [hA]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.pos
  apply le_of_eq
  unfold F
  field_simp [hp0.ne',hσ.ne',(sieveV_pos p).ne',(sieveV_pos z).ne']
  ring

end
end TwinJacobsthal.Pass160
