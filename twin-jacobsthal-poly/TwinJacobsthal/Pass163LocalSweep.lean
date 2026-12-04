import TwinJacobsthal.Pass163EndpointWindow
import TwinJacobsthal.Pass160SweepNorm

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass139 Pass160
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

/-- A bound on the scaled parent log certifies a single mesh cut. -/
theorem exp_cut_of_scaled_log {z : ℝ} (hz : 1 < z) {i j : ℕ} (hj : 0 < j)
    (h : (600001:ℝ)*(j:ℝ) ≤ (i:ℝ)*Real.log z) :
    Real.exp 600000+1 ≤ meshCut z i j := by
  have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
  have hz0 : 0 < z := by linarith
  have hlog : 600001 ≤ Real.log (meshCut z i j) := by
    rw [meshCut, Real.log_rpow hz0, div_mul_eq_mul_div]
    exact (le_div_iff₀ hjR).mpr h
  have hex := (Real.le_log_iff_exp_le (meshCut_pos hz0 i j)).mp hlog
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
  rw [← Real.exp_add,show (600000:ℝ)+1=600001 by norm_num] at hv
  linarith only [hex,hv,Real.one_le_exp (by norm_num : (0:ℝ) ≤ 600000)]

private theorem density_of_local_cut {z x : ℝ} (hz : 1 < z) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hzlarge : Real.exp 600000+1 ≤ z)
    (hb : Real.exp 600000+1 ≤ meshCut z i j) (hx : meshCut z i j ≤ x) :
    (i:ℝ)^2*(sieveV x/sieveV z) ≤ (125001/125000:ℝ)*(j:ℝ)^2 := by
  have hl := log_scale_above_mesh hz hi hj hx
  have hr := density_ratio_large (hb.trans hx) hzlarge
  have hs := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg i) (Real.log_pos hz).le) hl.2 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl.1)
  calc
    _ ≤ ((i:ℝ)^2*((125001/125000:ℝ)*(Real.log z/Real.log x)^2))*(Real.log x)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (sq_nonneg _)
    _ = (125001/125000:ℝ)*((i:ℝ)*Real.log z)^2 := by field_simp [hl.1.ne']; ring
    _ ≤ (125001/125000:ℝ)*((j:ℝ)*Real.log x)^2 := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

private theorem endpointVariation_const (w : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    endpointVariation w (fun _ => ε) n = ε*variationCost w n := by
  unfold endpointVariation variationCost
  rw [← Finset.sum_mul]
  ring

/-- Transfer an outward-rounded weighted mesh bound to a signed prime sum.
Each cut uses its own verified lower bound. -/
theorem sweep_cost_bound_of_local_height {z : ℝ} (hz : 1 < z)
    {i n : ℕ} (hi : 0 < i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlarge : ∀ t ≤ n+1, Real.exp 600000 + 1 ≤ meshCut z i (indices t))
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (terminal : ℕ) (terminalValue : ℝ) (hterminal : terminalValue ≤ terminal)
    (value : ℕ → ℝ)
    (hvalue : ∀ t < n+1, ∀ p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)), value p ≤ cost t) :
    let a := meshCut z i (indices (n+1))
    (i:ℝ)^2 * ((sieveV a/sieveV z)*terminalValue +
      ∑ p ∈ primeBin a z, ((2/(p:ℝ))*(sieveV p/sieveV z))*value p) ≤
      sweepCost indices cost n terminal := by
  let a := meshCut z i (indices (n+1))
  let cut := fun t => meshCut z i (indices t)
  let F (p : ℕ) := ((2/(p:ℝ))*(sieveV p/sieveV z))*value p
  let V (x : ℝ) := sieveV x/sieveV z
  let W := sweepWeight indices cost
  let κ : ℝ := 125001/125000
  have hκ : 0 ≤ κ := by norm_num [κ]
  have hcut : ∀ t < n+1, cut (t+1) ≤ cut t := fun t ht =>
    meshCut_antitone hz.le i (hpos t ht.le) (hstep t (by omega))
  have h0 : cut 0 = z := by
    unfold cut
    rw [hfirst]
    simp [meshCut,div_self (show (i:ℝ) ≠ 0 by exact_mod_cast (show i ≠ 0 by omega))]
  have hzlarge : Real.exp 600000+1 ≤ z := by
    have h := hlarge 0 (by omega)
    change _ ≤ cut 0 at h
    rwa [h0] at h
  have hP := prime_bin_sum_partition cut (n+1) hcut F
  rw [h0] at hP
  have hc : ∀ t < n+1, (i:ℝ)^2*(∑ p ∈ primeBin (cut (t+1)) (cut t), F p) ≤
      κ * W t * primeBinMass (cut (t+1)) (cut t) := by
    intro t ht
    rw [primeBinMass,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hm := mem_primeBin.mp hp
    have hp2 : 0 ≤ (2/(p:ℝ)) := by positivity
    have hVp : 0 ≤ V p := div_nonneg (sieveV_pos p).le (sieveV_pos z).le
    have hbd := density_of_local_cut hz hi (hpos (t+1) (by omega)) hzlarge
      (hlarge (t+1) (by omega)) hm.2.1
    calc
      _ = ((i:ℝ)^2*V p)*(2/(p:ℝ))*value p := by unfold F V; ring
      _ ≤ ((i:ℝ)^2*V p)*(2/(p:ℝ))*(cost t:ℝ) :=
        mul_le_mul_of_nonneg_left (hvalue t ht p hp) (mul_nonneg (mul_nonneg (sq_nonneg _) hVp) hp2)
      _ ≤ (κ*(indices (t+1):ℝ)^2)*(2/(p:ℝ))*(cost t:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd hp2) (Nat.cast_nonneg _)
      _ = _ := by unfold W sweepWeight; ring
  have hs : (i:ℝ)^2*(∑ p ∈ primeBin a z, F p) ≤
      κ*∑ t ∈ Finset.range (n+1), W t * primeBinMass (cut (t+1)) (cut t) := by
    change (i:ℝ)^2*(∑ p ∈ primeBin (cut (n+1)) z, F p) ≤ _
    rw [hP,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun t ht => (hc t (Finset.mem_range.mp ht)).trans_eq (by ring))
  have haV : 0 ≤ V a := div_nonneg (sieveV_pos a).le (sieveV_pos z).le
  have haD := density_of_local_cut hz hi (hpos (n+1) le_rfl) hzlarge
    (hlarge (n+1) le_rfl) (le_refl a)
  have haC : (i:ℝ)^2*(V a*terminalValue) ≤ κ*(indices (n+1):ℝ)^2*(terminal:ℝ) := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hterminal (mul_nonneg (sq_nonneg _) haV)).trans
      (mul_le_mul_of_nonneg_right haD (Nat.cast_nonneg _))
  have hw₀ := mesh_weighted_at_each_cut hz hi indices hpos hstep W (fun _ => 600000)
    (by intro t ht; unfold W sweepWeight; positivity)
    (by intro t ht
        have hpos₀ := meshCut_pos (by linarith : 0 < z) i (indices t)
        have hh := (Real.le_log_iff_exp_le hpos₀).mpr (by linarith only [hlarge t ht])
        exact ⟨by norm_num,hh⟩)
  have herr : endpointVariation W (fun _ => (208/125:ℝ)/(600000-1)) n ≤
      (1/125000)*variationCost W n := by
    rw [endpointVariation_const]
    apply mul_le_mul_of_nonneg_right (by norm_num)
    unfold variationCost
    positivity
  have hw := hw₀.trans (add_le_add_left herr _)
  change (i:ℝ)^2*(V a*terminalValue+∑ p ∈ primeBin a z, F p) ≤ _
  rw [mul_add]
  apply (add_le_add haC (hs.trans (mul_le_mul_of_nonneg_left hw hκ))).trans_eq
  unfold sweepCost W κ
  ring

theorem lower_chain_cost_of_local_height {z : ℝ} (hz : 1 < z)
    {i n : ℕ} (hi : 0 < i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlarge : ∀ t ≤ n+1, Real.exp 600000 + 1 ≤ meshCut z i (indices t))
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (H : ℝ) (terminal : ℕ) (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (ha : 5 ≤ meshCut z i (indices (n+1))) (haz : meshCut z i (indices (n+1)) ≤ z)
    (hterminal : H - scaledMain H (meshCut z i (indices (n+1))) anchor ≤ terminal)
    (hchild : ∀ t < n+1, ∀ p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)), scaledMain H p (child p)-H ≤ cost t) :
    (i:ℝ)^2 * (H - scaledMain H z (primeChain (meshCut z i (indices (n+1))) z anchor child))
      ≤ sweepCost indices cost n terminal := by
  rw [scaled_lower_chain ha haz]
  exact sweep_cost_bound_of_local_height hz hi indices cost hfirst hpos hlarge hstep terminal _ hterminal _ hchild

theorem upper_chain_cost_of_local_height {z : ℝ} (hz : 1 < z)
    {i n : ℕ} (hi : 0 < i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlarge : ∀ t ≤ n+1, Real.exp 600000 + 1 ≤ meshCut z i (indices t))
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (H : ℝ) (terminal : ℕ) (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (ha : 5 ≤ meshCut z i (indices (n+1))) (haz : meshCut z i (indices (n+1)) ≤ z)
    (hterminal : scaledMain H (meshCut z i (indices (n+1))) anchor-H ≤ terminal)
    (hchild : ∀ t < n+1, ∀ p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)), H-scaledMain H p (child p) ≤ cost t) :
    (i:ℝ)^2 * (scaledMain H z (primeChain (meshCut z i (indices (n+1))) z anchor child)-H)
      ≤ sweepCost indices cost n terminal := by
  rw [scaled_upper_chain ha haz]
  exact sweep_cost_bound_of_local_height hz hi indices cost hfirst hpos hlarge hstep terminal _ hterminal _ hchild

/-- One outward-rounded sweep calculation also bounds the full divisor norm
when each anchor and child is charged at its allowed level. -/
theorem full_norm_le_of_sweep_of_local_height {z : ℝ} (hz : 1 < z)
    {i n : ℕ} (hi : 0 < i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlarge : ∀ t ≤ n+1, Real.exp 600000 + 1 ≤ meshCut z i (indices t))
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
  have he := sweep_cost_bound_of_local_height hz hi indices cost hfirst hpos hlarge hstep terminal E hE F hF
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
end TwinJacobsthal.Pass163
