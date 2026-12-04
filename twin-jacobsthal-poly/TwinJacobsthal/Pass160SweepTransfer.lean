import TwinJacobsthal.Pass160WeightedMesh

namespace TwinJacobsthal.Pass160
open Pass126 Pass127 Pass128
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

def sweepWeight (indices cost : ℕ → ℕ) (t : ℕ) : ℝ :=
  (indices (t+1):ℝ)^2 * (cost t:ℝ)

def sweepCost (indices cost : ℕ → ℕ) (n terminal : ℕ) : ℝ :=
  (125001/125000) * ((indices (n+1):ℝ)^2*(terminal:ℝ) +
    (∑ t ∈ Finset.range (n+1), sweepWeight indices cost t *
      (2*((indices (t+1):ℝ)/indices t-1))) +
    (1/125000)*variationCost (sweepWeight indices cost) n)

/-- Transfer an outward-rounded weighted mesh bound to a signed prime sum.
The grid indices may have any positive step, including the two-tick grid. -/
theorem sweep_cost_bound {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlast : ∀ t ≤ n+1, indices t ≤ 32768)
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
    have hbd := density_mesh_coefficient hz hlog hi
      (hpos (t+1) (by omega)) (hlast (t+1) (by omega)) hm.2.1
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
  have haD := density_mesh_coefficient hz hlog hi (hpos (n+1) le_rfl) (hlast (n+1) le_rfl)
    (le_refl a)
  have haC : (i:ℝ)^2*(V a*terminalValue) ≤ κ*(indices (n+1):ℝ)^2*(terminal:ℝ) := by
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hterminal (mul_nonneg (sq_nonneg _) haV)).trans
      (mul_le_mul_of_nonneg_right haD (Nat.cast_nonneg _))
  have hw := weighted_mesh_upper hz hlog hi indices hpos hlast hstep W
    (by intro t ht; unfold W sweepWeight; positivity)
  change (i:ℝ)^2*(V a*terminalValue+∑ p ∈ primeBin a z, F p) ≤ _
  rw [mul_add]
  apply (add_le_add haC (hs.trans (mul_le_mul_of_nonneg_left hw hκ))).trans_eq
  unfold sweepCost W κ
  ring

theorem lower_chain_cost {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlast : ∀ t ≤ n+1, indices t ≤ 32768)
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (H : ℝ) (terminal : ℕ) (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (ha : 5 ≤ meshCut z i (indices (n+1))) (haz : meshCut z i (indices (n+1)) ≤ z)
    (hterminal : H - scaledMain H (meshCut z i (indices (n+1))) anchor ≤ terminal)
    (hchild : ∀ t < n+1, ∀ p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)), scaledMain H p (child p)-H ≤ cost t) :
    (i:ℝ)^2 * (H - scaledMain H z (primeChain (meshCut z i (indices (n+1))) z anchor child))
      ≤ sweepCost indices cost n terminal := by
  rw [scaled_lower_chain ha haz]
  exact sweep_cost_bound hz hlog hi indices cost hfirst hpos hlast hstep terminal _ hterminal _ hchild

theorem upper_chain_cost {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (indices cost : ℕ → ℕ)
    (hfirst : indices 0 = i) (hpos : ∀ t ≤ n+1, 0 < indices t)
    (hlast : ∀ t ≤ n+1, indices t ≤ 32768)
    (hstep : ∀ t ≤ n, indices t ≤ indices (t+1))
    (H : ℝ) (terminal : ℕ) (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (ha : 5 ≤ meshCut z i (indices (n+1))) (haz : meshCut z i (indices (n+1)) ≤ z)
    (hterminal : scaledMain H (meshCut z i (indices (n+1))) anchor-H ≤ terminal)
    (hchild : ∀ t < n+1, ∀ p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)), H-scaledMain H p (child p) ≤ cost t) :
    (i:ℝ)^2 * (scaledMain H z (primeChain (meshCut z i (indices (n+1))) z anchor child)-H)
      ≤ sweepCost indices cost n terminal := by
  rw [scaled_upper_chain ha haz]
  exact sweep_cost_bound hz hlog hi indices cost hfirst hpos hlast hstep terminal _ hterminal _ hchild

end
end TwinJacobsthal.Pass160
