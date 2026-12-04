import TwinJacobsthal.Pass158Residual

namespace TwinJacobsthal.Pass158
open Pass126 Pass127 Pass128 Pass138 Pass139 Pass146 Pass102.DPMesh
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem mesh_slab_mass {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i lo hi : ℕ} (hi₀ : 2048 ≤ i) (hlo : 0 < lo) (hh : lo ≤ hi) (hhi : hi ≤ 32768) :
    primeBinMass (meshCut z i hi) (meshCut z i lo) ≤ 2*((hi:ℝ)/lo-1)+2/125000 := by
  let a := meshCut z i hi
  let b := meshCut z i lo
  have hab : a ≤ b := meshCut_antitone hz.le i hlo hh
  have ha := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₀ (j:=hi) (by omega) hhi))
  have hb := abs_le.mp (stored_allowance_after (meshCut_large hz (by linarith)
    hi₀ (j:=lo) hlo (by omega)))
  have hL : (0:ℝ) < (lo:ℕ) := by exact_mod_cast hlo
  have hH : (0:ℝ) < (hi:ℕ) := by exact_mod_cast (hlo.trans_le hh)
  have hl : Real.log (Real.log b)-Real.log (Real.log a) ≤ (hi:ℝ)/lo-1 := by
    have he := Real.log_le_sub_one_of_pos (div_pos hH hL)
    rw [Real.log_div hH.ne' hL.ne'] at he
    unfold b a
    rw [meshCut_loglog hz (by omega : 0 < i) hlo,
      meshCut_loglog hz (by omega : 0 < i) (hlo.trans_le hh)]
    linarith only [he]
  rw [primeBinMass_eq_difference hab]
  change 2*(primeReciprocalSum b-primeReciprocalSum a) ≤ _
  linarith only [ha.1,hb.2,hl]

def primeDebit (z : ℝ) (i p : ℕ) : ℝ :=
  ((2/(p:ℝ))*(sieveV p/sieveV z)) * (debit (meshIndex z i p):ℝ)

private theorem primeDebit_nonneg (z : ℝ) (i p : ℕ) : 0 ≤ primeDebit z i p :=
  mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sieveV_pos p).le (sieveV_pos z).le))
    (Nat.cast_nonneg _)

private theorem block_charge {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i b : ℕ} (hi : 4402 ≤ i) (hb : 812 ≤ b) (ht : b < 1536) :
    (i:ℝ)^2 * (∑ p ∈ primeBin (meshCut z i (8*(b+1))) (meshCut z i (8*b)),
      primeDebit z i p) ≤ debitCost b := by
  let lo := 8*b
  let up := 8*(b+1)
  have hpos : 0 < lo := by dsimp [lo]; omega
  have hup : 0 < up := by dsimp [up]; omega
  have htop : up ≤ 32768 := by dsimp [up]; omega
  let C : ℝ := (125001/125000)*(up:ℝ)^2 * (blockDebit b:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw : ∀ p ∈ primeBin (meshCut z i up) (meshCut z i lo),
      (i:ℝ)^2 * primeDebit z i p ≤ C*(2/(p:ℝ)) := by
    intro p hp
    have hm := mem_primeBin.mp hp
    have hindex := mesh_index_in_range hz (show 0 < i by omega) hpos hup hm.1 hm.2.1 hm.2.2
    have hdiv : meshIndex z i p/8 = b := by dsimp [lo,up] at hindex; omega
    have hdebit : debit (meshIndex z i p) ≤ blockDebit b := by
      unfold debit
      split
      · rw [hdiv]
      · exact Nat.zero_le _
    have hcoef := density_mesh_coefficient hz hlog (show 2048 ≤ i by omega) hup htop hm.2.1
    unfold primeDebit C
    rw [show (i:ℝ)^2*((2/(p:ℝ))*(sieveV p/sieveV z)*(debit (meshIndex z i p):ℝ)) =
      ((i:ℝ)^2*(sieveV p/sieveV z))*(debit (meshIndex z i p):ℝ)*(2/(p:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef (by exact_mod_cast hdebit) (Nat.cast_nonneg _) (by positivity))
      (by positivity)
  have hmass := mesh_slab_mass hz hlog (show 2048 ≤ i by omega) hpos
    (show lo ≤ up by dsimp [lo,up]; omega) htop
  have hceil := le_roundUp_mul
    (250002 * (8*(b+1))^2 * blockDebit b * (125000*8+8*b))
    (b:=125000^2*(8*b)) (by positivity)
  change _ ≤ debitCost b*(125000^2*(8*b)) at hceil
  have hceilR : (250002:ℝ)*(up:ℝ)^2*(blockDebit b:ℝ)*(125000*8+(lo:ℝ)) ≤
      (debitCost b:ℝ)*(125000^2*(lo:ℝ)) := by
    exact_mod_cast hceil
  have hl : 0 < (lo:ℝ) := by exact_mod_cast hpos
  calc
    _ ≤ ∑ p ∈ primeBin (meshCut z i up) (meshCut z i lo), C*(2/(p:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hw
    _ = C*primeBinMass (meshCut z i up) (meshCut z i lo) := by rw [primeBinMass,Finset.mul_sum]
    _ ≤ C*(2*((up:ℝ)/lo-1)+2/125000) := mul_le_mul_of_nonneg_left hmass hC
    _ ≤ _ := by
      have he : (up:ℝ) = (lo:ℝ)+8 := by dsimp [lo,up]; push_cast; ring
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 125000^2*(lo:ℝ) by positivity)
      rw [show C*(2*((up:ℝ)/lo-1)+2/125000)*(125000^2*(lo:ℝ)) =
        250002*(up:ℝ)^2*(blockDebit b:ℝ)*(125000*8+(lo:ℝ)) by
        dsimp [C]
        rw [show ((up:ℝ)/(lo:ℝ)-1) = 8/(lo:ℝ) by rw [he]; field_simp]
        field_simp
        ring]
      exact hceilR

private theorem list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- One charge for the entire residual slab. The exact half-open partition
allows eight mesh cells to use a single reciprocal-prime error allowance. -/
theorem total_debit_scaled {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 4402 ≤ i) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (i:ℝ)^2 * (∑ p ∈ P, primeDebit z i p) ≤ 609516449879649501 := by
  let slab := primeBin (meshCut z i 12288) (meshCut z i 6496)
  let active := P.filter (fun p => Pass147.gapIndex (meshIndex z i p))
  have hsub : active ⊆ slab := by
    intro p hp
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hp
    have h := mem_primeBin.mp (mesh_index_bin hz (hP p hm)
      (show 0 < meshIndex z i p from lt_of_lt_of_le (by decide) hk.1))
    exact mem_primeBin.mpr ⟨h.1,
      (meshCut_antitone hz.le i (show 0 < meshIndex z i p+1 by have := hk.1; omega)
        (show meshIndex z i p+1 ≤ 12288 by have := hk.2; omega)).trans h.2.1,
      h.2.2.trans_le (meshCut_antitone hz.le i (by decide : 0 < 6496) (by have := hk.1; omega))⟩
  have hsum : (∑ p ∈ P, primeDebit z i p) = ∑ p ∈ active, primeDebit z i p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : Pass147.gapIndex (meshIndex z i p)
    · rw [if_pos h]
    · simp [h, primeDebit, debit]
  have hpart := prime_bin_sum_partition (fun t => meshCut z i (8*(812+t))) 724
    (by intro t ht; exact meshCut_antitone hz.le i (by omega) (by omega)) (primeDebit z i)
  change (∑ p ∈ slab, primeDebit z i p) = _ at hpart
  have hC : (∑ t ∈ Finset.range 724, (debitCost (812+t):ℝ)) ≤ (609516449879649501:ℝ) := by
    have h := sum_debitCost_le
    rw [list_range_sum] at h
    exact_mod_cast h
  have hfinal : (i:ℝ)^2*(∑ p ∈ slab, primeDebit z i p) ≤ 609516449879649501 := by
    rw [hpart, Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ Finset.range 724, (debitCost (812+t):ℝ) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [←Nat.add_assoc]
        exact block_charge hz hlog hi (by omega) (by have := Finset.mem_range.mp ht; omega)
      _ ≤ _ := hC
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => primeDebit_nonneg z i p))
    (sq_nonneg _)).trans hfinal

end
end TwinJacobsthal.Pass158
