import TwinJacobsthal.Pass151WeightedNorm

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass146 Pass149 Pass150
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

private theorem seedBudget_positive_checks :
    (List.range 911).all (fun k => decide (12 ≤ Pass146.seedExcess (65+k))) = true := by
  decide +kernel

private theorem seedBudget_positive {i : ℕ} (hi : 65 ≤ i) (ht : i ≤ 975) :
    12 ≤ Pass146.seedExcess i := by
  have h := List.all_eq_true.mp seedBudget_positive_checks (i-65)
    (List.mem_range.mpr (show i-65 < 911 by omega))
  simpa only [show 65+(i-65)=i by omega,decide_eq_true_eq] using h

private theorem anchor_scale_compare {z a : ℝ} (hz : 1 < z) (ha : a ≤ z)
    (i e : ℕ) {A k : ℝ} (he : 12*k ≤ e) (hA : A ≤ k*scheduleScale z i) :
    A ≤ (scheduleScale z i/12)*((sieveV a/sieveV z)*(e:ℝ)) := by
  have hVa : sieveV z ≤ sieveV a := sieveVPartialProduct_antitone (Nat.ceil_mono ha)
  have hr := (one_le_div (sieveV_pos z)).mpr hVa
  have hm := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg e : (0:ℝ) ≤ e)
  rw [one_mul] at hm
  have h := mul_le_mul_of_nonneg_left (he.trans hm)
    (div_nonneg (scheduleScale_nonneg hz i) (by norm_num : (0:ℝ) ≤ 12))
  refine hA.trans ?_
  convert h using 1
  ring

private theorem weighted_chain_norm {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 32 ≤ i) (ha : i ≤ a)
    (hbig : Real.exp 30000+1 ≤ blockCut z i a) (anchor : Finset ℕ → ℚ)
    (U : ℝ → ℕ → Finset ℕ → ℚ) (e B : ℕ) (err : ℕ → ℕ)
    (hanchor : fullNorm (blockCut z i a) anchor ≤
      (scheduleScale z i/12)*((sieveV (blockCut z i a)/sieveV z)*(e:ℝ)))
    (hchild : ∀ b, i ≤ b → b < a → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      fullNorm p (U p (b-32)) ≤ (err b:ℝ)*(scheduleScale p (b-32)/12))
    (hB : abelChainCost err i a e ≤ B*(32*i)^2) :
    fullNorm z (primeChain (blockCut z i a) z anchor (lowerChild U z i)) ≤
      (B:ℝ)*(scheduleScale z i/12) := by
  let cut := blockCut z i a
  let f (p : ℕ) := (err (meshIndex z i p):ℝ)
  have hcut := blockCut_le_root hz.le (by omega : 0 < i) ha
  have ha₅ : 5 ≤ cut := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have hf : ∀ k < a-i, ∀ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)),
      f p ≤ err (i+k) := by
    intro k hk p hp
    rw [show f p = (err (i+k):ℝ) by
      unfold f
      rw [block_index_eq hz (by omega : 0 < i) (by omega : 0 < i+k) hp]]
  have hcost := abel_block_chain_cost hz (by omega : 0 < i) ha hbig (e:ℝ) e err f le_rfl hf
  have hB' : (abelChainCost err i a e:ℝ) ≤ (B:ℝ)*((32*i:ℕ):ℝ)^2 := by exact_mod_cast hB
  have hbound := le_of_mul_le_mul_left
    ((hcost.trans hB').trans_eq (mul_comm (B:ℝ) _)) (by positivity)
  have hpoint : ∀ p ∈ primeBin cut z, 2*fullNorm p (lowerChild U z i p) ≤
      (scheduleScale z i/12)*(((2/(p:ℝ))*(sieveV p/sieveV z))*f p) := by
    intro p hp
    obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega : 0 < i) ha hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hbp
    have hp₀ : (0:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.pos
    have hL : (p:ℝ)^(((b-32:ℕ):ℝ)/32) ≤ z^((i:ℝ)/32)/(p:ℝ) := by
      have h := block_child_level hz (show 0 < i by omega) (show 32 ≤ b by omega) hbp
      unfold dividedLevel at h
      push_cast at h
      convert h using 1
      congr 1
      ring
    rw [lowerChild,hidx]
    have hg : f p = (err b:ℝ) := by simp only [f,hidx]
    rw [hg]
    calc
      _ ≤ 2*((err b:ℝ)*(scheduleScale p (b-32)/12)) :=
        mul_le_mul_of_nonneg_left (hchild b hb hbt p hbp) (by norm_num)
      _ ≤ 2*((err b:ℝ)*(z^((i:ℝ)/32)/(p:ℝ)*sieveV p/10^76/12)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL (sieveV_pos _).le) (by norm_num)
      _ = _ := by
        unfold scheduleScale
        field_simp [(sieveV_pos z).ne',hp₀.ne']
        ring
  rw [full_primeChain_norm ha₅ hcut]
  calc
    _ ≤ (scheduleScale z i/12)*((sieveV cut/sieveV z)*(e:ℝ)) +
        ∑ p ∈ primeBin cut z, (scheduleScale z i/12)*(((2/(p:ℝ))*(sieveV p/sieveV z))*f p) :=
      add_le_add hanchor (Finset.sum_le_sum hpoint)
    _ ≤ _ := by
      rw [←Finset.mul_sum,←mul_add,mul_comm (B:ℝ)]
      exact mul_le_mul_of_nonneg_left hbound (div_nonneg (scheduleScale_nonneg hz i) (by norm_num))

variable {S : SweepSchedule} {C : WeightedSchedule} {depth : ℕ}

private theorem weighted_lower_norm {n : ℕ} (H : S.Certified depth) (HC : C.Certified S depth) (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → Pass146.UpperReady S z n i → 65 ≤ i → i ≤ 975 →
      fullNorm z (scheduledUpper S n z i) ≤ (C.bound n i:ℝ)*(scheduleScale z i/12))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : Pass146.LowerReady S z n i) (hi : 97 ≤ i) (ht : i ≤ 1008) :
    fullNorm z (lowerWith (scheduledUpper S n) z i) ≤ (C.lowerBound n i:ℝ)*(scheduleScale z i/12) := by
  let a := blockCut z i 1008
  have hbig : Real.exp 30000+1 ≤ a := lower_block_high H hz hn hi ht hlog
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz := blockCut_le_root hz.le (by omega : 0 < i) ht
  rw [lowerWith,dif_pos (show 19 ≤ blockCut z i 1008 from ha)]
  apply weighted_chain_norm hz (by omega) ht hbig (terminalLower a ha).weights (scheduledUpper S n)
    80000 (C.lowerBound n i) (fun b => C.bound n (b-32))
    (anchor_scale_compare hz haz i _ (k:=1) (by norm_num)
      (by simpa only [one_mul] using lower_anchor_norm hz hi ht hbig ha))
  · intro b hb hbt p hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    exact hU hp₁ (lower_height_branch hz H hn hi hb hbt hp hlog) (by omega) (by omega)
  · exact weighted_lower_cost HC hn hi ht

private theorem weighted_candidate_norm {n : ℕ} (H : S.Certified depth) (HC : C.Certified S depth) (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → Pass146.UpperReady S z n i → 65 ≤ i → i ≤ 975 →
      fullNorm z (scheduledUpper S n z i) ≤ (C.bound n i:ℝ)*(scheduleScale z i/12))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : CandidateReady S z n i) (hi : 129 ≤ i) (ht : i ≤ 688) :
    fullNorm z (upperSweepCandidate (scheduledUpper S n) z i) ≤ (C.upperBound n i:ℝ)*(scheduleScale z i/12) := by
  have hbig := candidate_block_high H hz hn hi ht hlog
  have haz := blockCut_le_root hz.le (by omega : 0 < i) ht
  have he : 12*29 ≤ Pass146.seedExcess 688 := by decide +kernel
  have hanchor := anchor_scale_compare hz haz i (Pass146.seedExcess 688) (k:=29)
    (by exact_mod_cast he) (upper_anchor_norm hz hi ht hbig)
  unfold upperSweepCandidate
  apply weighted_chain_norm hz (by omega) ht hbig (sweepAnchor z i) (lowerWith (scheduledUpper S n))
    (Pass146.seedExcess 688) (C.upperBound n i) (fun b => C.lowerBound n (b-32)) hanchor
  · intro b hb hbt p hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    exact weighted_lower_norm H HC hn hU hp₁ (candidate_height_branch hz H hn hi hb hbt hp hlog)
      (by omega) (by omega)
  · exact weighted_upper_cost HC hn hi ht

private theorem initial_norm (S : SweepSchedule) (C : WeightedSchedule)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : Pass146.UpperReady S z 0 i) (hi : 65 ≤ i) (ht : i ≤ 975) :
    fullNorm z (scheduledUpper S 0 z i) ≤ (C.bound 0 i:ℝ)*(scheduleScale z i/12) := by
  have hl : 30001 ≤ Real.log z := hlog
  have h := seed_norm_le hz (show 30000 ≤ Real.log z by linarith) (show 32 ≤ i by omega)
  have he : (12:ℝ) ≤ Pass146.seedExcess i := by exact_mod_cast seedBudget_positive hi ht
  exact h.trans (by
    have h' := mul_le_mul_of_nonneg_right he (div_nonneg (scheduleScale_nonneg hz i) (by norm_num : (0:ℝ) ≤ 12))
    rw [show (12:ℝ)*(scheduleScale z i/12)=scheduleScale z i by ring] at h'
    simpa only [WeightedSchedule.bound,ne_eq,not_true_eq_false,false_and,if_false] using h')

theorem scheduled_upper_tight_norm (H : S.Certified depth) (HC : C.Certified S depth)
    {n : ℕ} (hn : n ≤ depth) {z : ℝ} {i : ℕ} (hz : 1 < z)
    (hlog : Pass146.UpperReady S z n i) (hi : 65 ≤ i) (ht : i ≤ 975) :
    fullNorm z (scheduledUpper S n z i) ≤ (C.bound n i:ℝ)*(scheduleScale z i/12) := by
  induction n generalizing z i with
  | zero => exact initial_norm S C hz hlog hi ht
  | succ n ih =>
    have hn' : n < depth := by omega
    have hstep := upperData_succ (i:=i) H hn'
    have hw := weighted_bound_succ (b:=i) HC hn'
    rw [scheduledUpper_succ,hw]
    by_cases h : S.Select n i (S.upperData n i).1
    · simp only [if_pos h]
      have hready : CandidateReady S z n i := by
        simpa only [Pass146.UpperReady,CandidateReady,hstep,if_pos h] using hlog
      exact weighted_candidate_norm H HC hn' (fun hz hr hi ht => ih hn'.le hz hr hi ht) hz hready h.1 h.2.1
    · simp only [if_neg h]
      apply ih hn'.le hz _ hi ht
      simpa only [Pass146.UpperReady,hstep,if_neg h] using hlog

end
end TwinJacobsthal.Pass157
