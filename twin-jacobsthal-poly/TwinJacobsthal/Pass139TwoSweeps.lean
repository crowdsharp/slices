import TwinJacobsthal.Pass139ShortSeed
import TwinJacobsthal.Pass133LowerRows

namespace TwinJacobsthal.Pass139
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4500000

def lowerSweepChild (z : ℝ) (i p : ℕ) : Finset ℕ → ℚ :=
  (strictSeed p (shortLevel p (meshIndex z i p-32))).upper.weights

def lowerSweep (z : ℝ) (i : ℕ) : Finset ℕ → ℚ :=
  let a := blockCut z i 1008
  if h : 19 ≤ a then primeChain a z (terminalLower a h).weights (lowerSweepChild z i)
  else fun _ => 0

def upperSweepChild (z : ℝ) (i p : ℕ) : Finset ℕ → ℚ :=
  lowerSweep p (meshIndex z i p-32)

def upperSweepAnchor (z : ℝ) (i : ℕ) : Finset ℕ → ℚ :=
  let a := blockCut z i 688
  (strictSeed a (shortLevel a 688)).upper.weights

def upperSweep (z : ℝ) (i : ℕ) : Finset ℕ → ℚ :=
  primeChain (blockCut z i 688) z (upperSweepAnchor z i) (upperSweepChild z i)

theorem block_bin_cover {z : ℝ} (hz : 1 ≤ z) {i b a p : ℕ}
    (hb : 0 < b) (hab : b ≤ a) (hp : p ∈ primeBin (blockCut z i a) (blockCut z i b)) :
    ∃ k, b ≤ k ∧ k < a ∧ p ∈ primeBin (blockCut z i (k+1)) (blockCut z i k) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases he : b=a+1
    · subst b
      exact ((not_lt_of_ge (mem_primeBin.mp hp).2.1) (mem_primeBin.mp hp).2.2).elim
    have ha : b ≤ a := by omega
    have h₁ : blockCut z i (a+1) ≤ blockCut z i a :=
      meshCut_antitone hz _ (by omega) (by omega)
    have h₂ : blockCut z i a ≤ blockCut z i b :=
      meshCut_antitone hz _ (by omega) (by omega)
    rw [primeBin_split h₁ h₂] at hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact ⟨a,ha,by omega,hp⟩
    · obtain ⟨k,hka,hkb,hpk⟩ := ih ha hp
      exact ⟨k,hka,by omega,hpk⟩

private theorem block_cut_self (z : ℝ) {i : ℕ} (hi : 0 < i) : blockCut z i i=z := by
  unfold blockCut meshCut
  rw [div_self (by exact_mod_cast (show 32*i ≠ 0 by omega)),Real.rpow_one]

theorem lower_sweep_cutoff {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z) {i : ℕ}
    (hi : 549 ≤ i) : Real.exp 600000+1 ≤ blockCut z i 1008 := by
  have hi' : (549:ℝ) ≤ i := by exact_mod_cast hi
  apply blockCut_high hz (by decide)
  have h := mul_le_mul hi' hlog (by norm_num : (0:ℝ) ≤ 1125000) (Nat.cast_nonneg _)
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

theorem lower_sweep_main_sign {z : ℝ} (hz : 1 < z) (hlog : 1125000 ≤ Real.log z) {i : ℕ}
    (hi : 549 ≤ i) (ht : i ≤ 1008) :
    (D:ℝ)-lowerDeficit i ≤ scaledMain D z (lowerSweep z i) ∧
      SieveLower (strictSievePrimes z) (lowerSweep z i) := by
  let a := blockCut z i 1008
  have hlarge : Real.exp 600000+1 ≤ a := lower_sweep_cutoff hz hlog hi
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  let anchor := (terminalLower a ha).weights
  have he : lowerSweep z i=primeChain a z anchor (lowerSweepChild z i) := by
    simp only [lowerSweep,a,anchor,dif_pos ha]
  have hnorm := terminal_lower_normalized ha
  have hanchor : (D:ℝ)-scaledMain D a anchor ≤ 80000 := by
    unfold scaledMain
    change (D:ℝ)-(D:ℝ)*((sieveMain (strictSievePrimes a) (terminalLower a ha).weights
      (fun p=>2/(p:ℚ)):ℝ)/sieveV a) ≤ _
    rw [terminal_lower_main_exact]
    norm_num [D] at hnorm ⊢
    linarith only [hnorm]
  have hc : ∀ k < 1008-i, ∀ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)),
      scaledMain D p (lowerSweepChild z i p) - (D:ℝ) ≤ seedExcess (i+k-32) := by
    intro k hk p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < i+k by omega) hp
    have hpc : a ≤ (p:ℝ) :=
      (meshCut_antitone hz.le _ (show 0 < 32*(i+k+1) by omega)
        (show 32*(i+k+1) ≤ 32*1008 by omega)).trans (mem_primeBin.mp hp).2.1
    have hp6000 : Real.exp 6000 ≤ (p:ℝ) := by
      linarith [hpc,hlarge,Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 600000)]
    have hm := short_seed_main hp6000 (b:=i+k-32) (by omega) (by omega)
    simp only [lowerSweepChild,hidx]
    linarith only [hm]
  have hcost := block_chain_cost hz (show 0 < i by omega) ht hlarge
    ((D:ℝ)-scaledMain D a anchor) 80000 (fun b => seedExcess (b-32))
    (fun p => scaledMain D p (lowerSweepChild z i p)-D) hanchor hc
  rw [← scaled_lower_chain (by linarith : 5 ≤ a) haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (lower_deficit_bound hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (lowerDeficit i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  rw [he]
  refine ⟨?_,?_⟩
  · linarith only [hmain]
  · apply primeChain_lower (by linarith : 5 ≤ a) haz _ _ (terminal_lower_sign ha)
    intro p _
    exact (strictSeed p (shortLevel p (meshIndex z i p-32))).upper.certificate.upper

theorem upper_sweep_cutoff {z : ℝ} (hz : 1 < z) (hlog : 1340000 ≤ Real.log z) {i : ℕ}
    (hi : 581 ≤ i) : Real.exp 1125000 ≤ blockCut z i 688 := by
  have hi' : (581:ℝ) ≤ i := by exact_mod_cast hi
  have h := mul_le_mul hi' hlog (by norm_num : (0:ℝ) ≤ 1340000) (Nat.cast_nonneg _)
  have hz₀ : 0 < z := by linarith
  apply (Real.le_log_iff_exp_le (meshCut_pos hz₀ _ _)).mp
  change 1125000 ≤ Real.log (meshCut z (32*i) (32*688))
  unfold meshCut
  rw [Real.log_rpow hz₀,div_mul_eq_mul_div]
  push_cast
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<22016)).mpr
  linarith only [h]

theorem upper_sweep_main_sign {z : ℝ} (hz : 1 < z) (hlog : 1340000 ≤ Real.log z) {i : ℕ}
    (hi : 581 ≤ i) (ht : i ≤ 688) :
    scaledMain D z (upperSweep z i) ≤ (D:ℝ)+upperExcess i ∧
      SieveUpper (strictSievePrimes z) (upperSweep z i) := by
  let a := blockCut z i 688
  have hlarge : Real.exp 1125000 ≤ a := upper_sweep_cutoff hz hlog hi
  have ha₆ : Real.exp 6000 ≤ a := (Real.exp_le_exp.mpr (by norm_num)).trans hlarge
  have hbig : Real.exp 600000+1 ≤ a := by
    have h := Real.exp_le_exp.mpr (by norm_num : (600001:ℝ)≤1125000)
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
    rw [← Real.exp_add] at he
    norm_num at he
    linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤600000)]
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have hanchor : scaledMain D a (upperSweepAnchor z i)-(D:ℝ) ≤ seedExcess 688 := by
    have h := short_seed_main ha₆ (b:=688) (by decide) (by decide)
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)
  have hc : ∀ k < 688-i, ∀ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)),
      (D:ℝ)-scaledMain D p (upperSweepChild z i p) ≤ lowerDeficit (i+k-32) := by
    intro k hk p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < i+k by omega) hp
    have hpc : a ≤ (p:ℝ) :=
      (meshCut_antitone hz.le _ (show 0 < 32*(i+k+1) by omega)
        (show 32*(i+k+1) ≤ 32*688 by omega)).trans (mem_primeBin.mp hp).2.1
    have hp₀ : 0 < (p:ℝ) := (Real.exp_pos _).trans_le (hlarge.trans hpc)
    have hp₁ : 1 < (p:ℝ) := by linarith [hlarge,hpc,Real.add_one_le_exp (1125000:ℝ)]
    have hpl : 1125000 ≤ Real.log (p:ℝ) := (Real.le_log_iff_exp_le hp₀).mpr (hlarge.trans hpc)
    have hm := (lower_sweep_main_sign hp₁ hpl (i:=i+k-32) (by omega) (by omega)).1
    simp only [upperSweepChild,hidx]
    linarith only [hm]
  have hcost := block_chain_cost hz (show 0 < i by omega) ht hbig
    (scaledMain D a (upperSweepAnchor z i)-(D:ℝ)) (seedExcess 688) (fun b => lowerDeficit (b-32))
    (fun p => (D:ℝ)-scaledMain D p (upperSweepChild z i p)) hanchor hc
  rw [← scaled_upper_chain ha haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (upper_excess_bound hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (upperExcess i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  refine ⟨?_,?_⟩
  · change scaledMain D z (primeChain a z (upperSweepAnchor z i) (upperSweepChild z i)) ≤ _
    linarith only [hmain]
  · apply primeChain_upper ha haz
    · exact (strictSeed a (shortLevel a 688)).upper.certificate.upper
    · intro p hp
      have hx := (mem_primeBin.mp hp).2.1
      have hp₀ : 0 < (p:ℝ) := (Real.exp_pos _).trans_le (hlarge.trans hx)
      have hp₁ : 1 < (p:ℝ) := by linarith [hlarge,hx,Real.add_one_le_exp (1125000:ℝ)]
      have hpl : 1125000 ≤ Real.log (p:ℝ) := (Real.le_log_iff_exp_le hp₀).mpr (hlarge.trans hx)
      rw [← block_cut_self z (show 0 < i by omega)] at hp
      obtain ⟨k,hka,hkb,hpk⟩ := block_bin_cover hz.le (show 0 < i by omega) ht hp
      have he := block_index_eq hz (show 0 < i by omega) (show 0 < k by omega) hpk
      simpa only [upperSweepChild,he] using (lower_sweep_main_sign hp₁ hpl
        (i:=k-32) (by omega) (by omega)).2

theorem two_sweeps_grid {z : ℝ} (hz : 1 < z) (hlog : 1340000 ≤ Real.log z) {j : ℕ}
    (hj : 18592 ≤ j) (ht : j < 20521) :
    scaledMain D z (upperSweep z (j/32)) ≤ upper j ∧
      SieveUpper (strictSievePrimes z) (upperSweep z (j/32)) := by
  have h := upper_sweep_main_sign hz hlog (i:=j/32) (by omega) (by omega)
  refine ⟨h.1.trans ?_,h.2⟩
  exact_mod_cast sweep_grid_row hj ht

end
end TwinJacobsthal.Pass139
