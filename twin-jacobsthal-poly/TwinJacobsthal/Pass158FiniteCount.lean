import TwinJacobsthal.Pass158Debit

namespace TwinJacobsthal.Pass158
open Pass126 Pass127 Pass128 Pass133 Pass138 Pass139 Pass146 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

private theorem root_index {z : ℝ} (hz : 1 < z) {i p : ℕ} (hi : 0 < i)
    (hp : p ∈ primeBin (meshCut z i 32256) z) :
    i ≤ meshIndex z i p ∧ meshIndex z i p < 32256 := by
  have h := mem_primeBin.mp hp
  apply mesh_index_in_range hz hi hi (by decide) h.1 h.2.1
  simpa [meshCut, div_self (show (i:ℝ) ≠ 0 by exact_mod_cast hi.ne')] using h.2.2

private theorem actual_main {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 4402 ≤ i) (hit : i < 32256) (htop : lowerCut i = 32256)
    {cap : ℝ} (hcap : 609516449879649501 ≤ (i:ℝ)^2*cap)
    (ha : 19 ≤ meshCut z i 32256) :
    (lower i:ℝ)-cap ≤ scaledMain D z
      (primeChain (meshCut z i 32256) z
        (terminalLower (meshCut z i 32256) ha).weights (childWeights z i)) := by
  let a := meshCut z i 32256
  let A := (terminalLower a ha).weights
  let w := childWeights z i
  let P := primeBin a z
  let W (p : ℕ) : ℝ := (2/(p:ℝ))*(sieveV p/sieveV z)
  have hW (p : ℕ) : 0 ≤ W p :=
    mul_nonneg (by positivity) (div_nonneg (sieveV_pos p).le (sieveV_pos z).le)
  have haz : a ≤ z := meshCut_le_parent hz.le (by omega) hit.le
  have hterm : (D:ℝ)-scaledMain D a A ≤ (D-lower 32256:ℕ) := by
    have ht := terminal_lower_scaled ha
    exact (sub_le_sub_left ht _).trans (real_sub_le_nat_sub _ _)
  have hboundary := mul_le_mul_of_nonneg_left hterm
    (div_nonneg (sieveV_pos a).le (sieveV_pos z).le)
  have hbase := prime_sum_le_mesh_loss hz.le (i:=i) (j:=32256)
    (by omega) hit.le (fun p => W p*(scaledMain D p (w p)-D)-primeDebit z i p)
    (fun k => upper (k-1024)-D) (by
      intro t ht p hp
      have h := (child_at hz hlog hi
        (show 4402 ≤ i+t by omega) (show i+t+1 ≤ 32768 by omega) hp).1
      have hidx := fine_index_eq hz (show 0 < i by omega) (show 0 < i+t by omega) hp
      have hn := real_sub_le_nat_sub (upper (i+t-1024)) D
      have hb : scaledMain D p (w p)-D-(debit (i+t):ℝ) ≤ (upper (i+t-1024)-D:ℕ) := by
        change scaledMain D p (childWeights z i p) ≤ _ at h
        linarith only [h,hn]
      change W p*(scaledMain D p (w p)-D)-W p*(debit (meshIndex z i p):ℝ) ≤ _
      rw [hidx]
      rw [←mul_sub,mul_comm (↑(upper (i+t-1024)-D):ℝ)]
      exact mul_le_mul_of_nonneg_left hb (hW p))
  rw [Finset.sum_sub_distrib] at hbase
  have hdebit := le_of_mul_le_mul_left
    ((total_debit_scaled hz hlog hi P (fun p hp => (mem_primeBin.mp hp).1)).trans hcap)
    (show 0 < (i:ℝ)^2 by positivity)
  have hrow := certified_lower_density_loss hz hlog (show 2048 ≤ i by omega) hit
    (show lowerCut i ≠ 0 by rw [htop]; decide)
  rw [htop] at hrow
  unfold lowerDensityLoss densityLoss at hrow
  have hchain := scaled_lower_chain (by linarith : 5 ≤ a) haz A w (H:=(D:ℝ))
  change (lower i:ℝ)-cap ≤ scaledMain D z (primeChain a z A w)
  change (∑ p ∈ P, W p*(scaledMain D p (w p)-D)) -
    (∑ p ∈ P, primeDebit z i p) ≤ _ at hbase
  change (D:ℝ) - scaledMain D z (primeChain a z A w) =
    sieveV a/sieveV z*((D:ℝ)-scaledMain D a A)+_ at hchain
  simp only [P,W,a] at hbase hdebit hchain hboundary
  norm_num [D] at hchain hboundary hbase hrow ⊢
  linarith only [hbase,hdebit,hrow,hboundary,hchain]

private theorem root_remainder {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i : ℕ} (hi : 4402 ≤ i) (hit : i ≤ 32256)
    (ha : 19 ≤ meshCut z i 32256) :
    chainRemainder (meshCut z i 32256) z
      (terminalLower (meshCut z i 32256) ha).weights (childWeights z i) ≤
      z^((i:ℝ)/1024)*sieveV z/10^10 := by
  let a := meshCut z i 32256
  let Long := z^((i:ℝ)/1024)
  have hM : primeBinMass a z ≤ 13 := by
    have hi2 : 2048 ≤ i := by omega
    have hi0 : 0 < i := by omega
    have hiR : (4402:ℝ) ≤ i := by exact_mod_cast hi
    have h := mesh_slab_mass hz hlog (i:=i) (lo:=i) (hi:=32256)
      hi2 hi0 hit (by decide)
    have he : meshCut z i i = z := by
      simp [meshCut, div_self (show (i:ℝ) ≠ 0 by exact_mod_cast hi0.ne')]
    rw [he] at h
    have hr : (32256:ℝ)/(i:ℝ) ≤ 32256/4402 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hiR
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,hr]
  have hpos : 0 ≤ Long*sieveV z := mul_nonneg
    (Real.rpow_nonneg (by linarith) _) (sieveV_pos z).le
  have hc : ∀ p ∈ primeBin a z,
      2*fullNorm p (childWeights z i p) ≤ (60*Long*sieveV z/10^13)*(2/(p:ℝ)) := by
    intro p hp
    have hm := mem_primeBin.mp hp
    have hidx := root_index hz (by omega : 0 < i) hp
    have hbin := mesh_index_bin (i:=i) hz hm.1 (show 0 < meshIndex z i p by omega)
    have hnorm := (child_at hz hlog hi (show 4402 ≤ meshIndex z i p by omega) (by omega) hbin).2.2
    have hden := density_mesh_coefficient hz hlog (show 2048 ≤ i by omega)
      (by decide : 0 < 32256) (by decide : 32256 ≤ 32768) hm.2.1
    have hρ : sieveV p/sieveV z ≤ 60 := by
      have hiR : (4402:ℝ) ≤ i := by exact_mod_cast hi
      have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4402) hiR 2
      apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ)^2 by positivity)
      norm_num only [Nat.cast_ofNat] at hden
      linarith only [hden, hs]
    have hV := (div_le_iff₀ (sieveV_pos z)).mp hρ
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hm.1.pos
    have hl : 0 ≤ dividedLevel z i p :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) hp₀.le
    calc
      _ ≤ 2*(dividedLevel z i p*sieveV p/10^13) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
      _ ≤ 2*(dividedLevel z i p*(60*sieveV z)/10^13) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hl) (by norm_num)) (by norm_num)
      _ = _ := by unfold dividedLevel Long; ring
  have hsum : (∑ p ∈ primeBin a z, 2*fullNorm p (childWeights z i p)) ≤
      (60*Long*sieveV z/10^13)*13 := by
    let C : ℝ := 60*Long*sieveV z/10^13
    have hC : 0 ≤ C := by
      dsimp [C]
      rw [mul_assoc]
      exact div_nonneg (mul_nonneg (by norm_num) hpos) (by norm_num)
    calc
      _ ≤ ∑ p ∈ primeBin a z, C*(2/(p:ℝ)) := Finset.sum_le_sum hc
      _ = C*primeBinMass a z := by rw [primeBinMass,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hM hC
  have hterm := Pass147.terminal_remainder_small hz hlog (i:=i) (by omega)
  have hchain := chainRemainder_le (b:=z) (terminalLower a ha).weights (childWeights z i)
    (Pass112.remainderEnvelope a 15) (fun p => fullNorm p (childWeights z i p))
    (terminal_lower_root_remainder ha) (fun _ _ => le_rfl)
  have hcap : Pass112.remainderEnvelope a 15 + (60*Long*sieveV z/10^13)*13 ≤
      Long*sieveV z/10^10 := by
    change Pass112.remainderEnvelope a 15 ≤ Long*sieveV z/10^18 at hterm
    linarith only [hterm,hpos]
  exact hchain.trans ((add_le_add_left hsum _).trans hcap)

/-- An accepted lower row with positive slack after the residual charge
gives a finite count using the actual Pass157 weights. -/
theorem strict_count_at_row {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    {i : ℕ} (hi : 4402 ≤ i) (hit : i < 32256) (htop : lowerCut i = 32256)
    {cap c : ℝ} (hcap : 609516449879649501 ≤ (i:ℝ)^2*cap)
    (hc : c+1/10^10 ≤ ((lower i:ℝ)-cap)/D)
    (B : ℕ → Finset ℕ) (hres : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2)
    (L : ℕ) (hL : z^((i:ℝ)/1024) ≤ L) :
    c*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  let a := meshCut z i 32256
  have ha : 19 ≤ a := by
    have h := lower_mesh_anchor_large hz hlog (i:=i) (by omega) htop
    simpa only [a,htop] using h
  let A := (terminalLower a ha).weights
  let w := childWeights z i
  have haz : a ≤ z := meshCut_le_parent hz.le (by omega) hit.le
  have hsign : ∀ p ∈ primeBin a z, SieveUpper (strictSievePrimes (p:ℝ)) (w p) := by
    intro p hp
    have hidx := root_index hz (by omega : 0 < i) hp
    have hbin := mesh_index_bin (i:=i) hz (mem_primeBin.mp hp).1
      (show 0 < meshIndex z i p by omega)
    exact (child_at hz hlog hi (show 4402 ≤ meshIndex z i p by omega) (by omega) hbin).2.1
  have hcount := primeChain_interval_lower (by linarith : 5 ≤ a) haz A w
    (terminal_lower_sign ha) hsign B hres hcard L
  have hmain := mul_le_mul_of_nonneg_left
    (scaledMain_lower (by norm_num [D] : (0:ℝ) < D) _ (actual_main hz hlog hi hit htop hcap ha))
    (Nat.cast_nonneg L)
  have hrem := root_remainder hz hlog hi hit.le ha
  have hscale := mul_le_mul_of_nonneg_right hL (sieveV_pos z).le
  have hbounded : c*(L:ℝ)*sieveV z ≤
      (L:ℝ)*(sieveV z*(((lower i:ℝ)-cap)/D))-chainRemainder a z A w := by
    change chainRemainder a z A w ≤ z^((i:ℝ)/1024)*sieveV z/10^10 at hrem
    have hfactor : c*(L:ℝ)*sieveV z + (L:ℝ)*sieveV z/10^10 ≤
        (L:ℝ)*(sieveV z*(((lower i:ℝ)-cap)/D)) := by
      convert mul_le_mul_of_nonneg_left hc
        (mul_nonneg (Nat.cast_nonneg L) (sieveV_pos z).le) using 1 <;> ring
    linarith only [hrem,div_le_div_of_nonneg_right hscale (by norm_num : (0:ℝ) ≤ 10^10),hfactor]
  exact hbounded.trans ((sub_le_sub_right hmain _).trans hcount)

/-- The third manuscript anchor gives an unconditional finite count at
the stated higher logarithmic cutoff. -/
theorem strict_count_at_2209_div_512 {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (B : ℕ → Finset ℕ) (hres : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2)
    (L : ℕ) (hL : z^(2209/512:ℝ) ≤ L) :
    (1823/100000:ℝ)*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  apply strict_count_at_row hlog hz (i:=4418) (cap:=31230000000)
    (by decide) (by decide) (by decide) (by norm_num)
    (by rw [manuscript_anchors.2.2]; norm_num [D]) B hres hcard L
  change z^((4418:ℝ)/1024) ≤ L
  rwa [show (4418:ℝ)/1024 = 2209/512 by norm_num]

/-- Row 4406 still has positive slack after charging the full residual
main-term error and the divisor remainder. -/
theorem strict_count_at_2203_div_512 {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (B : ℕ → Finset ℕ) (hres : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2)
    (L : ℕ) (hL : z^(2203/512:ℝ) ≤ L) :
    (486/100000:ℝ)*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  have hl : lower 4406 = 36261118180 := by decide +kernel
  apply strict_count_at_row hlog hz (i:=4406) (cap:=31400000000)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
    (by rw [hl]; norm_num [D]) B hres hcard L
  change z^((4406:ℝ)/1024) ≤ L
  rwa [show (4406:ℝ)/1024 = 2203/512 by norm_num]

/-- The eight-tick charge and the high-cutoff seeds extend positivity to row 4402. -/
theorem strict_count_at_2201_div_512 {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (B : ℕ → Finset ℕ) (hres : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2)
    (L : ℕ) (hL : z^(2201/512:ℝ) ≤ L) :
    (36/10^5:ℝ)*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  have hl : lower 4402 = 31817383743 := by decide +kernel
  apply strict_count_at_row hlog hz (i:=4402) (cap:=31455000000)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
    (by rw [hl]; norm_num [D]) B hres hcard L
  change z^((4402:ℝ)/1024) ≤ L
  rwa [show (4402:ℝ)/1024 = 2201/512 by norm_num]

theorem strict_count_pos_at_2209_div_512 {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (B : ℕ → Finset ℕ) (hres : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2)
    (L : ℕ) (hL : z^(2209/512:ℝ) ≤ L) :
    0 < strictIntervalCount z B L := by
  have hpos : (0:ℝ) < L := (Real.rpow_pos_of_pos (by linarith) _).trans_le hL
  have hh := strict_count_at_2209_div_512 hlog hz B hres hcard L hL
  exact_mod_cast (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1823/100000) hpos) (sieveV_pos z)) hh)

/-- Export the lower weights with their main term and full remainder so the
same certificate can be applied after a shift of the prime support. -/
theorem certified_weights_at_row {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    {i : ℕ} (hi : 4402 ≤ i) (hit : i < 32256) (htop : lowerCut i = 32256)
    {cap : ℝ} (hcap : 609516449879649501 ≤ (i:ℝ)^2*cap) :
    ∃ w : Finset ℕ → ℚ,
      SieveLower (strictSievePrimes z) w ∧
      sieveV z*(((lower i:ℝ)-cap)/D) ≤
        (sieveMain (strictSievePrimes z) w (fun p => 2/(p:ℚ)):ℝ) ∧
      (sieveRemainder (strictSievePrimes z) w (fun _ => 2):ℝ) ≤
        z^((i:ℝ)/1024)*sieveV z/10^10+1 := by
  let a := meshCut z i 32256
  have ha : 19 ≤ a := by
    have h := lower_mesh_anchor_large hz hlog (i:=i) (by omega) htop
    simpa only [a,htop] using h
  let A := (terminalLower a ha).weights
  let w := childWeights z i
  have haz : a ≤ z := meshCut_le_parent hz.le (by omega) hit.le
  have ha₅ : 5 ≤ a := by linarith
  have hsign : ∀ p ∈ primeBin a z, SieveUpper (strictSievePrimes (p:ℝ)) (w p) := by
    intro p hp
    have hidx := root_index hz (by omega : 0 < i) hp
    have hbin := mesh_index_bin (i:=i) hz (mem_primeBin.mp hp).1
      (show 0 < meshIndex z i p by omega)
    exact (child_at hz hlog hi (show 4402 ≤ meshIndex z i p by omega) (by omega) hbin).2.1
  have hlow := primeChain_lower ha₅ haz A w (terminal_lower_sign ha) hsign
  refine ⟨primeChain a z A w, hlow, scaledMain_lower (by norm_num [D]) _ (actual_main hz hlog hi hit htop hcap ha), ?_⟩
  rw [sieveRemainder_eq_nontrivial,hlow.1,abs_one,Rat.cast_add,Rat.cast_one,
    primeChain_remainder ha₅ haz]
  exact add_le_add_right (root_remainder hz hlog hi hit.le ha) 1

end
end TwinJacobsthal.Pass158
