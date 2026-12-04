import Goldbach.V61MidpointRung9Extended
import Goldbach.V61MidpointIntegration

noncomputable section
namespace Goldbach.MidpointSift

/-- The witness conditions in the finite part of the gapless midpoint
corollary, with the exact exponent and both component caps. -/
def MidpointWitness (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1<a ∧ 1<b ∧ GoodPair n a b ∧ (a*b).Coprime 6 ∧
    JointCaps a b 5 3 3 ∧ |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ)

theorem boundedMidpoint_to_witness {n maxGap : ℕ} (h : BoundedMidpoint n maxGap) :
    MidpointWitness n := by
  obtain ⟨a,b,hab,ha,hb,hpair,h6,hP2a,hP2b,hcap,_,hgap⟩ := h
  refine ⟨a,b,ha,hb,hpair,h6,⟨hcap.trans (by omega),hP2a.2.trans (by omega),hP2b.2.trans (by omega)⟩,?_⟩
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab'), ← Nat.cast_sub hab]
  exact hgap.le

private theorem width_le_half {n : ℕ} (hn : 38950080 ≤ n) :
    (n : ℝ)^(23/25 : ℝ) ≤ (n : ℝ)/2 := by
  have hn' : (38950080 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hpow : (2 : ℝ)^25 ≤ (n : ℝ)^2 :=
    (by norm_num : (2 : ℝ)^25 ≤ (38950080 : ℝ)^2).trans (pow_le_pow_left₀ (by norm_num) hn' 2)
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ)≤(2 : ℝ)^25) hpow
    (by norm_num : (0 : ℝ) ≤ 1/25)
  have hleft : ((2 : ℝ)^(25 : ℕ))^(1/25 : ℝ) = 2 := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 2 by norm_num) (by decide : (25 : ℕ)≠0)
  have hright : ((n : ℝ)^(2 : ℕ))^(1/25 : ℝ) = (n : ℝ)^(2/25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  rw [hleft,hright] at hp
  have he : (n : ℝ)^(23/25 : ℝ)*(n : ℝ)^(2/25 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn0, show (23/25 + 2/25 : ℝ)=1 by norm_num, Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hn0.le (23/25 : ℝ))
  linarith only [he,hm]

theorem centered_witness_is_nontrivial {n a b : ℕ} (hn : 38950080 ≤ n)
    (hp : GoodPair n a b) (h : |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ)) :
    1<a ∧ 1<b := by
  have hsum : (a : ℝ)+b = n := by exact_mod_cast hp.2.2.1
  have hn' : (38950080 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hl,hr⟩ := abs_le.mp (h.trans (width_le_half hn))
  exact ⟨by exact_mod_cast (show (1 : ℝ)<a by linarith only [hsum,hn',hl]),
    by exact_mod_cast (show (1 : ℝ)<b by linarith only [hsum,hn',hr])⟩

theorem midpointWitness_p2_p3 {n : ℕ} (h : MidpointWitness n) :
    ∃ a b : ℕ, GoodPair n a b ∧ (a*b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 3 b ∧
      |(a : ℝ)-(b : ℝ)| ≤ (n : ℝ)^(23/25 : ℝ) := by
  obtain ⟨a,b,ha,hb,hpair,h6,hcap,hwidth⟩ := h
  have htotal := hcap.1
  rw [bigOmega_mul (by omega : a≠0) (by omega : b≠0)] at htotal
  by_cases h : bigOmega a ≤ 2
  · exact ⟨a,b,hpair,h6,⟨by omega,h⟩,⟨by omega,hcap.2.2⟩,hwidth⟩
  · have hb2 : bigOmega b ≤ 2 := by omega
    exact ⟨b,a,goodPair_symm hpair,by simpa only [mul_comm] using h6,
      ⟨by omega,hb2⟩,⟨by omega,hcap.2.1⟩,by simpa only [abs_sub_comm] using hwidth⟩

/-- Join the finite primorial scan to the full checked centered interval. -/
theorem finite_midpoint_join
    (hsmall : ∀ {n : ℕ}, Even n → 16 ≤ n → n ≤ 38950080 → BoundedMidpoint n 1908)
    {n : ℕ} (he : Even n) (hn : 16 ≤ n) (hu : n ≤ 3000000000000) : MidpointWitness n := by
  by_cases h : n ≤ 38950080
  · exact boundedMidpoint_to_witness (hsmall he hn h)
  · have hl : 38950080 ≤ n := by omega
    obtain ⟨a,b,hpair,hcap,h6,hwidth⟩ := centered_92_le_3000000000000 hl hu he
    have hnt := centered_witness_is_nontrivial hl hpair hwidth
    exact ⟨a,b,hnt.1,hnt.2,hpair,h6,hcap,hwidth⟩

end Goldbach.MidpointSift
