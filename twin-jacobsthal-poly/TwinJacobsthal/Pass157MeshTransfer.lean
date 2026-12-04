import TwinJacobsthal.Pass157MeshCost

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass129 Pass139 Pass146 Pass149 Pass152
noncomputable section
set_option maxHeartbeats 4500000

theorem meshCut_mul (z : ℝ) (i b k : ℕ) (hk : 0 < k) :
    meshCut z (k*i) (k*b) = meshCut z i b := by
  unfold meshCut
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hk.ne')]

theorem blockCut_four (z : ℝ) (i b : ℕ) :
    blockCut z (4*i) (4*b) = blockCut z i b := by
  unfold blockCut
  rw [show 32*(4*i)=4*(32*i) by omega,show 32*(4*b)=4*(32*b) by omega,
    meshCut_mul _ _ _ _ (by decide)]

theorem refined_block_chain_cost {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 0 < i) (ha : i ≤ a)
    (hlarge : Real.exp 30000+1 ≤ blockCut z i a)
    (E : ℝ) (e : ℕ) (err : ℕ → ℕ) (F : ℕ → ℝ) (he : E ≤ e)
    (hf : ∀ k < a-i, ∀ p ∈ primeBin (blockCut z i (i+k+1)) (blockCut z i (i+k)),
      F p ≤ err (i+k)) :
    ((32*(4*i):ℕ):ℝ)^2*((sieveV (blockCut z i a)/sieveV z)*E+
      ∑ p ∈ primeBin (blockCut z i a) z, ((2/(p:ℝ))*(sieveV p/sieveV z))*F p) ≤
      abelChainCost (refinedErrors err) (4*i) (4*a) e := by
  have h := abel_block_chain_cost hz (i:=4*i) (a:=4*a) (by omega) (by omega)
    (by rw [blockCut_four]; exact hlarge) E e (refinedErrors err) F he
  rw [blockCut_four] at h
  apply h
  intro k hk p hp
  let t := 4*i+k
  let b := t/4
  have hi' : i ≤ b := by dsimp [b,t]; omega
  have ht : b < a := by dsimp [b,t]; omega
  have hlo : blockCut z i (b+1) ≤ blockCut z (4*i) (t+1) := by
    rw [←blockCut_four z i (b+1)]
    exact meshCut_antitone hz.le _ (by omega) (by dsimp [b]; omega)
  have hhi : blockCut z (4*i) t ≤ blockCut z i b := by
    rw [←blockCut_four z i b]
    exact meshCut_antitone hz.le _ (by omega) (by dsimp [b]; omega)
  have hm := mem_primeBin.mp hp
  have hb : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b) :=
    mem_primeBin.mpr ⟨hm.1,hlo.trans hm.2.1,hm.2.2.trans_le hhi⟩
  change F p ≤ err b
  simpa only [Nat.add_sub_of_le hi'] using
    hf (b-i) (by omega) p (by simpa only [Nat.add_sub_of_le hi'] using hb)

private theorem startTick_refinement {j k : ℕ} :
    4*startTick j (j/32) (((4*j)/32+k)/4-j/32) ≤ startTick (4*j) ((4*j)/32) k := by
  by_cases hk : k=0
  · subst k
    have he : ((4*j)/32)/4-j/32=0 := by omega
    simp [startTick,he]
  · simp only [startTick,if_neg hk]
    split <;> omega

theorem refined_fractional_chain_cost {z : ℝ} (hz : 1 < z) {j a : ℕ} (hj : 0 < j)
    (h32 : 32 ≤ j) (ha : j/32 < a)
    (hlarge : Real.exp 30000+1 ≤ meshCut z j (32*a))
    (E : ℝ) (e : ℕ) (err : ℕ → ℕ) (F : ℕ → ℝ) (he : E ≤ e)
    (hf : ∀ k < a-j/32, ∀ p ∈ primeBin (meshCut z j (32*(j/32+k+1)))
      (meshCut z j (startTick j (j/32) k)), F p ≤ err (j/32+k)) :
    ((4*j:ℕ):ℝ)^2*((sieveV (meshCut z j (32*a))/sieveV z)*E+
      ∑ p ∈ primeBin (meshCut z j (32*a)) z, ((2/(p:ℝ))*(sieveV p/sieveV z))*F p) ≤
      fractionCost (refinedErrors err) (4*j) ((4*j)/32) (4*a) e := by
  have htop : meshCut z (4*j) (32*(4*a)) = meshCut z j (32*a) := by
    rw [show 32*(4*a)=4*(32*a) by omega,meshCut_mul _ _ _ _ (by decide)]
  have h := fractional_chain_cost hz (j:=4*j) (b:=(4*j)/32) (a:=4*a)
    (by omega) (by omega) (by omega) (htop ▸ hlarge) E e (refinedErrors err) F he
  rw [htop] at h
  apply h
  intro k hk p hp
  let b := ((4*j)/32+k)/4
  let d := b-j/32
  have hb0 : j/32 ≤ b := by dsimp [b]; omega
  have hb1 : b < a := by dsimp [b]; omega
  have hbd : j/32+d=b := by dsimp [d]; omega
  have hlo : meshCut z j (32*(b+1)) ≤ meshCut z (4*j) (32*((4*j)/32+k+1)) := by
    rw [←meshCut_mul z j (32*(b+1)) 4 (by decide)]
    exact meshCut_antitone hz.le _ (by omega) (by dsimp [b]; omega)
  have hhi : meshCut z (4*j) (startTick (4*j) ((4*j)/32) k) ≤
      meshCut z j (startTick j (j/32) d) := by
    rw [←meshCut_mul z j (startTick j (j/32) d) 4 (by decide)]
    apply meshCut_antitone hz.le _
    · have h := startTick_pos (b:=j/32) hj d
      omega
    · exact startTick_refinement
  have hm := mem_primeBin.mp hp
  have h' : p ∈ primeBin (meshCut z j (32*(j/32+d+1))) (meshCut z j (startTick j (j/32) d)) := by
    rw [hbd]
    exact mem_primeBin.mpr ⟨hm.1,hlo.trans hm.2.1,hm.2.2.trans_le hhi⟩
  change F p ≤ err b
  simpa only [hbd] using hf d (by omega) p h'

end
end TwinJacobsthal.Pass157
