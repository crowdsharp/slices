import TwinJacobsthal.Stage1DensityEndpointAbel
import TwinJacobsthal.Stage1SmoothVolterra

namespace TwinJacobsthal.Stage1

open Pass126 Pass127 Pass128
open scoped BigOperators
noncomputable section

private def realSupportDensity (Q : Finset ℕ) : ℝ :=
  (sieveDensity Q fun p => 2/(p:ℚ))

private theorem support_density_pos (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 5 ≤ p) :
    0 < realSupportDensity Q := by
  unfold realSupportDensity sieveDensity
  push_cast
  exact Finset.prod_pos fun p hp => by
    have h : (5:ℝ) ≤ p := by exact_mod_cast hQ p hp
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith))

private theorem reciprocal_density_chain (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (hq : ∀ p ∈ Q, 5 ≤ p) (hp : ∀ p ∈ ps, 5 ≤ p) :
    (realSupportDensity (buchstabChainSupport Q ps))⁻¹ = (realSupportDensity Q)⁻¹ +
      ((buchstabStages Q ps).map (fun t => (2/((t.1:ℝ)-2))/realSupportDensity t.2)).sum := by
  induction ps generalizing Q with
  | nil => simp [buchstabChainSupport,buchstabStages]
  | cons p ps ih =>
    have hp5 : 5 ≤ p := hp p (by simp)
    have hins : ∀ q ∈ insert p Q, 5 ≤ q := by
      intro q h
      rcases Finset.mem_insert.mp h with rfl | hm
      · exact hp5
      · exact hq q hm
    rw [buchstabChainSupport, ih _ hf.2 hins (fun r hr => hp r (List.mem_cons_of_mem _ hr))]
    have he : realSupportDensity (insert p Q) = (1-2/(p:ℝ))*realSupportDensity Q := by
      unfold realSupportDensity sieveDensity
      rw [Finset.prod_insert hf.1]
      push_cast
      rfl
    simp only [buchstabStages,List.map_cons,List.sum_cons]
    rw [he]
    have hpp : (5:ℝ) ≤ p := by exact_mod_cast hp5
    let v := realSupportDensity Q
    have hv : v ≠ 0 := (support_density_pos Q hq).ne'
    have hden : (1:ℝ)-2/(p:ℝ) ≠ 0 := by
      have hp0 : 0 < (p:ℝ) := by linarith
      have hlt := (div_lt_iff₀ hp0).mpr (show (2:ℝ) < 1*p by linarith)
      exact (sub_pos.mpr hlt).ne'
    have hstep : ((1-2/(p:ℝ))*v)⁻¹ = v⁻¹+(2/((p:ℝ)-2))/v := by
      have hp0 : (p:ℝ) ≠ 0 := by linarith
      have hp2 : (p:ℝ)-2 ≠ 0 := by linarith
      rw [show (1:ℝ)-2/(p:ℝ) = ((p:ℝ)-2)/(p:ℝ) by field_simp [hp0]]
      field_simp [hp0,hp2,hv]
      <;> ring
    change ((1-2/(p:ℝ))*v)⁻¹+_ = v⁻¹+((2/((p:ℝ)-2))/v+_)
    rw [hstep,add_assoc]

/-- Exact reciprocal density increments absorb the Selberg factor
`2/(p-2)` on the half-open prime bins. -/
theorem reciprocal_sieve_density_difference {a b : ℝ} (ha : 5 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ primeBin a b, (2/((p:ℝ)-2))/sieveV p = (sieveV b)⁻¹-(sieveV a)⁻¹ := by
  have hr := reciprocal_density_chain (strictSievePrimes a) (primeSweep a b)
    (primeSweep_fresh _ _)
    (fun p hp => ((mem_strictSievePrimes _ _).mp hp).2.1)
    (fun p hp => by exact_mod_cast ha.trans (mem_primeSweep.mp hp).2.1)
  unfold realSupportDensity at hr
  rw [primeSweep_support ha hab, strict_density_cast, strict_density_cast,
    primeSweep_sum ha (fun p Q => (2/((p:ℝ)-2))/((sieveDensity Q fun r => 2/(r:ℚ)):ℝ))] at hr
  simp_rw [strict_density_cast] at hr
  linarith only [hr]

/-- A member of the normalized Volterra sum carries a nonnegative jump of
reciprocal sieve density. -/
def reciprocalDensityBin (z a b : ℝ) : ℝ :=
  ∑ p ∈ primeBin a b, (2/((p:ℝ)-2))*(sieveV z/sieveV p)

theorem reciprocal_density_bin_exact {z a b : ℝ} (ha : 5 ≤ a) (hab : a ≤ b) :
    reciprocalDensityBin z a b = sieveV z/sieveV b-sieveV z/sieveV a := by
  calc
    _ = sieveV z*(∑ p ∈ primeBin a b, (2/((p:ℝ)-2))/sieveV p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [reciprocal_sieve_density_difference ha hab]; ring

theorem stratum_reciprocal_density_budget {z : ℝ} (cut : ℕ → ℝ) (w lo hi : ℕ → ℚ)
    (n : ℕ) (boundary cap : ℚ) (h0 : cut 0 = z)
    (hcut : ∀ k ≤ n, 5 ≤ cut k ∧ cut k ≤ cut (k+1))
    (hlo : ∀ k < n+1, (lo (k+1):ℝ) ≤ sieveV z/sieveV (cut (k+1)))
    (hhi : ∀ k < n+1, sieveV z/sieveV (cut (k+1)) ≤ (hi (k+1):ℝ))
    (hcap : densityEndpointBudget w lo hi n boundary 1 ≤ cap) :
    (∑ k ∈ Finset.range (n+1), (w k:ℝ)*reciprocalDensityBin z (cut k) (cut (k+1))) +
      (boundary:ℝ)*(sieveV z/sieveV (cut (n+1))) ≤ (cap:ℝ) := by
  let A (k : ℕ) := sieveV z/sieveV (cut k)
  have hA0 : A 0 = (↑(1:ℚ):ℝ) := by simp [A,h0,(sieveV_pos z).ne']
  have hs : (∑ k ∈ Finset.range (n+1), (w k:ℝ)*reciprocalDensityBin z (cut k) (cut (k+1))) =
      ∑ k ∈ Finset.range (n+1), (w k:ℝ)*(A (k+1)-A k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have h := hcut k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [reciprocal_density_bin_exact h.1 h.2]
  rw [hs]
  exact (density_endpoint_abel_le w lo hi A n boundary 1 hA0 hlo hhi).trans (Rat.cast_le.mpr hcap)

end
end TwinJacobsthal.Stage1
