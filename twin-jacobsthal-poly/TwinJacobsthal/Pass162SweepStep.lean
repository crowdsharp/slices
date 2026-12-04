import TwinJacobsthal.Pass162SweepSuffix
import TwinJacobsthal.Pass160SweepNorm

namespace TwinJacobsthal.Pass162
open Pass126 Pass127 Pass128 Pass139 Pass160
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000

private theorem mem_prime_bin_some {cut : ℕ → ℝ} {p : ℕ} (N : ℕ)
    (hp : p ∈ primeBin (cut N) (cut 0)) :
    ∃ t < N, p ∈ primeBin (cut (t+1)) (cut t) := by
  induction N with
  | zero =>
    have h := mem_primeBin.mp hp
    exact False.elim (not_lt_of_ge h.2.1 h.2.2)
  | succ n ih =>
    have h := mem_primeBin.mp hp
    by_cases he : cut n ≤ (p:ℝ)
    · obtain ⟨t,ht,hbin⟩ := ih (mem_primeBin.mpr ⟨h.1,he,h.2.2⟩)
      exact ⟨t,lt_trans ht (Nat.lt_succ_self n),hbin⟩
    · exact ⟨n,Nat.lt_succ_self n,mem_primeBin.mpr ⟨h.1,h.2.1,lt_of_not_ge he⟩⟩

/-- Arithmetic conditions shared by both signs. The first cut is the parent,
and the checked numerator bounds the aggregate analytic loss and norm. -/
structure SweepWindow (z : ℝ) (i n : ℕ) (indices cost : ℕ → ℕ) (terminal bound : ℕ) : Prop where
  cutoff : 9600016 ≤ Real.log z
  root : 2048 ≤ i
  first : indices 0 = i
  positive : ∀ t ≤ n+1, 0 < indices t
  bounded : ∀ t ≤ n+1, indices t ≤ 32768
  increasing : ∀ t ≤ n, indices t ≤ indices (t+1)
  anchor : 5 ≤ meshCut z i (indices (n+1))
  anchor_le_root : meshCut z i (indices (n+1)) ≤ z
  numeric : sweepNumerator indices cost n terminal ≤ 125000^2*i^2*bound

namespace SweepWindow
variable {z : ℝ} {i n : ℕ} {indices cost : ℕ → ℕ} {terminal bound : ℕ}

private theorem parent_bin (W : SweepWindow z i n indices cost terminal bound)
    {p : ℕ} (hp : p ∈ primeBin (meshCut z i (indices (n+1))) z) :
    ∃ t < n+1, p ∈ primeBin (meshCut z i (indices (t+1))) (meshCut z i (indices t)) := by
  have h0 : meshCut z i (indices 0) = z := by
    rw [W.first]
    simp [meshCut,div_self (show (i:ℝ) ≠ 0 by exact_mod_cast (show i ≠ 0 by have := W.root; omega))]
  exact mem_prime_bin_some (cut:=fun t => meshCut z i (indices t)) (n+1) (by simpa only [h0] using hp)

private theorem bound_le (W : SweepWindow z i n indices cost terminal bound) :
    sweepCost indices cost n terminal ≤ (i:ℝ)^2*bound :=
  sweep_cost_le_of_numerator indices cost n terminal i bound
    (fun t ht => W.positive t (by omega)) W.increasing W.numeric

private theorem sq_pos (W : SweepWindow z i n indices cost terminal bound) : (0:ℝ) < (i:ℝ)^2 := by
  have hi := W.root
  exact sq_pos_of_pos (by exact_mod_cast (show 0 < i by omega))

/-- Apply a lower Buchstab step with one certified arithmetic window. -/
theorem lower {H σ : ℝ} (hz : 1 < z) (hσ : 0 < σ)
    (W : SweepWindow z i n indices cost terminal bound)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (hasign : SieveLower (strictSievePrimes (meshCut z i (indices (n+1)))) anchor)
    (hamain : H-scaledMain H (meshCut z i (indices (n+1))) anchor ≤ terminal)
    (hanorm : fullNorm (meshCut z i (indices (n+1))) anchor ≤ σ*sieveV (meshCut z i (indices (n+1)))*terminal)
    (hc : ∀ t < n+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)) →
      SieveUpper (strictSievePrimes (p:ℝ)) (child p) ∧ scaledMain H p (child p)-H ≤ cost t ∧
        fullNorm p (child p) ≤ σ*sieveV p/(p:ℝ)*cost t) :
    let w := primeChain (meshCut z i (indices (n+1))) z anchor child
    SieveLower (strictSievePrimes z) w ∧ H-scaledMain H z w ≤ bound ∧
      fullNorm z w ≤ σ*sieveV z*bound := by
  refine ⟨primeChain_lower W.anchor W.anchor_le_root anchor child hasign ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t,ht,hp'⟩ := W.parent_bin hp
    exact (hc t ht p hp').1
  · exact le_of_mul_le_mul_left ((lower_chain_cost hz W.cutoff W.root indices cost W.first
      W.positive W.bounded W.increasing H terminal anchor child W.anchor W.anchor_le_root
      hamain (fun t ht p hp => (hc t ht p hp).2.1)).trans W.bound_le) W.sq_pos
  · exact full_norm_le_of_sweep hz W.cutoff W.root indices cost W.first W.positive W.bounded
      W.increasing σ hσ terminal bound anchor child W.anchor W.anchor_le_root hanorm
      (fun t ht p hp => (hc t ht p hp).2.2) W.numeric

/-- Apply an upper Buchstab step with one certified arithmetic window. -/
theorem upper {H σ : ℝ} (hz : 1 < z) (hσ : 0 < σ)
    (W : SweepWindow z i n indices cost terminal bound)
    (anchor : Finset ℕ → ℚ) (child : ℕ → Finset ℕ → ℚ)
    (hasign : SieveUpper (strictSievePrimes (meshCut z i (indices (n+1)))) anchor)
    (hamain : scaledMain H (meshCut z i (indices (n+1))) anchor-H ≤ terminal)
    (hanorm : fullNorm (meshCut z i (indices (n+1))) anchor ≤ σ*sieveV (meshCut z i (indices (n+1)))*terminal)
    (hc : ∀ t < n+1, ∀ p : ℕ, p ∈ primeBin
      (meshCut z i (indices (t+1))) (meshCut z i (indices t)) →
      SieveLower (strictSievePrimes (p:ℝ)) (child p) ∧ H-scaledMain H p (child p) ≤ cost t ∧
        fullNorm p (child p) ≤ σ*sieveV p/(p:ℝ)*cost t) :
    let w := primeChain (meshCut z i (indices (n+1))) z anchor child
    SieveUpper (strictSievePrimes z) w ∧ scaledMain H z w-H ≤ bound ∧
      fullNorm z w ≤ σ*sieveV z*bound := by
  refine ⟨primeChain_upper W.anchor W.anchor_le_root anchor child hasign ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t,ht,hp'⟩ := W.parent_bin hp
    exact (hc t ht p hp').1
  · exact le_of_mul_le_mul_left ((upper_chain_cost hz W.cutoff W.root indices cost W.first
      W.positive W.bounded W.increasing H terminal anchor child W.anchor W.anchor_le_root
      hamain (fun t ht p hp => (hc t ht p hp).2.1)).trans W.bound_le) W.sq_pos
  · exact full_norm_le_of_sweep hz W.cutoff W.root indices cost W.first W.positive W.bounded
      W.increasing σ hσ terminal bound anchor child W.anchor W.anchor_le_root hanorm
      (fun t ht p hp => (hc t ht p hp).2.2) W.numeric

end SweepWindow
end
end TwinJacobsthal.Pass162
