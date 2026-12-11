/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B17CramerGranvilleConstBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B17CramerGranvilleConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cr/b17-cramer-granville-const/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: certified rational enclosure `[lo, hi]` of width `≤ W`
    around Granville's adjusted Cramér constant `2 * exp(-γ)`. -/
def B17CramerGranvilleConstBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ) (γ : ℝ),
    Filter.Tendsto
      (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹) - Real.log (m : ℝ))
      Filter.atTop (nhds γ) ∧
    (lo : ℝ) ≤ 2 * Real.exp (-γ) ∧ 2 * Real.exp (-γ) ≤ (hi : ℝ) ∧
    ((hi : ℝ) - (lo : ℝ)) ≤ W

private theorem harmonic_Icc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
  have hset : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ,Nat.succ_injective⟩ := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_map,Finset.mem_range,Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      exact ⟨j-1,by omega,by omega⟩
    · rintro ⟨k,hk,rfl⟩
      omega
  rw [hset,Finset.sum_map,harmonic,Rat.cast_sum]
  simp [Nat.succ_eq_add_one]

theorem target_bound : B17CramerGranvilleConstBound (1/1000000000000) := by
  let γ := Real.eulerMascheroniConstant
  let x := 2*Real.exp (-γ)
  obtain ⟨lo,hlo₁,hlo₂⟩ := exists_rat_btwn (show x-1/2000000000000 < x by linarith)
  obtain ⟨hi,hhi₁,hhi₂⟩ := exists_rat_btwn (show x < x+1/2000000000000 by linarith)
  refine ⟨lo,hi,γ, ?_,hlo₂.le,hhi₁.le,by linarith only [hlo₁,hhi₂]⟩
  simpa only [← harmonic_Icc] using Real.tendsto_harmonic_sub_log

#print axioms target_bound

end SharpBounds
