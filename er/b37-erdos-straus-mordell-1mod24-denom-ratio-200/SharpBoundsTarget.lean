import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b37-erdos-straus-mordell-1mod24-denom-ratio-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Mordell Hard-Class Erdős–Straus Denominator Scale max_{p∈{73,97,193}} min{z/p² : 4/p = 1/x+1/y+1/z} ≤ C (`max_{p in {73, 97, 193}} min_{4/p = 1/x + 1/y + 1/z} (max(x,y,z) / p^2) <= C  (2716 / 97^2 = 28 / 97 = 0.288660...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, p ∈ ({73, 97, 193} : Finset ℕ) → ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) ∧ (z : ℝ) ≤ C * ((p : ℝ) ^ 2)

theorem target_bound : target_pred (28/97) := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨20, 292, 730, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 194, 2716, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 1930, 4825, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
