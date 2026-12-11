import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (N₀ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/b29-totient-even-all-n-ge-3/ (exclude .lake/) -/


namespace SharpBounds

/-- Threshold `N₀` above which `Nat.totient n` is always even (`N₀ = 3` exact). -/
def target_pred (N₀ : ℝ) : Prop :=
  3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ (n : ℝ) → Even (Nat.totient n)

theorem target_bound : target_pred (3) := by
  refine ⟨le_rfl,?_⟩
  intro n hn
  exact Nat.totient_even (show 2 < n from (show 3 ≤ n by exact_mod_cast hn))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
