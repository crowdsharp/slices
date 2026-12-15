import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under no/b96-nordhaus-gaddum-sum-n12/ (exclude .lake/) -/


namespace SharpBounds

/-- Nordhaus–Gaddum Chromatic Sum Bound χ(G)+χ(Ḡ) ≤ C for n = 12 (Exact 13) (Nordhaus–Gaddum (1956) complementary chromatic sum bound on n = 12 vertices). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 12 + 1 → (a + b : ℝ) ≤ C

theorem target_bound : target_pred (13) := by
  intro a b _ _ h
  have hsum : a + b ≤ 13 := h
  exact_mod_cast hsum

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
