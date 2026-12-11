module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wa/b102-waring-cubes-23/ (exclude .lake/) -/


namespace SharpBounds

/-- Waring Minimal Cube Count for n = 23 ≤ C (Exact 9 cubes) (Minimal sum-of-cubes representation length for n = 23). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ L : List ℕ, (L.map (fun x => x ^ 3)).sum = 23 ∧ (L.length : ℝ) ≤ C

theorem target_bound : target_pred (9) := by
  unfold target_pred
  refine ⟨[1, 1, 1, 1, 1, 1, 1, 2, 2], ?_⟩
  norm_num [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
