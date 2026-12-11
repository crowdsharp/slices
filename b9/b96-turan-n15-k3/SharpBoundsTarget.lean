module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b96-turan-n15-k3/ (exclude .lake/) -/


namespace SharpBounds

/-- Turán Number ex(15, K_{3}) ≥ C (Exact 56) (Exact K_3-free Turán graph T(15, 2) edge count). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin 15), ∃ _ : DecidableRel G.Adj,
    G.CliqueFree 3 ∧ C ≤ (G.edgeFinset.card : ℝ)

theorem target_bound : target_pred (56) := by
  unfold target_pred
  refine ⟨SimpleGraph.turanGraph 15 2, inferInstance, SimpleGraph.turanGraph_cliqueFree (by norm_num), ?_⟩
  change _ ≤ (SimpleGraph.turanNumber 15 2 : ℝ)
  norm_num [SimpleGraph.turanNumber_eq, Nat.choose]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
