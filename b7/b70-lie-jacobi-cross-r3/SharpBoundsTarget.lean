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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b70-lie-jacobi-cross-r3/ (exclude .lake/) -/


namespace SharpBounds

/-- Jacobi identity for the 3D cross product `(ℝ³, ×) ≅ so(3)` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℝ,
    let cr := fun (a : ℝ × ℝ × ℝ) (b : ℝ × ℝ × ℝ) =>
      (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
    let u := (u1, u2, u3); let v := (v1, v2, v3); let w := (w1, w2, w3)
    let j1 := cr u (cr v w); let j2 := cr v (cr w u); let j3 := cr w (cr u v)
    |j1.1 + j2.1 + j3.1| + |j1.2.1 + j2.2.1 + j3.2.1| + |j1.2.2 + j2.2.2 + j3.2.2| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro u1 u2 u3 v1 v2 v3 w1 w2 w3
  dsimp
  ring_nf
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
