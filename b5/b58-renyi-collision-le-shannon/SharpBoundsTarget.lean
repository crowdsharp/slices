module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b58-renyi-collision-le-shannon/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Rényi Collision vs. Shannon Entropy:
    `-log(∑ p_i²) ≤ C · (-∑ p_i log p_i)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ),
    (∀ i, 0 < p i) → (∑ i : Fin n, p i) = 1 →
    -Real.log (∑ i : Fin n, (p i) ^ 2) ≤ C * (-(∑ i : Fin n, p i * Real.log (p i)))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p hp hsum
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := p) (p := p)
    (fun i _ => (hp i).le) hsum (fun i _ => hp i)
  simp only [smul_eq_mul, ← pow_two, one_mul] at h ⊢
  exact neg_le_neg h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
