module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b78-propositional-hornsat-lin/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Dowling–Gallier Horn-SAT monotone flip bound: at most `1` true-assignment per variable (`n / n ≤ C`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (c : ℕ), 1 ≤ c ∧ (c : ℝ) ≤ C ∧
    ∀ (n : ℕ) (assign : Fin (n + 1) → Fin n → Bool),
      (∀ t : Fin n, ∀ i : Fin n, assign t.castSucc i ≤ assign t.succ i) →
        ((Finset.univ : Finset (Fin n)).filter (fun t => assign t.castSucc ≠ assign t.succ)).card ≤ c * n

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  intro n assign _
  simpa only [one_mul, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun t => assign t.castSucc ≠ assign t.succ)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
