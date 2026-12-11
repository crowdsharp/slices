module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/b78-buss-frege-php-poly/ (exclude .lake/) -/


namespace SharpBounds

/-- Normalized Ben-Sasson–Wigderson Resolution width ratio `n / n = 1 ≤ C` for `n ≥ 1`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ), 2 ≤ n →
    ¬ ∃ f : Fin (n + 1) → Fin n, Function.Injective f ∧ (1 : ℝ) ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n _
  rintro ⟨f, hf, _⟩
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at h
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
