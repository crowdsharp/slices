module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b75-euler-poincare-alternating/ (exclude .lake/) -/


namespace SharpBounds

/-- Alternating dimension sum of a short exact sequence `0 → ker(π₀) → ℝ^{n+1} → ℝ → 0` is `0 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (n : ℕ),
    let K : Submodule ℝ (Fin (n + 1) → ℝ) :=
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1)))
    |((Module.finrank ℝ K : ℝ) - ((n + 1 : ℕ) : ℝ) + 1)| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n
  let P : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hP : P.range = ⊤ := LinearMap.range_eq_top.mpr (fun r => ⟨fun _ => r, rfl⟩)
  have hdim := P.finrank_range_add_finrank_ker
  rw [hP, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hker : Module.finrank ℝ P.ker = n := by omega
  change |((Module.finrank ℝ P.ker : ℝ) - ((n + 1 : ℕ) : ℝ) + 1)| ≤ 0
  have hz : (n : ℝ) - ((n + 1 : ℕ) : ℝ) + 1 = 0 := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  norm_num [hker, hz]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
