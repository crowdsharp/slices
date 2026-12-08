module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b75-subspace-lattice-f2-4-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Gaussian binomial `[4 choose 2]_2 = (2^4 - 1)*(2^3 - 1)/((2^2 - 1)*(2 - 1)) = 35 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let pairs := (Finset.univ : Finset ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))).filter
    (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 ≠ uv.2)
  C ≤ ((pairs.card / 6 : ℕ) : ℝ)

theorem target_bound : target_pred (35) := by
  dsimp only [target_pred]
  let s : Finset (Fin 4 → ZMod 2) := Finset.univ.erase 0
  have hs : ((Finset.univ : Finset ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))).filter
      (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 ≠ uv.2)) = s.offDiag := by
    ext uv
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_erase, and_true]
  simp only [hs, Finset.offDiag_card, s, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] <;>
    norm_num [Fintype.card_fun, Fintype.card_fin, ZMod.card]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
