module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b75-subspace-lattice-f2-3-total/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Galois number `|L(𝔽₂³)| = 1 + 7 + 7 + 1 = 16 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((1 + ((Finset.univ : Finset (Fin 3 → ZMod 2)).filter (fun v => v ≠ 0)).card + ((Finset.univ : Finset (Fin 3 → ZMod 2)).filter (fun v => v ≠ 0)).card + 1 : ℕ) : ℝ)

theorem target_bound : target_pred (16) := by
  dsimp only [target_pred]
  have h : (Finset.univ : Finset (Fin 3 → ZMod 2)).filter (fun v => v ≠ 0) = Finset.univ.erase 0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  norm_num [Fintype.card_fun, Fintype.card_fin, ZMod.card]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
