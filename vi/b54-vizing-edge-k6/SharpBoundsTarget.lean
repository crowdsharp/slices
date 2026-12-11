module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vi/b54-vizing-edge-k6/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Edge Chromatic Number `χ'(K_6) ≤ C`:
    there exists `k ≤ C` and a proper symmetric `k`-edge-coloring of `K_6`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (k : ℕ) (ecol : Fin 6 → Fin 6 → Fin k),
    (k : ℝ) ≤ C ∧
    (∀ u v : Fin 6, ecol u v = ecol v u) ∧
    (∀ u v w : Fin 6, u ≠ v → u ≠ w → v ≠ w → ecol u v ≠ ecol u w)

theorem target_bound : target_pred (5) := by
  unfold target_pred
  let col (u v : Fin 6) : Fin 5 := ⟨(if u.val = 5 then v.val else if v.val = 5 then u.val else (u.val + v.val) * 3) % 5, Nat.mod_lt _ (by decide)⟩
  exact ⟨5, col, by norm_num, by decide, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
