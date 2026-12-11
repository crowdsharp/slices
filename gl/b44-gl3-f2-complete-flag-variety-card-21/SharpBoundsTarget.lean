module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gl/b44-gl3-f2-complete-flag-variety-card-21/ (exclude .lake/) -/


namespace SharpBounds

/-- Complete Flag Variety Cardinality |GL₃(𝔽₂) / B(𝔽₂)| = #{(L ⊂ P ⊂ 𝔽₂³)} ≥ C (Exact 21 = 7 × 3) (`(2^3 - 1) * (2^2 - 1) / (2 - 1)^2 = |GL_3(F_2)| / |B(F_2)| >= C  (14 -> sharp 21)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).filter (fun uv => Nat.xor uv.1 uv.2 < uv.2 ∧ uv.1 < uv.2)).card * 3 : ℕ) : ℝ) ∧ (((2 ^ 3 - 1) * (2 ^ 2 - 1) : ℕ) : ℝ) ≥ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (21) := by
  unfold target_pred
  have h : ((Finset.Icc 1 7 ×ˢ Finset.Icc 1 7).filter
      (fun uv => Nat.xor uv.1 uv.2 < uv.2 ∧ uv.1 < uv.2)).card = 14 := by decide
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
