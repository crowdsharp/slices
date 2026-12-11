import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under rs/b79-rsk-involutions-s4/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of involutions in `S₄` (equals `∑_{λ ⊢ 4} f^λ = 10 ≥ C`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Equiv.Perm (Fin 4)),
    (∀ σ, σ ∈ S ↔ σ * σ = 1) → C ≤ (S.card : ℝ)

theorem target_bound : target_pred (10) := by
  intro S h
  let T := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ * σ = 1)
  have hST : S = T := by
    ext σ
    simpa only [T,Finset.mem_filter,Finset.mem_univ,true_and] using h σ
  have hc : T.card = 10 := by decide
  rw [hST,hc]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
