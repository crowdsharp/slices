import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pl/b76-platonic-solids-count/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of Schläfli pairs `(p, q)` with `3 ≤ p, q ≤ 6` and `(p - 2) * (q - 2) < 4`: `5 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (ℕ × ℕ),
    (∀ x, x ∈ S ↔ 3 ≤ x.1 ∧ x.1 ≤ 6 ∧ 3 ≤ x.2 ∧ x.2 ≤ 6 ∧ (x.1 - 2) * (x.2 - 2) < 4) →
    C ≤ (S.card : ℝ)

theorem target_bound : target_pred (5) := by
  intro S h
  let T := (((Finset.Icc 3 6 : Finset ℕ) ×ˢ Finset.Icc 3 6).filter
    (fun z => (z.1 - 2) * (z.2 - 2) < 4))
  have heq : S = T := by
    ext ⟨p,q⟩
    rw [h]
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    tauto
  have hc : T.card = 5 := by decide
  rw [heq, hc]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
