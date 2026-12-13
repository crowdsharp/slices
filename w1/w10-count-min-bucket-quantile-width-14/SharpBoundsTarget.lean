import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-count-min-bucket-quantile-width-14/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-count-min-bucket-quantile-width-14` — Streaming & Sketching · Count-Min Load Averaging):
    Count-Min Sketch Width-14 Minimum-Bucket Collision Ratio Constant (1/14).
    Exact deterministic minimum-bucket load fraction 1/14 across a width-14 hash table (tight on uniform loads), 2× sharper than Markov's single-row median bound 2/14. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ b : Fin 14 → ℝ,
    (∀ j : Fin 14, 0 ≤ b j) →
    ∃ j : Fin 14, b j ≤ C * (∑ i : Fin 14, b i)

theorem target_bound : target_pred (1/14) := by
  refine ⟨by norm_num, ?_⟩
  intro b _
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 14)))
    ⟨0,Finset.mem_univ _⟩ (fun j _ => h j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  linarith only [hsum]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
