module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b54-turan-hyper-k43-n7/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Turán 3-Graph `ex(7, K_4^(3)) ≥ C`:
    existence of a 3-uniform hypergraph on `Fin 7` with `≥ C` triples and no complete 4-set `K_4^(3)`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ H : Finset (Finset (Fin 7)),
    C ≤ (H.card : ℝ) ∧
    (∀ e ∈ H, e.card = 3) ∧
    ¬ ∃ Q : Finset (Fin 7), Q.card = 4 ∧ ∀ e : Finset (Fin 7), e ⊆ Q → e.card = 3 → e ∈ H

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (20) := by
  unfold target_pred
  let B : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 4, 5}, {0, 4, 6}, {1, 2, 3}, {1, 2, 4}, {1, 2, 6}, {1, 3, 5}, {1, 3, 6}, {1, 4, 5}, {1, 5, 6}, {2, 3, 4}, {2, 3, 5}, {2, 4, 6}, {2, 5, 6}, {3, 4, 5}, {3, 4, 6}, {4, 5, 6}}
  have hc : B.card = 23 := by decide
  have htest : ∀ Q : Finset (Fin 7), Q.card = 4 →
      ((Q.powersetCard 3).filter (fun e => e ∉ B)).Nonempty := by decide
  refine ⟨B, by norm_num [hc], by decide, ?_⟩
  rintro ⟨Q,hQ,hall⟩
  obtain ⟨e,he⟩ := htest Q hQ
  obtain ⟨hsub,hsize⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1
  exact (Finset.mem_filter.mp he).2 (hall e hsub hsize)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
