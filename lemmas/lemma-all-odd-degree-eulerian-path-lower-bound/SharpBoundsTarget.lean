/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_all_odd_degree_eulerian_path_lower_bound/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Odd-Degree Endpoint Necessity: Any Graph With 2m Odd-Degree Vertices Requires ≥ m Edge-Disjoint Paths (`lemma-all-odd-degree-eulerian-path-lower-bound`): Internal vertices of any simple path have degree 2 (even) in that path, so parity changes only at the 2 endpoints of each path; hence covering 2m odd-degree vertices requires at least m paths (making ⌈n/2⌉ sharp on every all-odd-degree connected graph, and on K_{2m} where all 2m degrees are 2m − 1!). -/
def lemma_all_odd_degree_eulerian_path_lower_bound_spec : Prop :=
  ∀ (n k : ℕ) (deg : Fin n → ℕ) (endA endB : Fin k → Fin n),
    (∀ v : Fin n, deg v % 2 = 1 →
      ((Finset.univ.filter (fun r : Fin k => endA r = v)).card +
       (Finset.univ.filter (fun r : Fin k => endB r = v)).card) % 2 = 1) →
    (Finset.univ.filter (fun v : Fin n => deg v % 2 = 1)).card ≤ 2 * k

theorem target_lemma : lemma_all_odd_degree_eulerian_path_lower_bound_spec := by
  intro n k deg e₁ e₂ h
  let P := Finset.univ.filter (fun v : Fin n => deg v % 2 = 1)
  let T (e : Fin k → Fin n) (v) := (Finset.univ.filter (fun r => e r=v)).card
  have hcount (e : Fin k → Fin n) : (∑ v : Fin n, T e v) = k := by
    simpa [T] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin n)) e
  calc
    P.card = ∑ _v ∈ P, (1:ℕ) := by simp
    _ ≤ ∑ v ∈ P, (T e₁ v+T e₂ v) := by
      apply Finset.sum_le_sum
      intro v hv
      have he := h v (Finset.mem_filter.1 hv).2
      change 1 ≤ T e₁ v+T e₂ v
      change (T e₁ v+T e₂ v)%2=1 at he
      omega
    _ ≤ ∑ v : Fin n, (T e₁ v+T e₂ v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2*k := by
      rw [Finset.sum_add_distrib,hcount,hcount]
      omega

#print axioms target_lemma

end CrowdSharp.Lemmas
