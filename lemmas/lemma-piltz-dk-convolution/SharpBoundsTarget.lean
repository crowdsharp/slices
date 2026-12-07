/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-piltz-dk-convolution/ -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CrowdSharp.Lemmas



def piltzD : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, piltzD k d

/-- Exact base identities: d_1(n) = 1 and d_2(n) = d(n) for all n ≥ 1. -/
def piltz_base_identities_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    piltzD 1 n = 1 ∧ piltzD 2 n = n.divisors.card

theorem target_lemma : piltz_base_identities_spec := by
  intro n hn
  have h₁ (m : ℕ) (hm : m ≠ 0) : piltzD 1 m = 1 := by
    change (∑ d ∈ m.divisors, if d = 1 then (1 : ℕ) else 0) = 1
    rw [Finset.sum_ite_eq' m.divisors 1 (fun _ => 1)]
    simp [Nat.one_mem_divisors, hm]
  refine ⟨h₁ n (by omega), ?_⟩
  change (∑ d ∈ n.divisors, piltzD 1 d) = _
  calc
    _ = ∑ _d ∈ n.divisors, 1 := Finset.sum_congr rfl fun d hd =>
      h₁ d (Nat.pos_of_mem_divisors hd).ne'
    _ = _ := by simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
