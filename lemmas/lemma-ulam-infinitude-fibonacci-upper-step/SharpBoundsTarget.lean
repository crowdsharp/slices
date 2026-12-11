import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ulam_infinitude_fibonacci_upper_step/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ulam's Infinitude Lemma: At Every Step k ≥ 1, M = u_{k−1} + u_k Has a UNIQUE Representation Among u₀ < ⋯ < u_k, Proving u_{k+1} ≤ u_k + u_{k−1}! (`lemma-ulam-infinitude-fibonacci-upper-step`): For strictly increasing u₀ < u₁ < ⋯ < u_k, the largest pairwise sum u_{k−1} + u_k is strictly greater than u_k and strictly greater than EVERY other pair sum u_i + u_j ((i, j) ≠ (k − 1, k)), so u_{k−1} + u_k ALWAYS has multiplicity 1 — guaranteeing u_{k+1} exists and satisfies u_{k+1} ≤ u_k + u_{k−1}! -/
def lemma_ulam_infinitude_fibonacci_upper_step_spec : Prop :=
  ∀ (k : ℕ) (u : ℕ → ℕ),
    1 ≤ k → StrictMono u →
    (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
      (fun p => p.1 < p.2 ∧ u p.1 + u p.2 = u (k - 1) + u k)).card = 1

theorem target_lemma : lemma_ulam_infinitude_fibonacci_upper_step_spec := by
  intro k u hk hu
  have hm : k - 1 < k := by omega
  let S := (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun p => p.1 < p.2 ∧ u p.1 + u p.2 = u (k - 1) + u k))
  change S.card = 1
  have hS : S = {(k-1,k)} := by
    ext p
    rcases p with ⟨i,j⟩
    simp only [S, Finset.mem_filter, 
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, hij, hsum⟩
      obtain ⟨hi,hj⟩ := (Finset.mem_product (p := (i,j))).mp hp
      have hi := Finset.mem_range.mp hi
      have hj := Finset.mem_range.mp hj
      have hile : i ≤ k - 1 := by omega
      have hjle : j ≤ k := by omega
      have hule := hu.monotone hile
      have hvle := hu.monotone hjle
      refine ⟨?_, ?_⟩
      · by_contra hne
        have := hu (show i < k - 1 by omega)
        omega
      · by_contra hne
        have := hu (show j < k by omega)
        omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨Finset.mk_mem_product (Finset.mem_range.mpr (by omega))
        (Finset.mem_range.mpr (by omega)), hm, rfl⟩
  rw [hS, Finset.card_singleton]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
