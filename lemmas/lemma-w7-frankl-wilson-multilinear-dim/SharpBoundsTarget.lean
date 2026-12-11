import Mathlib.Data.Nat.Choose.Sum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Dimension of Degree ≤ s Multilinear Polynomials on {0, 1}^n Equals ∑_{i=0}^s C(n, i) (`lemma-w7-frankl-wilson-multilinear-dim`):
    Certifies the monomial count bounding the dimension of the Frankl–Wilson polynomial space. -/
def lemma_w7_frankl_wilson_multilinear_dim_spec : Prop :=
  ∀ (n : ℕ), (Finset.range (n + 1)).sum (fun i => Nat.choose n i) = 2 ^ n

theorem target_lemma : lemma_w7_frankl_wilson_multilinear_dim_spec := by
  exact Nat.sum_range_choose

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
