import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_permanent_trivial_row_sum_product/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Elementary Row-Sum Product Permanent Upper Bound (perm(A) ≤ ∏_{i=1}^n r_i) (`lemma-permanent-trivial-row-sum-product`): Embedding permutations Equiv.Perm (Fin n) injectively into all functions Fin n → Fin n bounds perm(A) above by ∑_f ∏_i A_{i,f(i)} = ∏_i (∑_j A_{ij}). -/
def lemma_permanent_trivial_row_sum_product_spec : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℕ),
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) ≤
      ∏ i : Fin n, (∑ j : Fin n, A i j)

theorem target_lemma : lemma_permanent_trivial_row_sum_product_spec := by
  intro n A
  let includePerm (σ : Equiv.Perm (Fin n)) : Fin n → Fin n := σ
  have hinj : Function.Injective includePerm := fun _ _ h => Equiv.ext (congrFun h)
  rw [Fintype.prod_sum]
  calc
    _ = ∑ f ∈ Finset.univ.image includePerm, ∏ i, A i (f i) :=
      (Finset.sum_image (fun _ _ _ _ hf => hinj hf)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
