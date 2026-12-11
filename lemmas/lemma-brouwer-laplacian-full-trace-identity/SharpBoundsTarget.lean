/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_brouwer_laplacian_full_trace_identity/ -/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ky Fan Full-Basis Laplacian Trace Identity & k = n Brouwer Bound (∑_{a=1}^n ⟨u_a, L_G u_a⟩ = 2|E| ≤ |E| + C(n + 1, 2)) (`lemma-brouwer-laplacian-full-trace-identity`): Proves that for any simple graph G on n vertices and any orthonormal basis u₁,…,u_n of ℝⁿ (columns also orthonormal since UᵀU = I_n ⟹ UUᵀ = I_n), the sum of all n Laplacian quadratic forms equals 2|E(G)| ≤ |E(G)| + n(n + 1)/2, settling k = n of Brouwer's Conjecture. -/
def lemma_brouwer_laplacian_full_trace_identity_spec : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n → Fin n → ℝ),
    (∀ i j : Fin n, ∑ a : Fin n, u a i * u a j = if i = j then 1 else 0) →
    (∑ a : Fin n,
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
        (u a p.1 - u a p.2) ^ 2) ≤
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card : ℝ) +
        ((n * (n + 1) : ℕ) : ℝ) / 2

theorem target_lemma : lemma_brouwer_laplacian_full_trace_identity_spec := by
  intro n G _ u hu
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1<p.2 ∧ G.Adj p.1 p.2)
  change (∑ a : Fin n, ∑ p ∈ E, (u a p.1-u a p.2)^2) ≤ (E.card:ℝ)+((n*(n+1):ℕ):ℝ)/2
  have hper (p : Fin n × Fin n) (hp : p ∈ E) :
      (∑ a : Fin n, (u a p.1-u a p.2)^2) = 2 := by
    have hn := (Finset.mem_filter.mp hp).2.1.ne
    calc
      _ = ∑ a : Fin n, ((u a p.1*u a p.1 + u a p.2*u a p.2) - 2*(u a p.1*u a p.2)) :=
        Finset.sum_congr rfl (fun a _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
          hu p.1 p.1,hu p.2 p.2,hu p.1 p.2]
        norm_num [hn]
  rw [Finset.sum_comm,Finset.sum_congr rfl hper,Finset.sum_const,nsmul_eq_mul]
  let E' := E.image Prod.swap
  have he : E'.card=E.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hdis : Disjoint E E' := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp hp'
    subst p
    exact lt_asymm (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1
  have hc : E.card+E.card ≤ n*n := by
    have h := Finset.card_le_univ (E ∪ E')
    rw [Finset.card_union_of_disjoint hdis,he,Fintype.card_prod,Fintype.card_fin] at h
    exact h
  have hh : (E.card:ℝ)+(E.card:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast hc
  push_cast
  nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) n]

#print axioms target_lemma

end CrowdSharp.Lemmas
