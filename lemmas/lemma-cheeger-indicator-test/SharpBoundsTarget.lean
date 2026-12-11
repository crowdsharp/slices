/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_cheeger_indicator_test/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

namespace CrowdSharp.Lemmas

/-- Cheeger Indicator Vector Identity: (1/2) ∑_{u~v} (1_S(u) - 1_S(v))² = |∂S| -/
noncomputable def lemma_cheeger_indicator_test_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∑ u : Fin n, ∑ v : Fin n,
      if adj u v = true then ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then (1 : ℝ) else 0)) ^ 2 else 0) =
      2 * ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true)).card : ℝ)

theorem target_lemma : lemma_cheeger_indicator_test_spec := by
  classical
  intro n adj S _ hsym
  let F : Fin n × Fin n → ℝ := fun p =>
    if p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true then 1 else 0
  have hterm (u v : Fin n) :
    (if adj u v = true then ((if u ∈ S then (1 : ℝ) else 0) -
      (if v ∈ S then 1 else 0)) ^ 2 else 0) = F (u,v) + F (v,u) := by
    have hE := hsym v u
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases h : adj u v = true <;>
      simp [F, hu, hv, h, hE, sq]
  have hcount : (∑ u : Fin n, ∑ v : Fin n, F (u,v)) =
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true)).card : ℝ) := by
    rw [Finset.natCast_card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hswap : (∑ u : Fin n, ∑ v : Fin n, F (v,u)) = ∑ u, ∑ v, F (u,v) := Finset.sum_comm
  simp only [hterm, Finset.sum_add_distrib, hswap, hcount]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
