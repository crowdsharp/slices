/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bhatia_davis_algebraic_identity/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bhatia–Davis Exact Deficit Identity ((M − μ)(μ − m) − Var(X) = E[(M − X)(X − m)] ≥ 0) (`lemma-bhatia-davis-algebraic-identity`): Proves the exact algebraic identity (M − μ)(μ − m) − ∑ p_i (X_i − μ)² = ∑ p_i (M − X_i)(X_i − m), revealing simultaneously non-negativity and equality iff X ∈ {m, M} a.s.! -/
def lemma_bhatia_davis_algebraic_identity_spec : Prop :=
  ∀ (n : ℕ) (p X : Fin n → ℝ) (m M : ℝ),
    (∑ i : Fin n, p i = 1) →
    let μ := ∑ i : Fin n, p i * X i
    (M - μ) * (μ - m) - (∑ i : Fin n, p i * ((X i - μ) ^ 2)) =
      ∑ i : Fin n, p i * (M - X i) * (X i - m)

private theorem variance_identity (n : ℕ) (p X : Fin n → ℝ) (m M : ℝ)
    (hp : ∑ i : Fin n, p i=1) :
    let μ := ∑ i : Fin n, p i*X i
    (M-μ)*(μ-m) - (∑ i : Fin n, p i*(X i-μ)^2) =
      ∑ i : Fin n, p i*(M-X i)*(X i-m) := by
  let μ := ∑ i : Fin n, p i*X i
  change (M-μ)*(μ-m) - (∑ i : Fin n, p i*(X i-μ)^2) = _
  have hzero : (∑ i : Fin n, (p i*X i-μ*p i))=0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hp,mul_one]
    exact sub_self μ
  have he :
      (∑ i : Fin n, (p i*(M-X i)*(X i-m) + p i*(X i-μ)^2)) = (M-μ)*(μ-m) := by
    calc
      _ = ∑ i : Fin n, (p i*((M-μ)*(μ-m)) + (M+m-2*μ)*(p i*X i-μ*p i)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
          hp,hzero,mul_zero,one_mul,add_zero]
  rw [Finset.sum_add_distrib] at he
  linarith only [he]

theorem target_lemma : lemma_bhatia_davis_algebraic_identity_spec := variance_identity

#print axioms target_lemma

end CrowdSharp.Lemmas
