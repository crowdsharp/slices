/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_schwartz_zippel_inductive_fiber_sum/ -/

import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Schwartz–Zippel Inductive Fiber Arithmetic Identity ((d − k) · M^{n−2} · M + M^{n−1} · k = d · M^{n−1}) (`lemma-schwartz-zippel-inductive-fiber-sum`): Exact algebraic telescoping of the degenerate fiber bound (d − k) M^{n−2} · M and the generic univariate root bound M^{n−1} · k into d · M^{n−1} (independent of top-variable degree k!). -/
def lemma_schwartz_zippel_inductive_fiber_sum_spec : Prop :=
  ∀ (n d k M : ℕ), 2 ≤ n → k ≤ d →
    (d - k) * (M ^ (n - 2)) * M + k * (M ^ (n - 1)) = d * (M ^ (n - 1))

theorem target_lemma : lemma_schwartz_zippel_inductive_fiber_sum_spec := by
  intro n d k M hn hk
  rw [mul_assoc,← pow_succ,show n-2+1=n-1 by omega,← add_mul,Nat.sub_add_cancel hk]

#print axioms target_lemma

end CrowdSharp.Lemmas
