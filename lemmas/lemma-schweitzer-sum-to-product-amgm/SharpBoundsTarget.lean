/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_schweitzer_sum_to_product_amgm_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_schweitzer_sum_to_product_amgm_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-schweitzer-sum-to-product-amgm`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-schweitzer-sum-to-product-amgm/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Schweitzer Sum-to-Product Closure (S + m M T ≤ n(m + M) ⟹ 4 m M · S · T ≤ (m + M)² n²) (`lemma-schweitzer-sum-to-product-amgm`): Converts the summed chord bound ∑ a_i + m M ∑ (1/a_i) ≤ n(m + M) into Schweitzer's multiplicative inequality via 4 U V ≤ (U + V)². -/
def lemma_schweitzer_sum_to_product_amgm_spec : Prop :=
  ∀ (m M S T n_r : ℝ),
    0 ≤ m → 0 ≤ M → 0 ≤ S → 0 ≤ T → 0 ≤ n_r →
    S + m * M * T ≤ n_r * (m + M) →
    4 * m * M * S * T ≤ ((m + M) ^ 2) * (n_r ^ 2)

private theorem reverse_am_hm_close (m M S T n : ℝ)
    (hm : 0≤m) (hM : 0≤M) (hS : 0≤S) (hT : 0≤T)
    (h : S+m*M*T ≤ n*(m+M)) :
    4*m*M*S*T ≤ (m+M)^2*n^2 := by
  have hpos : 0 ≤ S+m*M*T := by positivity
  have hs := pow_le_pow_left₀ hpos h 2
  nlinarith only [sq_nonneg (S-m*M*T), hs]

theorem target_lemma : lemma_schweitzer_sum_to_product_amgm_spec := by
  intro m M S T n hm hM hS hT _ h
  exact reverse_am_hm_close m M S T n hm hM hS hT h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
