/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b85_kervaire_milnor_exotic_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b85_kervaire_milnor_exotic_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b85-kervaire-milnor-exotic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b85-kervaire-milnor-exotic/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Kervaire–Milnor Exotic Spheres Exact Sequence -/
noncomputable def lemma_b85_kervaire_milnor_exotic_spec : Prop :=
  let bpOrder (k : ℕ) : ℕ := 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) * 4; bpOrder 2 / 4 = 28 ∧ 2 ^ 5 * (2 ^ 5 - 1) = 992 ∧ ∀ k : ℕ, 2 ≤ k → 28 ≤ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1)

theorem target_lemma : lemma_b85_kervaire_milnor_exotic_spec := by
  refine ⟨by decide, by decide, fun k hk => ?_⟩
  have h2 : 2 ^ (2 : ℕ) ≤ 2 ^ (2*k-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (3 : ℕ) ≤ 2 ^ (2*k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mul_le_mul h2 (Nat.sub_le_sub_right h3 1)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
