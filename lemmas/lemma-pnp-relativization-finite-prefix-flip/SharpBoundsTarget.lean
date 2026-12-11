/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_relativization_finite_prefix_flip : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_relativization_finite_prefix_flip := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-relativization-finite-prefix-flip`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-relativization-finite-prefix-flip/ (exclude .lake/) -/

import Mathlib.Data.Finset.Max

/-!
# Baker–Gill–Solovay Finite-Prefix Oracle Flip Witness
CrowdSharp Structural Lemma `lemma-pnp-relativization-finite-prefix-flip` (P vs. NP Buildup — `summit-pnp-three-barriers-williams`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-relativization-finite-prefix-flip`. -/
def pnp_relativization_finite_prefix_flip : Prop :=
  ∀ Q : Finset ℕ, ∃ m : ℕ, m ∉ Q ∧ ∀ q ∈ Q, q < m

theorem target_lemma : pnp_relativization_finite_prefix_flip := by
  intro Q
  by_cases h : Q.Nonempty
  · refine ⟨Q.max' h + 1, ?_, ?_⟩
    · intro hm
      have hu := Finset.le_max' Q _ hm
      omega
    · intro q hq
      exact (Finset.le_max' Q q hq).trans_lt (Nat.lt_succ_self _)
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    subst Q
    exact ⟨0, by simp, by simp⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
