/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_nt_primorial_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_nt_primorial_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-nt-primorial-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-nt-primorial-pos/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Positivity of Every Primorial Product p_k# ≥ 1. -/
noncomputable def lemma_w2_nt_primorial_pos_spec : Prop :=
  ∀ N : ℕ, 1 ≤ ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), p

theorem target_lemma : lemma_w2_nt_primorial_pos_spec := by
  intro N
  have h : (∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2
  exact Nat.pos_of_ne_zero h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
