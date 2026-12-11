/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-cohen-lenstra-automorphism/ -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Finite Cohen–Lenstra Euler-product normalization factor is strictly in (0, 1) for every prime p and cutoff K ≥ 1. -/
def bridge_cohen_lenstra_norm_spec : Prop :=
  ∀ (p K : ℕ), Nat.Prime p → 1 ≤ K →
    0 < ∏ k ∈ Finset.Icc 1 K, (1 - (p : ℝ) ^ (-(k : ℤ))) ∧
    (∏ k ∈ Finset.Icc 1 K, (1 - (p : ℝ) ^ (-(k : ℤ)))) < 1

theorem target_lemma : bridge_cohen_lenstra_norm_spec := by
  intro p K hp hK
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hfac (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      0 < 1 - (p : ℝ) ^ (-(k : ℤ)) ∧ 1 - (p : ℝ) ^ (-(k : ℤ)) < 1 := by
    have hk' : (0 : ℤ) < k := by exact_mod_cast (show 0 < k from (Finset.mem_Icc.mp hk).1)
    exact ⟨sub_pos.mpr (zpow_lt_one_of_neg₀ hp' (neg_neg_of_pos hk')),
      sub_lt_self _ (zpow_pos (zero_lt_one.trans hp') _)⟩
  refine ⟨Finset.prod_pos (fun k hk => (hfac k hk).1), ?_⟩
  simpa only [Finset.prod_const_one] using
    Finset.prod_lt_prod_of_nonempty₀ (g := fun _ : ℕ => (1 : ℝ))
      (fun k hk => (hfac k hk).1) (fun k hk => (hfac k hk).2)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
