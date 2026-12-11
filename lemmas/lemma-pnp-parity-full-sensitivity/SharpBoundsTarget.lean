import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-parity-full-sensitivity/ -/





/-!
# Parity Full Sensitivity (Every Single-Bit Flip Inverts XOR_n)
CrowdSharp Structural Lemma `lemma-pnp-parity-full-sensitivity` (P vs. NP Buildup — `summit-p-neq-np-circuit-superpolynomial`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-parity-full-sensitivity`. -/
def pnp_parity_full_sensitivity : Prop :=
  ∀ (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n),
    (∑ j : Fin n, Function.update x i (x i + 1) j) ≠ ∑ j : Fin n, x j

theorem target_lemma : pnp_parity_full_sensitivity := by
  intro n x i
  rw [Finset.sum_update_of_mem (Finset.mem_univ i) x,
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) x]
  intro h
  have hi : x i + 1 = x i := add_right_cancel h
  exact one_ne_zero (add_left_cancel (hi.trans (add_zero (x i)).symm))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
