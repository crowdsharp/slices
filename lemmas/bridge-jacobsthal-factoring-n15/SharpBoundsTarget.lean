/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-jacobsthal-factoring-n15/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient

namespace CrowdSharp.Lemmas

/-- Wheel-density saving bridge: skipping multiples of primes ≤ p_k reduces search points by φ(W)/W while widening step by ≤ h(k). -/
def bridge_wheel_factoring_spec : Prop :=
  ∀ (W : ℕ), 1 ≤ W →
    0 < ((Nat.totient W : ℝ) / (W : ℝ)) ∧ ((Nat.totient W : ℝ) / (W : ℝ)) ≤ 1

theorem target_lemma : bridge_wheel_factoring_spec := by
  intro W hW
  have hW' : (0 : ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hφ : (0 : ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.mpr (show 0 < W by omega)
  have hφ' : (Nat.totient W : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  exact ⟨div_pos hφ hW', (div_le_iff₀ hW').2 (by simpa only [one_mul] using hφ')⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
