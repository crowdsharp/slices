import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Quantum SVP Sieving (0.257) Strictly Beats Classical BDGL (0.2925)
CrowdSharp Structural Lemma `lemma-pqc-quantum-svp-beats-classical` (`summit-post-quantum-lwe-sis-lattices`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pqc-quantum-svp-beats-classical`. -/
def pqc_quantum_svp_beats_classical : Prop :=
  (0 : ℝ) < 257 / 1000 ∧ (257 : ℝ) / 1000 < 2925 / 10000 ∧ (2925 : ℝ) / 10000 < 1

theorem target_lemma : pqc_quantum_svp_beats_classical := by
  norm_num [pqc_quantum_svp_beats_classical]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
