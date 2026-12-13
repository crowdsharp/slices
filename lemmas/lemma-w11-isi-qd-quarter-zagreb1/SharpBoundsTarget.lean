import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hypercube ISI Equals Quarter First Zagreb. -/
noncomputable def lemma_w11_isi_qd_quarter_zagreb1_spec : Prop :=
  ∀ d : ℕ, 2 ≤ d → 4 * (d ^ 2 * 2 ^ (d - 2)) = d ^ 2 * 2 ^ d

theorem target_lemma : lemma_w11_isi_qd_quarter_zagreb1_spec := by
  intro d hd
  calc
    _ = d^2 * (2^(d-2) * 2^2) := by ring
    _ = d^2 * 2^((d-2)+2) := by rw [pow_add]
    _ = _ := by rw [show d-2+2=d by omega]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
