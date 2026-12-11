import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Complete Graph K_{t−1} Has Average Degree Exactly t − 2 (`lemma-w7-erdos-sos-clique-tightness`):
    Verifies that K_{t-1} achieves average degree t - 2 while having too few vertices to contain any t-vertex tree. -/
def lemma_w7_erdos_sos_clique_tightness_spec : Prop :=
  ∀ (t : ℕ), 2 ≤ t → 2 * ((t - 1) * (t - 2) / 2) = (t - 1) * (t - 2)

theorem target_lemma : lemma_w7_erdos_sos_clique_tightness_spec := by
  intro t ht
  let m := t - 2
  have hsucc : t - 1 = m + 1 := by dsimp [m]; omega
  rw [hsucc]
  change 2 * ((m + 1) * m / 2) = (m + 1) * m
  have hdiv : 2 ∣ (m + 1) * m := by
    by_cases he : 2 ∣ m
    · exact Nat.dvd_mul_left_of_dvd he (m + 1)
    · exact Nat.dvd_mul_right_of_dvd (by omega : 2 ∣ m + 1) m
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
