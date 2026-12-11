import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Checkerboard Lattice D_d Minimum Norm Squared = 2 -/
noncomputable def lemma_checkerboard_dn_minnorm_spec : Prop :=
  ∀ (d : ℕ) (z : Fin d → ℤ),
    z ≠ 0 → Even (∑ i : Fin d, z i) →
    (2 : ℤ) ≤ ∑ i : Fin d, (z i) ^ 2

theorem target_lemma : lemma_checkerboard_dn_minnorm_spec := by
  intro d z hz he
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! ha
    exact hz (funext ha)
  have hp : 0 < ∑ k, (z k)^2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i))
  have hd : 2 ∣ ∑ k, ((z k)^2-z k) := Finset.dvd_sum fun k _ =>
    by simpa [mul_sub,sq] using (even_iff_two_dvd.mp (z k).even_mul_pred_self)
  rw [Finset.sum_sub_distrib] at hd
  have hs := even_iff_two_dvd.mp he
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
