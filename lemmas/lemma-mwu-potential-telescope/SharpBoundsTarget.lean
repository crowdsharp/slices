import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Multiplicative Weights Log-Partition Potential Telescoping Lemma (`lemma-mwu-potential-telescope`): Standalone potential-telescoping lemma turning per-round CGF bounds into finite-horizon expert regret. -/
def lemma_mwu_potential_telescope_spec : Prop :=
  ∀ (N T : ℕ) (Φ avg_loss : ℕ → ℝ) (L_star η : ℝ),
    1 ≤ N → 0 < η →
    Φ 0 = (N : ℝ) →
    Real.exp (-η * L_star) ≤ Φ T →
    (∀ t : ℕ, t < T → 0 < Φ t ∧ Real.log (Φ (t + 1) / Φ t) ≤ -η * avg_loss t + (η ^ 2) / 8) →
    (∑ t ∈ Finset.range T, avg_loss t) - L_star ≤ (Real.log (N : ℝ)) / η + (η * (T : ℝ)) / 8

theorem target_lemma : lemma_mwu_potential_telescope_spec := by
  intro N T P loss l η hn he h0 hl hs
  have pos (i : ℕ) (hi : i≤T) : 0<P i := by
    rcases lt_or_eq_of_le hi with h|rfl
    · exact (hs i h).1
    · exact (Real.exp_pos _).trans_le hl
  have last := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at last
  have step (i) (hi : i<T) : Real.log (P (i+1))-Real.log (P i) ≤ -η*loss i+η^2/8 := by
    simpa [Real.log_div (pos (i+1) (by omega)).ne' (pos _ hi.le).ne'] using (hs i hi).2
  have bound := Finset.sum_le_sum (s:=Finset.range T) (fun i hi => step i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub (fun i => Real.log (P i)), h0,Finset.sum_add_distrib,← Finset.mul_sum] at bound
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
  field_simp [he.ne']
  nlinarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
