import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Elementary 2-term rational logarithm separation lower bound |a log p - b log q| ≥ 1/(2 q^b) when p^a ≠ q^b. -/
def baker_two_term_rational_spec : Prop :=
  ∀ (p q a b : ℕ), 2 ≤ p → 2 ≤ q → 1 ≤ a → 1 ≤ b → p ^ a ≠ q ^ b →
    |(a : ℝ) * Real.log (p : ℝ) - (b : ℝ) * Real.log (q : ℝ)| ≥
      1 / (2 * max ((p ^ a : ℕ) : ℝ) ((q ^ b : ℕ) : ℝ))

theorem target_lemma : baker_two_term_rational_spec := by
  have step {m n : ℕ} (hm : 0<m) (hmn : m<n) :
      1/(2*(n:ℝ)) ≤ Real.log (n:ℝ)-Real.log (m:ℝ) := by
    have ha : (0:ℝ)<m := by exact_mod_cast hm
    have hb : (0:ℝ)<n := by exact_mod_cast (hm.trans hmn)
    have gap : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne',inv_div] at h
    apply le_trans _ h
    field_simp
    linarith
  intro p q a b hp hq _ _ hne
  rw [←Real.log_pow,←Real.log_pow,←Nat.cast_pow,←Nat.cast_pow]
  rcases lt_or_gt_of_ne hne with h|h
  · have h' : ((p^a:ℕ):ℝ) ≤ ((q^b:ℕ):ℝ) := by exact_mod_cast h.le
    rw [max_eq_right h',abs_sub_comm]
    exact (step (pow_pos (by omega) _) h).trans (le_abs_self _)
  · have h' : ((q^b:ℕ):ℝ) ≤ ((p^a:ℕ):ℝ) := by exact_mod_cast h.le
    rw [max_eq_left h']
    exact (step (pow_pos (by omega) _) h).trans (le_abs_self _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
