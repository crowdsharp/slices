import Goldbach.V61MidpointCentered
import Goldbach.JointDeletionSieve

noncomputable section
namespace Goldbach.MidpointSift
open SelbergCounting

/-- Positive joint counts on any admissible prefix of the full centered
progression give a single squarefree, coprime witness in the requested window. -/
theorem centered_witness_of_clean_count {n L R ra rb : ℕ} {θ : ℝ} {P : Finset ℕ}
    (hn : 1 ≤ n) (he : Even n) (hθ : θ ≤ 1) (hwidth : 15 ≤ (n : ℝ) ^ θ)
    (hL : L ≤ centeredLength n θ)
    (hcount : 0 < cleanJointCount n 1 6 (midpointStart n ⌊(n : ℝ) ^ θ / 2⌋₊) L P R ra rb) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b R ra rb ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ := by
  let Y := ⌊(n : ℝ) ^ θ / 2⌋₊
  let C := cleanJointCount n 1 6 (midpointStart n Y) L P R ra rb
  have hC : (0 : ℝ) < C := by exact_mod_cast hcount
  obtain ⟨i, hi, _, hclean⟩ := exists_cleanJoint_of_positive_lower
    n 1 6 (midpointStart n Y) L R ra rb P le_rfl hC
  have hparam := centered_window_parameters hn hθ hwidth
  have hprefix : 6 * L + 13 ≤ 2 * Y := by
    have h := hparam.2.2
    omega
  obtain ⟨ha, hb, hsum, hgap, hcop⟩ := centered_progression he hparam.1 hprefix hi
  let a := 6 * i + midpointStart n Y
  let b := n - a
  change cleanJoint a (n - 1 * a) R ra rb at hclean
  rw [one_mul] at hclean
  exact ⟨a, b, ⟨Nat.zero_lt_one.trans ha, Nat.zero_lt_one.trans hb, hsum, hclean.1⟩, hclean.2, hcop, hgap.trans hparam.2.1⟩

end Goldbach.MidpointSift

