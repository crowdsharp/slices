import Goldbach.QEndpointTransfer
import TwinJacobsthal.QExplicitEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Unconditional numerical Q bounds, with the inclusive Goldbach cutoff.
Both the companion's sharper coefficients and the manuscript constants survive. -/
open scoped Topology
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def qEnvelope (A B C W : ℝ) : ℝ := A*W*Real.log W+B*W+C*W^(3/4:ℝ)
def qNormalizedEnvelope (A B C W : ℝ) : ℝ := A*Real.log W+B+C*W^(-1/4:ℝ)
def BQ (W : ℝ) : ℝ :=
  qNormalizedEnvelope (15086313/100000000) (422460/1000000) (239836/10000) W
def BQSharp (W : ℝ) : ℝ :=
  qNormalizedEnvelope (15085973/100000000) (422300/1000000) (1911/80) W

theorem qEnvelope_continuousAt (A B C : ℝ) {W : ℝ} (hW : W ≠ 0) :
    ContinuousAt (qEnvelope A B C) W := by
  exact (((continuousAt_const.mul continuousAt_id).mul (Real.continuousAt_log hW)).add
    (continuousAt_const.mul continuousAt_id)).add
    (continuousAt_const.mul (Real.continuousAt_rpow_const W (3/4:ℝ) (Or.inl hW)))

theorem qEnvelope_eq_mul_normalized (A B C : ℝ) {W : ℝ} (hW : 0 < W) :
    qEnvelope A B C W = W*qNormalizedEnvelope A B C W := by
  have hp : W^(3/4:ℝ) = W^(-1/4:ℝ)*W := by
    simpa only [show (-1/4:ℝ)+1=3/4 by norm_num] using
      (Real.rpow_add_one (ne_of_gt hW) (-1/4:ℝ))
  unfold qEnvelope qNormalizedEnvelope
  rw [hp]
  ring

theorem Q6Inclusive_sharp_envelope {W : ℝ} (hW : 1 ≤ W) :
    Q6Inclusive W ≤ qEnvelope (15085973/100000000) (422300/1000000) (1911/80) W := by
  apply Q6Inclusive_bound_of_strict (by linarith)
    (qEnvelope_continuousAt _ _ _ (by linarith)).continuousWithinAt
  intro x hx
  exact TwinJacobsthal.Q6_explicit_numerical_envelope (hW.trans hx.le)

theorem Q6Inclusive_paper_envelope {W : ℝ} (hW : 1 ≤ W) :
    Q6Inclusive W ≤ qEnvelope (15086313/100000000) (422460/1000000) (239836/10000) W := by
  apply Q6Inclusive_bound_of_strict (by linarith)
    (qEnvelope_continuousAt _ _ _ (by linarith)).continuousWithinAt
  intro x hx
  exact TwinJacobsthal.Q6_paper_numerical_envelope (hW.trans hx.le)

theorem Q6Inclusive_le_mul_BQSharp {W : ℝ} (hW : 1 ≤ W) :
    Q6Inclusive W ≤ W*BQSharp W := by
  simpa only [BQSharp, qEnvelope_eq_mul_normalized _ _ _ (show 0 < W by linarith)]
    using Q6Inclusive_sharp_envelope hW

theorem Q6Inclusive_le_mul_BQ {W : ℝ} (hW : 1 ≤ W) :
    Q6Inclusive W ≤ W*BQ W := by
  simpa only [BQ, qEnvelope_eq_mul_normalized _ _ _ (show 0 < W by linarith)]
    using Q6Inclusive_paper_envelope hW

theorem Q_le_mul_BQSharp {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : Q P W ≤ W*BQSharp W :=
  (Q_le_Q6Inclusive hP (by linarith)).trans (Q6Inclusive_le_mul_BQSharp hW)

theorem Q_le_mul_BQ {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : Q P W ≤ W*BQ W :=
  (Q_le_Q6Inclusive hP (by linarith)).trans (Q6Inclusive_le_mul_BQ hW)

theorem Q6Inclusive_normalized_bound {W : ℝ} (hW : 1 ≤ W) :
    Q6Inclusive W/W ≤ BQ W := by
  exact (div_le_iff₀ (by linarith : 0 < W)).mpr
    (by simpa only [mul_comm] using Q6Inclusive_le_mul_BQ hW)

theorem Q_normalized_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : Q P W/W ≤ BQ W := by
  exact (div_le_iff₀ (by linarith : 0 < W)).mpr
    (by simpa only [mul_comm] using Q_le_mul_BQ hP hW)

theorem roughPrimes_Q_bound (z : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    Q (roughPrimes z) W ≤ W*BQ W :=
  Q_le_mul_BQ (fun _ hp => ⟨(mem_roughPrimes.mp hp).2.2, (mem_roughPrimes.mp hp).2.1⟩) hW

theorem Q_div_J_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W J : ℝ} (hW : 1 ≤ W) (hJ : 0 < J) : Q P W/J ≤ W*BQ W/J :=
  div_le_div_of_nonneg_right (Q_le_mul_BQ hP hW) hJ.le

end ArithmeticSupports
end Goldbach
