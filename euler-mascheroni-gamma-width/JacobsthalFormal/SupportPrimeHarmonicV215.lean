import JacobsthalFormal.SupportAbelBoundsV215
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportPrimeReciprocal (p : ℕ) : ℝ := if Nat.Prime p then 1/(p : ℝ) else 0
def supportPrimeHarmonic (t : ℝ) : ℝ := supportCumulative supportPrimeReciprocal t
def supportPrimeError (B t : ℝ) : ℝ := supportPrimeHarmonic t - (Real.log (Real.log t)+B)
def supportPrimeWindow (a b : ℝ) : Finset ℕ := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def supportPrimeWeighted (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ supportPrimeWindow a b, f p/(p : ℝ)

theorem supportPrimeWindow_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ supportPrimeWindow a b ↔ a < p ∧ (p : ℝ) ≤ b ∧ Nat.Prime p := by
  simp only [supportPrimeWindow,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]
  tauto

theorem supportPrimeWeighted_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f p*supportPrimeReciprocal p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  simp only [supportPrimeReciprocal]
  split_ifs <;> simp [div_eq_mul_inv]

theorem support_loglog_hasDeriv {t B : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x)+B) (1/(t*Real.log t)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  convert ((Real.hasDerivAt_log ht0.ne').log hL.ne').add_const B using 1 <;> field_simp <;> ring

theorem support_loglog_deriv_continuous {a b B : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => Real.log (Real.log x)+B)) (Set.Icc a b) := by
  have hc : ContinuousOn (fun x : ℝ => 1/(x*Real.log x)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht
      change t ≠ 0
      linarith [ht.1]
    · intro t ht
      change t*Real.log t ≠ 0
      have ht1 : 1<t := ha.trans_le ht.1
      exact (mul_pos (by linarith) (Real.log_pos ht1)).ne'
  apply hc.congr
  intro t ht
  exact (support_loglog_hasDeriv (B := B) (ha.trans_le ht.1)).deriv

/-- The paper's increasing-weight prime sum comparison, with the error
hypotheses stated explicitly rather than assumed as external axioms. -/
theorem supportPrimeWeighted_upper_increasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportPrimeError B t)
    (hupper : supportPrimeError B b ≤ ε) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f b := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_increasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hinc hlower hupper
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

theorem supportPrimeWeighted_upper_decreasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportPrimeError B t ≤ ε)
    (hlower : -δ ≤ supportPrimeError B a) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f a := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_decreasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hdec hupper hlower
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

end
end JacobsthalFormal
