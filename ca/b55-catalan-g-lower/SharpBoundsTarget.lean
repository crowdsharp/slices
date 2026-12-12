import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b55-catalan-g-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Catalan's Constant Lower Bound `C ≤ G = ∑' n, (-1)^n / (2n + 1)²`. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ∑' n : ℕ, ((-1 : ℝ) ^ n) / (2 * (n : ℝ) + 1) ^ 2

set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

private def scale : ℕ := 1000000000000

private def fixedPrefix (d : ℕ → ℕ) (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => fixedPrefix d s n + s n * ↑(scale / d n)

private theorem fixedTerm (d : ℕ) (hd : 0 < d) :
    |1 / (d : ℝ) - ((scale / d : ℕ) : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hlo : ((scale / d : ℕ) : ℝ) * (d : ℝ) ≤ (scale : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self scale d
  have hhi : (scale : ℝ) < (d : ℝ) * (((scale / d : ℕ) : ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ scale hd
  have h₁ : ((scale / d : ℕ) : ℝ) / (scale : ℝ) ≤ (1:ℝ) / (d : ℝ) := (div_le_div_iff₀ hscale hdR).2 (by simpa only [one_mul] using hlo)
  have h₂ : (1 : ℝ)/(d : ℝ) ≤ (((scale / d : ℕ) : ℝ)+1) / (scale : ℝ) :=
    (div_le_div_iff₀ hdR hscale).2 (by simpa only [one_mul, mul_one, mul_comm] using hhi.le)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  rw [add_div] at h₂
  exact (sub_le_iff_le_add').mpr h₂

private theorem fixedError (d : ℕ → ℕ) (s : ℕ → ℤ)
    (hd : ∀ k, 0 < d k) (hs : ∀ k, |((s k : ℤ) : ℝ)| = 1) (n : ℕ) :
    |(∑ k ∈ Finset.range n, (s k : ℝ) * (1 / (d k : ℝ))) -
      ((fixedPrefix d s n : ℤ) : ℝ) / (scale : ℝ)| ≤ (n : ℝ) / (scale : ℝ) := by
  induction n with
  | zero => simp [fixedPrefix, scale]
  | succ n ih =>
    rw [Finset.sum_range_succ, fixedPrefix]
    push_cast only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_succ]
    rw [add_div, add_div, mul_div_assoc, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le ..).trans (add_le_add ih ?_)
    rw [abs_mul, hs, one_mul]
    exact fixedTerm (d n) (hd n)

private def denom (n : ℕ) : ℕ := (2*n+1)^2

private theorem denomCast (n : ℕ) : (denom n : ℝ) = (2*(n : ℝ)+1)^2 := by
  simp only [denom, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]

private def sign (n : ℕ) : ℤ := (-1)^n

private theorem signCast (n : ℕ) : (sign n : ℝ) = (-1 : ℝ)^n := by
  simp only [sign, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem catError (n : ℕ) :
    |(∑ k ∈ Finset.range n, (-1 : ℝ)^k / (2*(k : ℝ)+1)^2) -
      ((fixedPrefix denom sign n : ℤ) : ℝ) / (scale : ℝ)| ≤ (n : ℝ) / (scale : ℝ) := by
  simpa only [denomCast, signCast, mul_one_div] using fixedError denom sign
    (by intro k; unfold denom; positivity) (by intro k; simp only [signCast, abs_pow, abs_neg, abs_one, one_pow]) n

private theorem magnSummable : Summable (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)^2) := by
  have h : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine h.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  have hn : (0 : ℝ) ≤ n := by positivity
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  linarith

private theorem magnAntitone : Antitone (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)^2) := by
  intro m n h
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

private theorem catLimit :
    Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, (-1 : ℝ)^k * (1/(2*(k:ℝ)+1)^2))
    Filter.atTop (nhds (∑' k : ℕ, (-1 : ℝ)^k / (2*(k:ℝ)+1)^2)) := by
  simpa only [mul_one_div] using magnSummable.tendsto_alternating_series_tsum

set_option maxRecDepth 12000 in
private theorem catFixed : fixedPrefix denom sign 800 = 915965398870 := rfl

theorem target_bound : target_pred (91596539/100000000) := by
  have h := (abs_le.mp (catError 800)).1
  rw [catFixed] at h
  unfold scale at h
  norm_num at h
  have hlim := magnAntitone.alternating_series_le_tendsto catLimit 400
  norm_num only [Nat.reduceMul, Nat.reduceAdd, mul_one_div] at hlim
  unfold target_pred
  linarith only [h, hlim]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
