import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Euler–Mascheroni Harmonic Lower Bound:
    for all `n ≥ 1`, `Real.eulerMascheroniConstant + C / (2n + 1) ≤ (∑_{k=1}^n 1/k) - log n` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Real.eulerMascheroniConstant + C / (2 * (n : ℝ) + 1) ≤
      (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ)

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology

private theorem logRatio {x : ℝ} (hx : 0 < x) :
    2/(2*x+1) ≤ Real.log ((x+1)/x) ∧
    Real.log ((x+1)/x) ≤ 1/(2*x)+1/(2*(x+1)) := by
  let u : ℝ := 1/(2*x+1)
  have hp : 0 < 2*x+1 := by positivity
  have hm : 0 < x+1 := by positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have hn : 0 < 1-u := sub_pos.mpr hu1
  have hd : 0 < 1-u^2 := by
    nlinarith [mul_pos hn (show 0 < 1+u by positivity)]
  have harg : (1+u)/(1-u) = (x+1)/x := by
    field_simp [hx.ne', hn.ne']
    dsimp [u]
    field_simp [hp.ne']
    <;> ring
  have he : 2*u/(1-u^2) = 1/(2*x)+1/(2*(x+1)) := by
    field_simp [hx.ne', hm.ne', hd.ne']
    dsimp [u]
    field_simp [hp.ne']
    <;> ring
  have hlo := Real.sum_range_le_log_div hu hu1 1
  have hhi := Real.log_div_le_sum_range_add hu hu1 0
  rw [harg] at hlo hhi
  norm_num at hlo hhi
  have hu2 : 2*u = 2/(2*x+1) := by dsimp [u]; ring
  have he' : 2*(u/(1-u^2)) = 2*u/(1-u^2) := by ring
  exact ⟨by linarith only [hlo,hu2], by linarith only [hhi,he',he]⟩

private noncomputable def shiftedH (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - Real.log (n+1:ℕ)

private theorem shiftedStep (n : ℕ) :
    let x : ℝ := (n+1:ℕ)
    shiftedH n - shiftedH (n+1) = Real.log ((x+1)/x) - 1/(x+1) := by
  dsimp
  rw [Real.log_div (by positivity) (by positivity)]
  unfold shiftedH
  rw [harmonic_succ (n+1)]
  push_cast
  simp only [one_div]
  ring

private theorem shiftedLimit (a : ℝ) :
    Tendsto (fun n : ℕ => shiftedH n - 1/(2*((n+1:ℕ):ℝ)+a))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have ha := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ => 2*((n+1:ℕ):ℝ)+a) atTop atTop :=
    (hx.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_add tendsto_const_nhds
  have ht := ha.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hden)
  simpa [shiftedH, Function.comp_def] using ht

private theorem shiftedEnclosure (n : ℕ) :
    Real.eulerMascheroniConstant + 1/(2*((n+1:ℕ):ℝ)+1) ≤ shiftedH n ∧
    shiftedH n ≤ Real.eulerMascheroniConstant + 1/(2*((n+1:ℕ):ℝ)) := by
  have hanti : Antitone (fun n : ℕ => shiftedH n - 1/(2*((n+1:ℕ):ℝ)+1)) := by
    apply antitone_nat_of_succ_le
    intro j
    let x : ℝ := (j+1:ℕ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hm : 0 < x+1 := by positivity
    have hp : 0 < 2*x+1 := by positivity
    have hq : 0 < 2*(x+1)+1 := by positivity
    have he : 2/(2*x+1) - 1/(x+1) - 1/(2*x+1) + 1/(2*(x+1)+1) =
        1/((x+1)*(2*x+1)*(2*(x+1)+1)) := by
      field_simp [hm.ne',hp.ne',hq.ne'] <;> ring
    have hn : ((j+1+1:ℕ):ℝ) = x+1 := Nat.cast_succ _
    rw [hn]
    change shiftedH (j+1) - 1/(2*(x+1)+1) ≤ shiftedH j - 1/(2*x+1)
    linarith only [shiftedStep j, (logRatio hx).1, he,
      show 0 < 1/((x+1)*(2*x+1)*(2*(x+1)+1)) by positivity]
  have hmono : Monotone (fun n : ℕ => shiftedH n - 1/(2*((n+1:ℕ):ℝ))) := by
    apply monotone_nat_of_le_succ
    intro j
    let x : ℝ := (j+1:ℕ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hm : 0 < x+1 := by positivity
    have he : 1/(x+1) = 2*(1/(2*(x+1))) := by field_simp [hm.ne']
    have hn : ((j+1+1:ℕ):ℝ) = x+1 := Nat.cast_succ _
    rw [hn]
    change shiftedH j - 1/(2*x) ≤ shiftedH (j+1) - 1/(2*(x+1))
    linarith only [shiftedStep j, (logRatio hx).2, he]
  have hlo := hanti.le_of_tendsto (shiftedLimit 1) n
  have hhi := hmono.ge_of_tendsto (by simpa only [add_zero] using shiftedLimit 0) n
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem harmonicIcc (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1:ℝ)/(k:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    simp [ih, one_div]

theorem target_bound : target_pred (1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    simpa only [shiftedH, harmonicIcc] using (shiftedEnclosure n).1

end SharpBounds

#print axioms SharpBounds.target_bound
