import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Robbins's (1955) Upper Stirling Bound:
    for all `n ≥ 1`, `n! ≤ √(2 π n) (n / e)^n exp(C / (12 n))` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.factorial n : ℝ) ≤
      Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
      Real.exp (C / (12 * (n : ℝ)))

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology

private theorem stepBounds (n : ℕ) :
    1/(12*((n+1:ℕ):ℝ)+1)-1/(12*((n+1:ℕ):ℝ)+13) ≤
      Real.log (Stirling.stirlingSeq (n+1)) - Real.log (Stirling.stirlingSeq (n+2)) ∧
    Real.log (Stirling.stirlingSeq (n+1)) - Real.log (Stirling.stirlingSeq (n+2)) ≤
      1/(12*((n+1:ℕ):ℝ))-1/(12*(((n+1:ℕ):ℝ)+1)) := by
  let x : ℝ := (n+1:ℕ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n+1 by omega)
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hn : 0 < x+1 := by positivity
  have h1 : 0 < 12*x+1 := by positivity
  have h13 : 0 < 12*x+13 := by positivity
  have hodd : 0 < 2*x+1 := by positivity
  have hs := Stirling.log_stirlingSeq_sdiff_hasSum n
  have hfirst := hs.summable.sum_le_tsum ({0}:Finset ℕ) (fun i _ => by positivity)
  rw [hs.tsum_eq] at hfirst
  norm_num at hfirst
  have hlhs : 1/(12*x+1)-1/(12*x+13) = 12/((12*x+1)*(12*x+13)) := by
    field_simp [h1.ne',h13.ne'] <;> ring
  have hcompare : 12/((12*x+1)*(12*x+13)) ≤ (1/3)*(1/(2*x+1))^2 := by
    rw [div_pow, one_pow, div_mul_div_comm, one_mul]
    apply (div_le_div_iff₀ (mul_pos h1 h13) (mul_pos (by norm_num) (pow_pos hodd 2))).2
    nlinarith only [hx]
  have he : 1/(12*x*(x+1)) = 1/(12*x)-1/(12*(x+1)) := by
    field_simp [hx'.ne', hn.ne'] <;> ring
  have hhi := Stirling.log_stirlingSeq_sdiff_le (n+1)
  change _ ≤ 1/(12*x*(x+1)) at hhi
  change 1/(12*x+1)-1/(12*x+13) ≤ _ ∧ _ ≤ 1/(12*x)-1/(12*(x+1))
  rw [hlhs, ← he]
  exact ⟨hcompare.trans (by
    simpa only [x, Nat.cast_succ, div_pow, one_pow, one_div, inv_pow] using hfirst), hhi⟩

private noncomputable def shifted (a : ℝ) (n : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq (n+1)) - 1/(12*((n+1:ℕ):ℝ)+a)

private theorem shiftedLimit (a : ℝ) :
    Tendsto (shifted a) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun n : ℕ => 12*((n+1:ℕ):ℝ)+a) atTop atTop :=
    (hx.const_mul_atTop (by norm_num : (0:ℝ)<12)).atTop_add tendsto_const_nhds
  have hlog := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have ht := hlog.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hden)
  unfold shifted
  simpa [Function.comp_def] using ht

private theorem comparison (n : ℕ) :
    Real.log (Real.sqrt Real.pi) ≤ shifted 1 n ∧
    shifted 0 n ≤ Real.log (Real.sqrt Real.pi) := by
  have hanti : Antitone (shifted 1) := by
    apply antitone_nat_of_succ_le
    intro j
    unfold shifted
    rw [show 12*((j+1+1:ℕ):ℝ)+1 = 12*((j+1:ℕ):ℝ)+13 by push_cast; ring]
    linarith only [(stepBounds j).1]
  have hmono : Monotone (shifted 0) := by
    apply monotone_nat_of_le_succ
    intro j
    unfold shifted
    rw [Nat.cast_succ (j+1)]
    simp only [add_zero]
    linarith only [(stepBounds j).2]
  exact ⟨hanti.le_of_tendsto (shiftedLimit 1) n, hmono.ge_of_tendsto (shiftedLimit 0) n⟩

private theorem stirlingFactor (n : ℕ) :
    Real.sqrt Real.pi * (Real.sqrt (2*(n:ℝ)) * ((n:ℝ)/Real.exp 1)^n) =
      Real.sqrt (2*Real.pi*(n:ℝ)) * ((n:ℝ)/Real.exp 1)^n := by
  rw [← mul_assoc, ← Real.sqrt_mul Real.pi_pos.le]
  ring_nf

theorem target_bound : target_pred (1) := by
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = j+1 := ⟨n-1, by omega⟩
  let x : ℝ := (j+1:ℕ)
  have hx : 0 < x := by dsimp [x]; positivity
  let d := Real.sqrt (2*x)*(x/Real.exp 1)^(j+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 0 < Stirling.stirlingSeq (j+1) := by
    unfold Stirling.stirlingSeq
    exact div_pos (by positivity) hd
  have h : Real.log (Stirling.stirlingSeq (j+1)) ≤
      Real.log (Real.sqrt Real.pi) + 1/(12*x) := by
    have hb := (comparison j).2
    change Real.log (Stirling.stirlingSeq (j+1))-1/(12*x+0) ≤ _ at hb
    simpa only [add_zero, sub_le_iff_le_add] using hb
  have he := Real.exp_le_exp.2 h
  rw [Real.exp_add, Real.exp_log hs, Real.exp_log (by positivity)] at he
  change (Nat.factorial (j+1):ℝ)/d ≤ Real.sqrt Real.pi * Real.exp (1/(12*x)) at he
  have hm := (div_le_iff₀ hd).1 he
  calc
    _ ≤ Real.sqrt Real.pi * Real.exp (1/(12*x))*d := hm
    _ = _ := by
      rw [← stirlingFactor (j+1)]
      change _ = Real.sqrt Real.pi * d * Real.exp (1/(12*x))
      ring

end SharpBounds

#print axioms SharpBounds.target_bound
