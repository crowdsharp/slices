/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-robbins-stirling-gamma/ -/

import Mathlib.Analysis.SpecialFunctions.Stirling

namespace CrowdSharp.Lemmas

open Stirling Real Filter
open scoped Topology

private noncomputable def adjusted (c : ℝ) (m : ℕ) : ℝ :=
  log (stirlingSeq (m+1)) - 1 / (12 * ((m+1 : ℕ) : ℝ) + c)

private theorem adjusted_limit (c : ℝ) : Tendsto (adjusted c) atTop (𝓝 (log (√π))) := by
  have hlog := (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log
    (by positivity : √π ≠ 0)
  have hn : Tendsto (fun m : ℕ => ((m+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun m : ℕ => 1 / (12 * ((m+1 : ℕ) : ℝ) + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((hn.const_mul_atTop (by norm_num : (0:ℝ) < 12)).atTop_add tendsto_const_nhds)
  unfold adjusted
  simpa [Function.comp_def] using hlog.sub hinv

private theorem steps (m : ℕ) :
    adjusted 1 (m+1) < adjusted 1 m ∧ adjusted 0 m < adjusted 0 (m+1) := by
  let x : ℝ := (m + 1 : ℕ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.le_add_left 1 m
  let r := (1 / (2*x+1)) ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    have hh : 0 < 2*x+1 := by linarith
    have ha : 1/(2*x+1) < 1 := (div_lt_one hh).2 (by linarith)
    dsimp [r]
    nlinarith [mul_pos (sub_pos.mpr ha) (by positivity : 0 < 1+1/(2*x+1))]
  let v (j : ℕ) := 1 / (2 * ((j+1 : ℕ) : ℝ) + 1) * r^(j+1)
  have H : HasSum v (log (stirlingSeq (m+1)) - log (stirlingSeq (m+2))) :=
    log_stirlingSeq_sdiff_hasSum m
  have low := H.summable.le_tsum 0 (fun j _ => (by dsimp [v]; positivity))
  rw [H.tsum_eq] at low
  have hv : v 0 = 1/(3*(2*x+1)^2) := by dsimp [v,r]; norm_num; ring
  rw [hv] at low
  have hlow : 1/(12*x+1) - 1/(12*(x+1)+1) < 1/(3*(2*x+1)^2) := by
    field_simp
    nlinarith
  have hg := ((hasSum_geometric_of_lt_one hr.le hr1).mul_right r).div_const 3
  have hg' : HasSum (fun j : ℕ => r^(j+1)/3) ((1-r)⁻¹*r/3) := by simpa [pow_succ] using hg
  have hle (j : ℕ) : v j ≤ r^(j+1)/3 := by
    dsimp [v]
    have hden : (3:ℝ) ≤ 2 * ((j+1 : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) hden
    calc
      _ ≤ (1/3) * r^(j+1) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by ring
  have hlt : v 1 < r^(1+1)/3 := by
    dsimp [v]
    norm_num
    nlinarith [sq_pos_of_pos hr]
  have up := hasSum_lt hle hlt H hg'
  have hu : (1-r)⁻¹*r/3 = 1/(12*x) - 1/(12*(x+1)) := by
    have hx0 : 0 < x := by linarith
    field_simp [ne_of_gt (sub_pos.mpr hr1)]
    dsimp [r]
    field_simp
    <;> ring
  rw [hu] at up
  have hx' : ((m+2 : ℕ) : ℝ) = x+1 := by push_cast [x]; ring
  change log (stirlingSeq (m+2)) - 1/(12*((m+2 : ℕ) : ℝ)+1) <
      log (stirlingSeq (m+1)) - 1/(12*x+1) ∧
    log (stirlingSeq (m+1)) - 1/(12*x+0) <
      log (stirlingSeq (m+2)) - 1/(12*((m+2 : ℕ) : ℝ)+0)
  simp only [hx', add_zero]
  constructor <;> linarith

/-- Robbins (1955) explicit two-sided Stirling inequality for all n ≥ 1. -/
def robbins_stirling_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ) + 1)) < (Nat.factorial n : ℝ) ∧
    (Nat.factorial n : ℝ) <
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ)))

theorem target_lemma : robbins_stirling_spec := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hA : StrictAnti (adjusted 1) := strictAnti_nat_of_succ_lt (fun j => (steps j).1)
  have hB : StrictMono (adjusted 0) := strictMono_nat_of_lt_succ (fun j => (steps j).2)
  have lo := (hA.antitone.le_of_tendsto (adjusted_limit 1) (m+1)).trans_lt (steps m).1
  have up := (steps m).2.trans_le (hB.monotone.ge_of_tendsto (adjusted_limit 0) (m+1))
  let n := m+1
  change log (√π) < log (stirlingSeq n) - 1/(12*(n:ℝ)+1) at lo
  change log (stirlingSeq n) - 1/(12*(n:ℝ)+0) < log (√π) at up
  rw [add_zero] at up
  have pos := stirlingSeq'_pos m
  have l := Real.exp_lt_exp.mpr (show log (√π) + 1/(12*(n:ℝ)+1) < log (stirlingSeq n) by linarith)
  have u := Real.exp_lt_exp.mpr (show log (stirlingSeq n) < log (√π) + 1/(12*(n:ℝ)) by linarith)
  have hs : 0 < stirlingSeq n := pos
  simp only [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos), Real.exp_log hs] at l u
  let D := Real.sqrt (2*(n:ℝ)) * ((n:ℝ)/Real.exp 1)^n
  have hn' : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have e : Real.sqrt (2*π*n) * ((n:ℝ)/Real.exp 1)^n = √π * D := by
    dsimp [D]
    simp [Real.sqrt_mul']; ring
  change Real.sqrt (2*π*n) * ((n:ℝ)/Real.exp 1)^n * _ < (n.factorial:ℝ) ∧
    (n.factorial:ℝ) < Real.sqrt (2*π*n) * ((n:ℝ)/Real.exp 1)^n * _
  rw [e]
  change _ < (n.factorial : ℝ)/D at l
  change (n.factorial : ℝ)/D < _ at u
  constructor
  · convert (lt_div_iff₀ hD).mp l using 1 <;> ring
  · convert (div_lt_iff₀ hD).mp u using 1 <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
