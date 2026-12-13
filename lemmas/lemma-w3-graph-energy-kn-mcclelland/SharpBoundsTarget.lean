import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_graph_energy_kn_mcclelland_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_graph_energy_kn_mcclelland_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-graph-energy-kn-mcclelland`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-graph-energy-kn-mcclelland/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- McClelland Energy Inequality Holds for All Complete Graphs K_n (n ≥ 2). -/
noncomputable def lemma_w3_graph_energy_kn_mcclelland_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((2 * (n - 1) : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) * (Nat.choose n 2 : ℝ)

theorem target_lemma : lemma_w3_graph_energy_kn_mcclelland_spec := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hpair : n * (n-1) = 2 * n.choose 2 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    norm_num [Nat.descFactorial_succ] at h
    simpa only [Nat.mul_comm] using h
  have hc : (n : ℝ) * ((n : ℝ) - 1) = 2 * (n.choose 2 : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_two] using
      congrArg (fun x : ℕ => (x : ℝ)) hpair
  have hm := congrArg (fun x : ℝ => (n : ℝ) * x) hc
  have hpos : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn1)
  simp only [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_two]
  nlinarith only [hm,mul_nonneg hpos (sq_nonneg ((n : ℝ) - 2))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
