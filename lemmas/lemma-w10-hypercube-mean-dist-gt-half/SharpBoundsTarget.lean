/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w10_hypercube_mean_dist_gt_half/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hypercube Mean Distance Exceeds d/2. -/
noncomputable def lemma_w10_hypercube_mean_dist_gt_half_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℝ) / 2 < ((d * 2 ^ (d - 1) : ℕ) : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ)

theorem target_lemma : lemma_w10_hypercube_mean_dist_gt_half_spec := by
  intro d hd
  have hpow : (2 : ℕ) ^ d = 2 ^ (d - 1) * 2 := by
    calc
      _ = (2 : ℕ) ^ ((d - 1) + 1) := by rw [show d - 1 + 1 = d by omega]
      _ = _ := by rw [pow_succ]
  have hp : 0 < (2 : ℕ) ^ (d - 1) := pow_pos (by decide) _
  have hgt : 1 < (2 : ℕ) ^ d := by rw [hpow]; omega
  have hpos : (0 : ℝ) < ((2 ^ d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hgt)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by exact_mod_cast hpow
  apply (lt_div_iff₀ hpos).2
  rw [Nat.cast_sub hgt.le, Nat.cast_mul]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hr]
  nlinarith only [hd']

#print axioms target_lemma

end CrowdSharp.Lemmas
