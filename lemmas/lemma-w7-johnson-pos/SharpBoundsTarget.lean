import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_johnson_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_johnson_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-johnson-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-johnson-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Johnson Constant-Weight Bound Positivity. -/
noncomputable def lemma_w7_johnson_pos_spec : Prop :=
  ∀ n w : ℕ, 2 ≤ w → w ≤ n → 1 ≤ (n * ((n - 1) / (w - 1))) / w

theorem target_lemma : lemma_w7_johnson_pos_spec := by
  intro n w hw hwn
  have h : 1 ≤ (n-1)/(w-1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < w-1), Nat.one_mul]
    omega
  rw [Nat.le_div_iff_mul_le (by omega : 0 < w), Nat.one_mul]
  calc
    w ≤ n := hwn
    _ = n*1 := (Nat.mul_one _).symm
    _ ≤ n*((n-1)/(w-1)) := Nat.mul_le_mul_left _ h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
