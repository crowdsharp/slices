import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b404-beta2-alt-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(2) Partial Sums (n = 34) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 34, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 2))

private noncomputable def betaTerm (j : ℕ) : ℝ := ((-1 : ℝ)^j) / (((2*j+1) : ℝ)^2)

private theorem beta_eval_0 : (Finset.range 0).sum betaTerm = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem beta_eval_4 : (Finset.range 4).sum betaTerm = 10016/11025 := by
  rw [Finset.sum_range_succ betaTerm 3, Finset.sum_range_succ betaTerm 2, Finset.sum_range_succ betaTerm 1, Finset.sum_range_succ betaTerm 0, beta_eval_0]
  norm_num [betaTerm]

private theorem beta_eval_8 : (Finset.range 8).sum betaTerm = 1854623872/2029052025 := by
  rw [Finset.sum_range_succ betaTerm 7, Finset.sum_range_succ betaTerm 6, Finset.sum_range_succ betaTerm 5, Finset.sum_range_succ betaTerm 4, beta_eval_4]
  norm_num [betaTerm]

private theorem beta_eval_12 : (Finset.range 12).sum betaTerm = 102476291858462752/111983464450883025 := by
  rw [Finset.sum_range_succ betaTerm 11, Finset.sum_range_succ betaTerm 10, Finset.sum_range_succ betaTerm 9, Finset.sum_range_succ betaTerm 8, beta_eval_8]
  norm_num [betaTerm]

private theorem beta_eval_16 : (Finset.range 16).sum betaTerm = 18642496069331249273291264/20363658289350325129805625 := by
  rw [Finset.sum_range_succ betaTerm 15, Finset.sum_range_succ betaTerm 14, Finset.sum_range_succ betaTerm 13, Finset.sum_range_succ betaTerm 12, beta_eval_12]
  norm_num [betaTerm]

private theorem beta_eval_20 : (Finset.range 20).sum betaTerm = 25526454212104235663244470816/27877848198120595102703900625 := by
  rw [Finset.sum_range_succ betaTerm 19, Finset.sum_range_succ betaTerm 18, Finset.sum_range_succ betaTerm 17, Finset.sum_range_succ betaTerm 16, beta_eval_16]
  norm_num [betaTerm]

private theorem beta_eval_24 : (Finset.range 24).sum betaTerm = 175281457960945145613153151493014238336/191407781395434380939145360944667725625 := by
  rw [Finset.sum_range_succ betaTerm 23, Finset.sum_range_succ betaTerm 22, Finset.sum_range_succ betaTerm 21, Finset.sum_range_succ betaTerm 20, beta_eval_20]
  norm_num [betaTerm]

private theorem beta_eval_28 : (Finset.range 28).sum betaTerm = 2193402599426819581928627372579663704510816/2395050767186271238804082420525910038431875 := by
  rw [Finset.sum_range_succ betaTerm 27, Finset.sum_range_succ betaTerm 26, Finset.sum_range_succ betaTerm 25, Finset.sum_range_succ betaTerm 24, beta_eval_24]
  norm_num [betaTerm]

private theorem beta_eval_32 : (Finset.range 32).sum betaTerm = 28411864699555914664756385874977416015272173295616/31022615972261101288252757580670428071710428931875 := by
  rw [Finset.sum_range_succ betaTerm 31, Finset.sum_range_succ betaTerm 30, Finset.sum_range_succ betaTerm 29, Finset.sum_range_succ betaTerm 28, beta_eval_28]
  norm_num [betaTerm]

private theorem beta_eval_34 : (Finset.range 34).sum betaTerm = 127542799090890329789438185122478069484985408776857624/139260523099480083682966628779629551613908115475186875 := by
  rw [Finset.sum_range_succ betaTerm 33, Finset.sum_range_succ betaTerm 32, beta_eval_32]
  norm_num [betaTerm]

theorem target_bound : target_pred (127542799090890329789438185122478069484985408776857624/139260523099480083682966628779629551613908115475186875) := by
  change (127542799090890329789438185122478069484985408776857624/139260523099480083682966628779629551613908115475186875 : ℝ) ≤ (Finset.range 34).sum betaTerm
  exact le_of_eq beta_eval_34.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
