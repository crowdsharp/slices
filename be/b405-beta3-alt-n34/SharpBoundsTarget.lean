import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b405-beta3-alt-n34/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet Beta β(3) Partial Sums (n = 34) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range 34, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3))

private noncomputable def betaTerm (j : ℕ) : ℝ := ((-1 : ℝ)^j) / (((2*j+1) : ℝ)^3)

private theorem beta_eval_0 : (Finset.range 0).sum betaTerm = 0 := by rw [Finset.range_zero, Finset.sum_empty]

private theorem beta_eval_4 : (Finset.range 4).sum betaTerm = 1120636/1157625 := by
  rw [Finset.sum_range_succ betaTerm 3, Finset.sum_range_succ betaTerm 2, Finset.sum_range_succ betaTerm 1, Finset.sum_range_succ betaTerm 0, beta_eval_0]
  norm_num [betaTerm]

private theorem beta_eval_8 : (Finset.range 8).sum betaTerm = 88549460868952/91398648466125 := by
  rw [Finset.sum_range_succ betaTerm 7, Finset.sum_range_succ betaTerm 6, Finset.sum_range_succ betaTerm 5, Finset.sum_range_succ betaTerm 4, beta_eval_4]
  norm_num [betaTerm]

private theorem beta_eval_12 : (Finset.range 12).sum betaTerm = 36309012891238202028010228/37474068715335702122297625 := by
  rw [Finset.sum_range_succ betaTerm 11, Finset.sum_range_succ betaTerm 10, Finset.sum_range_succ betaTerm 9, Finset.sum_range_succ betaTerm 8, beta_eval_8]
  norm_num [betaTerm]

private theorem beta_eval_16 : (Finset.range 16).sum betaTerm = 89038234768972265325515221724864013488/91893268965418617764445120486697078125 := by
  rw [Finset.sum_range_succ betaTerm 15, Finset.sum_range_succ betaTerm 14, Finset.sum_range_succ betaTerm 13, Finset.sum_range_succ betaTerm 12, beta_eval_12]
  norm_num [betaTerm]

private theorem beta_eval_20 : (Finset.range 20).sum betaTerm = 346929853068998633758675248320174825737628/358051519454257634278649129847128238328125 := by
  rw [Finset.sum_range_succ betaTerm 19, Finset.sum_range_succ betaTerm 18, Finset.sum_range_succ betaTerm 17, Finset.sum_range_succ betaTerm 16, beta_eval_16]
  norm_num [betaTerm]

private theorem beta_eval_24 : (Finset.range 24).sum betaTerm = 197375685045805382762296751227996236063676808455105001768/203702346498434084046946718063537589569905105819412390625 := by
  rw [Finset.sum_range_succ betaTerm 23, Finset.sum_range_succ betaTerm 22, Finset.sum_range_succ betaTerm 21, Finset.sum_range_succ betaTerm 20, beta_eval_20]
  norm_num [betaTerm]

private theorem beta_eval_28 : (Finset.range 28).sum betaTerm = 10078969400487511694451309359297063860911076070226599728583122348/10402021824199048297815449284984833002782775516603293858323796875 := by
  rw [Finset.sum_range_succ betaTerm 27, Finset.sum_range_succ betaTerm 26, Finset.sum_range_succ betaTerm 25, Finset.sum_range_succ betaTerm 24, beta_eval_24]
  norm_num [betaTerm]

private theorem beta_eval_32 : (Finset.range 32).sum betaTerm = 469853089288634648756221964165078293591856089133305570129658143963833683552/484912411952739617910581105281088986821896577241750545987713813816182453125 := by
  rw [Finset.sum_range_succ betaTerm 31, Finset.sum_range_succ betaTerm 30, Finset.sum_range_succ betaTerm 29, Finset.sum_range_succ betaTerm 28, beta_eval_28]
  norm_num [betaTerm]

private theorem beta_eval_34 : (Finset.range 34).sum betaTerm = 1837088121001317197618829297942757802145758027374288339793097445410877296177796538/1895968252829843734121321364579530170265683043392488053017736007202354280940046875 := by
  rw [Finset.sum_range_succ betaTerm 33, Finset.sum_range_succ betaTerm 32, beta_eval_32]
  norm_num [betaTerm]

theorem target_bound : target_pred (1837088121001317197618829297942757802145758027374288339793097445410877296177796538/1895968252829843734121321364579530170265683043392488053017736007202354280940046875) := by
  change (1837088121001317197618829297942757802145758027374288339793097445410877296177796538/1895968252829843734121321364579530170265683043392488053017736007202354280940046875 : ℝ) ≤ (Finset.range 34).sum betaTerm
  exact le_of_eq beta_eval_34.symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
