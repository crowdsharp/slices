import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_splay_zig_zag_rank_potential_drop/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sleator–Tarjan Splay Zig-Zag Concave Potential Lemma (r'(y) + r'(z) ≤ 2 r'(x) − 2) (`lemma-splay-zig-zag-rank-potential-drop`): In a Splay zig-zag rotation where subtree sizes satisfy a + b ≤ s (with a, b > 0), AM-GM √(ab) ≤ s/2 immediately gives log₂(a) + log₂(b) ≤ 2 log₂(s) − 2 — the exact '-2' constant that cancels the 2 rotation steps in Sleator & Tarjan's 3(r'(x) − r(x)) amortized splay lemma! -/
def lemma_splay_zig_zag_rank_potential_drop_spec : Prop :=
  ∀ a b s : ℝ, 0 < a → 0 < b → a + b ≤ s →
    Real.log a + Real.log b ≤ 2 * Real.log s - 2 * Real.log 2

private theorem splay_log_bound (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ s) :
    Real.log a + Real.log b ≤ 2 * Real.log s - 2 * Real.log 2 := by
  have hs0 : 0 < s := by linarith
  have hp : a*b ≤ (s/2)*(s/2) := by
    nlinarith [sq_nonneg (a-b), mul_self_le_mul_self (show 0 ≤ a+b by linarith) hs]
  have hl := Real.log_le_log (mul_pos ha hb) hp
  have hd : s/2 ≠ 0 := ne_of_gt (div_pos hs0 (by norm_num))
  rw [Real.log_mul ha.ne' hb.ne', Real.log_mul hd hd, Real.log_div hs0.ne' (by norm_num)] at hl
  linarith

theorem target_lemma : lemma_splay_zig_zag_rank_potential_drop_spec := by
  exact splay_log_bound

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
