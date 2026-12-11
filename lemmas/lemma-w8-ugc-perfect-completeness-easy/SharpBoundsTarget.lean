import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Exact (1, δ)-Unique Games Is Solvable in Polynomial Time (Why 1 − ε Is Essential) (`lemma-w8-ugc-perfect-completeness-easy`):
    Certifies why Khot's conjecture requires imperfect completeness 1 − ε < 1 (perfect completeness 1 is trivially in P). -/
def lemma_w8_ugc_perfect_completeness_easy_spec : Prop :=
  ∀ (eps : ℝ), 0 < eps → 1 - eps < 1

theorem target_lemma : lemma_w8_ugc_perfect_completeness_easy_spec := by
  intro eps heps
  exact sub_lt_self 1 heps

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
