import Mathlib.Data.Fin.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_schur_from_ramsey/ -/



namespace CrowdSharp.Lemmas

/-- Ramsey monochromatic triangle difference-coloring yields a Schur monochromatic triple `x + y = z`. -/
noncomputable def lemma_schur_from_ramsey_spec : Prop :=
  ∀ (N k : ℕ) (c : ℕ → Fin k) (i j m : ℕ),
    i < j → j < m → m ≤ N →
    c (j - i - 1) = c (m - j - 1) →
    c (m - j - 1) = c (m - i - 1) →
    ∃ a b d : ℕ, a < N ∧ b < N ∧ d < N ∧ (a + 1) + (b + 1) = (d + 1) ∧ c a = c b ∧ c b = c d

theorem target_lemma : lemma_schur_from_ramsey_spec := by
  intro N k c i j m hij hjm hm h₁ h₂
  exact ⟨j-i-1,m-j-1,m-i-1,by omega,by omega,by omega,by omega,h₁,h₂⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
