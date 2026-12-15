import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_bogdanov_trevisan_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_bogdanov_trevisan_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-bogdanov-trevisan`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-bogdanov-trevisan/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bogdanov–Trevisan Non-Adaptive Truth-Table Query Distributional Identity:
    for any Boolean oracle f : Fin n → Bool and q non-adaptive queries q_1..q_k,
    the induced answer vector takes at most 2^k values out of 2^n inputs. -/
noncomputable def lemma_b89_bogdanov_trevisan_spec : Prop :=
  ∀ (n k : ℕ) (queries : Fin k → Fin n),
    ((Finset.univ : Finset (Fin n → Bool)).image (fun f => fun i : Fin k => f (queries i))).card ≤ 2 ^ k

theorem target_lemma : lemma_b89_bogdanov_trevisan_spec := by
  intro n k qs
  exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_pi_const,Fintype.card_bool])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
