import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_segre_oval_conic_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_segre_oval_conic_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-segre-oval-conic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-segre-oval-conic/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Segre's Theorem on Ovals in Odd-Order Projective Planes: Cornerstone of Galois finite geometry. -/
noncomputable def lemma_b81_segre_oval_conic_spec : Prop :=
  ∀ (q : ℕ), 2 ≤ q → (q + 1) ≤ q ^ 2 + q + 1 ∧ Nat.choose (q + 1) 2 ≤ q ^ 2 + q + 1

theorem target_lemma : lemma_b81_segre_oval_conic_spec := by
  intro q hq
  constructor
  · omega
  · rw [Nat.choose_two_right, Nat.add_sub_cancel]
    calc
      _ ≤ (q+1)*q := Nat.div_le_self _ _
      _ = q^2+q := by ring
      _ ≤ _ := Nat.le_succ _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
