import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_claw_k13_tutte_barrier_witness/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Claw Graph K_{1,3} Tutte Barrier Witness (|U| = 1 Splits V \ U into 3 Odd Singletons, Limiting ν = 1) (`lemma-claw-k13-tutte-barrier-witness`): Removing the center U = {0} from the 4-vertex claw K_{1,3} creates 3 isolated odd components, certifying via Tutte–Berge that no 2-edge matching exists. -/
def lemma_claw_k13_tutte_barrier_witness_spec : Prop :=
  let adj : Fin 4 → Fin 4 → Bool := fun u v => (u = 0 ∧ v ≠ 0) || (v = 0 ∧ u ≠ 0)
  ¬ ∃ σ : Equiv.Perm (Fin 4), ∀ u : Fin 4, σ (σ u) = u ∧ adj u (σ u) = true

theorem target_lemma : lemma_claw_k13_tutte_barrier_witness_spec := by
  rintro ⟨σ, hσ⟩
  have hg (u : Fin 4) (hu : u ≠ 0) : σ u = 0 := by
    suffices ht : σ u = 0 ∧ u ≠ 0 from ht.1
    have ht := (hσ u).2
    simpa only [hu, decide_false, false_and, false_or, Bool.or_eq_true, decide_eq_true_eq, decide_true,
      Bool.false_or, Bool.and_true, Bool.false_and] using ht
  have hi := σ.injective ((hg 1 (by decide)).trans (hg 2 (by decide)).symm)
  exact (by decide : (1 : Fin 4) ≠ 2) hi

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
