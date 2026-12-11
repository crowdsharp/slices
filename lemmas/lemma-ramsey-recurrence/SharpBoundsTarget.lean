import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ramsey_recurrence_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ramsey_recurrence_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ramsey-recurrence`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ramsey-recurrence/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Erdős–Szekeres Ramsey Recurrence: R(s,t) ≤ R(s-1,t) + R(s,t-1) -/
noncomputable def lemma_ramsey_recurrence_spec : Prop :=
  ∀ (N a b : ℕ) (c : Fin N → Fin N → Bool) (v : Fin N),
    a + b ≤ N →
    a ≤ (Finset.univ.filter (fun u : Fin N => u ≠ v ∧ c v u = true)).card ∨
    b ≤ (Finset.univ.filter (fun u : Fin N => u ≠ v ∧ c v u = false)).card

theorem target_lemma : lemma_ramsey_recurrence_spec := by
  intro N a b c v h
  let S := (Finset.univ : Finset (Fin N)).erase v
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun u => c v u = true)
  have hred : S.filter (fun u => c v u = true) =
      Finset.univ.filter (fun u => u ≠ v ∧ c v u = true) := by
    ext u
    simp [S]
  have hblue : S.filter (fun u => ¬ c v u = true) =
      Finset.univ.filter (fun u => u ≠ v ∧ c v u = false) := by
    ext u
    cases c v u <;> simp [S]
  have hcard : S.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hred, hblue, hcard] at hc
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
