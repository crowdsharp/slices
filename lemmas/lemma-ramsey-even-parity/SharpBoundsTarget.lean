import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ramsey_even_parity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ramsey_even_parity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ramsey-even-parity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ramsey-even-parity/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Ramsey Parity Sharpening: R(s,t) ≤ a + b − 1 when a, b Even -/
noncomputable def lemma_ramsey_even_parity_spec : Prop :=
  ∀ (N : ℕ) (adj : Fin N → Fin N → Bool),
    Odd N →
    (∀ u : Fin N, adj u u = false) →
    (∀ u v : Fin N, adj u v = adj v u) →
    ∃ u : Fin N, Even (Finset.univ.filter (fun v : Fin N => adj u v = true)).card

private theorem existsEvenDegree {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → Bool) (hsym : ∀ u v, c u v = c v u) (hV : Odd (Fintype.card V)) :
    ∃ u : V, Even (Finset.univ.filter (fun v => v ≠ u ∧ c u v = true)).card := by
  let G : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ c u v = true
    symm := ⟨fun u v h => ⟨h.1.symm, (hsym v u).trans h.2⟩⟩
    loopless := ⟨fun u h => h.1 rfl⟩
  }
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ c u v = true))
  have hdeg (u : V) : G.degree u = (Finset.univ.filter (fun v => v ≠ u ∧ c u v = true)).card := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (u ≠ v ∧ c u v = true) ↔ (v ≠ u ∧ c u v = true)
    exact and_congr ne_comm Iff.rfl
  by_contra! h
  have hodd (v : V) : Odd (G.degree v) := by
    rw [hdeg]
    exact h v
  have he := G.even_card_odd_degree_vertices
  rw [Finset.filter_true_of_mem (fun v _ => hodd v), Finset.card_univ] at he
  exact (Nat.not_even_iff_odd.mpr hV) he

theorem target_lemma : lemma_ramsey_even_parity_spec := by
  intro N adj hN hdiag hsym
  exact existsEvenDegree adj hsym (by simpa only [Fintype.card_fin] using hN) |>.imp
    (fun u hu => by
      have hfilter : (Finset.univ.filter (fun v => v ≠ u ∧ adj u v = true)) =
          Finset.univ.filter (fun v => adj u v = true) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hv he
        subst v
        rw [hdiag] at hv
        contradiction
      rwa [hfilter] at hu)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
