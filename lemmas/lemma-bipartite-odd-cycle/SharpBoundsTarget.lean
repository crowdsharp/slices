import Mathlib.Data.ZMod.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_bipartite_odd_cycle_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_bipartite_odd_cycle_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-bipartite-odd-cycle`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bipartite-odd-cycle/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- No Odd Cycle C_{2k+1} Is 2-Colorable -/
noncomputable def lemma_bipartite_odd_cycle_spec : Prop :=
  ∀ (k : ℕ) (col : ZMod (2 * k + 1) → Bool),
    ∃ i : ZMod (2 * k + 1), col i = col (i + 1)

theorem target_lemma : lemma_bipartite_odd_cycle_spec := by
  intro k col
  by_contra! h
  have htwo (x : ZMod (2*k+1)) : col (x + 2) = col x := by
    have ha := h x
    have hb := h (x+1)
    rw [add_assoc, one_add_one_eq_two] at hb
    cases h0 : col x <;> cases h1 : col (x+1) <;> cases h2 : col (x+2) <;> simp_all
  have heven (j : ℕ) : col ((2 : ZMod (2*k+1)) * (j : ZMod (2*k+1))) = col 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, mul_add, mul_one, htwo, ih]
  have hz : (2 : ZMod (2*k+1))*(k : ZMod (2*k+1))+1 = 0 := by
    exact_mod_cast ZMod.natCast_self (2*k+1)
  exact h _ ((heven k).trans (congrArg col hz).symm)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
