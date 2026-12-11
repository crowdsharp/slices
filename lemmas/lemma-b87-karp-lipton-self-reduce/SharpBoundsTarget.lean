/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b87_karp_lipton_self_reduce_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b87_karp_lipton_self_reduce_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b87-karp-lipton-self-reduce`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b87-karp-lipton-self-reduce/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Karp–Lipton Self-Reducibility Hierarchy Collapse: Explains why non-uniform polynomial circuits for SAT are widely believed impossible. -/
noncomputable def lemma_b87_karp_lipton_self_reduce_spec : Prop :=
  ∀ (f : Bool × Bool → Bool), (∃ x y, f (x, y) = true) ↔ ((∃ y, f (false, y) = true) ∨ (∃ y, f (true, y) = true))

theorem target_lemma : lemma_b87_karp_lipton_self_reduce_spec := by
  intro f
  constructor
  · rintro ⟨x, y, h⟩
    cases x
    · exact Or.inl ⟨y, h⟩
    · exact Or.inr ⟨y, h⟩
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · exact ⟨false, y, h⟩
    · exact ⟨true, y, h⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
