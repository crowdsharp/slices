/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-hall-marriage-grimm/ -/

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.PrimeFin

namespace CrowdSharp.Lemmas

/-- Hall's condition directly yields an injective assignment of distinct prime factors to a Finset of integers. -/
def bridge_hall_grimm_spec : Prop :=
  ∀ (A : Finset ℕ),
    (∀ S ⊆ A, S.card ≤ (S.biUnion Nat.primeFactors).card) →
    ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ a.primeFactors

theorem target_lemma : bridge_hall_grimm_spec := by
  intro A h
  let e : A ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hHall (T : Finset A) : T.card ≤ (T.biUnion (fun a => a.val.primeFactors)).card := by
    have hsub : T.map e ⊆ A := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    have hUnion : (T.map e).biUnion Nat.primeFactors =
        T.biUnion (fun a => a.val.primeFactors) := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨x, ⟨a, ha, rfl⟩, hb⟩
        exact ⟨a, ha, hb⟩
      · rintro ⟨a, ha, hb⟩
        exact ⟨a.val, ⟨a, ha, rfl⟩, hb⟩
    simpa only [Finset.card_map, hUnion] using h (T.map e) hsub
  obtain ⟨f, hf, hfp⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun a : A => a.val.primeFactors)).mp hHall
  let g (a : ℕ) : ℕ := if ha : a ∈ A then f ⟨a, ha⟩ else 1
  have hg (a : ℕ) (ha : a ∈ A) : g a = f ⟨a, ha⟩ := dif_pos ha
  refine ⟨g, ?_, ?_⟩
  · intro a ha b hb hab
    rw [hg a ha, hg b hb] at hab
    exact congrArg Subtype.val (hf hab)
  · intro a ha
    rw [hg a ha]
    exact hfp ⟨a, ha⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
