import Mathlib.Combinatorics.Hall.Finite

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-cuckoo-hashing-bipartite-orientability/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Pagh–Rodler Cuckoo Hashing 1-Out-Orientability & Unicyclic Subgraph Density Characterization (`summit-cuckoo-hashing-bipartite-orientability`):
    Rasmus Pagh & Flemming Friche Rodler (J. Algorithms 2004) showed that worst-case O(1)-lookup Cuckoo Hashing (assigning each of m keys e ∈ E to one of two hash buckets h₁(e), h₂(e) ∈ V with ≤ 1 key per bucket!) succeeds if and only if the cuckoo multigraph G = (V, E) is 1-out-orientable — equivalently, EVERY vertex subset S ⊆ V spans at most |S| keys (trees and unicyclic components only)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (n m : ℕ) (h1 h2 : Fin m → Fin n),
    (∃ slot : Fin m → Fin n,
      Function.Injective slot ∧ ∀ e : Fin m, slot e = h1 e ∨ slot e = h2 e) ↔
    (∀ S : Finset (Fin n),
      (Finset.univ.filter (fun e : Fin m => h1 e ∈ S ∧ h2 e ∈ S)).card ≤ S.card)

theorem target_theorem : target_conjecture := by
  classical
  intro n m h1 h2
  constructor
  · rintro ⟨slot, hi, hs⟩ S
    apply Finset.card_le_card_of_injOn slot _ hi.injOn
    intro e he
    obtain ⟨_, he1, he2⟩ := Finset.mem_filter.mp he
    exact (hs e).elim (fun eq => eq.symm ▸ he1) (fun eq => eq.symm ▸ he2)
  · intro h
    let choices (e : Fin m) : Finset (Fin n) := {h1 e,h2 e}
    have hall (T : Finset (Fin m)) : T.card ≤ (T.biUnion choices).card := by
      let S := T.biUnion choices
      refine (Finset.card_le_card (t := Finset.univ.filter
        (fun e => h1 e ∈ S ∧ h2 e ∈ S)) ?_).trans (h S)
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨e, he, by simp [choices]⟩,
        Finset.mem_biUnion.mpr ⟨e, he, by simp [choices]⟩⟩
    obtain ⟨slot, hi, hs⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
    exact ⟨slot, hi, fun e => by simpa only [choices, Finset.mem_insert, Finset.mem_singleton] using hs e⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
