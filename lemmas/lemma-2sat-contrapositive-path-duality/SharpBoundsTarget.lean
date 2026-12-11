/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_2sat_contrapositive_path_duality/ -/

import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Notation

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 2-SAT Implication-Graph Contrapositive Path Symmetry (u →* v in G_Φ ⇔ ¬v →* ¬u in G_Φ) (`lemma-2sat-contrapositive-path-duality`): Every 2-clause (ℓ₁ ∨ ℓ₂) emits the contrapositive pair of arcs (¬ℓ₁ → ℓ₂) and (¬ℓ₂ → ℓ₁), so reversing any implication path and negating every literal along it yields a valid implication path ¬v →* ¬u! -/
def lemma_2sat_contrapositive_path_duality_spec : Prop :=
  ∀ (n m : ℕ) (c₁ c₂ : Fin m → Fin n × Bool) (u v : Fin n × Bool),
    let neg : Fin n × Bool → Fin n × Bool := fun lit => (lit.1, !lit.2)
    let step : Fin n × Bool → Fin n × Bool → Prop :=
      fun a b => ∃ r : Fin m, (a = neg (c₁ r) ∧ b = c₂ r) ∨ (a = neg (c₂ r) ∧ b = c₁ r)
    Relation.ReflTransGen step u v ↔ Relation.ReflTransGen step (neg v) (neg u)

theorem target_lemma : lemma_2sat_contrapositive_path_duality_spec := by
  intro n m c₁ c₂ u v
  let neg : Fin n × Bool → Fin n × Bool := fun a => (a.1,!a.2)
  let step (a b : Fin n × Bool) := ∃ r : Fin m,
    (a=neg (c₁ r) ∧ b=c₂ r) ∨ (a=neg (c₂ r) ∧ b=c₁ r)
  change Relation.ReflTransGen step u v ↔ Relation.ReflTransGen step (neg v) (neg u)
  have hn (a) : neg (neg a)=a := by rcases a with ⟨i,b⟩; cases b <;> rfl
  have reverse_step {a b} (h : step a b) : step (neg b) (neg a) := by
    obtain ⟨r,he⟩ := h
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨r,Or.inr ⟨rfl,hn _⟩⟩
    · exact ⟨r,Or.inl ⟨rfl,hn _⟩⟩
  have reverse {a b} (h : Relation.ReflTransGen step a b) :
      Relation.ReflTransGen step (neg b) (neg a) := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact (Relation.ReflTransGen.single (reverse_step he)).trans ih
  exact ⟨reverse,fun h => by simpa only [hn] using reverse h⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
