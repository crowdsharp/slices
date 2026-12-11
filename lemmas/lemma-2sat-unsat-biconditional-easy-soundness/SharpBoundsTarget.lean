/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_2sat_unsat_biconditional_easy_soundness/ -/

import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Notation

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 2-SAT Unsatisfiability Certificate Soundness (x_i →* ¬x_i ∧ ¬x_i →* x_i ⇒ Φ Has Zero Satisfying Assignments) (`lemma-2sat-unsat-biconditional-easy-soundness`): Under any satisfying assignment σ of Φ, truth is preserved forward along every implication arc and hence along ReflTransGen; thus x_i →* ¬x_i forces σ(i) = false while ¬x_i →* x_i forces σ(i) = true, an instant contradiction! -/
def lemma_2sat_unsat_biconditional_easy_soundness_spec : Prop :=
  ∀ (n m : ℕ) (c₁ c₂ : Fin m → Fin n × Bool) (i : Fin n),
    let neg : Fin n × Bool → Fin n × Bool := fun lit => (lit.1, !lit.2)
    let evalLit : (Fin n → Bool) → Fin n × Bool → Bool := fun σ lit => (σ lit.1 == lit.2)
    let step : Fin n × Bool → Fin n × Bool → Prop :=
      fun a b => ∃ r : Fin m, (a = neg (c₁ r) ∧ b = c₂ r) ∨ (a = neg (c₂ r) ∧ b = c₁ r)
    Relation.ReflTransGen step (i, true) (i, false) →
    Relation.ReflTransGen step (i, false) (i, true) →
    ¬ ∃ σ : Fin n → Bool, ∀ r : Fin m, evalLit σ (c₁ r) = true ∨ evalLit σ (c₂ r) = true

theorem target_lemma : lemma_2sat_unsat_biconditional_easy_soundness_spec := by
  intro n m c₁ c₂ i
  dsimp only
  intro h1 h2 h
  obtain ⟨σ,hσ⟩ := h
  let neg : Fin n × Bool → Fin n × Bool := fun a => (a.1,!a.2)
  let step (a b : Fin n × Bool) := ∃ r : Fin m,
    (a=neg (c₁ r) ∧ b=c₂ r) ∨ (a=neg (c₂ r) ∧ b=c₁ r)
  let eval (a : Fin n × Bool) := (σ a.1 == a.2)
  change Relation.ReflTransGen step (i,true) (i,false) at h1
  change Relation.ReflTransGen step (i,false) (i,true) at h2
  have hn (a) (ha : eval (neg a)=true) : eval a=false := by
    rcases a with ⟨j,b⟩
    cases b <;> cases hs : σ j <;> simp [eval,neg,hs] at *
  change ∀ r : Fin m, eval (c₁ r)=true ∨ eval (c₂ r)=true at hσ
  have forward {a b} (h : step a b) (ha : eval a=true) : eval b=true := by
    obtain ⟨r,H⟩ := h
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (hσ r).resolve_left (by rw [hn _ ha]; decide)
    · exact (hσ r).resolve_right (by rw [hn _ ha]; decide)
  have propagate {a b} (h : Relation.ReflTransGen step a b) (ha : eval a=true) : eval b=true := by
    induction h with
    | refl => exact ha
    | tail _ he ih => exact forward he ih
  cases hs : σ i
  · have h := propagate h2 (by simp [eval,hs])
    simp [eval,hs] at h
  · have h := propagate h1 (by simp [eval,hs])
    simp [eval,hs] at h

#print axioms target_lemma

end CrowdSharp.Lemmas
