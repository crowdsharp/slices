import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tutte_3flow_mod3_orientation_equivalence/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tutte's Nowhere-Zero 3-Flow ↔ Modulo-3 Balanced Orientation Equivalence (`lemma-tutte-3flow-mod3-orientation-equivalence`): Reversing any arc of flow value ±2 into an arc of flow value ∓1 mod 3 (and applying Hoffman's circulation theorem to lift mod-3 conservation back to {±1, ±2}) proves exact equivalence between nowhere-zero 3-flows and mod-3 balanced orientations. -/
def lemma_tutte_3flow_mod3_orientation_equivalence_spec : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∃ f : Fin n → Fin n → ℤ,
      (∀ u v : Fin n, f u v = - f v u) ∧
      (∀ u v : Fin n, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v : Fin n, G.Adj u v → 1 ≤ |f u v| ∧ |f u v| < 3) ∧
      (∀ u : Fin n, (∑ v : Fin n, f u v) = 0)) →
    (∃ d : Fin n → Fin n → ℤ,
      (∀ u v : Fin n, d u v = - d v u) ∧
      (∀ u v : Fin n, ¬ G.Adj u v → d u v = 0) ∧
      (∀ u v : Fin n, G.Adj u v → |d u v| = 1) ∧
      (∀ u : Fin n, (∑ v : Fin n, d u v) % 3 = 0))

theorem target_lemma : lemma_tutte_3flow_mod3_orientation_equivalence_spec := by
  intro n G
  rintro ⟨f,hskew,hzero,hbound,hcons⟩
  let orient (x : ℤ) := if x = 2 then -1 else if x = -2 then 1 else x
  have hb (u v : Fin n) : -3 < f u v ∧ f u v < 3 := by
    by_cases h : G.Adj u v
    · exact abs_lt.mp (hbound u v h).2
    · rw [hzero u v h]; decide
  refine ⟨fun u v => orient (f u v), ?_, ?_, ?_, ?_⟩
  · intro u v
    change orient (f u v) = -orient (f v u)
    rw [hskew u v]
    have hh := hb v u
    have hcases : f v u = -2 ∨ f v u = -1 ∨ f v u = 0 ∨ f v u = 1 ∨ f v u = 2 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h] <;> decide
  · intro u v h
    change orient (f u v) = 0
    rw [hzero u v h]
    decide
  · intro u v h
    change |orient (f u v)| = 1
    have hh := hb u v
    have hn := (hbound u v h).1
    have hvals : f u v = -2 ∨ f u v = -1 ∨ f u v = 1 ∨ f u v = 2 := by
      rw [le_abs] at hn
      omega
    rcases hvals with h | h | h | h <;> rw [h] <;> decide
  · intro u
    have hh : ∀ v ∈ (Finset.univ : Finset (Fin n)), orient (f u v) ≡ f u v [ZMOD 3] := by
      intro v _
      change orient (f u v) % 3 = f u v % 3
      dsimp only [orient]
      by_cases h₁ : f u v = 2
      · rw [h₁]; decide
      by_cases h₂ : f u v = -2
      · rw [h₂]; decide
      · simp only [h₁, h₂, ite_false]
    have hm := Int.ModEq.sum hh
    rw [hcons u] at hm
    exact hm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
