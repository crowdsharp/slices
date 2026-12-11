import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ramsey_r33_six_pigeonhole/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact Diagonal Ramsey Theorem R(3, 3) = 6 (Every 2-Coloring of K₆ Has a Monochromatic Triangle & K₅ Witness) (`lemma-ramsey-r33-six-pigeonhole`): Proves both halves of R(3, 3) = 6: pigeonhole on vertex 0's 5 incident edges in K₆ forces 3 same-colored neighbors containing a monochromatic triangle, while pentagon C₅ avoids K₃ and K̄₃ on 5 vertices. -/
def lemma_ramsey_r33_six_pigeonhole_spec : Prop :=
  (∀ (red : Fin 6 → Fin 6 → Bool),
    (∀ u, red u u = false) → (∀ u v, red u v = red v u) →
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red a b = true ∧ red b c = true ∧ red a c = true) ∨
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red a b = false ∧ red b c = false ∧ red a c = false)) ∧
  (∃ (red5 : Fin 5 → Fin 5 → Bool),
    (∀ u, red5 u u = false) ∧ (∀ u v, red5 u v = red5 v u) ∧
    ¬ (∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red5 a b = true ∧ red5 b c = true ∧ red5 a c = true) ∧
    ¬ (∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red5 a b = false ∧ red5 b c = false ∧ red5 a c = false))

private theorem ramseySix (red : Fin 6 → Fin 6 → Bool) :
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red a b = true ∧ red b c = true ∧ red a c = true) ∨
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ red a b = false ∧ red b c = false ∧ red a c = false) := by
  have hthree : ∀ f : Fin 5 → Bool,
      ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i = f j ∧ f j = f k := by decide
  obtain ⟨i, j, k, hij, hik, hjk, h₁, h₂⟩ := hthree (fun i => red 0 i.succ)
  let a := i.succ
  let b := j.succ
  let c := k.succ
  have hab : a ≠ b := fun h => hij (Fin.succ_inj.mp h)
  have hac : a ≠ c := fun h => hik (Fin.succ_inj.mp h)
  have hbc : b ≠ c := fun h => hjk (Fin.succ_inj.mp h)
  have h0a : 0 ≠ a := Ne.symm (Fin.succ_ne_zero _)
  have h0b : 0 ≠ b := Ne.symm (Fin.succ_ne_zero _)
  have h0c : 0 ≠ c := Ne.symm (Fin.succ_ne_zero _)
  change red 0 a = red 0 b at h₁
  change red 0 b = red 0 c at h₂
  cases ha : red 0 a with
  | false =>
    have hb : red 0 b = false := h₁.symm.trans ha
    have hc : red 0 c = false := h₂.symm.trans hb
    by_cases hAB : red a b = false
    · exact Or.inr ⟨0, a, b, h0a, h0b, hab, ha, hAB, hb⟩
    by_cases hBC : red b c = false
    · exact Or.inr ⟨0, b, c, h0b, h0c, hbc, hb, hBC, hc⟩
    by_cases hAC : red a c = false
    · exact Or.inr ⟨0, a, c, h0a, h0c, hac, ha, hAC, hc⟩
    exact Or.inl ⟨a, b, c, hab, hac, hbc, by simpa using hAB,
      by simpa using hBC, by simpa using hAC⟩
  | true =>
    have hb : red 0 b = true := h₁.symm.trans ha
    have hc : red 0 c = true := h₂.symm.trans hb
    by_cases hAB : red a b = true
    · exact Or.inl ⟨0, a, b, h0a, h0b, hab, ha, hAB, hb⟩
    by_cases hBC : red b c = true
    · exact Or.inl ⟨0, b, c, h0b, h0c, hbc, hb, hBC, hc⟩
    by_cases hAC : red a c = true
    · exact Or.inl ⟨0, a, c, h0a, h0c, hac, ha, hAC, hc⟩
    exact Or.inr ⟨a, b, c, hab, hac, hbc, by simpa using hAB,
      by simpa using hBC, by simpa using hAC⟩

theorem target_lemma : lemma_ramsey_r33_six_pigeonhole_spec := by
  constructor
  · intro red _ _
    exact ramseySix red
  · let pentagon (u v : Fin 5) : Bool :=
      decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
    refine ⟨pentagon, ?_⟩
    decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
