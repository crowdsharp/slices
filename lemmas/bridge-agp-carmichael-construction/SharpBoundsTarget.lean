import Mathlib.Data.Nat.Squarefree

namespace CrowdSharp.Lemmas

/-- Full AGP Carmichael construction bridge: a product N = ∏_{p ∈ S} p of ≥ 2 distinct primes ≡ 1 (mod L) with (p-1) ∣ L satisfies Korselt's criterion. -/
def bridge_agp_carmichael_spec : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ),
    2 ≤ S.card →
    (∀ p ∈ S, Nat.Prime p ∧ (p - 1) ∣ L) →
    L ∣ ((∏ p ∈ S, p) - 1) →
    Squarefree (∏ p ∈ S, p) ∧ ¬ Nat.Prime (∏ p ∈ S, p) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ (∏ q ∈ S, q) → (p - 1) ∣ ((∏ q ∈ S, q) - 1)

theorem target_lemma : bridge_agp_carmichael_spec := by
  intro L S hc h hL
  let N := ∏ p ∈ S, p
  have hw : N.primeFactors = S := Nat.primeFactors_prod fun p hp => (h p hp).1
  have hs := Nat.squarefree_prod_primeFactors N
  rw [hw] at hs
  refine ⟨hs, ?_, ?_⟩
  · intro hN
    change Nat.Prime N at hN
    rw [← hw, hN.primeFactors, Finset.card_singleton] at hc
    omega
  · intro p hp hdiv
    have hm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hs.ne_zero⟩
    exact (h p (hw ▸ hm)).2.trans hL

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
