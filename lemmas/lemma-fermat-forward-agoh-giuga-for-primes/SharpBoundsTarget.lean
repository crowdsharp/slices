import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fermat's Little Theorem Forward Direction for Agoh–Giuga (p Prime ⟹ ∑_{k=1}^{p−1} k^{p−1} ≡ p − 1 (mod p)) (`lemma-fermat-forward-agoh-giuga-for-primes`): Proves the forward direction of the Agoh–Giuga equivalence: for every prime p, each of the p − 1 nonzero residues mod p satisfies k^{p−1} ≡ 1 (mod p), summing to p − 1 ≡ −1 (mod p). -/
def lemma_fermat_forward_agoh_giuga_for_primes_spec : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)],
    (∑ k : ZMod p, if k = 0 then (0 : ZMod p) else k ^ (p - 1)) = (-1 : ZMod p)

theorem target_lemma : lemma_fermat_forward_agoh_giuga_for_primes_spec := by
  intro p hp
  classical
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  have hfilter : (Finset.univ.filter fun k : ZMod p => k ≠ 0) = Finset.univ.erase 0 := by
    ext k
    simp
  calc
    _ = ∑ k : ZMod p, (if k ≠ 0 then (1 : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = 0
      · simp [hk]
      · simp [hk, ZMod.pow_card_sub_one_eq_one hk]
    _ = ∑ _k ∈ (Finset.univ : Finset (ZMod p)).erase 0, (1 : ZMod p) := by
      rw [← Finset.sum_filter, hfilter]
    _ = ((p - 1 : ℕ) : ZMod p) := by
      simp [Finset.card_erase_of_mem, ZMod.card]
    _ = -1 := by rw [Nat.cast_sub hp.out.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
