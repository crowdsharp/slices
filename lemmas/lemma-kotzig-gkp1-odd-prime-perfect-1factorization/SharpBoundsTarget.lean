import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kotzig's GK_{p+1} Rotational Construction: For Every Odd Prime p, K_{p+1} (ZMod p ∪ {∞}) Admits a Perfect 1-Factorization! (`lemma-kotzig-gkp1-odd-prime-perfect-1factorization`): In Kotzig's famous GK_{p+1} 1-factorization on ZMod p ∪ {∞}, matching c pairs ∞ ↔ c and reflects x ↔ 2c − x on ZMod p \ {c}; for any two matchings a ≠ b, alternating reflections translates by 2(a − b) ∈ (ZMod p)ˣ, cycling through ALL p elements of ZMod p (with ∞ spliced between a and b) to form a single (p + 1)-cycle!! -/
def lemma_kotzig_gkp1_odd_prime_perfect_1factorization_spec : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)],
    3 ≤ p →
    ∀ a b : ZMod p, a ≠ b →
      ∀ x y : ZMod p, ∃ k : ℕ, k < p ∧ y = x + (k : ZMod p) * (2 * (a - b))

theorem target_lemma : lemma_kotzig_gkp1_odd_prime_perfect_1factorization_spec := by
  intro p inst hp a b hab x y
  haveI : NeZero p := ⟨by omega⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    have he := congrArg ZMod.val e
    have lt : 2 < p := by omega
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt lt, ZMod.val_ofNat] using he
  let d := 2*(a-b)
  have hd : d ≠ 0 := mul_ne_zero two (sub_ne_zero.mpr hab)
  let k := (y-x)/d
  refine ⟨k.val,k.val_lt,?_⟩
  rw [ZMod.natCast_zmod_val]
  dsimp [k]
  rw [div_mul_cancel₀ _ hd,add_sub_cancel]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
