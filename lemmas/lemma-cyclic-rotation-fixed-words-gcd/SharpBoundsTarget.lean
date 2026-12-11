import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Push

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cyclic Shift Invariance Period Reduction (w(i + r mod n) = w(i) ∀ i ⟹ w Is Periodic Modulo gcd(r, n)) (`lemma-cyclic-rotation-fixed-words-gcd`): Proves via Bézout's identity that a length-n word invariant under cyclic rotation by r steps is completely determined by its first gcd(r, n) letters, giving k^{gcd(r, n)} fixed words. -/
def lemma_cyclic_rotation_fixed_words_gcd_spec : Prop :=
  ∀ {n : ℕ} [NeZero n] (r : ℕ) (w : ZMod n → ℕ),
    (∀ x : ZMod n, w (x + (r : ZMod n)) = w x) →
    ∀ x : ZMod n, w (x + (Nat.gcd r n : ZMod n)) = w x

theorem target_lemma : lemma_cyclic_rotation_fixed_words_gcd_spec := by
  intro n hn r w hr x
  let H : AddSubgroup (ZMod n) :=
    { carrier := {a | ∀ y, w (y+a) = w y}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb y
        change ∀ z, w (z+a) = w z at ha
        change ∀ z, w (z+b) = w z at hb
        change w (y+(a+b)) = w y
        rw [← add_assoc, hb, ha]
      neg_mem' := by
        intro a ha y
        change ∀ z, w (z+a) = w z at ha
        change w (y+(-a)) = w y
        have h := ha (y-a)
        change w ((y-a)+a) = w (y-a) at h
        simpa [sub_eq_add_neg] using h.symm }
  have hh : (r : ZMod n) ∈ H := hr
  have hA := H.zsmul_mem hh (Nat.gcdA r n)
  have hg := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab r n)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hg
  have hmem : (Nat.gcd r n : ZMod n) ∈ H := by
    simpa [hg, zsmul_eq_mul, mul_comm] using hA
  exact hmem x

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
