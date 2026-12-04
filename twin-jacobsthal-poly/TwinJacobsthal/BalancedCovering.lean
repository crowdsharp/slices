import TwinJacobsthal.Basic

/-! Exact local ingredients of Lemma 5.1 and the wildcard reduction. -/
namespace TwinJacobsthal

/-- Membership in at most two residue classes. -/
def TwoClassHit (p u v x : ℕ) : Prop := x % p = u ∨ x % p = v

/-- If a modulus is at least the interval width, each class hits at most once. -/
theorem large_modulus_hit {p w u v x : ℕ} (hp : w ≤ p) (hx : x < w) :
    TwoClassHit p u v x ↔ x = u ∨ x = v := by
  simp [TwoClassHit, Nat.mod_eq_of_lt (lt_of_lt_of_le hx hp)]

/-- Three distinct covered positions force p ≤ w-1. -/
theorem three_hits_force_small_modulus {p w u v x y z : ℕ}
    (hx : x < w) (hy : y < w) (hz : z < w)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cx : TwoClassHit p u v x) (cy : TwoClassHit p u v y)
    (cz : TwoClassHit p u v z) : p ≤ w - 1 := by
  by_contra hp
  have hwp : w ≤ p := by omega
  rw [large_modulus_hit hwp hx] at cx
  rw [large_modulus_hit hwp hy] at cy
  rw [large_modulus_hit hwp hz] at cz
  rcases cx with rfl | rfl <;> rcases cy with rfl | rfl <;>
    rcases cz with rfl | rfl <;> contradiction

/-- Replace one modulus if at most two positions depend exclusively on it.
`other` is the union of all the unchanged residue classes. -/
theorem replace_two_exclusive_positions {w q u v : ℕ} {other : ℕ → Prop}
    (h : ∀ x, x < w → ¬ other x → x = u ∨ x = v) :
    ∀ x, x < w → other x ∨ TwoClassHit q (u % q) (v % q) x := by
  intro x hx
  by_cases ho : other x
  · exact Or.inl ho
  · right
    rcases h x hx ho with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- No residue enumeration is needed for a prime at least the width: two
arbitrary uncovered positions can be assigned to its two classes. -/
theorem two_wildcard_hits (q u v : ℕ) :
    TwoClassHit q (u % q) (v % q) u ∧ TwoClassHit q (u % q) (v % q) v :=
  ⟨Or.inl rfl, Or.inr rfl⟩

end TwinJacobsthal
