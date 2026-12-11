import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Orthogonality of Dirichlet Characters Detecting Residue Class a mod q (`lemma-bpg-orthogonality-dirichlet-chars`):
    Character orthogonality identity picking out integers n ≡ a (mod q) for (a, q) = 1, converting prime counts in arithmetic progressions into Dirichlet character sums. -/
def orthogonality_dirichlet_chars : Prop :=
  ∀ (q : ℕ) [NeZero q] (a n : ZMod q), IsUnit a →
    (Finset.univ.sum (fun χ : DirichletCharacter ℂ q => χ n * starRingEnd ℂ (χ a))) =
      if n = a then (Nat.totient q : ℂ) else 0

theorem target_lemma : orthogonality_dirichlet_chars := by
  intro q _ a n ha
  let m := Monoid.exponent (ZMod q)ˣ
  let _ : NeZero m := Monoid.neZero_exponent_of_finite
  let _ : HasEnoughRootsOfUnity ℂ m :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp m (NeZero.ne m)⟩, rootsOfUnity.isCyclic ℂ m⟩
  calc
    _ = Finset.univ.sum (fun χ : DirichletCharacter ℂ q => χ a⁻¹ * χ n) := by
      apply Finset.sum_congr rfl
      intro χ _
      change χ n * star (χ a) = χ a⁻¹ * χ n
      have hvalue : χ a⁻¹ * χ a = 1 := by
        rw [← map_mul, ZMod.inv_mul_of_unit a ha, map_one]
      rw [MulChar.star_apply', MulChar.inv_apply_eq_inv', inv_eq_of_mul_eq_one_left hvalue, mul_comm]
    _ = _ := by
      simpa only [eq_comm (a := a)] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
