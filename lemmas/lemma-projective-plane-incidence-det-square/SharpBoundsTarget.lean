import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Projective Plane Incidence Determinant Law (M Mᵀ = q I + J on V = q² + q + 1 Points Forces (det M)² = (q + 1)² · q^{q² + q}) (`lemma-projective-plane-incidence-det-square`): Because (q I_V + J_V) has eigenvalue q + V = (q + 1)² on span(1) and eigenvalue q with multiplicity V − 1 = q² + q (even!), det(M Mᵀ) = ((q + 1) q^{(q²+q)/2})² is ALWAYS a perfect integer square (explaining why determinant alone never rules out ANY q, and why Bruck–Ryser's Witt/Lagrange 4-square reduction is needed!). -/
def lemma_projective_plane_incidence_det_square_spec : Prop :=
  ∀ q : ℕ,
    let V := q ^ 2 + q + 1
    (q + V) * (q ^ (V - 1)) = ((q + 1) * (q ^ ((q ^ 2 + q) / 2))) ^ 2

theorem target_lemma : lemma_projective_plane_incidence_det_square_spec := by
  intro q
  dsimp only
  have he : Even (q^2+q) := by
    rw [show q^2+q = q*(q+1) by ring]
    exact Nat.even_mul_succ_self q
  have hv : q + (q^2+q+1) = (q+1)^2 := by ring
  rw [hv, Nat.add_sub_cancel, mul_pow, ← pow_mul]
  rw [Nat.mul_comm ((q^2+q)/2) 2,Nat.two_mul_div_two_of_even he]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
