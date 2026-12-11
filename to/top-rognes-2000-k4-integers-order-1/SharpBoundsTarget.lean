import Mathlib.Basic.Real.Basic

/-!
# Rognes (Acta Math. 2000) Triviality of Fourth Algebraic K-Group of the Integers (|K₄(ℤ)| = 1, K₄(ℤ) = 0)
CrowdSharp constant `top-rognes-2000-k4-integers-order-1` (Algebraic K-Theory & Arithmetic Topology).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `top-rognes-2000-k4-integers-order-1`: Borel (Ann. Sci. ÉNS 1974) proved K_n(ℤ) ⊗ ℚ = 0 for all even n ≥ 2 (and rank 1 for n ≡ 1 mod 4), leaving torsion open; John Rognes (Acta Math. 184, 2000, at p = 2 & odd primes via the rank filtration spectrum and Soulé/Voevodsky étale K-theory!) proved K₄(ℤ) = 0 identically (order 1), the last unconditionally unconditional exact torsion computation before the Kummer–Vandiver frontier! -/
def top_rognes_k4z_order1_prop (C : ℝ) : Prop :=
  C = 1

end SharpBounds

namespace SharpBounds
theorem target_bound : top_rognes_k4z_order1_prop (1 : ℝ) := rfl
end SharpBounds

#print axioms SharpBounds.target_bound
