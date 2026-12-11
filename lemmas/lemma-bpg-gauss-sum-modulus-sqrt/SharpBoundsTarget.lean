import Mathlib.NumberTheory.LSeries.Nonvanishing

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Gauss Sum Norm Identity |τ(χ)|² = q for Primitive Dirichlet Characters (`lemma-bpg-gauss-sum-modulus-sqrt`):
    For any primitive Dirichlet character χ mod q, the Gauss sum τ(χ) = ∑_{a mod q} χ(a) e(a/q) has exact modulus √q; key link from additive to multiplicative Large Sieve. -/
def gauss_sum_modulus_sqrt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
    ‖(Finset.range q).sum (fun a => χ (a : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)))‖ ^ 2 = (q : ℝ)

theorem target_lemma : gauss_sum_modulus_sqrt := by
  intro q _ χ hχ
  have hsum :
      (Finset.range q).sum (fun a => χ (a : ZMod q) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))) =
        gaussSum χ ZMod.stdAddChar := by
    unfold gaussSum
    refine Finset.sum_bij' (fun a _ => (a : ZMod q)) (fun a _ => a.val)
      (fun _ _ => Finset.mem_univ _) (fun a _ => Finset.mem_range.mpr a.val_lt)
      (fun _ ha => ZMod.val_natCast_of_lt (Finset.mem_range.mp ha))
      (fun a _ => ZMod.natCast_zmod_val a) ?_
    intro a _
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  rw [hsum, DirichletCharacter.norm_gaussSum_stdAddChar hχ]
  exact Real.sq_sqrt (Nat.cast_nonneg q)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
