/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b33-liouville-algebraic-approx-exp-deg/ (exclude .lake/) -/

import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Liouville (1844) Diophantine Exponent Bound |α − p/q| ≥ c(α) / q^{C·d} for Degree-d Algebraic Irrationals (`For every real algebraic alpha of degree d >= 2, exists c > 0 : forall p, q >= 1, |alpha - p/q| >= c / q^(C*d)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : Polynomial ℤ) (α : ℝ), 2 ≤ P.natDegree → Irreducible (P.map (Int.castRingHom ℚ)) → Polynomial.aeval α P = 0 → ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c / ((q : ℝ) ^ (C * (P.natDegree : ℝ))) ≤ |α - (p : ℝ) / (q : ℝ)|

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro P α hdeg hirr ha
  have hP0 : P ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  have hRoot : (P.map (algebraMap ℤ ℝ)).eval α = 0 := by
    rwa [Polynomial.eval_map_algebraMap]
  have hIrr : Irrational α := by
    rintro ⟨r, rfl⟩
    let Q := P.map (Int.castRingHom ℚ)
    have hdegQ : Q.natDegree ≠ 1 := by
      have he : Q.natDegree = P.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ)
          (fun _ _ h => Int.cast_injective (α := ℚ) h) P
      omega
    apply hirr.not_isRoot_of_natDegree_ne_one hdegQ
    have hm : Q.map (Rat.castHom ℝ) = P.map (algebraMap ℤ ℝ) := by
      rw [show Q = P.map (Int.castRingHom ℚ) from rfl, Polynomial.map_map]
      congr 1
    have h := Polynomial.eval_map_apply (p := Q) (f := Rat.castHom ℝ) r
    rw [hm] at h
    change (P.map (algebraMap ℤ ℝ)).eval (r : ℝ) = ((Q.eval r : ℚ) : ℝ) at h
    rw [hRoot] at h
    change Q.eval r = 0
    exact_mod_cast h.symm
  obtain ⟨A, hA, h⟩ := Liouville.exists_pos_real_of_irrational_root hIrr hP0 hRoot
  refine ⟨1 / A, one_div_pos.mpr hA, ?_⟩
  intro p q hq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [one_mul, Real.rpow_natCast, Nat.cast_succ]
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hb' : 0 < ((b : ℝ) + 1) ^ P.natDegree := pow_pos hb _
  apply (div_le_iff₀ hb').2
  apply (div_le_iff₀ hA).2
  calc
    (1 : ℝ) ≤ ((b : ℝ) + 1) ^ P.natDegree * (|α - p / (b + 1 : ℝ)| * A) := h p b
    _ = |α - p / (b + 1 : ℝ)| * ((b : ℝ) + 1) ^ P.natDegree * A := by ring

#print axioms target_bound

end SharpBounds
