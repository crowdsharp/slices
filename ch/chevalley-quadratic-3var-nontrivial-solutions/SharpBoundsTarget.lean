import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ChevalleyQuadratic3varNontrivialSolutionsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ChevalleyQuadratic3varNontrivialSolutionsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/chevalley-quadratic-3var-nontrivial-solutions/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Chevalley–Warning Homogeneous 3-Variable Quadratic Form Solution Count Floor over 𝔽_p (N ≥ C · p, C = 1) (`chevalley-quadratic-3var-nontrivial-solutions`):
    Exact sharp Warning factor C = 1 in |{(x,y,z) in F_p^3 : a x^2 + b y^2 + c z^2 = 0}| >= C * p. -/
def ChevalleyQuadratic3varNontrivialSolutionsBound (C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (a b c : ZMod p),
    C * (p : ℝ) ≤ (((Finset.univ.filter (fun v : Fin 3 → ZMod p =>
      a * ((v 0) ^ 2) + b * ((v 1) ^ 2) + c * ((v 2) ^ 2) = 0)).card : ℕ) : ℝ)

theorem target_bound : ChevalleyQuadratic3varNontrivialSolutionsBound (1) := by
  intro p hp a b c
  classical
  let P : MvPolynomial (Fin 3) (ZMod p) :=
    MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C b * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C c * MvPolynomial.X 2 ^ 2
  have hterm (r : ZMod p) (i : Fin 3) :
      (MvPolynomial.C r * MvPolynomial.X i ^ 2).totalDegree ≤ 2 := by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add,
      MvPolynomial.totalDegree_X_pow])
  have hdeg : P.totalDegree < Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ (by decide : 2 < 3)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hterm c 2))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hterm a 0) (hterm b 1))
  have hdiv := char_dvd_card_solutions p hdeg
  rw [Fintype.card_subtype] at hdiv
  have hval (v : Fin 3 → ZMod p) : MvPolynomial.eval v P = a*v 0^2+b*v 1^2+c*v 2^2 := by
    simp only [P, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [hval] at hdiv
  have hpos : 0 < (Finset.univ.filter (fun v : Fin 3 → ZMod p =>
      a*v 0^2+b*v 1^2+c*v 2^2 = 0)).card := Finset.card_pos.mpr
    ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  rw [one_mul]
  exact_mod_cast Nat.le_of_dvd hpos hdiv

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
