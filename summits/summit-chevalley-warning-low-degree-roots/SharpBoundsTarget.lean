/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-chevalley-warning-low-degree-roots`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-chevalley-warning-low-degree-roots/ (exclude .lake/) -/

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Data.ZMod.Basic

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Chevalley–Warning Finite-Field Low-Degree Zero-Count Divisibility Theorem (`summit-chevalley-warning-low-degree-roots`):
    Over ZMod p (p prime), if polynomials f₁..f_r ∈ (ZMod p)[x₁..x_n] have total degree sum ∑_{j=1}^r deg(f_j) < n, then the number N of common zeros in (ZMod p)^n is divisible by p — so having 1 trivial zero forces ≥ p common zeros!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-chevalley-warning-low-degree-roots/`. -/
def target_conjecture : Prop :=
  ∀ (p n r : ℕ) [Fact (Nat.Prime p)] (f : Fin r → MvPolynomial (Fin n) (ZMod p)),
    1 ≤ n →
    (∑ j : Fin r, (f j).totalDegree) < n →
    (((Finset.univ.filter (fun x : Fin n → ZMod p =>
      ∀ j : Fin r, MvPolynomial.eval x (f j) = 0)).card : ℕ) % p = 0)

theorem target_theorem : target_conjecture := by
  intro p n r _ f hn hsum
  classical
  let S := Finset.univ.filter (fun x : Fin n → ZMod p => ∀ j, MvPolynomial.eval x (f j) = 0)
  have h := char_dvd_card_solutions_of_fintype_sum_lt (K := ZMod p) p (f := f)
    (by simpa only [Fintype.card_fin] using hsum)
  let _ : DecidablePred (fun x : Fin n → ZMod p => ∀ j, MvPolynomial.eval x (f j) = 0) :=
    fun _ => Fintype.decidableForallFintype
  let e : {x // x ∈ S} ≃ {x : Fin n → ZMod p // ∀ j, MvPolynomial.eval x (f j) = 0} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun x => by simp [S])
  have hc : S.card = Fintype.card {x : Fin n → ZMod p // ∀ j, MvPolynomial.eval x (f j) = 0} := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  exact Nat.mod_eq_zero_of_dvd (hc.symm ▸ h)

#print axioms target_theorem

end SharpBounds
