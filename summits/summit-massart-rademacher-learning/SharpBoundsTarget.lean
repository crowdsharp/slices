/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-massart-rademacher-learning`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-massart-rademacher-learning/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Massart's Finite-Class Rademacher Complexity Lemma (√(2 log N) · R) (`summit-massart-rademacher-learning`):
    Decomposed into Rademacher cosh(x) ≤ exp(x²/2) + Softmax Jensen optimization: expected Rademacher supremum over N vectors is ≤ √(2 ln N) max ‖v_j‖₂.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-massart-rademacher-learning/`. -/
def target_conjecture : Prop :=
  ∀ (N m : ℕ) (R : ℝ) (v : Fin N → Fin m → ℝ) (choice : (Fin m → Bool) → Fin N),
    2 ≤ N → 0 ≤ R →
    (∀ j : Fin N, (∑ i : Fin m, (v j i) ^ 2) ≤ R ^ 2) →
    (((1 : ℝ) / ((2 : ℝ) ^ m)) *
      ∑ σ : Fin m → Bool,
        ∑ i : Fin m, (if σ i then v (choice σ) i else -v (choice σ) i)) ≤
      Real.sqrt (2 * Real.log (N : ℝ)) * R

/- @donor: finite-rademacher-mgf | Product exponential-moment bound for Rademacher sums. -/
theorem rademacher_mgf {m : ℕ} (a : Fin m → ℝ) (l : ℝ) :
    (1/(2:ℝ)^m) * (∑ σ : Fin m → Bool, Real.exp (l*(∑ i, if σ i then a i else -a i))) ≤
      Real.exp (l^2*(∑ i, (a i)^2)/2) := by
  let b := fun (i : Fin m) (s : Bool) => Real.exp (l*(if s then a i else -a i))
  have hf : (∑ σ : Fin m → Bool, Real.exp (l*(∑ i, if σ i then a i else -a i))) =
      ∏ i, ∑ s : Bool, b i s := by
    simp only [Finset.mul_sum, Real.exp_sum]
    have h := Finset.sum_prod_piFinset (ι := Fin m) (Finset.univ : Finset Bool) b
    simpa only [Fintype.piFinset_univ] using h
  rw [hf, show 1/(2:ℝ)^m = ∏ _i : Fin m, (1/2:ℝ) by simp [one_div],
    ← Finset.prod_mul_distrib]
  have hbit (i : Fin m) : (1/2:ℝ)*(∑ s : Bool, b i s) = Real.cosh (l*a i) := by
    rw [Fintype.univ_bool,Real.cosh_eq]
    simp [b,mul_neg,div_eq_mul_inv,mul_comm]
  simp_rw [hbit]
  calc
    _ ≤ ∏ i : Fin m, Real.exp ((l*a i)^2/2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
        (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [mul_pow,← Finset.sum_div,← Finset.mul_sum]

example : (1/2:ℝ) * (∑ σ : Fin 1 → Bool, Real.exp (if σ 0 then 1 else -1)) ≤
    Real.exp (1/2) := by
  simpa using rademacher_mgf (fun _ : Fin 1 => 1) 1

/- @end_donor -/

theorem target_theorem : target_conjecture := by
  intro N m R v choice hN hR hv
  classical
  let X := fun σ : Fin m → Bool => ∑ i, if σ i then v (choice σ) i else -v (choice σ) i
  let μ := (1/(2:ℝ)^m) * ∑ σ, X σ
  change μ ≤ _
  by_cases hR0 : R=0
  · have hz (j : Fin N) (i : Fin m) : v j i = 0 := by
      have hh := hv j
      rw [hR0,zero_pow (by decide : 2 ≠ 0)] at hh
      have he := le_antisymm hh (Finset.sum_nonneg fun k _ => sq_nonneg (v j k))
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v j k))).mp he i (Finset.mem_univ _)
      simpa using h
    simp [μ,X,hz,hR0]
  · have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hN' : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
    let T := Real.sqrt (2*Real.log (N:ℝ))
    have hlog : 0 < Real.log (N:ℝ) := Real.log_pos hN'
    have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
    have hT2 : T^2 = 2*Real.log (N:ℝ) := Real.sq_sqrt (by positivity)
    let l := T/R
    have hl : 0 < l := div_pos hT hRp
    have hK : (2:ℝ)^m ≠ 0 := by positivity
    have hw : (∑ _σ : Fin m → Bool, (1/(2:ℝ)^m))=1 := by
      simp [Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,hK]
    have hjensen := ConvexOn.map_sum_le convexOn_exp
      (t := (Finset.univ : Finset (Fin m → Bool))) (w := fun _ => (1/(2:ℝ)^m))
      (p := fun σ => l*X σ) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
    have hpoint (σ : Fin m → Bool) :
        Real.exp (l*X σ) ≤ ∑ j : Fin N,
          Real.exp (l*(∑ i, if σ i then v j i else -v j i)) := by
      exact Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ (choice σ))
    have hexp : Real.exp (l*μ) ≤ Real.exp (Real.log (N:ℝ)+l^2*R^2/2) := by
      calc
        _ ≤ (1/(2:ℝ)^m) * ∑ σ, Real.exp (l*X σ) := by
          simpa only [smul_eq_mul, ← Finset.mul_sum, μ, mul_left_comm] using hjensen
        _ ≤ (1/(2:ℝ)^m) * (∑ σ : Fin m → Bool, ∑ j : Fin N,
              Real.exp (l*(∑ i, if σ i then v j i else -v j i))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpoint σ) (by positivity)
        _ ≤ ∑ _j : Fin N, Real.exp (l^2*R^2/2) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j _
          refine (rademacher_mgf (v j) l).trans (Real.exp_le_exp.mpr ?_)
          have h := mul_le_mul_of_nonneg_left (hv j) (sq_nonneg l)
          linarith only [h]
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Real.exp_add]
          rw [Real.exp_log (zero_lt_one.trans hN')]
    have hbound := Real.exp_le_exp.mp hexp
    change μ ≤ T*R
    apply le_of_mul_le_mul_left _ hl
    calc
      _ ≤ Real.log (N:ℝ)+l^2*R^2/2 := hbound
      _ = l*(T*R) := by
        dsimp [l]
        field_simp
        nlinarith only [hT2]

#print axioms target_theorem

end SharpBounds
