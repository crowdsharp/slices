/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-fkg-holley-lattice-correlation`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-fkg-holley-lattice-correlation/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Harris–FKG Hypercube Monotone Positive-Correlation Inequality (`summit-fkg-holley-lattice-correlation`):
    For any two coordinatewise non-decreasing functions f, g : {0, 1}^n → ℝ under any product Bernoulli measure, 𝔼[f · g] ≥ 𝔼[f] · 𝔼[g].
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-fkg-holley-lattice-correlation/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x ≤ f y ∧ g x ≤ g y) →
    ((∑ x : Fin n → Bool, f x) * (∑ x : Fin n → Bool, g x)) ≤
      ((2 : ℝ) ^ n) * (∑ x : Fin n → Bool, f x * g x)

private def boolCons {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons (α := fun _ => Bool) b x

private theorem bool_split {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) :
    (∑ x, h x) = (∑ x, h (boolCons false x)) + (∑ x, h (boolCons true x)) := by
  calc
    _ = ∑ p : Bool × (Fin n → Bool), h (boolCons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) _ _ (fun _ => rfl)).symm
    _ = ∑ b : Bool, ∑ x, h (boolCons b x) := Fintype.sum_prod_type _
    _ = _ := by rw [Fintype.univ_bool]; simp [add_comm]

private theorem bool_push {n : ℕ} {a b : Bool} {x y : Fin n → Bool}
    (h : a = true → b = true) (hxy : ∀ i, x i = true → y i = true) :
    ∀ i, boolCons a x i = true → boolCons b y i = true := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [boolCons] using h
  · simpa [boolCons] using hxy j

theorem target_theorem : target_conjecture := by
  intro n
  induction n with
  | zero =>
    intro f g _
    simp [Finset.univ_unique]
  | succ n ih =>
    intro f g h
    let F := fun b : Bool => ∑ x, f (boolCons b x)
    let G := fun b : Bool => ∑ x, g (boolCons b x)
    let H := fun b : Bool => ∑ x, f (boolCons b x)*g (boolCons b x)
    have hh (b : Bool) : F b * G b ≤ (2:ℝ)^n * H b :=
      ih (fun x => f (boolCons b x)) (fun x => g (boolCons b x))
        (fun x y hxy => h _ _ (bool_push id hxy))
    have hF : F false ≤ F true := Finset.sum_le_sum fun x _ =>
      (h _ _ (bool_push (by simp) (fun _ h => h))).1
    have hG : G false ≤ G true := Finset.sum_le_sum fun x _ =>
      (h _ _ (bool_push (by simp) (fun _ h => h))).2
    have hm := mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG)
    rw [bool_split f, bool_split g, bool_split (fun x => f x*g x), pow_succ]
    change (F false+F true)*(G false+G true) ≤ (2:ℝ)^n*2*(H false+H true)
    nlinarith only [hh false, hh true, hm]

#print axioms target_theorem

end SharpBounds
