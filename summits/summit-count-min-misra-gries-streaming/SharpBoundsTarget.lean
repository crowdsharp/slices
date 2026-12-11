/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-count-min-misra-gries-streaming`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-count-min-misra-gries-streaming/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Count-Min Sketch & Misra–Gries Streaming Heavy-Hitter Guarantees (`summit-count-min-misra-gries-streaming`):
    Decomposed into (k+1)-tuple decrement conservation + universal-hash Markov bound: streaming point queries within ε‖f‖₁ in sublinear space.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-count-min-misra-gries-streaming/`. -/
def target_conjecture : Prop :=
  ∀ (U S B : ℕ) (H : Fin S → Fin U → Fin B) (f : Fin U → ℝ) (i : Fin U),
    1 ≤ S → 1 ≤ B →
    (∀ j : Fin U, 0 ≤ f j) →
    (∀ j : Fin U, j ≠ i → B * ((Finset.univ.filter (fun s : Fin S => H s j = H s i)).card) ≤ S) →
    (∀ s : Fin S, f i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin U => H s j = H s i), f j) ∧
    2 * ((Finset.univ.filter (fun s : Fin S =>
      f i + (2 * ∑ j : Fin U, f j) / (B : ℝ) <
        ∑ j ∈ Finset.univ.filter (fun j : Fin U => H s j = H s i), f j)).card) ≤ S

theorem target_theorem : target_conjecture := by
  intro U S B H f i hS hB hf hcoll
  classical
  let C := fun s : Fin S => Finset.univ.filter (fun j : Fin U => H s j = H s i)
  let F := ∑ j : Fin U, f j
  let g := fun s : Fin S => ∑ j ∈ (C s).erase i, f j
  let T := Finset.univ.filter (fun s : Fin S => f i + 2*F/(B:ℝ) < ∑ j ∈ C s, f j)
  have hg (s : Fin S) : 0 ≤ g s := Finset.sum_nonneg fun j _ => hf j
  have hsplit (s : Fin S) : (∑ j ∈ C s, f j) = g s + f i := by
    have hm : i ∈ C s := by simp [C]
    exact (Finset.sum_erase_add _ _ hm).symm
  refine ⟨fun s => ?_, ?_⟩
  · change f i ≤ ∑ j ∈ C s, f j
    linarith [hsplit s, hg s]
  · change 2*T.card ≤ S
    have hF : 0 ≤ F := Finset.sum_nonneg fun j _ => hf j
    by_cases hzero : F = 0
    · have hz (j : Fin U) : f j = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => hf j)).mp hzero j (Finset.mem_univ _)
      simp [T, hz, hzero]
    · have hFpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hzero)
      have hBp : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
      have hb (j : Fin U) : (B:ℝ) * (Finset.univ.filter
          (fun s : Fin S => j ≠ i ∧ H s j = H s i)).card ≤ (S:ℝ) := by
        by_cases hj : j = i
        · simp [hj]
        · simpa [hj] using (show (B:ℝ) * (Finset.univ.filter
              (fun s : Fin S => H s j = H s i)).card ≤ (S:ℝ) by exact_mod_cast hcoll j hj)
      have hsum : (B:ℝ) * (∑ s, g s) ≤ (S:ℝ) * F := by
        have hform (s : Fin S) : g s =
            ∑ j : Fin U, if j ≠ i ∧ H s j = H s i then f j else 0 := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp [C]
        have hswap : (∑ s, g s) = ∑ j : Fin U,
            (Finset.univ.filter (fun s : Fin S => j ≠ i ∧ H s j = H s i)).card * f j := by
          simp_rw [hform]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap, Finset.mul_sum, show F = ∑ j : Fin U, f j from rfl, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hb j) (hf j)
      have hsmall (s : Fin S) (hs : s ∈ T) : 2*F ≤ (B:ℝ)*g s := by
        have h := (Finset.mem_filter.mp hs).2
        rw [hsplit] at h
        have h' : 2*F/(B:ℝ) < g s := by linarith
        exact (by simpa [mul_comm] using ((div_lt_iff₀ hBp).mp h').le)
      have hcount : (2*(T.card:ℝ))*F ≤ (S:ℝ)*F := by
        calc
          _ = ∑ _s ∈ T, 2*F := by simp [nsmul_eq_mul]; ring
          _ ≤ ∑ s ∈ T, (B:ℝ)*g s := Finset.sum_le_sum hsmall
          _ = (B:ℝ) * (∑ s ∈ T, g s) := (Finset.mul_sum ..).symm
          _ ≤ (B:ℝ) * (∑ s : Fin S, g s) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hg s)) hBp.le
          _ ≤ _ := hsum
      exact_mod_cast (le_of_mul_le_mul_right hcount hFpos)

#print axioms target_theorem

end SharpBounds
