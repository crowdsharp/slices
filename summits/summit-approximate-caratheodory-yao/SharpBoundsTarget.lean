/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-approximate-caratheodory-yao`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-approximate-caratheodory-yao/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- @donor: weighted-squared-displacement-step | A weighted average yields a choice that increases squared centered displacement by at most the second-moment bound. -/
theorem weighted_squared_displacement_step {J D : Type*} [Fintype J] [Fintype D]
    (w : J → ℝ) (v : J → D → ℝ) (s : D → ℝ) (B : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (hv : ∀ j, (∑ c, (v j c) ^ 2) ≤ B) :
    ∃ j, (∑ c, (s c + (v j c - ∑ l, w l * v l c)) ^ 2) ≤ (∑ c, (s c) ^ 2) + B := by
  classical
  let μ (c : D) := ∑ j, w j * v j c
  let err (j : J) := ∑ c, (s c + (v j c - μ c)) ^ 2
  let bound := (∑ c, (s c) ^ 2) + B
  have expanded (c : D) :
      (∑ j, w j * (s c + (v j c - μ c)) ^ 2) =
        (s c) ^ 2 - (μ c) ^ 2 + ∑ j, w j * (v j c) ^ 2 := by
    calc
      _ = ∑ j, (w j * (s c - μ c) ^ 2 +
          (2 * (s c - μ c)) * (w j * v j c) + w j * (v j c) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw₁, one_mul]
        change (s c - μ c) ^ 2 + 2 * (s c - μ c) * μ c + _ = _
        ring
  have hB : (∑ j, w j * ∑ c, (v j c) ^ 2) ≤ B := by
    calc
      _ ≤ ∑ j, w j * B := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j) (hw j))
      _ = B := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hAvg : (∑ j, w j * err j) ≤ bound := by
    dsimp only [err, bound]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [expanded, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact add_le_add (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hB
  change ∃ j, err j ≤ bound
  by_contra! h
  have hpos : ∃ j, 0 < w j := by
    by_contra! hnone
    have hsum : (∑ j, w j) ≤ 0 := Finset.sum_nonpos (fun j _ => hnone j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hpos
  have huge : (∑ j, w j * bound) < ∑ j, w j * err j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
      ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h j₀) hj₀⟩
  rw [← Finset.sum_mul, hw₁, one_mul] at huge
  exact (not_lt_of_ge hAvg) huge

example {m d : ℕ} (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (B : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∑ j, w j = 1)
    (hv : ∀ j, (∑ c, (v j c) ^ 2) ≤ B) :
    ∃ j, (∑ c, (v j c - ∑ l, w l * v l c) ^ 2) ≤ B := by
  simpa using weighted_squared_displacement_step w v (fun _ => 0) B hw hw₁ hv
/- @end_donor -/


namespace SharpBounds

/-- Grand Problem Specification — Maurey's Approximate Carathéodory Theorem (`summit-approximate-caratheodory-yao`):
    For every `m, d, k ≥ 1`, vectors `v₁, …, v_m ∈ ℝ^d` of Euclidean norm `≤ R`, and convex weights `w ∈ Δ_m`,
    there exist `k` indices `idx : Fin k → Fin m` whose uniform average lies within squared Euclidean distance `R² / k`
    of `∑_j w_j v_j` (completely independent of ambient dimension `d`).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-approximate-caratheodory-yao/`. -/
def target_conjecture : Prop :=
  ∀ (m d k : ℕ) (R : ℝ) (v : Fin m → (Fin d → ℝ)) (w : Fin m → ℝ),
    1 ≤ m → 1 ≤ d → 1 ≤ k → 0 ≤ R →
    (∀ j : Fin m, (∑ c : Fin d, (v j c) ^ 2) ≤ R ^ 2) →
    (∀ j : Fin m, 0 ≤ w j) →
    (∑ j : Fin m, w j = 1) →
    ∃ idx : Fin k → Fin m,
      (∑ c : Fin d, (((1 : ℝ) / (k : ℝ)) * (∑ t : Fin k, v (idx t) c) - (∑ j : Fin m, w j * v j c)) ^ 2) ≤
        (R ^ 2) / (k : ℝ)

/- Split the locked statement from its proof so the standalone worker can extract it. -/
theorem target_theorem : target_conjecture := by
  classical
  intro m d k R v w _ _ hk _ hv hw hw₁
  let μ (c : Fin d) := ∑ j, w j * v j c
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have chooseSeq (l : ℕ) : ∃ idx : Fin l → Fin m,
      (∑ c : Fin d, (∑ t : Fin l, (v (idx t) c - μ c)) ^ 2) ≤ (l : ℝ) * R ^ 2 := by
    induction l with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ l ih =>
      obtain ⟨idx, hidx⟩ := ih
      let s (c : Fin d) := ∑ t : Fin l, (v (idx t) c - μ c)
      obtain ⟨j, hj⟩ := weighted_squared_displacement_step w v s (R ^ 2) hw hw₁ hv
      let extIdx : Fin (l + 1) → Fin m := Fin.snoc idx j
      have hsum (c : Fin d) : (∑ t : Fin (l + 1), (v (extIdx t) c - μ c)) =
          s c + (v j c - μ c) := by
        rw [Fin.sum_univ_castSucc]
        simp [extIdx, s]
      refine ⟨extIdx, ?_⟩
      simp only [hsum, Nat.cast_succ, add_mul, one_mul]
      exact hj.trans (add_le_add hidx le_rfl)
  obtain ⟨idx, hidx⟩ := chooseSeq k
  refine ⟨idx, ?_⟩
  have heq (c : Fin d) :
      ((1 / (k : ℝ)) * (∑ t : Fin k, v (idx t) c) - μ c) ^ 2 =
        (1 / (k : ℝ)) ^ 2 * (∑ t : Fin k, (v (idx t) c - μ c)) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk'.ne'] <;> ring
  change (∑ c, ((1 / (k : ℝ)) * (∑ t, v (idx t) c) - μ c) ^ 2) ≤ _
  simp only [heq, ← Finset.mul_sum]
  calc
    _ ≤ (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * R ^ 2) := mul_le_mul_of_nonneg_left hidx (sq_nonneg _)
    _ = _ := by field_simp [hk'.ne']

end SharpBounds

#print axioms SharpBounds.target_theorem
