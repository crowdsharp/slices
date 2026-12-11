import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_d5_root_system_40_kissing_vectors/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- D₅ Root Lattice Explicit 40-Sphere Kissing Configuration in ℝ⁵ (All 2 · C(5, 2) · 2 = 40 Vectors (±e_a ± e_b)/√2 Have Inner Product ≤ 1/2!) (`lemma-d5-root-system-40-kissing-vectors`): The 40 root vectors of D₅ supported on C(5, 2) = 10 coordinate pairs with 4 sign choices (±1, ±1)/√2 each have unit norm and pairwise dot products in {−1, −1/2, 0, +1/2}, proving τ₅ ≥ 40! -/
def lemma_d5_root_system_40_kissing_vectors_spec : Prop :=
  ∃ u : Fin 40 → Fin 5 → ℝ,
    (∀ i : Fin 40, (∑ a : Fin 5, ((u i a) ^ 2)) = 1) ∧
    (∀ i j : Fin 40, i ≠ j → (∑ a : Fin 5, u i a * u j a) ≤ (1 / 2 : ℝ))

private def d5Pair : ℕ → ℕ × ℕ
| 0 => (0, 1)
| 1 => (0, 2)
| 2 => (0, 3)
| 3 => (0, 4)
| 4 => (1, 2)
| 5 => (1, 3)
| 6 => (1, 4)
| 7 => (2, 3)
| 8 => (2, 4)
| 9 => (3, 4)
| _ => (0,1)

private def d5Entry (i a : ℕ) : ℤ :=
  let p := d5Pair (i / 4)
  if a = p.1 then (if i % 2 = 0 then 1 else -1)
  else if a = p.2 then (if (i / 2) % 2 = 0 then 1 else -1)
  else 0

private def d5Dot (i j : ℕ) : ℤ :=
  d5Entry i 0 * d5Entry j 0 + d5Entry i 1 * d5Entry j 1 +
    d5Entry i 2 * d5Entry j 2 + d5Entry i 3 * d5Entry j 3 + d5Entry i 4 * d5Entry j 4

private def d5Row (i : ℕ) : ℕ → Bool
| 0 => true
| j+1 => decide (if i = j then d5Dot i j = 2 else d5Dot i j ≤ 1) && d5Row i j

private def d5Rows : ℕ → Bool
| 0 => true
| i+1 => d5Row i 40 && d5Rows i

private theorem d5Row_correct (i k : ℕ) (h : d5Row i k = true) (j : ℕ) (hj : j < k) :
    if i = j then d5Dot i j = 2 else d5Dot i j ≤ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [d5Row, Bool.and_eq_true] at h
    by_cases he : j = k
    · subst j
      exact of_decide_eq_true h.1
    · exact ih h.2 (by omega)

private theorem d5Rows_correct (k : ℕ) (h : d5Rows k = true) (i : ℕ) (hi : i < k) :
    d5Row i 40 = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [d5Rows, Bool.and_eq_true] at h
    by_cases he : i = k
    · subst i
      exact h.1
    · exact ih h.2 (by omega)

private theorem d5Cert : d5Rows 40 = true := rfl

theorem target_lemma : lemma_d5_root_system_40_kissing_vectors_spec := by
  let t := Real.sqrt (2:ℝ)/2
  have ht : t^2 = 1/2 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let u (i : Fin 40) (j : Fin 5) := t * (d5Entry i.val j.val : ℝ)
  have hd (i j : Fin 40) : (∑ a : Fin 5, u i a * u j a) = t^2 * (d5Dot i.val j.val : ℝ) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, u, d5Dot, Int.cast_add,
      Int.cast_mul, Fin.val_zero, Fin.val_succ]
    ring
  refine ⟨u, ?_, ?_⟩
  · intro i
    have hi := d5Row_correct _ _ (d5Rows_correct _ d5Cert _ i.isLt) _ i.isLt
    rw [ite_eq_left rfl] at hi
    simp only [pow_two]
    rw [hd, hi, ht]
    norm_num
  · intro i j hij
    have hj := d5Row_correct _ _ (d5Rows_correct _ d5Cert _ i.isLt) _ j.isLt
    rw [ite_eq_right (fun h => hij (Fin.ext h))] at hj
    rw [hd, ht]
    have hj' : (d5Dot i.val j.val : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
