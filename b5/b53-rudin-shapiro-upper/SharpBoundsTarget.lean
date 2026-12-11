import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Rudin–Shapiro Flat `±1` Polynomials:
    for every `k : ℕ`, there exists a `±1` polynomial of length `2^k` with sup-norm on `|z| = 1` at most `C · √(2^k)` (sharp `√2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ,
    ∃ a : Fin (2 ^ k) → ℤ,
      (∀ j, a j = 1 ∨ a j = -1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j : Fin (2 ^ k), (a j : ℂ) * z ^ j.1‖ ≤ C * Real.sqrt ((2 ^ k : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def val {n : ℕ} (a : Fin n → ℤ) (z : ℂ) : ℂ :=
  ∑ j, (a j : ℂ) * z^j.val

private def signs {n : ℕ} (a : Fin n → ℤ) : Prop := ∀ j, a j = 1 ∨ a j = -1

private theorem appendSigns {n : ℕ} {a b : Fin n → ℤ} (ha : signs a) (hb : signs b) :
    signs (Fin.append a b) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using ha i
  · simpa only [Fin.append_right] using hb i

private theorem appendVal {n : ℕ} (a b : Fin n → ℤ) (z : ℂ) :
    val (Fin.append a b) z = val a z + z^n * val b z := by
  unfold val
  rw [Fin.sum_univ_add,Finset.mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private def pair (n : ℕ) : Prop :=
  ∃ a b : Fin n → ℤ, signs a ∧ signs b ∧
    ∀ z : ℂ, ‖z‖=1 → ‖val a z‖^2 + ‖val b z‖^2 = 2*n

private theorem grow (n : ℕ) (h : pair n) : pair (n+n) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  let c := fun i => -b i
  have hc : signs c := by
    intro i
    rcases hb i with v|v <;> simp [c,v]
  refine ⟨Fin.append a b,Fin.append a c,appendSigns ha hb,appendSigns ha hc,?_⟩
  intro z hz
  have hneg : val c z = - val b z := by simp [val,c,Finset.sum_neg_distrib]
  rw [appendVal,appendVal,hneg,mul_neg,← sub_eq_add_neg,parallelogram_law_with_norm ℝ]
  simp only [norm_mul,norm_pow,hz,one_pow,one_mul,he z hz]
  push_cast
  ring

private theorem families (k : ℕ) : pair (2^k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,fun _ => 1,fun _ => Or.inl rfl,fun _ => Or.inl rfl,?_⟩
    intro z hz
    norm_num [val,Fin.sum_univ_one]
  | succ k ih => simpa only [pow_succ,mul_two] using grow (2^k) ih

theorem target_bound : target_pred (1414213563/1000000000) := by
  refine ⟨by norm_num,?_⟩
  intro k
  obtain ⟨a,b,ha,hb,he⟩ := families k
  refine ⟨a,ha,?_⟩
  intro z hz
  change ‖val a z‖ ≤ _
  have hs : ‖val a z‖^2 ≤ 2*((2^k:ℕ):ℝ) := by linarith only [he z hz,sq_nonneg ‖val b z‖]
  have hroot : ‖val a z‖ ≤ Real.sqrt (2*((2^k:ℕ):ℝ)) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hs
  rw [Real.sqrt_mul (by norm_num)] at hroot
  have htwo : Real.sqrt 2 ≤ (1414213563/1000000000:ℝ) := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  exact hroot.trans (mul_le_mul_of_nonneg_right htwo (Real.sqrt_nonneg _))
end SharpBounds

#print axioms SharpBounds.target_bound
