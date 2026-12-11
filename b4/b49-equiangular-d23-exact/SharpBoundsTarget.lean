import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec for equiangular lines in `ℝ^23` (`N(23) ≥ C`):
    existence of `M` unit vectors (`C ≤ M`) and common angle cosine `α ∈ [0, 1)` such that
    `|⟨v_i, v_j⟩| = α` for all `i ≠ j`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 23 → ℝ) (α : ℝ),
    C ≤ (M : ℝ) ∧ 0 ≤ α ∧ α < 1 ∧
    (∀ i : Fin M, (∑ k : Fin 23, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → |∑ k : Fin 23, v i k * v j k| = α)

end SharpBounds

namespace SharpBounds
private def mask : ℕ → ℕ
  | 1 => 2787
  | 2 => 13481
  | 3 => 18493
  | 4 => 45333
  | 5 => 52609
  | 6 => 82757
  | 7 => 99367
  | 8 => 138259
  | 9 => 139865
  | 10 => 207137
  | 11 => 332337
  | _ => 0

private def coeff (a k : ℕ) : ℤ :=
  if a=0 then (if k=0 then 44 else -2)
  else if (mask a).testBit k then 16 else -7

private def offset (a : ℕ) : ℤ := if a=0 then 3 else -1
private def A (a : Fin 12) (k : Fin 23) := coeff a.val k.val
private def B (a : Fin 12) := offset a.val
private def corr (a b : Fin 12) (s : Fin 23) : ℤ :=
  (∑ k, A a k * A b (k+s)) + 69*B a*B b

private def Good (a b : Fin 12) (s : Fin 23) : Prop :=
  if a=b ∧ s=0 then corr a b s = 2645 else corr a b s = 529 ∨ corr a b s = -529


private def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => total f k + f k

private theorem total_eq (f : ℕ → ℤ) (k : ℕ) : (∑ i ∈ Finset.range k, f i) = total f k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [Finset.sum_range_succ, ih, total]

private def score (a b s : ℕ) : ℤ :=
  total (fun k => coeff a k * coeff b ((k+s)%23)) 23 + 69*offset a*offset b

private theorem corr_score (a b : Fin 12) (s : Fin 23) : corr a b s = score a.val b.val s.val := by
  unfold corr score
  congr 1
  change (∑ i : Fin 23, (fun k : ℕ => coeff a.val k * coeff b.val ((k+s.val)%23)) i.val) = _
  exact (Fin.sum_univ_eq_sum_range (fun k => coeff a.val k * coeff b.val ((k+s.val)%23)) 23).trans (total_eq _ _)

private def check (a b s : ℕ) : Bool :=
  decide (if a=b ∧ s=0 then score a b s=2645 else score a b s=529 ∨ score a b s= -529)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

private theorem every_at {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (k : ℕ) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every f n && f n) = true at h
    have both := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with v|v
    · exact ih both.1 v
    · simpa only [v] using both.2

private def rowOK (a : ℕ) := every (fun b => every (check a b) 23) 12
private theorem row0 : rowOK 0 = true := rfl
private theorem row1 : rowOK 1 = true := rfl
private theorem row2 : rowOK 2 = true := rfl
private theorem row3 : rowOK 3 = true := rfl
private theorem row4 : rowOK 4 = true := rfl
private theorem row5 : rowOK 5 = true := rfl
private theorem row6 : rowOK 6 = true := rfl
private theorem row7 : rowOK 7 = true := rfl
private theorem row8 : rowOK 8 = true := rfl
private theorem row9 : rowOK 9 = true := rfl
private theorem row10 : rowOK 10 = true := rfl
private theorem row11 : rowOK 11 = true := rfl
private theorem cert (a b : Fin 12) (s : Fin 23) : Good a b s := by
  have ha : rowOK a.val = true := by
    fin_cases a
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
  have hb := every_at (f := fun b => every (check a.val b) 23) ha b.val b.isLt
  have hs := every_at hb s.val s.isLt
  unfold check at hs
  simpa only [Good,corr_score,Fin.ext_iff,Fin.val_zero] using of_decide_eq_true hs

private noncomputable def w (a : Fin 12) (k : Fin 23) : ℝ := (A a k : ℝ) + (B a : ℝ)*Real.sqrt 3

private theorem metric (a b : Fin 12) (s : Fin 23) :
    ∑ k, w a k * w b (k+s) = (corr a b s : ℝ) := by
  have hz : ∀ a, ∑ k, A a k = 0 := by decide
  have ha : ∑ k, (A a k : ℝ) = 0 := by exact_mod_cast hz a
  have hb : ∑ k, (A b (k+s) : ℝ) = 0 := by
    have e := Equiv.sum_comp (Equiv.addRight s) (fun k => (A b k : ℝ))
    exact e.trans (by exact_mod_cast hz b)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold w corr
  push_cast
  simp only [add_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,ha,hb,mul_zero,zero_mul,add_zero,zero_add]
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat]
  nlinarith only [congrArg (fun x : ℝ => (B a : ℝ)*B b*x) hs]

theorem target_bound : target_pred (276) := by
  let idc := (finProdFinEquiv : Fin 12 × Fin 23 ≃ Fin 276).symm
  let v (i : Fin 276) (k : Fin 23) := w (idc i).1 (k+(idc i).2) / Real.sqrt 2645
  have dot (i j : Fin 276) :
      ∑ k, v i k*v j k = (corr (idc i).1 (idc j).1 ((idc j).2-(idc i).2) : ℝ)/2645 := by
    let s := (idc j).2-(idc i).2
    have e := Equiv.sum_comp (Equiv.addRight (idc i).2) (fun k => w (idc i).1 k * w (idc j).1 (k+s))
    have h : ∑ k, w (idc i).1 (k+(idc i).2)*w (idc j).1 (k+(idc j).2) =
        (corr (idc i).1 (idc j).1 s : ℝ) := by
      simpa [s,add_assoc,add_comm,add_left_comm] using e.trans (metric _ _ s)
    unfold v
    simp only [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2645), ← Finset.sum_div]
    rw [h]
  refine ⟨276,v,1/5,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro i
    have hc : corr (idc i).1 (idc i).1 0 = 2645 := by simpa [Good] using cert (idc i).1 (idc i).1 0
    simp only [sq, dot, sub_self, hc]
    norm_num
  · intro i j hij
    have hn : ¬ ((idc i).1 = (idc j).1 ∧ (idc j).2-(idc i).2=0) := by
      rintro ⟨h1,h2⟩
      exact hij (idc.injective (Prod.ext h1 (sub_eq_zero.mp h2).symm))
    have hc := cert (idc i).1 (idc j).1 ((idc j).2-(idc i).2)
    rw [Good,if_neg hn] at hc
    rw [dot]
    rcases hc with h | h <;> rw [h] <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
