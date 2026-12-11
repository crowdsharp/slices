/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-eckart-young-low-rank-svd`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-eckart-young-low-rank-svd/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Eckart–Young–Mirsky Optimal Low-Rank Matrix Approximation Theorem (Frobenius Norm) (`summit-eckart-young-low-rank-svd`):
    For any diagonal singular-value matrix Σ = diag(σ₁ ≥ σ₂ ≥ ··· ≥ σ_n ≥ 0), truncating after the top k singular values achieves minimum Frobenius error ∑_{i>k} σ_i² over all matrices B of column-space dimension ≤ k.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-eckart-young-low-rank-svd/`. -/
def target_conjecture : Prop :=
  ∀ (n k : ℕ) (σ : Fin n → ℝ) (U V : Fin n → Fin k → ℝ),
    k ≤ n →
    (∀ i : Fin n, 0 ≤ σ i) →
    (∀ i j : Fin n, i ≤ j → σ j ≤ σ i) →
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (σ i) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((if i = j then σ i else 0) - ∑ r : Fin k, U i r * V j r) ^ 2

/- Reuses the CrowdSharp Frobenius tail factor proof by ChubbyChaCha. -/
private def EckartYoungFrobeniusTailFactorBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (σ : Fin n → ℝ) (U V : Fin n → Fin k → ℝ),
    k ≤ n →
    (∀ i : Fin n, 0 ≤ σ i) →
    (∀ i j : Fin n, i ≤ j → σ j ≤ σ i) →
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    C * (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (σ i) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((if i = j then σ i else 0) - ∑ r : Fin k, U i r * V j r) ^ 2



/-- Orthonormal k-Frame Row Leverage Bounds (0 ≤ p_i ≤ 1 and ∑_i p_i = k) (`lemma-orthonormal-frame-row-leverage-bounds`): For any n × k matrix U with orthonormal columns (Uᵀ U = I_k), row leverage scores p_i = ∑_r U_{i,r}² satisfy 0 ≤ p_i ≤ 1 (Bessel's inequality) and sum to k. -/
def lemma_orthonormal_frame_row_leverage_bounds_spec : Prop :=
  ∀ (n k : ℕ) (U : Fin n → Fin k → ℝ),
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    (∀ i : Fin n, (∑ r : Fin k, (U i r) ^ 2) ≤ 1) ∧
    (∑ i : Fin n, ∑ r : Fin k, (U i r) ^ 2) = (k : ℝ)


private theorem frameEnergy {n k : ℕ} (U : Fin n → Fin k → ℝ) (v : Fin k → ℝ)
    (h : ∀ r s : Fin k,(∑ i,U i r*U i s)=if r=s then 1 else 0) :
    (∑ i,(∑ r,U i r*v r)^2) = ∑ r,(v r)^2 := by
  classical
  let g (i : Fin n) := ∑ r,U i r*v r
  have normal (r : Fin k) : (∑ i,U i r*g i)=v r := by
    calc
      _ = ∑ i,∑ s,(U i r*U i s)*v s := by simp only [g,Finset.mul_sum,mul_assoc]
      _ = ∑ s,∑ i,(U i r*U i s)*v s := Finset.sum_comm
      _ = ∑ s,(if r=s then (1:ℝ) else 0)*v s := by simp only [←Finset.sum_mul,h]
      _ = _ := by simp [ite_mul]
  calc
    _ = ∑ i,∑ r,(U i r*g i)*v r := by
      apply Finset.sum_congr rfl; intro i _
      rw [pow_two]
      change (∑ r,U i r*v r)*g i = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ r,∑ i,(U i r*g i)*v r := Finset.sum_comm
    _ = _ := by simp only [←Finset.sum_mul,normal,pow_two]

private theorem leverage : lemma_orthonormal_frame_row_leverage_bounds_spec := by
  intro n k U h
  constructor
  · intro i
    let l := ∑ r,(U i r)^2
    have same : (∑ r,U i r*U i r) = l := by simp [l,pow_two]
    have he := frameEnergy U (U i) h
    have hle := Finset.single_le_sum (f:=fun t : Fin n => (∑ r,U t r*U i r)^2) (fun t _ => sq_nonneg _) (Finset.mem_univ i)
    rw [same,he] at hle
    change l^2 ≤ l at hle
    change l ≤ 1
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (lt_trans zero_lt_one hc)]
  · rw [Finset.sum_comm]
    simp [pow_two,h]



/-- Sorted Weights Capped-Budget Tail Lower Bound (∑ w_i (1 − p_i) ≥ ∑_{i≥k} w_i) (`lemma-eckart-young-capped-weight-tail`): Allocating a total leverage budget ∑ p_i ≤ k with 0 ≤ p_i ≤ 1 against non-increasing non-negative weights w_i = σ_i² minimizes ∑ w_i (1 − p_i) at p_0 = ··· = p_{k-1} = 1. -/
def lemma_eckart_young_capped_weight_tail_spec : Prop :=
  ∀ (n k : ℕ) (w p : Fin n → ℝ),
    k ≤ n →
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ p i ∧ p i ≤ 1) →
    (∀ i j : Fin n, i ≤ j → w j ≤ w i) →
    (∑ i : Fin n, p i) ≤ (k : ℝ) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), w i) ≤
      ∑ i : Fin n, w i * (1 - p i)


private theorem tail : lemma_eckart_young_capped_weight_tail_spec := by
  intro n k w p hk hp hw hm
  classical
  by_cases hkn : k=n
  · subst k
    have hh : (Finset.univ.filter (fun i : Fin n => n≤i.val))=∅ := by ext i; simp [Nat.not_le_of_lt i.isLt]
    rw [hh,Finset.sum_empty]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2.2))
  let c := w ⟨k,by omega⟩
  have pc : 0≤c := (hp _).1
  let head (i : Fin n) : ℝ := if i.val<k then 1 else 0
  have hs : (∑ i,head i)=(k:ℝ) := by simp only [head,Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right hk]
  have pt (i : Fin n) : (if k≤i.val then w i else 0) ≤ w i*(1-p i)+c*(p i-head i) := by
    by_cases hki : k≤i.val
    · have h1 : w i ≤ c := hw ⟨k,by omega⟩ i hki
      simp only [if_pos hki,head,if_neg (Nat.not_lt.mpr hki),sub_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (hp i).2.1]
    · have h1 : c ≤ w i := hw i ⟨k,by omega⟩ (Nat.le_of_lt (Nat.lt_of_not_ge hki))
      simp only [if_neg hki,head,if_pos (Nat.lt_of_not_ge hki)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hp i).2.2)]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pt i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,hs] at total
  rw [Finset.sum_filter]
  exact total.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos pc (sub_nonpos.mpr hm)])


private theorem columnLower {n k : ℕ} (U : Fin n → Fin k → ℝ) (v : Fin k → ℝ) (s : ℝ) (j : Fin n)
    (h : ∀ r t : Fin k,(∑ i,U i r*U i t)=if r=t then 1 else 0) :
    s^2*(1-∑ r,(U j r)^2) ≤ ∑ i,((if i=j then s else 0) - ∑ r,U i r*v r)^2 := by
  let g (i : Fin n) := ∑ r,U i r*v r
  have he := frameEnergy U v h
  change (∑ i,(g i)^2)=_ at he
  have ex (i : Fin n) : ((if i=j then s else 0) - g i)^2 =
      (if i=j then s^2-2*s*g j else 0)+(g i)^2 := by split_ifs with hi <;> first | subst i; ring | ring
  have kernel : 0 ≤ ∑ r,(v r-s*U j r)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have sums : (∑ r,(v r-s*U j r)^2) =
      (∑ r,(v r)^2) - 2*s*g j + s^2*∑ r,(U j r)^2 := by
    simp only [g,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  change _ ≤ ∑ i,((if i=j then s else 0)-g i)^2
  simp only [ex,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,he]
  linarith only [kernel,sums]

private theorem frobenius_tail : EckartYoungFrobeniusTailFactorBound (1) := by
  intro n k σ U V hk hσ hsort hor
  let p (i : Fin n) := ∑ r,(U i r)^2
  obtain ⟨rows,ht⟩ := leverage n k U hor
  have hp (i : Fin n) : 0 ≤ (σ i)^2 ∧ 0≤p i ∧ p i≤1 := ⟨sq_nonneg _,Finset.sum_nonneg (fun _ _ => sq_nonneg _),rows i⟩
  have base := tail n k (fun i => (σ i)^2) p hk hp (fun i j hij => pow_le_pow_left₀ (hσ j) (hsort i j hij) 2) ht.le
  rw [one_mul,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply base.trans (Finset.sum_le_sum _)
  intro j _
  have hb := columnLower U (V j) (σ j) j hor
  convert hb using 1
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : i=j <;> simp [hi]



theorem target_theorem : target_conjecture := by
  intro n k σ U V hk hσ hs ho
  simpa only [one_mul] using frobenius_tail n k σ U V hk hσ hs ho

#print axioms target_theorem

end SharpBounds
