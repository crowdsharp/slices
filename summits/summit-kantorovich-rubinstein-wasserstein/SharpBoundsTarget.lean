/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-kantorovich-rubinstein-wasserstein`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-kantorovich-rubinstein-wasserstein/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Kantorovich–Rubinstein Wasserstein-1 Duality & Metric Total-Variation Coupling (`summit-kantorovich-rubinstein-wasserstein`):
    Decomposed into Lipschitz weak transport duality + shared-mass TV coupling: sup_{Lip≤1} E_P[f]−E_Q[f] ≤ W₁(P, Q) ≤ diam(X)·‖P − Q‖_TV.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-kantorovich-rubinstein-wasserstein/`. -/
def target_conjecture : Prop :=
  (∀ (n : ℕ) (d : Fin n → Fin n → ℝ) (P Q f : Fin n → ℝ) (π : Fin n → Fin n → ℝ),
    (∀ i j : Fin n, 0 ≤ π i j ∧ |f i - f j| ≤ d i j) →
    (∀ i : Fin n, ∑ j : Fin n, π i j = P i) →
    (∀ j : Fin n, ∑ i : Fin n, π i j = Q j) →
    (∑ i : Fin n, f i * (P i - Q i)) ≤ ∑ i : Fin n, ∑ j : Fin n, π i j * d i j) ∧
  (∀ (n : ℕ) (D : ℝ) (d : Fin n → Fin n → ℝ) (P Q : Fin n → ℝ),
    0 ≤ D →
    (∀ i : Fin n, d i i = 0 ∧ 0 ≤ P i ∧ 0 ≤ Q i) →
    (∀ i j : Fin n, 0 ≤ d i j ∧ d i j ≤ D) →
    (∑ i : Fin n, P i = 1) → (∑ j : Fin n, Q j = 1) →
    ∃ π : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, 0 ≤ π i j) ∧
      (∀ i : Fin n, ∑ j : Fin n, π i j = P i) ∧
      (∀ j : Fin n, ∑ i : Fin n, π i j = Q j) ∧
      (∑ i : Fin n, ∑ j : Fin n, π i j * d i j) ≤ D * ((1 / 2 : ℝ) * ∑ i : Fin n, |P i - Q i|))

theorem target_theorem : target_conjecture := by
  constructor
  · intro n d P Q f π hπ hP hQ
    have he : (∑ i, f i*(P i-Q i)) = ∑ i, ∑ j, π i j*(f i-f j) := by
      have h1 (i : Fin n) : (∑ j, π i j*f i)=f i*P i := by
        rw [← Finset.sum_mul,hP,mul_comm]
      have h2 (j : Fin n) : (∑ i, π i j*f j)=f j*Q j := by
        rw [← Finset.sum_mul,hQ,mul_comm]
      simp only [mul_sub,Finset.sum_sub_distrib,h1]
      congr 1
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl (fun j _ => h2 j)).symm
    rw [he]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hπ i j).2) (hπ i j).1
  · intro n D d P Q hD hdiag hd hP hQ
    classical
    let m := fun i => min (P i) (Q i)
    let a := fun i => P i-m i
    let b := fun i => Q i-m i
    let δ := 1-∑ i, m i
    have hm (i : Fin n) : 0 ≤ m i := le_min (hdiag i).2.1 (hdiag i).2.2
    have ha (i : Fin n) : 0 ≤ a i := sub_nonneg.mpr (min_le_left _ _)
    have hb (i : Fin n) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
    have hAs : (∑ i, a i) = δ := by simp [a,δ,Finset.sum_sub_distrib,hP]
    have hBs : (∑ i, b i) = δ := by simp [b,δ,Finset.sum_sub_distrib,hQ]
    have hδ : 0 ≤ δ := hAs ▸ (Finset.sum_nonneg fun i _ => ha i)
    let π := fun i j => (if i=j then m i else 0) + (a i*b j)/δ
    have hra (i : Fin n) : (∑ j, (a i*b j)/δ) = a i := by
      rw [← Finset.sum_div, ← Finset.mul_sum, hBs]
      by_cases h : δ=0
      · have ht : (∑ i, a i)=0 := hAs.trans h
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp ht i (Finset.mem_univ _)
        simp [h,hi]
      · exact mul_div_cancel_right₀ _ h
    have hrb (j : Fin n) : (∑ i, (a i*b j)/δ) = b j := by
      rw [← Finset.sum_div, ← Finset.sum_mul, hAs,mul_comm δ]
      by_cases h : δ=0
      · have ht : (∑ i, b i)=0 := hBs.trans h
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).mp ht j (Finset.mem_univ _)
        simp [h,hi]
      · exact mul_div_cancel_right₀ _ h
    refine ⟨π,fun i j => add_nonneg (by split_ifs <;> simp [hm])
      (div_nonneg (mul_nonneg (ha i) (hb j)) hδ),?_,?_,?_⟩
    · intro i
      simp only [π,Finset.sum_add_distrib,hra,Finset.sum_ite_eq, Finset.mem_univ, ite_true,a]
      ring
    · intro j
      have h (i : Fin n) : (if i=j then m i else 0)=(if i=j then m j else 0) := by
        by_cases he : i=j <;> simp [he]
      simp only [π,Finset.sum_add_distrib,hrb,h,Finset.sum_ite_eq',Finset.mem_univ,ite_true,b]
      ring
    · have hcost (i j : Fin n) : π i j*d i j = (a i*b j)/δ*d i j := by
        unfold π
        by_cases h : i=j
        · subst j
          simp [(hdiag i).1]
        · simp [h]
      have hTv : δ = (1/2:ℝ)*∑ i, |P i-Q i| := by
        have h (i : Fin n) : |P i-Q i|=a i+b i := by
          by_cases he : P i≤Q i
          · simp only [abs_of_nonpos (sub_nonpos.mpr he),a,b,m,min_eq_left he]
            ring
          · have hf := (lt_of_not_ge he).le
            simp only [abs_of_nonneg (sub_nonneg.mpr hf),a,b,m,min_eq_right hf]
            ring
        simp only [h,Finset.sum_add_distrib,hAs,hBs]
        ring
      calc
        _ ≤ ∑ i, ∑ j, (a i*b j)/δ*D := by
          simp only [hcost]
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hd i j).2 (div_nonneg (mul_nonneg (ha i) (hb j)) hδ)
        _ = _ := by
          simp only [← Finset.sum_mul,hra,hAs]
          rw [hTv,mul_comm]

#print axioms target_theorem

end SharpBounds
