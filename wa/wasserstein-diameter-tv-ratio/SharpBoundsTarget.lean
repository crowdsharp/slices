import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Wasserstein-1 to Diameter · Total-Variation Upper Bound Constant (`wasserstein-diameter-tv-ratio`):
    Sharp constant C = 1 in W₁(P, Q) ≤ D · ‖P − Q‖_TV. -/
def WassersteinDiameterTvRatioBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (D : ℝ) (d : Fin n → Fin n → ℝ) (P Q : Fin n → ℝ),
    0 ≤ D →
    (∀ i : Fin n, d i i = 0 ∧ 0 ≤ P i ∧ 0 ≤ Q i) →
    (∀ i j : Fin n, 0 ≤ d i j ∧ d i j ≤ D) →
    (∑ i : Fin n, P i = 1) → (∑ j : Fin n, Q j = 1) →
    ∃ π : Fin n → Fin n → ℝ,
      (∀ i j : Fin n, 0 ≤ π i j) ∧
      (∀ i : Fin n, ∑ j : Fin n, π i j = P i) ∧
      (∀ j : Fin n, ∑ i : Fin n, π i j = Q j) ∧
      (∑ i : Fin n, ∑ j : Fin n, π i j * d i j) ≤ C * D * ((1 / 2 : ℝ) * ∑ i : Fin n, |P i - Q i|)

end SharpBounds

namespace SharpBounds
private theorem constructCoupling (n : ℕ) (P Q : Fin n → ℝ)
    (h : ∀ i, 0≤P i ∧ 0≤Q i) (pSum : ∑ i, P i = 1) (qSum : ∑ i, Q i = 1) :
    ∃ π : Fin n → Fin n → ℝ, (∀ i j, 0≤π i j) ∧ (∀ i, ∑ j, π i j = P i) ∧
      (∀ j, ∑ i, π i j = Q j) ∧ 1 - ∑ i, π i i = (1/2:ℝ)*∑ i, |P i-Q i| := by
  classical
  let m i := min (P i) (Q i)
  let l i := P i-m i
  let r i := Q i-m i
  let L := ∑ i, l i
  have hl i : 0≤l i := sub_nonneg.mpr (min_le_left _ _)
  have hr i : 0≤r i := sub_nonneg.mpr (min_le_right _ _)
  have hm i : 0≤m i := le_min (h i).1 (h i).2
  have hL : L = 1-∑ i, m i := by simp [L,l,Finset.sum_sub_distrib,pSum]
  have hR : (∑ i, r i) = L := by simp [hL,r,Finset.sum_sub_distrib,qSum]
  have hL0 : 0≤L := Finset.sum_nonneg fun i _ => hl i
  have cancel {x : ℝ} (hx : 0≤x) (hxl : x≤L) : x*L/L=x := by
    by_cases he : L=0
    · rw [he] at hxl ⊢
      simp [le_antisymm hxl hx]
    · exact mul_div_cancel_right₀ _ he
  have hxl i : l i≤L := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)
  have hxr i : r i≤L := hR ▸ Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
  have hd i : l i*r i=0 := by rcases le_total (P i) (Q i) with he|he <;> simp [l,r,m,min_eq_left,min_eq_right,he]
  let π (i j : Fin n) := (if i=j then m i else 0) + l i*r j/L
  refine ⟨π,?_,?_,?_,?_⟩
  · intro i j
    apply add_nonneg _ (div_nonneg (mul_nonneg (hl i) (hr j)) hL0)
    split_ifs <;> first | exact hm i | exact le_rfl
  · intro i
    simp only [π,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,hR,cancel (hl i) (hxl i)]
    simp [l]
  · intro j
    simp only [π,Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_mul]
    change _+L*r j/L=Q j
    rw [mul_comm L,cancel (hr j) (hxr j)]
    simp [r]
  · have hab i : |P i-Q i|=P i+Q i-2*m i := by
      rcases le_total (P i) (Q i) with he|he
      · rw [abs_of_nonpos (sub_nonpos.mpr he),show m i=P i from min_eq_left he]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr he),show m i=Q i from min_eq_right he]
        ring
    simp only [π,if_true,hd,zero_div,add_zero,hab,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,pSum,qSum]
    ring

theorem target_bound : WassersteinDiameterTvRatioBound (1) := by
  intro n D d P Q hD h0 hd hp hq
  obtain ⟨π,hπ,hP,hQ,hdiag⟩ := constructCoupling n P Q (fun i => (h0 i).2) hp hq
  refine ⟨π,hπ,hP,hQ,?_⟩
  have he i j : π i j*d i j ≤ π i j*D - (if i=j then π i i*D else 0) := by
    split_ifs with eq
    · subst j; simp [(h0 i).1]
    · simpa only [sub_zero] using mul_le_mul_of_nonneg_left (hd i j).2 (hπ i j)
  calc
    _ ≤ ∑ i, ∑ j, (π i j*D - (if i=j then π i i*D else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = D*(1-∑ i, π i i) := by
      simp [Finset.sum_sub_distrib,←Finset.sum_mul,hP,hp]
      ring
    _ = _ := by rw [hdiag,one_mul]
end SharpBounds

#print axioms SharpBounds.target_bound
