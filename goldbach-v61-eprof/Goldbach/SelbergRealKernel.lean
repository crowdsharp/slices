import Goldbach.ArithmeticWeightDecay

/-! Real-valued generalization of the finite kernel cancellation proofs in
TwinJacobsthal Pass69. No two-root or strict-cutoff specialization is assumed. -/
noncomputable section
namespace Goldbach
namespace SelbergKernel
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- The union kernel separates into the fixed divisor and local reciprocal factors. -/
theorem selbergKernel_factor (d e : Finset ι) (a g : ι → ℝ)
    (hag : ∀ p ∈ d, a p*g p=1) :
    (∏ p ∈ d, a p)*(∏ p ∈ d ∪ e, g p)=
      (∏ p ∈ e, g p)*∏ p ∈ d, (if p ∈ e then a p else 1) := by
  induction d using Finset.induction_on with
  | empty => simp
  | @insert p d hp ih =>
    have hd : ∀ q ∈ d, a q*g q=1 := fun q hq => hag q (Finset.mem_insert_of_mem hq)
    have hpg := hag p (Finset.mem_insert_self p d)
    by_cases he : p ∈ e
    · have hu : insert p d ∪ e=d ∪ e := by ext q; simp; aesop
      rw [Finset.prod_insert hp, hu, Finset.prod_insert hp, if_pos he]
      rw [mul_assoc, ih hd]
      ring
    · have hu : p ∉ d ∪ e := by simp [hp, he]
      rw [Finset.insert_union, Finset.prod_insert hp, Finset.prod_insert hu,
        Finset.prod_insert hp, if_neg he, one_mul]
      calc
        _ = (a p*g p)*((∏ q ∈ d, a q)*(∏ q ∈ d ∪ e, g q)) := by ring
        _ = _ := by rw [hpg, one_mul, ih hd]

/-- Summing the signed reciprocal kernel is a product of local differences. -/
theorem selbergKernel_signed_sum (m e : Finset ι) (a g : ι → ℝ)
    (hag : ∀ p ∈ m, a p*g p=1) :
    (∑ d ∈ m.powerset, (-1:ℝ)^d.card*(∏ p ∈ d, a p)*(∏ p ∈ d ∪ e, g p))=
      (∏ p ∈ e, g p)*∏ p ∈ m, (1-(if p ∈ e then a p else 1)) := by
  rw [Finset.prod_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h := selbergKernel_factor d e a g (fun p hp => hag p ((Finset.mem_powerset.mp hd) hp))
  simp only [Finset.prod_const_one, mul_one]
  rw [mul_assoc, h]
  ring

/-- The local Selberg masses turn this kernel into the subset Möbius sign. -/
theorem selbergKernel_mass_cancel (m e : Finset ι) (a w : ι → ℝ)
    (haw : ∀ p ∈ m, w p*(1-a p)= -1) :
    (∏ p ∈ m, w p)*(∏ p ∈ m, (1-(if p ∈ e then a p else 1)))=
      if m ⊆ e then (-1:ℝ)^m.card else 0 := by
  by_cases hme : m ⊆ e
  · rw [if_pos hme, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ _p ∈ m, (-1:ℝ) := Finset.prod_congr rfl (fun p hp => by rw [if_pos (hme hp)]; exact haw p hp)
      _ = _ := Finset.prod_const _
  · rw [if_neg hme]
    obtain ⟨p, hp, he⟩ := Finset.not_subset.mp hme
    have hz : (∏ p ∈ m, (1-(if p ∈ e then a p else 1)))=0 := by
      apply Finset.prod_eq_zero hp
      simp [he]
    rw [hz, mul_zero]

/-- Alternating signs over all subsets vanish unless the ambient set is empty. -/
theorem selbergSubset_sign_sum (e : Finset ι) :
    (∑ m ∈ e.powerset, (-1:ℝ)^m.card)=if e=∅ then 1 else 0 := by
  have h := Finset.prod_one_add (f:=fun _ : ι => (-1:ℝ)) e
  simp only [Finset.prod_const] at h
  rw [← h]
  by_cases he : e=∅
  · simp [he]
  · simp [he, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)]

theorem downward_filter (D : Finset (Finset ι)) (hD : DownwardClosed D)
    {e : Finset ι} (he : e ∈ D) : D.filter (fun m => m ⊆ e) = e.powerset := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨hD e he m h, h⟩⟩

/-- A downward-closed divisor family contains every subset needed by cancellation. -/
theorem selbergDownward_sign_sum (D : Finset (Finset ι)) (hD : DownwardClosed D)
    {e : Finset ι} (he : e ∈ D) :
    (∑ m ∈ D, if m ⊆ e then (-1:ℝ)^m.card else 0)=if e=∅ then 1 else 0 := by
  rw [← Finset.sum_filter, downward_filter D hD he, selbergSubset_sign_sum]

/-- Exchanging a containing-support mass with any test function. -/
theorem cofactor_kernel_exchange (D : Finset (Finset ι))
    (hD : DownwardClosed D) (w F : Finset ι → ℝ) :
    (∑ d ∈ D, F d*(∑ m ∈ D, if d ⊆ m then w m else 0)) =
      ∑ m ∈ D, w m*(∑ d ∈ m.powerset, F d) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  calc
    _ = w m*(∑ d ∈ D.filter (fun d => d ⊆ m), F d) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ = _ := by rw [downward_filter D hD hm, Finset.mul_sum]

end SelbergKernel
end Goldbach
