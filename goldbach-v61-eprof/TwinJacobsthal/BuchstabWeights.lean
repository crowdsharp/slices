import TwinJacobsthal.SieveMonotonicity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Finite divisor sums, Selberg square leaves, and the one-prime Buchstab
transition. Subsets represent squarefree divisors by their prime indices. -/
namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

def sieveTheta (lam : Finset ι → ℚ) (U : Finset ι) : ℚ :=
  ∑ D ∈ U.powerset, lam D

def SieveLower (Q : Finset ι) (lam : Finset ι → ℚ) : Prop :=
  lam ∅ = 1 ∧ ∀ U ⊆ Q, U.Nonempty → sieveTheta lam U ≤ 0

def SieveUpper (Q : Finset ι) (lam : Finset ι → ℚ) : Prop :=
  lam ∅ = 1 ∧ ∀ U ⊆ Q, U.Nonempty → 0 ≤ sieveTheta lam U

omit [DecidableEq ι] in
@[simp]
theorem sieveTheta_empty (lam : Finset ι → ℚ) :
    sieveTheta lam ∅ = lam ∅ := by simp [sieveTheta]

/-- Collect the coefficients of the square according to the union (lcm). -/
def selbergSquare (Q : Finset ι) (rho : Finset ι → ℚ) (W : Finset ι) : ℚ :=
  ∑ D ∈ Q.powerset, ∑ E ∈ Q.powerset,
    if D ∪ E = W then rho D * rho E else 0

theorem selbergSquare_theta (Q U : Finset ι) (hU : U ⊆ Q)
    (rho : Finset ι → ℚ) :
    sieveTheta (selbergSquare Q rho) U = (sieveTheta rho U)^2 := by
  unfold sieveTheta selbergSquare
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := U.powerset)]
  simp only [Finset.sum_ite_eq, Finset.mem_powerset]
  have hf : ∀ D ∈ Q.powerset, ∀ E ∈ Q.powerset,
      (if D ∪ E ⊆ U then rho D * rho E else 0) =
        (if D ⊆ U then rho D else 0) * (if E ⊆ U then rho E else 0) := by
    intro D _ E _
    by_cases hd : D ⊆ U <;> by_cases he : E ⊆ U <;> simp [Finset.union_subset_iff, hd, he]
  simp_rw [Finset.sum_congr rfl (fun D hD => Finset.sum_congr rfl (hf D hD))]
  rw [← Finset.sum_mul_sum, ← pow_two]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.trans hU, h⟩⟩

theorem selbergSquare_upper (Q : Finset ι) (rho : Finset ι → ℚ)
    (hzero : rho ∅ = 1) : SieveUpper Q (selbergSquare Q rho) := by
  constructor
  · have h := selbergSquare_theta Q ∅ (Finset.empty_subset Q) rho
    simpa [hzero] using h
  · intro U hU _
    rw [selbergSquare_theta Q U hU]
    exact sq_nonneg _

/-- Add a new largest prime. The branch containing it subtracts the
opposite-sign subsieve on the preceding primes. -/
def buchstabStep (p : ι) (anchor sub : Finset ι → ℚ) (U : Finset ι) : ℚ :=
  if p ∈ U then -sub (U.erase p) else anchor U

theorem buchstabStep_theta_absent (p : ι) (anchor sub : Finset ι → ℚ)
    (U : Finset ι) (hp : p ∉ U) :
    sieveTheta (buchstabStep p anchor sub) U = sieveTheta anchor U := by
  apply Finset.sum_congr rfl
  intro D hD
  simp [buchstabStep, show p ∉ D from fun hd => hp (Finset.mem_powerset.mp hD hd)]

theorem buchstabStep_theta_insert (p : ι) (anchor sub : Finset ι → ℚ)
    (U : Finset ι) (hp : p ∉ U) :
    sieveTheta (buchstabStep p anchor sub) (insert p U) =
      sieveTheta anchor U - sieveTheta sub U := by
  unfold sieveTheta
  rw [Finset.sum_powerset_insert hp]
  have hD : ∀ D ∈ U.powerset, p ∉ D := fun D hd h => hp (Finset.mem_powerset.mp hd h)
  simp only [buchstabStep, Finset.mem_insert_self, if_true,
    Finset.erase_insert, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl
    intro D hd
    simp [hD D hd]
  · congr 1
    apply Finset.sum_congr rfl
    intro D hd
    simp [hD D hd]

theorem buchstabStep_lower (Q : Finset ι) (p : ι) (_hp : p ∉ Q)
    (anchor sub : Finset ι → ℚ) (ha : SieveLower Q anchor)
    (hs : SieveUpper Q sub) : SieveLower (insert p Q) (buchstabStep p anchor sub) := by
  refine ⟨by simpa [buchstabStep] using ha.1, ?_⟩
  intro U hU hne
  by_cases hpu : p ∈ U
  · have he : U.erase p ⊆ Q := by
      intro x hx
      exact (Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx)
    rw [← Finset.insert_erase hpu, buchstabStep_theta_insert _ _ _ _ (Finset.not_mem_erase _ _)]
    by_cases h : (U.erase p).Nonempty
    · linarith [ha.2 _ he h, hs.2 _ he h]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [ha.1, hs.1]
  · rw [buchstabStep_theta_absent _ _ _ _ hpu]
    exact ha.2 U (fun x hx => (Finset.mem_insert.mp (hU hx)).resolve_left
      (fun h => hpu (h ▸ hx))) hne

theorem buchstabStep_upper (Q : Finset ι) (p : ι) (_hp : p ∉ Q)
    (anchor sub : Finset ι → ℚ) (ha : SieveUpper Q anchor)
    (hs : SieveLower Q sub) : SieveUpper (insert p Q) (buchstabStep p anchor sub) := by
  refine ⟨by simpa [buchstabStep] using ha.1, ?_⟩
  intro U hU hne
  by_cases hpu : p ∈ U
  · have he : U.erase p ⊆ Q := by
      intro x hx
      exact (Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx)
    rw [← Finset.insert_erase hpu, buchstabStep_theta_insert _ _ _ _ (Finset.not_mem_erase _ _)]
    by_cases h : (U.erase p).Nonempty
    · linarith [ha.2 _ he h, hs.2 _ he h]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [ha.1, hs.1]
  · rw [buchstabStep_theta_absent _ _ _ _ hpu]
    exact ha.2 U (fun x hx => (Finset.mem_insert.mp (hU hx)).resolve_left
      (fun h => hpu (h ▸ hx))) hne

/-- Finite Buchstab constructions: true means upper, false means lower.
The empty support is exact in both directions; upper leaves may be any
normalized Selberg square. Larger anchor transitions are iterated steps. -/
inductive BuchstabWeight : Bool → Finset ι → (Finset ι → ℚ) → Prop
  | empty (upper : Bool) : BuchstabWeight upper ∅ (fun _ => 1)
  | square (Q : Finset ι) (rho : Finset ι → ℚ) (h : rho ∅ = 1) :
      BuchstabWeight true Q (selbergSquare Q rho)
  | lowerStep (Q : Finset ι) (p : ι) (hp : p ∉ Q)
      (a b : Finset ι → ℚ) (ha : BuchstabWeight false Q a)
      (hb : BuchstabWeight true Q b) :
      BuchstabWeight false (insert p Q) (buchstabStep p a b)
  | upperStep (Q : Finset ι) (p : ι) (hp : p ∉ Q)
      (a b : Finset ι → ℚ) (ha : BuchstabWeight true Q a)
      (hb : BuchstabWeight false Q b) :
      BuchstabWeight true (insert p Q) (buchstabStep p a b)

theorem BuchstabWeight.sign {upper : Bool} {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : BuchstabWeight upper Q lam) :
    if upper then SieveUpper Q lam else SieveLower Q lam := by
  induction h with
  | empty b =>
    have hn : ∀ U ⊆ (∅ : Finset ι), ¬U.Nonempty := by
      intro U hU
      simp [Finset.subset_empty.mp hU]
    cases b <;> exact ⟨rfl, fun U hU hne => False.elim (hn U hU hne)⟩
  | square Q rho hz => exact selbergSquare_upper Q rho hz
  | lowerStep Q p hp a b _ _ ia ib => exact buchstabStep_lower Q p hp a b ia ib
  | upperStep Q p hp a b _ _ ia ib => exact buchstabStep_upper Q p hp a b ia ib

theorem BuchstabWeight.lower {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : BuchstabWeight false Q lam) : SieveLower Q lam := h.sign

theorem BuchstabWeight.upper {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : BuchstabWeight true Q lam) : SieveUpper Q lam := h.sign

end TwinJacobsthal
