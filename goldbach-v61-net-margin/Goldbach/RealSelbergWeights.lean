import Goldbach.SelbergCofactorBound

/-! Real-level Selberg supports and the individual weight modulus bound. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def realSieveSupport (P : Finset ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun d => (primeProduct d : ℝ) ≤ W)

theorem mem_realSieveSupport {P d : Finset ℕ} {W : ℝ} :
    d ∈ realSieveSupport P W ↔ d ⊆ P ∧ (primeProduct d : ℝ) ≤ W := by
  simp [realSieveSupport]

theorem realSieveSupport_nat (P : Finset ℕ) (W : ℕ) :
    realSieveSupport P W = sieveSupport P W := by
  ext d
  simp only [realSieveSupport, sieveSupport, Finset.mem_filter, primeProduct, Nat.cast_le]

theorem realSieveSupport_floor (P : Finset ℕ) {W : ℝ} (hW : 0 ≤ W) :
    realSieveSupport P W = sieveSupport P ⌊W⌋₊ := by
  ext d
  simp only [realSieveSupport, sieveSupport, Finset.mem_filter, primeProduct,
    Nat.le_floor_iff hW]

theorem realSieveSupport_downward {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) (W : ℝ) :
    DownwardClosed (realSieveSupport P W) := by
  intro m hm d hdm
  obtain ⟨hmP,hmW⟩ := mem_realSieveSupport.mp hm
  apply mem_realSieveSupport.mpr
  refine ⟨hdm.trans hmP, le_trans ?_ hmW⟩
  exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le' hdm
    (fun p hp _ => hP p (hmP hp))

theorem empty_mem_realSieveSupport (P : Finset ℕ) {W : ℝ} (hW : 1 ≤ W) :
    ∅ ∈ realSieveSupport P W := by
  simp [mem_realSieveSupport, primeProduct, hW]

theorem real_selbergJ_eq_divisorSum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) (W : ℝ) :
    selbergJ (realSieveSupport P W) h = divisorSum P h W := by
  rw [← supportSum_eq_divisorSum hP]
  unfold selbergJ realSieveSupport LogDP.supportSum
  rw [Finset.sum_filter]
  simp only [primeProduct, Nat.cast_prod]

theorem real_cofactor_sum {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, 0 < p) (h : ℕ → ℝ) (W : ℝ) :
    (∑ m ∈ realSieveSupport P W, if d ⊆ m then ∏ p ∈ m \ d, h p else 0) =
      LogDP.supportSum (P \ d) h (W/(primeProduct d : ℝ)) := by
  have hr : (∑ m ∈ realSieveSupport P W, if d ⊆ m then ∏ p ∈ m \ d, h p else 0) =
      LogDP.containingMass P d (fun m =>
        if (∏ p ∈ m, (p : ℝ)) ≤ W then ∏ p ∈ m \ d, h p else 0) := by
    unfold realSieveSupport LogDP.containingMass
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [primeProduct, Nat.cast_prod]
    by_cases hs : d ⊆ m <;> by_cases hc : (∏ p ∈ m, (p : ℝ)) ≤ W <;> simp [hs,hc]
  rw [hr, LogDP.containingMass_reindex hd]
  unfold LogDP.supportSum
  simp only [primeProduct, Nat.cast_prod]
  apply Finset.sum_congr rfl
  intro e he
  have heD : Disjoint d e := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp he)).2.symm
  rw [Finset.union_sdiff_cancel_left heD, Finset.prod_union heD]
  have hpos : (0 : ℝ) < ∏ p ∈ d, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast hP p (hd hp))
  have hc : (∏ p ∈ d, (p : ℝ))*(∏ p ∈ e, (p : ℝ)) ≤ W ↔
      (∏ p ∈ e, (p : ℝ)) ≤ W/(∏ p ∈ d, (p : ℝ)) := by
    rw [le_div_iff₀ hpos, mul_comm]
  simp only [hc]

theorem real_selbergAbsWeight_eq_cofactor {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (h v : ℕ → ℝ) (W : ℝ) :
    selbergAbsWeight (realSieveSupport P W) h v d =
      (∏ p ∈ d, v p)*divisorSum (P \ d) h (W/(primeProduct d : ℝ)) /
        divisorSum P h W := by
  rw [selbergAbsWeight, real_cofactor_sum hd (fun p hp => (hP p hp).pos),
    supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1),
    real_selbergJ_eq_divisorSum hP]

theorem real_goldbachJ_pos (M : ℕ) (P : Finset ℕ) {W : ℝ} (hW : 1 ≤ W) :
    0 < selbergJ (realSieveSupport P W) (goldbachH M) :=
  selbergJ_pos _ _ (empty_mem_realSieveSupport P hW) (goldbachH_nonneg M)

theorem goldbach_divisorJ_pos (M : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {W : ℝ} (hW : 1 ≤ W) : 0 < divisorSum P (goldbachH M) W := by
  rw [← real_selbergJ_eq_divisorSum hP]
  exact real_goldbachJ_pos M P hW

theorem real_goldbach_absWeight_le_one (M : ℕ) {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    selbergAbsWeight (realSieveSupport P W) (goldbachH M) (goldbachV M) d ≤ 1 := by
  rw [real_selbergAbsWeight_eq_cofactor hd (fun p hp => (hP p hp).1)]
  apply (div_le_one (goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW)).mpr
  exact goldbach_cofactor_lower M hd hP (by linarith)

theorem real_goldbach_signedWeight_abs_le_one (M : ℕ) {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    |selbergSignedWeight (realSieveSupport P W) (goldbachH M) (goldbachV M) d| ≤ 1 := by
  rw [abs_selbergSignedWeight _ _ _ (goldbachH_nonneg M) (goldbachV_nonneg M)]
  exact real_goldbach_absWeight_le_one M hd hP hW

theorem goldbach_signedWeight_abs_le_one (M : ℕ) {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℕ} (hW : 1 ≤ W) :
    |selbergSignedWeight (sieveSupport P W) (goldbachH M) (goldbachV M) d| ≤ 1 := by
  rw [← realSieveSupport_nat]
  exact real_goldbach_signedWeight_abs_le_one M hd hP (by exact_mod_cast hW)

end ArithmeticSupports
end Goldbach
