import TwinJacobsthal.Pass125SelbergEnclosures

/-! Monotonicity and strict endpoint behavior of the actual finite Selberg sums. -/
namespace TwinJacobsthal.Pass129
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000

theorem divisorFamily_mono (Q : Finset ℕ) : Monotone (selbergDivisorFamily Q) := by
  intro x y hxy d hd
  obtain ⟨hd,hx⟩ := mem_selbergDivisorFamily.mp hd
  exact mem_selbergDivisorFamily.mpr ⟨hd,hx.trans_le hxy⟩

theorem G2_mono {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p) : Monotone (selbergG2 Q) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg (divisorFamily_mono Q hxy)
    (fun d hd _ => (selbergPrimeMass_pos hQ (mem_selbergDivisorFamily.mp hd).1).le)

theorem Q6_mono {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p) : Monotone (selbergQ6 Q) := by
  intro x y hxy
  rw [selbergQ6_eq_prime_product_sum,selbergQ6_eq_prime_product_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (divisorFamily_mono Q hxy)
  intro d hd _
  apply Finset.prod_nonneg
  intro p hp
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast hQ p ((mem_selbergDivisorFamily.mp hd).1 hp)
  apply div_nonneg <;> linarith

theorem reciprocal_G2_antitone {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : 1 / selbergG2 Q y ≤ 1 / selbergG2 Q x :=
  one_div_le_one_div_of_le (selbergG2_pos hQ hx) (G2_mono hQ hxy)

theorem divisorFamily_below_one {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x : ℝ} (hx : x ≤ 1) : selbergDivisorFamily Q x = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨hd,hx'⟩ := mem_selbergDivisorFamily.mp hd
  have hprod : 1 ≤ ∏ p ∈ d, p := Nat.succ_le_of_lt
    (Finset.prod_pos (fun p hp => by have := hQ p (hd hp); omega))
  have hr : (1 : ℝ) ≤ (∏ p ∈ d, p : ℕ) := by exact_mod_cast hprod
  linarith

theorem sums_below_one {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {x : ℝ} (hx : x ≤ 1) : selbergG2 Q x = 0 ∧ selbergQ6 Q x = 0 := by
  simp [selbergG2, selbergQ6, selbergMass, selbergMajorant, divisorFamily_below_one hQ hx]

theorem divisorFamily_before_first {Q : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ p ∈ Q, m ≤ p) {x : ℝ} (hx : 1 < x) (hxm : x ≤ m) :
    selbergDivisorFamily Q x = {∅} := by
  ext d
  simp only [Finset.mem_singleton]
  constructor
  · intro hd
    obtain ⟨hdQ,hcut⟩ := mem_selbergDivisorFamily.mp hd
    by_contra hne
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < ∏ q ∈ d, q := Finset.prod_pos (fun q hq => by
      have := hQ q (hdQ hq); omega)
    have hdiv : p ∣ ∏ q ∈ d, q := Finset.dvd_prod_of_mem (fun q => q) hp
    have hle : m ≤ ∏ q ∈ d, q := (hQ p (hdQ hp)).trans (Nat.le_of_dvd hpos hdiv)
    have hr : (m : ℝ) ≤ (∏ q ∈ d, q : ℕ) := by exact_mod_cast hle
    linarith
  · rintro rfl
    exact selbergDivisorFamily_empty hx

theorem sums_before_first {Q : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ p ∈ Q, m ≤ p) {x : ℝ} (hx : 1 < x) (hxm : x ≤ m) :
    selbergG2 Q x = 1 ∧ selbergQ6 Q x = 1 := by
  simp [selbergG2,selbergQ6,selbergMass,selbergMajorant,
    divisorFamily_before_first hm hQ hx hxm,selbergPrimeMass]

theorem sums_empty_support {x : ℝ} (hx : 1 < x) :
    selbergG2 ∅ x = 1 ∧ selbergQ6 ∅ x = 1 := by
  have hf : selbergDivisorFamily ∅ x = {∅} := by
    simp only [selbergDivisorFamily,Finset.powerset_empty,Finset.filter_singleton,
      Finset.prod_empty,Nat.cast_one,if_pos hx]
  simp [selbergG2,selbergQ6,selbergMass,selbergMajorant,hf,selbergPrimeMass]

end
end TwinJacobsthal.Pass129
