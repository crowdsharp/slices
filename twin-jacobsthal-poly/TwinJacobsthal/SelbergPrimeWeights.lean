import TwinJacobsthal.SelbergWeightCancellation
import TwinJacobsthal.ContourPrimeSupport

namespace TwinJacobsthal
open scoped BigOperators
noncomputable section

/-- Strict squarefree divisor cutoff, represented by subsets of the prime support. -/
def selbergDivisorFamily (Q : Finset ℕ) (x : ℝ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun d => ((∏ p ∈ d, p : ℕ):ℝ)<x)

def selbergPrimeMass (m : Finset ℕ) : ℚ := ∏ p ∈ m, 2/((p:ℚ)-2)

def selbergG2 (Q : Finset ℕ) (x : ℝ) : ℚ :=
  selbergMass (selbergDivisorFamily Q x) selbergPrimeMass

def selbergQ6 (Q : Finset ℕ) (x : ℝ) : ℚ :=
  selbergMajorant (selbergDivisorFamily Q x) selbergPrimeMass (fun p => (p:ℚ))

def selbergPrimeWeight (Q : Finset ℕ) (x : ℝ) (d : Finset ℕ) : ℚ :=
  selbergCofactorWeight (selbergDivisorFamily Q x) selbergPrimeMass (fun p => (p:ℚ)) d

theorem mem_selbergDivisorFamily {Q d : Finset ℕ} {x : ℝ} :
    d ∈ selbergDivisorFamily Q x ↔ d ⊆ Q ∧ ((∏ p ∈ d, p : ℕ):ℝ)<x := by
  simp [selbergDivisorFamily]

theorem selbergDivisorFamily_subset (Q : Finset ℕ) (x : ℝ) :
    selbergDivisorFamily Q x ⊆ Q.powerset := Finset.filter_subset _ _

theorem selbergDivisorFamily_empty {Q : Finset ℕ} {x : ℝ} (hx : 1<x) :
    ∅ ∈ selbergDivisorFamily Q x := by simp [selbergDivisorFamily, hx]

theorem selbergDivisorFamily_downward {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p) (x : ℝ) :
    SelbergDownward (selbergDivisorFamily Q x) := by
  intro m hm d hdm
  have hm' := mem_selbergDivisorFamily.mp hm
  have hmpos : 0<∏ p ∈ m, p := Finset.prod_pos (fun p hp => by have := hQ p (hm'.1 hp); omega)
  have hle : (∏ p ∈ d, p)≤∏ p ∈ m, p :=
    Nat.le_of_dvd hmpos (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hdm)
  exact mem_selbergDivisorFamily.mpr ⟨hdm.trans hm'.1,
    lt_of_le_of_lt (by exact_mod_cast hle) hm'.2⟩

theorem selbergPrimeMass_pos {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {m : Finset ℕ} (hm : m ⊆ Q) : 0<selbergPrimeMass m := by
  apply Finset.prod_pos
  intro p hp
  have h : (5:ℚ)≤p := by exact_mod_cast hQ p (hm hp)
  exact div_pos (by norm_num) (by linarith)

theorem selbergPrimeMass_empty : selbergPrimeMass ∅=1 := by simp [selbergPrimeMass]

theorem selbergG2_one_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) : 1≤selbergG2 Q x := by
  have h := Finset.single_le_sum
    (s:=selbergDivisorFamily Q x) (f:=selbergPrimeMass)
    (fun m hm => (selbergPrimeMass_pos hQ (mem_selbergDivisorFamily.mp hm).1).le)
    (selbergDivisorFamily_empty (Q:=Q) hx)
  simpa only [selbergPrimeMass_empty, selbergG2, selbergMass] using h

theorem selbergG2_pos {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) : 0<selbergG2 Q x := lt_of_lt_of_le zero_lt_one (selbergG2_one_le hQ hx)

/-- The numerator has exactly the local factors in the manuscript's Q6 sum. -/
theorem selbergQ6_eq_prime_product_sum (Q : Finset ℕ) (x : ℝ) :
    selbergQ6 Q x=∑ m ∈ selbergDivisorFamily Q x, ∏ p ∈ m, 2*((p:ℚ)+1)/((p:ℚ)-2) := by
  unfold selbergQ6 selbergMajorant selbergPrimeMass
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  ring

theorem selbergPrimeWeight_empty {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) : selbergPrimeWeight Q x ∅=1 :=
  selbergCofactorWeight_empty _ _ _ (selbergDivisorFamily_empty hx) (selbergG2_pos hQ hx).ne'

theorem selbergPrimeWeight_zero {Q d : Finset ℕ} {x : ℝ}
    (hd : d ∉ selbergDivisorFamily Q x) : selbergPrimeWeight Q x d=0 :=
  selbergCofactorWeight_of_not_mem _ _ _ hd

theorem selbergPrimeWeight_norm {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) :
    (∑ d ∈ selbergDivisorFamily Q x, |selbergPrimeWeight Q x d| * (2:ℚ)^d.card)=
      selbergQ6 Q x/selbergG2 Q x := by
  apply selbergCofactorWeight_norm _ (selbergDivisorFamily_downward hQ x)
  · intro m hm
    exact (selbergPrimeMass_pos hQ (mem_selbergDivisorFamily.mp hm).1).le
  · intro p; exact Nat.cast_nonneg p
  · exact selbergG2_pos hQ hx

/-- The double-sum weight-decay inequality, with no numerical envelope assumed. -/
theorem selbergPrimeWeight_decay {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) :
    (∑ d ∈ selbergDivisorFamily Q x, ∑ e ∈ selbergDivisorFamily Q x,
      |selbergPrimeWeight Q x d*selbergPrimeWeight Q x e| * (2:ℚ)^(d ∪ e).card)≤
      (selbergQ6 Q x/selbergG2 Q x)^2 := by
  have h := selbergDoubleRemainder_le_norm_square (selbergDivisorFamily Q x) (selbergPrimeWeight Q x)
  rw [selbergPrimeWeight_norm hQ hx] at h
  exact h

theorem selbergPrimeWeight_upper {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) : SieveUpper Q (selbergSquare Q (selbergPrimeWeight Q x)) :=
  selbergSquare_upper Q _ (selbergPrimeWeight_empty hQ hx)

/-- The manuscript's support [5,z) automatically meets the positivity hypotheses. -/
theorem contourSelbergWeight_decay (z : ℝ) {x : ℝ} (hx : 1<x) :
    (∑ d ∈ selbergDivisorFamily (contourPrimeSupport z) x,
      ∑ e ∈ selbergDivisorFamily (contourPrimeSupport z) x,
      |selbergPrimeWeight (contourPrimeSupport z) x d*selbergPrimeWeight (contourPrimeSupport z) x e| *
        (2:ℚ)^(d ∪ e).card)≤
      (selbergQ6 (contourPrimeSupport z) x/selbergG2 (contourPrimeSupport z) x)^2 :=
  selbergPrimeWeight_decay (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hx

end
end TwinJacobsthal
