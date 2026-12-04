import Goldbach.RichertPrimeWindow

/-! Finite square and common-factor penalties protect one joint witness.
The two prime windows are independent; a common factor is not a component square. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def squarePenalty (Q : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ q ∈ Q, if q^2 ∣ a ∨ q^2 ∣ b then 1 else 0

def commonPenalty (Q : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ q ∈ Q, if q ∣ a ∧ q ∣ b then 1 else 0

def cleanJoint (a b R ra rb : ℕ) : Prop :=
  Squarefree (a*b) ∧ JointCaps a b R ra rb

theorem squarePenalty_nonneg (Q : Finset ℕ) (a b : ℕ) : 0 ≤ squarePenalty Q a b := by
  apply Finset.sum_nonneg
  intro q hq
  split_ifs <;> norm_num

theorem commonPenalty_nonneg (Q : Finset ℕ) (a b : ℕ) : 0 ≤ commonPenalty Q a b := by
  apply Finset.sum_nonneg
  intro q hq
  split_ifs <;> norm_num

theorem squarePenalty_ge_one {Q : Finset ℕ} {a b q : ℕ} (hq : q ∈ Q)
    (hbad : q^2 ∣ a ∨ q^2 ∣ b) : 1 ≤ squarePenalty Q a b := by
  have h := Finset.single_le_sum (f:=fun q => if q^2 ∣ a ∨ q^2 ∣ b then (1 : ℝ) else 0)
    (fun q _ => by dsimp only; split_ifs <;> norm_num) hq
  simpa only [if_pos hbad] using h

theorem commonPenalty_ge_one {Q : Finset ℕ} {a b q : ℕ} (hq : q ∈ Q)
    (hbad : q ∣ a ∧ q ∣ b) : 1 ≤ commonPenalty Q a b := by
  have h := Finset.single_le_sum (f:=fun q => if q ∣ a ∧ q ∣ b then (1 : ℝ) else 0)
    (fun q _ => by dsimp only; split_ifs <;> norm_num) hq
  simpa only [if_pos hbad] using h

theorem squarefree_product_of_penalty_lt_one (Qs Qc : Finset ℕ) (a b : ℕ)
    (hscover : ∀ q, q.Prime → (q^2 ∣ a ∨ q^2 ∣ b) → q ∈ Qs)
    (hccover : ∀ q, q.Prime → q ∣ a → q ∣ b → q ∈ Qc)
    (hsmall : squarePenalty Qs a b + commonPenalty Qc a b < 1) :
    Squarefree (a*b) := by
  have hs := squarePenalty_nonneg Qs a b
  have hc := commonPenalty_nonneg Qc a b
  have ha : Squarefree a := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hp hd
    have hbad : q^2 ∣ a ∨ q^2 ∣ b := Or.inl (by simpa only [pow_two] using hd)
    have h := squarePenalty_ge_one (hscover q hp hbad) hbad
    linarith
  have hb : Squarefree b := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hp hd
    have hbad : q^2 ∣ a ∨ q^2 ∣ b := Or.inr (by simpa only [pow_two] using hd)
    have h := squarePenalty_ge_one (hscover q hp hbad) hbad
    linarith
  have hab : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro q hp hqa hqb
    have h := commonPenalty_ge_one (hccover q hp hqa hqb) ⟨hqa,hqb⟩
    linarith
  exact (Nat.squarefree_mul hab).mpr ⟨ha,hb⟩

theorem positive_deleted_score_cleanJoint (Qs Qc : Finset ℕ) (a b R ra rb : ℕ)
    (A K : ℝ) (hK : 0 < K)
    (hscover : ∀ q, q.Prime → (q^2 ∣ a ∨ q^2 ∣ b) → q ∈ Qs)
    (hccover : ∀ q, q.Prime → q ∣ a → q ∣ b → q ∈ Qc)
    (ht : K ≤ ((R : ℝ)+1)-(Real.log a+Real.log b)/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log a/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log b/A)
    (hscore : 0 < 1-(richert A a+richert A b)/K-squarePenalty Qs a b-commonPenalty Qc a b) :
    cleanJoint a b R ra rb := by
  have hn := div_nonneg (add_nonneg (richert_nonneg A a) (richert_nonneg A b)) hK.le
  have hs := squarePenalty_nonneg Qs a b
  have hc := commonPenalty_nonneg Qc a b
  have hsq := squarefree_product_of_penalty_lt_one Qs Qc a b hscover hccover (by linarith)
  exact ⟨hsq, joint_score_caps hsq.of_mul_left hsq.of_mul_right A K hK ht hl hr (by linarith)⟩

theorem deleted_joint_weighted_count {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (Qs Qc : Finset ℕ) (R ra rb : ℕ) (A K : ℝ) (hK : 0 < K)
    (hscover : ∀ i ∈ S, ∀ q, q.Prime → (q^2 ∣ a i ∨ q^2 ∣ b i) → q ∈ Qs)
    (hccover : ∀ i ∈ S, ∀ q, q.Prime → q ∣ a i → q ∣ b i → q ∈ Qc)
    (ht : ∀ i ∈ S, K ≤ ((R : ℝ)+1)-(Real.log (a i)+Real.log (b i))/A)
    (hl : ∀ i ∈ S, K ≤ ((ra : ℝ)+1)-Real.log (a i)/A)
    (hr : ∀ i ∈ S, K ≤ ((rb : ℝ)+1)-Real.log (b i)/A) :
    (∑ i ∈ S, (1-(richert A (a i)+richert A (b i))/K-
      squarePenalty Qs (a i) (b i)-commonPenalty Qc (a i) (b i))) ≤
      ((S.filter (fun i => cleanJoint (a i) (b i) R ra rb)).card : ℝ) := by
  apply weighted_count_bound
  · intro i hi
    have hn := div_nonneg (add_nonneg (richert_nonneg A (a i)) (richert_nonneg A (b i))) hK.le
    have hs := squarePenalty_nonneg Qs (a i) (b i)
    have hc := commonPenalty_nonneg Qc (a i) (b i)
    linarith
  · intro i hi hnot
    by_contra hn
    exact hnot (positive_deleted_score_cleanJoint Qs Qc (a i) (b i) R ra rb A K hK
      (hscover i hi) (hccover i hi) (ht i hi) (hl i hi) (hr i hi) (lt_of_not_ge hn))

end SelbergCounting
end Goldbach
