import Goldbach.Richert

/-! Quantitative extraction, including simultaneous caps on the SAME witness. -/
open scoped BigOperators
noncomputable section
namespace Goldbach

/-- Negative scores are allowed; no absolute-value or positivity assumption is hidden. -/
theorem weighted_count_bound {ι : Type*} (S : Finset ι) (P : ι → Prop)
    [DecidablePred P] (w : ι → ℝ)
    (hceil : ∀ i ∈ S, w i ≤ 1) (hout : ∀ i ∈ S, ¬ P i → w i ≤ 0) :
    (∑ i ∈ S, w i) ≤ ((S.filter P).card : ℝ) := by
  have ht : (∑ i ∈ S, w i) ≤ ∑ i ∈ S, if P i then (1 : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hp : P i
    · simpa [hp] using hceil i hi
    · simpa [hp] using hout i hi hp
  simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using ht

/-- Total count and both individual counts follow from one common penalty bound. -/
theorem joint_richert_cap {a b R ra rb : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (L : ℝ)
    (ht : richert L a + richert L b < ((R : ℝ)+1) - (Real.log a+Real.log b)/L)
    (hleft : richert L a + richert L b < ((ra : ℝ)+1) - Real.log a/L)
    (hright : richert L a + richert L b < ((rb : ℝ)+1) - Real.log b/L) :
    bigOmega (a*b) ≤ R ∧ bigOmega a ≤ ra ∧ bigOmega b ≤ rb := by
  refine ⟨richert_total_cap ha hb L ht, ?_, ?_⟩
  · apply richert_single_cap ha L
    linarith [richert_nonneg L b]
  · apply richert_single_cap hb L
    linarith [richert_nonneg L a]

def JointCaps (a b R ra rb : ℕ) : Prop :=
  bigOmega (a*b) ≤ R ∧ bigOmega a ≤ ra ∧ bigOmega b ≤ rb

instance (a b R ra rb : ℕ) : Decidable (JointCaps a b R ra rb) := by
  unfold JointCaps
  infer_instance

theorem joint_score_caps {a b R ra rb : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (L C : ℝ) (hC : 0 < C)
    (ht : C ≤ ((R : ℝ)+1) - (Real.log a+Real.log b)/L)
    (hl : C ≤ ((ra : ℝ)+1) - Real.log a/L)
    (hr : C ≤ ((rb : ℝ)+1) - Real.log b/L)
    (hscore : 0 < 1 - (richert L a+richert L b)/C) : JointCaps a b R ra rb := by
  have hw : richert L a+richert L b < C := (div_lt_one hC).mp (by linarith)
  exact joint_richert_cap ha hb L (hw.trans_le ht) (hw.trans_le hl) (hw.trans_le hr)

/-- One finite weighted sum lower-bounds the number of candidates satisfying
all three caps jointly. Independent existential witnesses are not combined. -/
theorem joint_weighted_count {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (R ra rb : ℕ) (L C : ℝ) (hC : 0 < C)
    (ha : ∀ i ∈ S, Squarefree (a i)) (hb : ∀ i ∈ S, Squarefree (b i))
    (ht : ∀ i ∈ S, C ≤ ((R : ℝ)+1) - (Real.log (a i)+Real.log (b i))/L)
    (hl : ∀ i ∈ S, C ≤ ((ra : ℝ)+1) - Real.log (a i)/L)
    (hr : ∀ i ∈ S, C ≤ ((rb : ℝ)+1) - Real.log (b i)/L) :
    (∑ i ∈ S, (1 - (richert L (a i)+richert L (b i))/C)) ≤
      ((S.filter (fun i => JointCaps (a i) (b i) R ra rb)).card : ℝ) := by
  classical
  apply weighted_count_bound
  · intro i hi
    have hnon : 0 ≤ (richert L (a i)+richert L (b i))/C :=
      div_nonneg (add_nonneg (richert_nonneg L (a i)) (richert_nonneg L (b i))) hC.le
    linarith
  · intro i hi hnot
    by_contra hn
    have hp : 0 < 1 - (richert L (a i)+richert L (b i))/C := lt_of_not_ge hn
    exact hnot (joint_score_caps (ha i hi) (hb i hi) L C hC (ht i hi) (hl i hi) (hr i hi) hp)

/-- Transfer the joint alpha/b result through the isolated factor 2. -/
theorem joint_odd_bucket_caps {α b : ℕ} (hα : 0 < α) (hb : 0 < b)
    (hc : JointCaps α b 5 3 3) :
    bigOmega ((2*α)*b) ≤ 6 ∧ AlmostPrime 4 (2*α) ∧ AlmostPrime 3 b := by
  refine ⟨odd_bucket_total_count (ne_of_gt hα) (ne_of_gt hb) hc.1, ?_, ⟨hb,hc.2.2⟩⟩
  refine ⟨by omega, ?_⟩
  rw [bigOmega_twice (ne_of_gt hα)]
  have hcap := hc.2.1
  omega

end Goldbach
