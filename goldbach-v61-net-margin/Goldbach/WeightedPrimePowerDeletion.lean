import Goldbach.FullProductSieve

/-! Finite weighted deletion sums with prime-dependent Selberg levels.
Each cost retains the better of the quadratic and exact linear bounds. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def survivorSet (T P : Finset ℕ) (B : ℕ → ℕ → Prop) : Finset ℕ :=
  T.filter (fun t => ∀ p ∈ P, ¬B p t)

theorem survivorSet_card (T P : Finset ℕ) (B : ℕ → ℕ → Prop) :
    (survivorSet T P B).card = survivorCount T P (fun _ => True) B := by
  simp only [survivorSet, survivorCount, true_and]

theorem weighted_deletion_reindex (T P Q : Finset ℕ) (B : ℕ → ℕ → Prop)
    (C : ℕ → ℕ → Prop) [DecidableRel C] (w : ℕ → ℝ) :
    (∑ t ∈ survivorSet T P B, ∑ q ∈ Q, if C q t then w q else 0) =
      ∑ q ∈ Q, w q*(survivorCount T P (C q) B : ℝ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have hc : (survivorCount T P (C q) B : ℝ) =
      ∑ t ∈ survivorSet T P B, if C q t then (1 : ℝ) else 0 := by
    simp [survivorCount, survivorSet, ← Finset.sum_filter, Finset.filter_filter, and_comm]
    congr 1
    ext t
    simp only [Finset.mem_filter]
  rw [hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  split_ifs <;> ring

theorem weighted_deletion_bound (T P Q : Finset ℕ) (B : ℕ → ℕ → Prop)
    (C : ℕ → ℕ → Prop) [DecidableRel C] (w U : ℕ → ℝ) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hU : ∀ q ∈ Q, (survivorCount T P (C q) B : ℝ) ≤ U q) :
    (∑ t ∈ survivorSet T P B, ∑ q ∈ Q, if C q t then w q else 0) ≤
      ∑ q ∈ Q, w q*U q := by
  rw [weighted_deletion_reindex]
  exact Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hU q hq) (hw q hq))

def primePowerDeletionBound (N : ℕ) (P : Finset ℕ) (L q k : ℕ) (W : ℝ) : ℝ :=
  min (((L : ℝ)/(q^k : ℕ))/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2)
    (((L : ℝ)/(q^k : ℕ))*goldbachDensity N P+(∏ p ∈ P, (1+(nu N p : ℝ))))

theorem left_prime_power_min_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) ≤
      primePowerDeletionBound N P L q k W := by
  apply le_min
  · exact left_prime_power_survivor_bound N c d r L hP hW hq hk hqP hcq hdq hc hd hwindow
  · have h := (abs_le.mp (left_prime_power_linear_discrepancy N c d r L
      (fun p hp => (hP p hp).1) hq hk hqP hcq hdq hc hd hwindow)).2
    linarith

theorem right_prime_power_min_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ) ≤
      primePowerDeletionBound N P L q k W := by
  apply le_min
  · exact right_prime_power_survivor_bound N c d r L hP hW hq hk hqP hcq hdq hc hd hwindow
  · have h := (abs_le.mp (right_prime_power_linear_discrepancy N c d r L
      (fun p hp => (hP p hp).1) hq hk hqP hcq hdq hc hd hwindow)).2
    linarith

theorem pair_prime_power_min_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) : ℝ) ≤
      (if q^k ∣ N then (1 : ℝ) else 2)*primePowerDeletionBound N P L q k W := by
  have hm : 0 ≤ (if q^k ∣ N then (1 : ℝ) else 2) := by split_ifs <;> norm_num
  rw [primePowerDeletionBound, mul_min_of_nonneg _ _ hm]
  apply le_min
  · exact pair_prime_power_survivor_bound N c d r L hP hW hq hk hqP hcq hdq hc hd hwindow
  · have h := (abs_le.mp (pair_prime_power_linear_discrepancy N c d r L
      (fun p hp => (hP p hp).1) hq hk hqP hcq hdq hc hd hwindow)).2
    nlinarith

theorem primePowerDeletionBound_full_level (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (L q k : ℕ)
    {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    primePowerDeletionBound N P L q k W =
      ((L : ℝ)/(q^k : ℕ))*goldbachDensity N P+(∏ p ∈ P, (1+(nu N p : ℝ))) := by
  have hmass : (1 : ℝ) ≤ ∏ p ∈ P, (1+(nu N p : ℝ)) := by
    calc
      1 = ∏ _p ∈ P, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun p _ => by have h : (0 : ℝ) ≤ nu N p := Nat.cast_nonneg _; linarith)
  rw [primePowerDeletionBound, goldbachUpsilon_full_level N hP hW,
    goldbachDensity_eq_inv_J_full_level N hP hW, mul_one_div]
  apply min_eq_right
  nlinarith

theorem weighted_left_prime_power_bound (N c d r L k : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (hk : 0 < k) (W w : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∑ q ∈ Q, if q^k ∣ d*t+r then w q else 0) ≤
        ∑ q ∈ Q, w q*primePowerDeletionBound N P L q k (W q) := by
  apply weighted_deletion_bound _ _ _ _ _ _ _ hw
  intro q hq
  exact left_prime_power_min_bound N c d r L hP (hW q hq) (hQ q hq) hk
    (fun h => Finset.disjoint_left.mp hQP hq h) (hcQ q hq) (hdQ q hq) hcP hdP hwindow

theorem weighted_right_prime_power_bound (N c d r L k : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (hk : 0 < k) (W w : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∑ q ∈ Q, if q^k ∣ N-c*(d*t+r) then w q else 0) ≤
        ∑ q ∈ Q, w q*primePowerDeletionBound N P L q k (W q) := by
  apply weighted_deletion_bound _ _ _ _ _ _ _ hw
  intro q hq
  exact right_prime_power_min_bound N c d r L hP (hW q hq) (hQ q hq) hk
    (fun h => Finset.disjoint_left.mp hQP hq h) (hcQ q hq) (hdQ q hq) hcP hdP hwindow

theorem weighted_pair_prime_power_bound (N c d r L k : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (hk : 0 < k) (W w : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∑ q ∈ Q, if q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r) then w q else 0) ≤
        ∑ q ∈ Q, w q*((if q^k ∣ N then (1 : ℝ) else 2)*primePowerDeletionBound N P L q k (W q)) := by
  apply weighted_deletion_bound _ _ _ _ _ _ _ hw
  intro q hq
  exact pair_prime_power_min_bound N c d r L hP (hW q hq) (hQ q hq) hk
    (fun h => Finset.disjoint_left.mp hQP hq h) (hcQ q hq) (hdQ q hq) hcP hdP hwindow

end SelbergCounting
end Goldbach
