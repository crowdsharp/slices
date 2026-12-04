import Goldbach.WeightedCounting
import Goldbach.Boundary

/-! Targets for Gemini revision 3 (November 15, 2026).
These are propositions to be proved, not asserted axioms. Targets.lean is retained
as the historical Pass01 target map and is not the current paper specification. -/
noncomputable section
namespace Goldbach
namespace CurrentTargets

def EvenFiveAt (n : ℕ) : Prop :=
  ∃ a b, Targets.OddGood n a b ∧ bigOmega (a*b) ≤ 5 ∧
    (16 ≤ n → (a*b).Coprime 6)

def EvenThreeThreeAt (n : ℕ) : Prop :=
  ∃ a b, Targets.OddGood n a b ∧ AlmostPrime 3 a ∧ AlmostPrime 3 b ∧
    (16 ≤ n → (a*b).Coprime 6)

def AllSixAt (N : ℕ) : Prop :=
  ∃ a b, GoodPair N a b ∧ bigOmega (a*b) ≤ 6

/-- One witness must satisfy the total and both individual caps simultaneously. -/
def OddJointAt (N : ℕ) : Prop :=
  ∃ a b, GoodPair N a b ∧ a % 4 = 2 ∧ 3 ≤ b ∧ b % 2 = 1 ∧
    bigOmega (a*b) ≤ 6 ∧ AlmostPrime 4 a ∧ AlmostPrime 3 b ∧
    (19 ≤ N → ((a/2)*b).Coprime 6)

def MainTheorem : Prop :=
  (∀ n, 8 ≤ n → n % 2 = 0 → EvenFiveAt n ∧ EvenThreeThreeAt n) ∧
  (∀ N, 2 ≤ N → AllSixAt N) ∧
  (∀ N, 5 ≤ N → N % 2 = 1 → OddJointAt N)

def EventualP2P3 : Prop :=
  ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 2 = 0 →
    ∃ a b, Targets.OddGood n a b ∧ (a*b).Coprime 6 ∧
      AlmostPrime 2 a ∧ AlmostPrime 3 b

theorem evenFive_implies_P2P4 {n : ℕ} (h : EvenFiveAt n) :
    Targets.OddCapsAt n 2 4 := by
  obtain ⟨a,b,hgood,ht,_⟩ := h
  rcases five_implies_P2_P4 hgood.2.1 hgood.2.2.1 ht with hc | hc
  · exact ⟨a,b,hgood,hc⟩
  · refine ⟨b,a,?_,hc⟩
    exact ⟨goodPair_symm hgood.1,hgood.2.2.1,hgood.2.1,hgood.2.2.2.2,hgood.2.2.2.1⟩

theorem evenFive_implies_allSix {n : ℕ} (h : EvenFiveAt n) : AllSixAt n := by
  obtain ⟨a,b,hgood,ht,_⟩ := h
  exact ⟨a,b,hgood.1,by omega⟩

theorem oddJoint_of_bucket {N α b : ℕ} (hgood : GoodPair N (2*α) b)
    (hα : 0 < α) (hb : 3 ≤ b) (hαodd : α % 2 = 1) (hbodd : b % 2 = 1)
    (hc : JointCaps α b 5 3 3) (h6 : 19 ≤ N → (α*b).Coprime 6) : OddJointAt N := by
  have hcaps := joint_odd_bucket_caps hα (by omega : 0 < b) hc
  refine ⟨2*α,b,hgood,?_,hb,hbodd,hcaps.1,hcaps.2.1,hcaps.2.2,?_⟩
  · omega
  · simpa using h6

/-- Only the exceptional base cases, not the million-case Python audit. -/
theorem allSix_two_through_six {N : ℕ} (hlo : 2 ≤ N) (hhi : N ≤ 6) : AllSixAt N := by
  interval_cases N
  · refine ⟨1,1,?_,?_⟩ <;> norm_num [GoodPair,bigOmega]
  · have h := one_prime_good (p:=2) (by norm_num)
    exact ⟨1,2,h.1,by omega⟩
  · have h := one_prime_good (p:=3) (by norm_num)
    exact ⟨1,3,h.1,by omega⟩
  · have h := two_distinct_primes_good (p:=2) (q:=3)
      (by norm_num) (by norm_num) (by norm_num [Nat.Coprime])
    exact ⟨2,3,h.1,by omega⟩
  · have h := one_prime_good (p:=5) (by norm_num)
    exact ⟨1,5,h.1,by omega⟩

end CurrentTargets
end Goldbach
