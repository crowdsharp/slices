import Goldbach.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
HISTORICAL Pass01 targets. See CurrentTargets.lean for revision 3.
Definitions of propositions, never axioms or theorem declarations.
The main theorems are not exported as proved results.
-/
noncomputable section
namespace Goldbach
namespace Targets

/-- Nontrivial odd squarefree coprime pair. -/
def OddGood (n a b : ℕ) : Prop :=
  GoodPair n a b ∧ 1 < a ∧ 1 < b ∧ a % 2 = 1 ∧ b % 2 = 1

def EvenSixAt (n : ℕ) : Prop :=
  ∃ a b, OddGood n a b ∧ bigOmega (a * b) ≤ 6 ∧ (16 ≤ n → (a * b).Coprime 6)

def OddCapsAt (n r s : ℕ) : Prop :=
  ∃ a b, OddGood n a b ∧ AlmostPrime r a ∧ AlmostPrime s b

/-- The three representations in Theorem 1.1 may be different. -/
def Theorem11 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n % 2 = 0 →
    EvenSixAt n ∧ OddCapsAt n 4 4 ∧ OddCapsAt n 3 5

def AllIntegerAt (N : ℕ) : Prop :=
  ∃ a b, GoodPair N a b ∧ bigOmega (a * b) ≤ 7 ∧ (7 ≤ N → 2 ≤ a ∧ 2 ≤ b)

def OddBucketCapsAt (N ra rb : ℕ) : Prop :=
  ∃ α b, GoodPair N (2 * α) b ∧ 1 ≤ α ∧ 2 ≤ b ∧ α % 2 = 1 ∧
    b % 2 = 1 ∧ AlmostPrime ra α ∧ AlmostPrime rb b

def Theorem12 : Prop :=
  (∀ N : ℕ, 2 ≤ N → AllIntegerAt N) ∧
  (∀ N : ℕ, 7 ≤ N → N % 2 = 1 → OddBucketCapsAt N 4 4) ∧
  (∀ N : ℕ, 10 ^ 6 < N → N % 2 = 1 → OddBucketCapsAt N 3 5)

/-- Avoid Nat subtraction in a midpoint window. -/
def InWindow (n a b : ℕ) (θ : ℝ) : Prop :=
  |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ θ

def WindowSixAt (n : ℕ) (θ : ℝ) (R : ℕ) : Prop :=
  ∃ a b, OddGood n a b ∧ InWindow n a b θ ∧ bigOmega (a * b) ≤ R

/-- Quantitative 'gg' means a positive constant and a threshold. -/
def ManyWindowPairs (θ : ℝ) (P : ℕ → ℕ → Prop) : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → n % 2 = 0 →
    c * (n : ℝ) ^ θ / (Real.log n) ^ 2 ≤
      ((Finset.range n).filter (fun a =>
        OddGood n a (n-a) ∧ InWindow n a (n-a) θ ∧ P a (n-a))).card

def Corollary13 : Prop :=
  (∀ n : ℕ, 4 * 10 ^ 18 < n → n % 2 = 0 → WindowSixAt n (96/100) 6) ∧
  ManyWindowPairs (70/100) (fun a b => bigOmega (a*b) ≤ 6) ∧
  ManyWindowPairs (85/100) (fun a b => bigOmega (a*b) ≤ 5) ∧
  (∀ r : ℕ, 4 ≤ r → ∀ θ : ℝ, 277 / (64 * ((r : ℝ)+1)) < θ →
    ManyWindowPairs θ (fun a b => AlmostPrime r a ∧ AlmostPrime r b))

def RestrictedAt (n P ra rb : ℕ) : Prop :=
  ∃ a b, OddGood n a b ∧ (a*b).Coprime (6*P) ∧ AlmostPrime ra a ∧ AlmostPrime rb b

def Corollary14 : Prop :=
  ∀ P : ℕ, 1 ≤ P → Squarefree P → P.Coprime 6 → 1 ≤ littleOmega P →
    ∀ n : ℕ, n % 2 = 0 → (10:ℕ)^35 ≤ n →
      ((19 * littleOmega P : ℕ) : ℝ) ^ (46/5 : ℝ) ≤ (n : ℝ) →
        (∃ a b, OddGood n a b ∧ (a*b).Coprime (6*P) ∧ bigOmega (a*b) ≤ 6) ∧
        RestrictedAt n P 4 4 ∧ RestrictedAt n P 3 5

def Theorem15 : Prop :=
  (∀ n : ℕ, 10^33 ≤ n → n % 2 = 0 →
    (∃ a b, OddGood n a b ∧ bigOmega (a*b) ≤ 5) ∧
    OddCapsAt n 3 3 ∧ OddCapsAt n 2 4) ∧
  (∀ N : ℕ, 10^33 ≤ N → N % 2 = 1 →
    (∃ α b, GoodPair N (2*α) b ∧ 1 ≤ α ∧ 2 ≤ b ∧ α % 2 = 1 ∧ b % 2 = 1 ∧
      bigOmega ((2*α)*b) ≤ 6) ∧ OddBucketCapsAt N 2 4)

def Theorem16 : Prop :=
  ∀ n : ℕ, 10^360 ≤ n → n % 2 = 0 →
    ∃ a b, OddGood n a b ∧ (a*b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 3 b

end Targets
end Goldbach
