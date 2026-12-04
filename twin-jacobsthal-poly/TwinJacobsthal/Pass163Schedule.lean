import TwinJacobsthal.Pass162WindowFromSuffix
import TwinJacobsthal.Pass161SeedBounds

namespace TwinJacobsthal.Pass163
open Pass139 Pass160 Pass161 Pass162
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- The unscaled main error and the required logarithmic cutoff of a row. -/
structure Row where
  cost : ℕ
  height : ℕ
  deriving DecidableEq

def Row.Encloses (outer inner : Row) : Prop := inner.cost ≤ outer.cost ∧ inner.height ≤ outer.height

instance (outer inner : Row) : Decidable (outer.Encloses inner) := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def seedRow (t : ℕ) : Row := ⟨max 1 (fineSeedExcess (2*t)), 2500000⟩

noncomputable def upperTerminalCost : ℕ := fineSeedExcess 22016

def suffixNumerator (last terminal : ℕ) (cell : SuffixCell) : ℕ :=
  125001*(125000*((2*last)^2*terminal + cell.mass) + cell.first + cell.variation)

def suffixRow (t last terminal : ℕ) (cell : SuffixCell) : Row :=
  ⟨roundUp (suffixNumerator last terminal cell) (125000^2*(2*t)^2),
    max 9600016 (roundUp cell.height (2*t))⟩

theorem suffix_row_cost {t last terminal : ℕ} (ht : 0 < t) (cell : SuffixCell) :
    suffixNumerator last terminal cell ≤ 125000^2*(2*t)^2*(suffixRow t last terminal cell).cost := by
  exact (le_roundUp_mul _ (b:=125000^2*(2*t)^2) (by positivity)).trans_eq (Nat.mul_comm ..)

theorem suffix_row_height {t last terminal : ℕ} (ht : 0 < t) (cell : SuffixCell) :
    cell.height ≤ (2*t)*(suffixRow t last terminal cell).height := by
  have h := le_roundUp_mul cell.height (b:=2*t) (by positivity)
  rw [Nat.mul_comm] at h
  exact h.trans (Nat.mul_le_mul_left _ (le_max_right _ _))

/-- The schedule stores two suffix tables and an upper choice at each stage. -/
structure Schedule where
  seedCost : ℕ → ℕ
  lowerCells : ℕ → ℕ → SuffixCell
  upperCells : ℕ → ℕ → SuffixCell
  upperData : ℕ → ℕ → Row
  select : ℕ → ℕ → Bool

namespace Schedule
variable (T : Schedule)

def seedData (t : ℕ) : Row := ⟨T.seedCost t, 2500000⟩

def upperRow (n t : ℕ) : Row :=
  if n = 0 ∨ t < 2745 ∨ 11008 ≤ t then T.seedData t else T.upperData n t

def lowerRow (n t : ℕ) : Row := suffixRow t 16128 5061 (T.lowerCells n t)

noncomputable def upperCandidate (n t : ℕ) : Row := suffixRow t 11008 upperTerminalCost (T.upperCells n t)

noncomputable def upperSelected (n t : ℕ) : Row :=
  if T.select n t then T.upperCandidate n t else T.upperRow n t

def lowerCost (n k : ℕ) : ℕ := (T.upperRow n (k-512)).cost

def lowerHeight (n k : ℕ) : ℕ := (T.upperRow n (k-512)).height

def upperCost (n k : ℕ) : ℕ := (T.lowerRow n (k-512)).cost

def upperHeight (n k : ℕ) : ℕ := (T.lowerRow n (k-512)).height

structure Certified (depth : ℕ) : Prop where
  seed : ∀ t, 1675 ≤ t → t < 15616 → (T.seedData t).Encloses (seedRow t)
  lower : ∀ n ≤ depth, CheckedSuffix (fun k => 2*k) (T.lowerCost n) (T.lowerHeight n)
    2187 16128 30001 (T.lowerCells n)
  upper : ∀ n < depth, CheckedSuffix (fun k => 2*k) (T.upperCost n) (T.upperHeight n)
    2745 11008 600001 (T.upperCells n)
  carry : ∀ n < depth, ∀ t, 2745 ≤ t → t < 11008 →
    (T.upperRow (n+1) t).Encloses (T.upperSelected n t)

end Schedule
end TwinJacobsthal.Pass163
