import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Goldbach.Audit5C
noncomputable section

/-- Audit 5C divides [1/6.8, 1/2] into 80 equal intervals. -/
def node (i : ℕ) : ℝ := (100 + 3*(i:ℝ))/680

def cell (t : ℝ) : ℕ := ⌊(680*t-100)/3⌋₊

def admitted (i j k : ℕ) : Prop :=
  i ≤ j ∧ j ≤ k ∧ k < 80 ∧ 4*node i ≤ 1 ∧
  node i + 3*node j ≤ 1 ∧ node i + node j + 2*node k ≤ 1

theorem cell_bounds {t : ℝ} (ht : 5/34 ≤ t) :
    node (cell t) ≤ t ∧ t < node (cell t + 1) := by
  have h := Nat.floor_le (show 0 ≤ (680*t-100)/3 by linarith)
  have hu := Nat.lt_floor_add_one ((680*t-100)/3)
  unfold node cell
  push_cast
  constructor <;> linarith

theorem cell_mono : Monotone cell := by
  intro x y h
  apply Nat.floor_mono
  linarith

/-- No point allowed by the sieve simplex is cut off by an Audit 5C loop guard. -/
theorem cover {x y z : ℝ} (hx : 5/34 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x+y+2*z ≤ 1) :
    admitted (cell x) (cell y) (cell z) ∧
      (node (cell x) ≤ x ∧ x < node (cell x+1)) ∧
      (node (cell y) ≤ y ∧ y < node (cell y+1)) ∧
      (node (cell z) ≤ z ∧ z < node (cell z+1)) := by
  have bx := cell_bounds hx
  have by' := cell_bounds (hx.trans hxy)
  have bz := cell_bounds ((hx.trans hxy).trans hyz)
  refine ⟨⟨cell_mono hxy, cell_mono hyz, ?_, ?_, ?_, ?_⟩, bx, by', bz⟩
  · apply (Nat.floor_lt (by linarith : 0 ≤ (680*z-100)/3)).2
    norm_num
    linarith
  · linarith [bx.1]
  · linarith [bx.1, by'.1]
  · linarith [bx.1, by'.1, bz.1]

/-- The capped upper sum used in the mixed-profile denominator encloses x+y+z. -/
theorem capped_sum {x y z : ℝ} (hx : 5/34 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x+y+2*z ≤ 1) :
    x+y+z ≤ min (node (cell x+1)+node (cell y+1)+node (cell z+1)) (1-node (cell z)) := by
  obtain ⟨_, bx, by', bz⟩ := cover hx hxy hyz h
  exact le_min (by linarith [bx.2,by'.2,bz.2]) (by linarith [bz.1])

/-- On the exact rational grid the three early-exit tests reduce to a single integer inequality. -/
theorem admitted_iff {i j k : ℕ} :
    admitted i j k ↔ i ≤ j ∧ j ≤ k ∧ i+j+2*k ≤ 93 := by
  constructor
  · rintro ⟨hij,hjk,_,_,_,h⟩
    refine ⟨hij,hjk,?_⟩
    unfold node at h
    have h' : (3:ℝ)*((i:ℝ)+j+2*k) ≤ 280 := by linarith
    have h'' : 3*(i+j+2*k) ≤ 280 := by exact_mod_cast h'
    omega
  · rintro ⟨hij,hjk,h⟩
    have h' : (i:ℝ)+j+2*k ≤ 93 := by exact_mod_cast h
    have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hj : (j:ℝ) ≤ k := by exact_mod_cast hjk
    refine ⟨hij,hjk,by omega,?_,?_,?_⟩ <;> unfold node <;> linarith

/-- Replacing exact left endpoints by certified lower enclosures preserves the three loop tests. -/
theorem rounded_guards {i j k : ℕ} (h : admitted i j k) {a b c : ℝ}
    (ha : a ≤ node i) (hb : b ≤ node j) (hc : c ≤ node k) :
    4*a ≤ 1 ∧ a+3*b ≤ 1 ∧ a+b+2*c ≤ 1 := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Conversely each admitted box contains its lower corner in the closed simplex. -/
theorem lower_corner {i j k : ℕ} (h : admitted i j k) :
    5/34 ≤ node i ∧ node i ≤ node j ∧ node j ≤ node k ∧
    node i + node j + 2*node k ≤ 1 := by
  obtain ⟨hij,hjk,_,_,_,hs⟩ := h
  have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hj : (j:ℝ) ≤ k := by exact_mod_cast hjk
  refine ⟨?_,?_,?_,hs⟩ <;> unfold node <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]

end
end Goldbach.Audit5C
