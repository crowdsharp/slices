import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur number `S(5) ≥ C`:
    existence of a `5`-coloring of `{1, ..., N}` (`C ≤ N`) with no monochromatic solution to `x + y = z`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin 5),
    C ≤ (N : ℝ) ∧
    ∀ a b d : Fin N, (a.1 + 1) + (b.1 + 1) = (d.1 + 1) →
      ¬ (c a = c b ∧ c b = c d)

end SharpBounds

namespace SharpBounds

/- The 160-term coloring is Geoffrey Exoo's construction.
   Certificate transcribed from Leaps in Bounds:
   https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/main/certificates/schur/schur-5-lower-160.txt
   The first color is stored in the least significant octal digit. -/
private def coloringCode : ℕ := 56594036719741302327319150506879268645889468171982915388804358371562878703890370153027927635522192142190792912564914714922243952327834699834440

private def colorNumber (i : ℕ) : ℕ := ((coloringCode >>> (3*i)) &&& 7) % 5

private def color (i : Fin 160) : Fin 5 :=
  ⟨colorNumber i.val, Nat.mod_lt _ (by decide)⟩

private def rowValid (a : ℕ) : Bool :=
  (List.range (159-a)).all fun b =>
    !(decide (colorNumber a = colorNumber b) &&
      decide (colorNumber b = colorNumber (a+b+1)))

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block0 : (List.range' 0 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block16 : (List.range' 16 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block32 : (List.range' 32 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block48 : (List.range' 48 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block64 : (List.range' 64 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block80 : (List.range' 80 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block96 : (List.range' 96 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block112 : (List.range' 112 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block128 : (List.range' 128 16).all rowValid = true := by rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 3200000 in
private theorem block144 : (List.range' 144 16).all rowValid = true := by rfl

private theorem allRows (a : ℕ) (ha : a < 160) : rowValid a = true := by
  rcases (show 0 ≤ a ∧ a < 16 ∨ 16 ≤ a ∧ a < 32 ∨ 32 ≤ a ∧ a < 48 ∨ 48 ≤ a ∧ a < 64 ∨ 64 ≤ a ∧ a < 80 ∨ 80 ≤ a ∧ a < 96 ∨ 96 ≤ a ∧ a < 112 ∨ 112 ≤ a ∧ a < 128 ∨ 128 ≤ a ∧ a < 144 ∨ 144 ≤ a ∧ a < 160
    by omega) with h0 | h16 | h32 | h48 | h64 | h80 | h96 | h112 | h128 | h144

  · exact List.all_eq_true.mp block0 a (List.mem_range'.mpr
      ⟨a-0, by omega, by omega⟩)

  · exact List.all_eq_true.mp block16 a (List.mem_range'.mpr
      ⟨a-16, by omega, by omega⟩)

  · exact List.all_eq_true.mp block32 a (List.mem_range'.mpr
      ⟨a-32, by omega, by omega⟩)

  · exact List.all_eq_true.mp block48 a (List.mem_range'.mpr
      ⟨a-48, by omega, by omega⟩)

  · exact List.all_eq_true.mp block64 a (List.mem_range'.mpr
      ⟨a-64, by omega, by omega⟩)

  · exact List.all_eq_true.mp block80 a (List.mem_range'.mpr
      ⟨a-80, by omega, by omega⟩)

  · exact List.all_eq_true.mp block96 a (List.mem_range'.mpr
      ⟨a-96, by omega, by omega⟩)

  · exact List.all_eq_true.mp block112 a (List.mem_range'.mpr
      ⟨a-112, by omega, by omega⟩)

  · exact List.all_eq_true.mp block128 a (List.mem_range'.mpr
      ⟨a-128, by omega, by omega⟩)

  · exact List.all_eq_true.mp block144 a (List.mem_range'.mpr
      ⟨a-144, by omega, by omega⟩)

theorem target_bound : target_pred (160) := by
  refine ⟨160,color,by norm_num,?_⟩
  intro a b d habd he
  have hd : d.val = a.val+b.val+1 := by omega
  have hb : b.val < 159-a.val := by have := d.isLt; omega
  have check := List.all_eq_true.mp (allRows a.val a.isLt) b.val (List.mem_range.mpr hb)
  have hab : colorNumber a.val = colorNumber b.val := congrArg Fin.val he.1
  have hbd : colorNumber b.val = colorNumber (a.val+b.val+1) := by
    rw [← hd]
    exact congrArg Fin.val he.2
  simp [hab,hbd] at check

end SharpBounds

#print axioms SharpBounds.target_bound
