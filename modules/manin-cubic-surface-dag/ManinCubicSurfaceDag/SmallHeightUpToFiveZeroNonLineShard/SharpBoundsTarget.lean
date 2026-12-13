import ManinCubicSurfaceDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace ManinCubicSurfaceDag.SmallHeightUpToFiveZeroNonLineShard

private def admissible (a b c d : ℤ) : Prop :=
  Int.gcd (Int.gcd a b) (Int.gcd c d) = 1 ∧
    a + b ≠ 0 ∧ a + c ≠ 0 ∧ a + d ≠ 0 ∧ a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 0

private instance (a b c d : ℤ) : Decidable (admissible a b c d) := by
  unfold admissible
  infer_instance

private def values : List ℤ := (List.range 11).map (fun (i : ℕ) => (i : ℤ) - 5)

private def sliceClear (a : ℤ) : Bool :=
  values.all fun b => values.all fun c => values.all fun d => !decide (admissible a b c d)

private theorem checkedSlice (i : ℕ) (hi : i < 11) : sliceClear ((i : ℤ) - 5) = true := by
  interval_cases i <;> rfl

private theorem memBox (x : ℤ) (hlo : -5 ≤ x) (hhi : x ≤ 5) : x ∈ values := by
  let i := (x + 5).toNat
  have he : (i : ℤ) - 5 = x := by dsimp [i]; omega
  have hi : i < 11 := by change (x + 5).toNat < 11; omega
  change x ∈ (List.range 11).map (fun (i : ℕ) => (i : ℤ) - 5)
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he⟩

private theorem noPoint (a b c d : ℤ) (ha : a ∈ values) (hb : b ∈ values)
    (hc : c ∈ values) (hd : d ∈ values) : ¬ admissible a b c d := by
  change a ∈ (List.range 11).map (fun (i : ℕ) => (i : ℤ) - 5) at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have h := checkedSlice i (List.mem_range.mp hi)
  unfold sliceClear at h
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h b hb) c hc) d hd
  simpa using hh

theorem height_le5_zero_manin_ok : ManinCubicSurfaceDag.Specs.SmallHeightUpToFiveZeroNonLineShardSpec := by
  intro B _ hB
  unfold ManinCubicSurfaceDag.Specs.fermatCubicNonLinePts
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxBox, hxCubic⟩ := Finset.mem_filter.mp hx
  simp only [Finset.mem_product, Finset.mem_Icc] at hxBox
  obtain ⟨ha, hb, hc, hd⟩ := hxBox
  have hcert := noPoint x.1 x.2.1 x.2.2.1 x.2.2.2
    (memBox x.1 (by omega) (by omega))
    (memBox x.2.1 (by omega) (by omega))
    (memBox x.2.2.1 (by omega) (by omega))
    (memBox x.2.2.2 (by omega) (by omega))
  exact hcert hxCubic

end ManinCubicSurfaceDag.SmallHeightUpToFiveZeroNonLineShard
