import Pass90Extremal

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Filter Topology Set
open scoped BigOperators

noncomputable def empiricalShare {ι : Type*} (s : Finset ι) (z : ι → ℝ) (t : ℝ) : ℝ :=
  ((s.filter (fun i => z i ≤ t)).card : ℝ) / s.card

theorem empiricalShare_monotone {ι : Type*} (s : Finset ι) (z : ι → ℝ) :
    Monotone (empiricalShare s z) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.trans hab⟩

noncomputable def twinShare (x y : ℝ) : ℝ → ℝ :=
  empiricalShare (twinPrimeInterval x y) (fun p => (p-x)/y)

theorem twinShare_eq {x y t : ℝ} (hx : 0≤x) (hy : 0<y) (ht : t ∈ Icc (0:ℝ) 1) :
    twinShare x y t = intervalMass x (t*y)/intervalMass x y := by
  have he : (twinPrimeInterval x y).filter (fun p : ℕ => ((p:ℝ)-x)/y≤t) = twinPrimeInterval x (t*y) := by
    ext p
    simp only [Finset.mem_filter,mem_twinPrimeInterval,div_le_iff₀ hy]
    constructor
    · rintro ⟨⟨hp,hp',hl,hu⟩,ht'⟩
      exact ⟨hp,hp',hl,by linarith⟩
    · rintro ⟨hp,hp',hl,hu⟩
      exact ⟨⟨hp,hp',hl,by linarith [mul_le_mul_of_nonneg_right ht.2 hy.le]⟩,by linarith⟩
  simp only [twinShare,empiricalShare,he,intervalMass,twinPrimeCount_difference hx hy.le,
    twinPrimeCount_difference hx (mul_nonneg ht.1 hy.le)]

noncomputable def twinDiscrepancy (x y : ℝ) : ℝ := ∫ t in Ioo (0:ℝ) 1, |twinShare x y t-t|

end TwinBrunSieve.Certificate90Fourier
