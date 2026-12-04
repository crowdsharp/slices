import TwinBrunSieve.StieltjesSequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Construction of the first Stieltjes constant by its standard limit of
logarithmically weighted harmonic sums. No limit or enclosure is assumed. -/
namespace TwinBrunSieve
open Filter Topology

theorem stieltjes_lower_le_upper (m n : ℕ) :
    stieltjesCenter (m+8)-stieltjesRadius (m+8) ≤
      stieltjesCenter (n+8)+stieltjesRadius (n+8) := by
  rcases le_total m n with h | h
  · have hm := stieltjes_lower_monotone h
    dsimp only at hm
    have hr := stieltjesRadius_nonneg (n:=n+8) (by omega)
    linarith
  · have hm := stieltjes_upper_antitone h
    dsimp only at hm
    have hr := stieltjesRadius_nonneg (n:=m+8) (by omega)
    linarith

noncomputable def firstStieltjesConstant : ℝ :=
  sSup (Set.range (fun n : ℕ => stieltjesCenter (n+8)-stieltjesRadius (n+8)))

theorem stieltjes_lower_bddAbove :
    BddAbove (Set.range (fun n : ℕ => stieltjesCenter (n+8)-stieltjesRadius (n+8))) := by
  refine ⟨stieltjesCenter 8+stieltjesRadius 8,?_⟩
  rintro _ ⟨n,rfl⟩
  exact stieltjes_lower_le_upper n 0

theorem firstStieltjesConstant_shifted_enclosure (n : ℕ) :
    stieltjesCenter (n+8)-stieltjesRadius (n+8) ≤ firstStieltjesConstant ∧
    firstStieltjesConstant ≤ stieltjesCenter (n+8)+stieltjesRadius (n+8) := by
  constructor
  · exact le_csSup stieltjes_lower_bddAbove ⟨n,rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m,rfl⟩
    exact stieltjes_lower_le_upper m n

theorem firstStieltjesConstant_enclosure {n : ℕ} (hn : 8 ≤ n) :
    stieltjesCenter n-stieltjesRadius n ≤ firstStieltjesConstant ∧
    firstStieltjesConstant ≤ stieltjesCenter n+stieltjesRadius n := by
  have h := firstStieltjesConstant_shifted_enclosure (n-8)
  simpa [Nat.sub_add_cancel hn] using h

theorem firstStieltjesConstant_error {n : ℕ} (hn : 8 ≤ n) :
    |stieltjesCenter n-firstStieltjesConstant| ≤ stieltjesRadius n := by
  obtain ⟨hl,hu⟩ := firstStieltjesConstant_enclosure hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end TwinBrunSieve
