import Pass90RegularBase
import Pass90BinSum

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped BigOperators

private theorem center_subset_card {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y) :
    (centers x y (regularQ y)).card=(largeTwinPrimeInterval x y (regularQ y)).card := by
  apply twinPrimeCenters_card
  intro p hp
  obtain ⟨hm,hu⟩ := mem_largeTwinPrimeInterval.mp hp
  obtain ⟨h1,h2,_,_⟩ := mem_twinPrimeInterval.mp hm
  exact ⟨h1,h2,by exact_mod_cast hQ.trans_lt hu⟩

private theorem center_span_members {x y Q : ℝ} (hQ : 3≤Q) :
    ∀ n∈centers x y Q, (n:ℝ)∈Icc (twinCenterStart x:ℝ) ((twinCenterStart x:ℝ)+y/6) := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hm,hu⟩ := mem_largeTwinPrimeInterval.mp hp
  have hh := twinPrimeCenter_mem_interval hm (by exact_mod_cast hQ.trans_lt hu)
  have hl : (twinCenterStart x:ℝ)≤(twinPrimeCenter p:ℝ) := by exact_mod_cast hh.1
  have hu' : (twinPrimeCenter p:ℝ)≤(twinCenterEnd x y:ℝ) := by exact_mod_cast hh.2
  have hsp := twinCenterSpan_lt x y
  unfold twinCenterSpan at hsp
  exact ⟨hl,by linarith⟩

private theorem center_mod_sifted {x y Q : ℝ} (hQ : 3≤Q) :
    ∀ n∈centers x y Q, modSixSifted Q n := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hm,hu⟩ := mem_largeTwinPrimeInterval.mp hp
  obtain ⟨h1,h2,_,_⟩ := mem_twinPrimeInterval.mp hm
  exact twinPrimeCenter_sifted h1 h2 (by exact_mod_cast hQ.trans_lt hu) hu

end TwinBrunSieve.Certificate90Fourier
