import Pass90NearSequences

namespace TwinBrunSieve.Certificate90Fourier
open Filter Topology

noncomputable def countAtShift (K y : ℝ) := 8*twinConstant*y/(Real.log y*(Real.log y+K))

theorem twin_full_at_most_sifted_add_cutoff {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y) :
    ((twinPrimeInterval x y).card:ℝ) ≤ ((centers x y (regularQ y)).card:ℝ) + ((⌊regularQ y⌋₊+1:ℕ):ℝ) := by
  classical
  let T := largeTwinPrimeInterval x y (regularQ y)
  have hm := Finset.card_sdiff_add_card_eq_card (show T⊆twinPrimeInterval x y from fun p h => (mem_largeTwinPrimeInterval.mp h).1)
  have he : (centers x y (regularQ y)).card=T.card := by
    apply twinPrimeCenters_card
    intro p hp
    obtain ⟨hm,hu⟩ := mem_largeTwinPrimeInterval.mp hp
    obtain ⟨h1,h2,_,_⟩ := mem_twinPrimeInterval.mp hm
    exact ⟨h1,h2,by exact_mod_cast hQ.trans_lt hu⟩
  rw [he]
  exact_mod_cast (show (twinPrimeInterval x y).card ≤ T.card+(⌊regularQ y⌋₊+1) by
    have := removed_card_le (x:=x) (y:=y) (Q:=regularQ y)
    change ((twinPrimeInterval x y) \ T).card≤_ at this
    omega)
end TwinBrunSieve.Certificate90Fourier
