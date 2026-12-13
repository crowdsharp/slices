import ThomassenLineGraphDag.Specs

namespace ThomassenLineGraphDag.LineGraphAlwaysClawFreeWitness

theorem line_graph_claw_free_ok : Specs.LineGraphAlwaysClawFreeWitnessSpec := by
  intro m E he hinj c u v w hcu hcv hcw huv hvw huw
  obtain ⟨_,a,ha⟩ := hcu
  obtain ⟨_,b,hb⟩ := hcv
  obtain ⟨_,d,hd⟩ := hcw
  have ha' := Finset.mem_inter.mp ha
  have hb' := Finset.mem_inter.mp hb
  have hd' := Finset.mem_inter.mp hd
  by_cases hab : a = b
  · exact Or.inl ⟨hinj.ne huv,a,Finset.mem_inter.mpr ⟨ha'.2,hab.symm ▸ hb'.2⟩⟩
  by_cases hbd : b = d
  · exact Or.inr (Or.inl ⟨hinj.ne hvw,b,Finset.mem_inter.mpr ⟨hb'.2,hbd.symm ▸ hd'.2⟩⟩)
  by_cases had : a = d
  · exact Or.inr (Or.inr ⟨hinj.ne huw,a,Finset.mem_inter.mpr ⟨ha'.2,had.symm ▸ hd'.2⟩⟩)
  have hc : 2 < (E c).card := Finset.two_lt_card_iff.mpr ⟨a,b,d,ha'.1,hb'.1,hd'.1,hab,had,hbd⟩
  rw [he c] at hc
  omega

#print axioms line_graph_claw_free_ok
end ThomassenLineGraphDag.LineGraphAlwaysClawFreeWitness
