import ElZaharSauerDag.Specs

open scoped Classical

namespace ElZaharSauerDag.ColorGraphHomomorphismAdapter


theorem color_graph_hom_ok : ElZaharSauerDag.Specs.ColorGraphHomomorphismAdapterSpec := by
  intro n m G H cP hH hP
  exact ⟨fun u x => cP (u, x),
    fun u v huv x y hxy => hP (u, x) (v, y) ⟨huv, hxy⟩,
    fun f hf => hH ⟨f, hf⟩⟩

end ElZaharSauerDag.ColorGraphHomomorphismAdapter
