import HarborthIntegerPlanarDag.Specs

namespace HarborthIntegerPlanarDag.SubgraphEdgeDeletionHarborthAdapter

open HarborthIntegerPlanarDag.Specs

theorem subgraph_del_harborth_ok : SubgraphEdgeDeletionHarborthAdapterSpec := by
  intro n adj₁ adj₂ p len hsub ⟨hinj, hedge, hvert⟩ hlen
  refine ⟨⟨hinj, ?_, ?_⟩, fun u v huv => hlen u v (hsub u v huv)⟩
  · intro a b c d hab hcd hne h₁ h₂
    exact hedge a b c d hab hcd hne (hsub a b h₁) (hsub c d h₂)
  · intro u v w huv hwu hwv h
    exact hvert u v w huv hwu hwv (hsub u v h)

#print axioms subgraph_del_harborth_ok

end HarborthIntegerPlanarDag.SubgraphEdgeDeletionHarborthAdapter
