import SplayDynamicOptDag.Specs

open scoped Classical

namespace SplayDynamicOptDag.OfflineArboralCardAtLeastAccessesWitness


theorem offline_arboral_ge_m_ok : SplayDynamicOptDag.Specs.OfflineArboralCardAtLeastAccessesWitnessSpec := by
  intro n m X Y hY
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := Y) (fun t : Fin m => (X t, t)) (fun t _ => hY t)
    (fun _ _ _ _ e => congrArg Prod.snd e)
  simpa using hcard

end SplayDynamicOptDag.OfflineArboralCardAtLeastAccessesWitness
