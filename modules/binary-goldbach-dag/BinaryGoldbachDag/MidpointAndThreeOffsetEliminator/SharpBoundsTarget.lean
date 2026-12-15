import BinaryGoldbachDag.Specs

open scoped Classical

namespace BinaryGoldbachDag.MidpointAndThreeOffsetEliminator


theorem midpoint_three_offset_ok : BinaryGoldbachDag.Specs.MidpointAndThreeOffsetEliminatorSpec := by
  intro n _ h
  rcases h with hp | ⟨hn,hp⟩
  · exact ⟨n,n,hp,hp,by omega⟩
  · exact ⟨3,2*n-3,Nat.prime_three,hp,by omega⟩

end BinaryGoldbachDag.MidpointAndThreeOffsetEliminator
