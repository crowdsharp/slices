import LittlewoodDiophantineDag.Specs

open scoped Classical

namespace LittlewoodDiophantineDag.RationalCoordinateLittlewoodEliminator


theorem rational_coord_littlewood_ok : LittlewoodDiophantineDag.Specs.RationalCoordinateLittlewoodEliminatorSpec := by

  rintro α β ε hε ⟨p,q,hq,h | h⟩
  · exact ⟨q,hq,p,0,by simpa [h] using hε⟩
  · exact ⟨q,hq,0,p,by simpa [h] using hε⟩


end LittlewoodDiophantineDag.RationalCoordinateLittlewoodEliminator
