import AndrewsCurtisDag.Specs

open scoped Classical

namespace AndrewsCurtisDag.TwoPlusGeneratorsAndrewsCurtisGate


theorem n2_plus_andrews_curtis_gate_ok : AndrewsCurtisDag.Specs.TwoPlusGeneratorsAndrewsCurtisGateSpec := by
  intro hone hmany n r hn hr
  by_cases heq : n = 1
  · subst n
    exact hone r hr
  · exact hmany n r (by omega) hr

end AndrewsCurtisDag.TwoPlusGeneratorsAndrewsCurtisGate
