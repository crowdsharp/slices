import LovaszLocalLemmaDag.Specs

namespace LovaszLocalLemmaDag.ZeroEventsEmptyProductEliminator

theorem zero_events_lll_ok : Specs.ZeroEventsEmptyProductEliminatorSpec := by
  classical
  intro N P A dep x hP
  simp [hP]

#print axioms zero_events_lll_ok
end LovaszLocalLemmaDag.ZeroEventsEmptyProductEliminator
