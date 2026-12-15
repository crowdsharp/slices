import GibbardSatterthwaiteDag.Specs
namespace GibbardSatterthwaiteDag.ReductionGate
open GibbardSatterthwaiteDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro one two step n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro m _ hm f honto hstrategy
      exact ⟨0, one m hm f honto hstrategy⟩
    | succ n =>
      cases n with
      | zero => intro m _; exact two m
      | succ n =>
        intro m _
        exact step two (n + 2) (by omega) (fun m => ih m (by omega)) m
#print axioms reduction_gate_ok
end GibbardSatterthwaiteDag.ReductionGate
