import DilworthErdosSzekeresDag.Specs

open scoped Classical

namespace DilworthErdosSzekeresDag.ZeroParameterSingletonSubseqEliminator


theorem zero_param_subseq_ok : DilworthErdosSzekeresDag.Specs.ZeroParameterSingletonSubseqEliminatorSpec := by
  intro a b x h
  rcases h with ha | hb
  · subst a
    left
    refine ⟨fun _ => 0, ?_, fun _ _ _ => le_rfl⟩
    intro i j hij
    change i.val < j.val at hij
    have hj := j.isLt
    omega
  · subst b
    right
    refine ⟨fun _ => 0, ?_, ?_⟩ <;> intro i j hij <;> change i.val < j.val at hij <;> have hj := j.isLt <;> omega

end DilworthErdosSzekeresDag.ZeroParameterSingletonSubseqEliminator
