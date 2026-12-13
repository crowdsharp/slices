import ToeplitzInscribedSquareDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace ToeplitzInscribedSquareDag.TranslationAndScalingToeplitzInvarianceAdapter


theorem trans_scale_toeplitz_inv_ok : ToeplitzInscribedSquareDag.Specs.TranslationAndScalingToeplitzInvarianceAdapterSpec := by
  intro γ c v hc h
  obtain ⟨a,b,d,e,ha,ha',hb,hb',hd,hd',he,he',hne,hcoords⟩ := h
  dsimp at hcoords ⊢
  obtain ⟨heq,deq⟩ := hcoords
  refine ⟨a,b,d,e,ha,ha',hb,hb',hd,hd',he,he',?_,?_⟩
  · intro eq
    apply hne
    funext i
    have hi : c * γ a i + v i = c * γ b i + v i := congrFun eq i
    exact mul_left_cancel₀ hc.ne' (add_right_cancel hi)
  · rw [heq.1,heq.2,deq.1,deq.2]
    constructor <;> constructor <;> ring

end ToeplitzInscribedSquareDag.TranslationAndScalingToeplitzInvarianceAdapter
