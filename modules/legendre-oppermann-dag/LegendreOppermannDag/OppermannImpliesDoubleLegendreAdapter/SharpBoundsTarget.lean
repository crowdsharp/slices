import LegendreOppermannDag.Specs

open scoped Classical

namespace LegendreOppermannDag.OppermannImpliesDoubleLegendreAdapter


theorem oppermann_double_legendre_ok : LegendreOppermannDag.Specs.OppermannImpliesDoubleLegendreAdapterSpec := by

  intro n hn h₀ h₁
  obtain ⟨q,hqL,hqU,hqP⟩ := h₀.2
  obtain ⟨p,hpL,hpU,hpP⟩ := h₁.1
  rw [Nat.add_sub_cancel] at hpL
  exact ⟨q,p,hqL,hqU.trans (by simpa only [Nat.mul_comm] using hpL),hpU,hqP,hpP⟩


end LegendreOppermannDag.OppermannImpliesDoubleLegendreAdapter
