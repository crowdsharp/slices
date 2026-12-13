import DavisKahanDag.Specs

open scoped Classical

namespace DavisKahanDag.ReductionGate


theorem reduction_gate_ok : DavisKahanDag.Specs.ReductionGateSpec := by
  intro localization projection norm_bound
  refine ⟨localization, ?_⟩
  intro n A E u u_hat lam₁ lam_hat γ _ hu hu_hat heu heu_hat hδ gap
  obtain ⟨w, horth, hsq, hres⟩ := projection n A E u u_hat lam₁ lam_hat hu hu_hat heu heu_hat
  have hgap := gap w horth
  rw [hsq, mul_comm (γ ^ 2)] at hgap
  simp_rw [hres] at hgap
  exact hgap.trans (norm_bound n (fun i => ∑ j : Fin n, E i j * u_hat j)
    u_hat (lam_hat - lam₁) hu_hat hδ)

end DavisKahanDag.ReductionGate
