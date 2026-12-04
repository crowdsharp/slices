import Subcubic.Wheel210Certificates
import BrunTitchmarsh.SieveWeights

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
noncomputable alias sieveSupport := BrunTitchmarsh.sieveSupport
theorem mem_sieveSupport {M W n : ℕ} :
    n ∈ sieveSupport M W ↔ n ≤ W ∧ Squarefree n ∧ n.Coprime M := by
  apply BrunTitchmarsh.mem_sieveSupport <;> assumption

noncomputable alias sieveUpsilon := BrunTitchmarsh.sieveUpsilon
end Subcubic.Wheel210.BT
