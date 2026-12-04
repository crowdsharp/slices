import Pass104.W7x260B0
import Pass104.W7x260B1
import Pass104.W7x260B2
import Pass104.W7x260B3
import Pass104.W7x260B4
namespace Subcubic.Pass104.W7x260
open Pass99 Numeric
set_option maxRecDepth 16000
private theorem all_rows : AllRows checks 0 480 :=
  (join (join block0 block96) (join block192 (join block288 block384)))

theorem certified : Certified table budget := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun j => (all_rows j (Nat.zero_le _) j.isLt).1, by decide +kernel⟩

theorem fits (j : Fin 480) : Fits table j (260*23025/10000) (750*23026/10000) (mode j) :=
  (all_rows j (Nat.zero_le _) j.isLt).2

end Subcubic.Pass104.W7x260
