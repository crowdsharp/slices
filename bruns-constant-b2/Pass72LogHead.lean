import Pass72Head
import Pass71Logs

namespace TwinBrunSieve.Certificate72
theorem log_enclosed : Enclosed (fun n => Real.log n) := by
  intro p hp _
  exact Certificate71.log_bounds (n:=p) (by omega)

theorem log_head_bounds : Bounds (fun n => Real.log n) 179999
    ⟨451370836841058,451370852397159,4236907745739963,4236908067064093,660162096918415⟩ :=
  checked_head log_enclosed
end TwinBrunSieve.Certificate72


