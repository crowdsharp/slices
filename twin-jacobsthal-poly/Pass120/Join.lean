import Pass120.Anchor
import Pass116.Chain1200552
namespace Subcubic.Pass120
open Pass110 Pass111 Oppermann
theorem joined_ledger : FineValid 1200552
    ⟨40105592655774932,40105593153151094,13998292008790756685,13998292009192756686,
     561485000000000000000000000000000000,true⟩ :=
  Pass116.ledger1200552 ledger1010600

theorem partial1200552 {z u : ℝ} (hz : 100000≤z) (hb : z≤1200552) (hu : 3≤u) (huz : u<z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z/Real.log u :=
  partial_interval_100000 joined_ledger rfl hz (by simpa using hb) hu huz
end Subcubic.Pass120
