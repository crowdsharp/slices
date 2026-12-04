import Pass72LossValue
import Pass72Product
import Pass72Endpoints

namespace TwinBrunSieve.Certificate72
open Certificate70
attribute [local irreducible] twinPrefix
theorem prefix_lower_1800005 : (660161795610834:ℝ)/10^15 ≤ twinPrefix 1800005 :=
  finite_prefix_transfer (x:=twinPrefix 179999) (y:=twinPrefix 1800005) prefix_lower_179999 finite_product_loss

end TwinBrunSieve.Certificate72
