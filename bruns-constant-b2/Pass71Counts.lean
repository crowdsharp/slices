import Pass71Mask
import Pass70Prefix

namespace TwinBrunSieve.Certificate71

def countHead : ℕ → ℕ
  | 0 => 0
  | n+1 => countHead n + if (n+1).Prime then 1 else 0

end TwinBrunSieve.Certificate71
