import EuclidMullinDag.Specs
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace EuclidMullinDag.FirstSevenEuclidMullinTermsShard


theorem euclid_mullin_0_to_6_ok : EuclidMullinDag.Specs.FirstSevenEuclidMullinTermsShardSpec := by
  norm_num [Specs.FirstSevenEuclidMullinTermsShardSpec, Specs.euclidMullin, Specs.euclidMullinProd]

end EuclidMullinDag.FirstSevenEuclidMullinTermsShard
