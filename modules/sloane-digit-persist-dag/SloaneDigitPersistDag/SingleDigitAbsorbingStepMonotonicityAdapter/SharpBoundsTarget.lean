import SloaneDigitPersistDag.Specs

open scoped Classical

namespace SloaneDigitPersistDag.SingleDigitAbsorbingStepMonotonicityAdapter


theorem single_digit_absorb_persist_ok : SloaneDigitPersistDag.Specs.SingleDigitAbsorbingStepMonotonicityAdapterSpec := by
  intro n k hk hsmall
  have he : 11 = (11 - k) + k := by omega
  nth_rw 1 [he]
  rw [Function.iterate_add_apply, Function.iterate_fixed]
  · exact hsmall
  · simp [Specs.digitProd10, hsmall]

end SloaneDigitPersistDag.SingleDigitAbsorbingStepMonotonicityAdapter
