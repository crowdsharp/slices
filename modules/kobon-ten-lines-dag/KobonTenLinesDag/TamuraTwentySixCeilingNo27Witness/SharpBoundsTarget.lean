import KobonTenLinesDag.Specs

namespace KobonTenLinesDag.TamuraTwentySixCeilingNo27Witness

theorem tamura_26_ceil_kobon_ok : Specs.TamuraTwentySixCeilingNo27WitnessSpec := by
  change (3 * 27 : ℕ) > 10 * (10 - 2)
  decide

end KobonTenLinesDag.TamuraTwentySixCeilingNo27Witness

#print axioms KobonTenLinesDag.TamuraTwentySixCeilingNo27Witness.tamura_26_ceil_kobon_ok
