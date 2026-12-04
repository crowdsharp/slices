import Lake

open Lake DSL

package EulerCell_Lean419_SourceRepo where
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := #["-s262144", "-DmaxRecDepth=200000"]
  weakLeanArgs := #["-j1", "-DElab.async=false"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "c44e0c8ee63ca166450922a373c7409c5d26b00b"

lean_lib EulerCellFrozen where
  roots := #[
    `JacobsthalFormal.EntireDiskZeroCountV224,
    `JacobsthalFormal.EntireFiniteFactorV224,
    `JacobsthalFormal.EntireZeroMultiplicityV224,
    `JacobsthalFormal.MertensDirichletCorrectionV224,
    `JacobsthalFormal.MertensDirichletEulerV224,
    `JacobsthalFormal.MertensInfiniteCorrectionV224,
    `JacobsthalFormal.SupportAbelBoundsV215,
    `JacobsthalFormal.SupportAbelIdentityV215,
    `JacobsthalFormal.SupportPrimeHarmonicV215,
    `JacobsthalFormal.ZetaContinuationBoundsV224,
    `JacobsthalFormal.ZetaCriticalStripZeroCountV225,
    `JacobsthalFormal.ZetaDirichletPhaseV224,
    `JacobsthalFormal.ZetaEulerCellV224,
    `JacobsthalFormal.ZetaEulerContinuationV224,
    `JacobsthalFormal.ZetaExplicitRightHalfPlaneV224,
    `JacobsthalFormal.ZetaFourthOrderContinuationV227,
    `JacobsthalFormal.ZetaLocalZeroCountV224,
    `JacobsthalFormal.ZetaLogDerivativePositivityV224,
    `JacobsthalFormal.ZetaSecondOrderCellV225,
    `JacobsthalFormal.ZetaSecondOrderContinuationV225
  ]
  leanOptions := #[⟨`autoImplicit, true⟩]

lean_lib EulerCellOverlays where
  roots := #[
    `V5MoebiusCenter,
    `V6FourthOrderStripCaps,
    `V6SquarefreeCenter
  ]

@[default_target]
lean_lib SharpBoundsTarget
