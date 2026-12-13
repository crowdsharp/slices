/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (R : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mm/b47-mm-rank-4-4-4-strassen2/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RankFortyEight

/- Coefficients of the rational rank-48 scheme of Dumas, Pernet and Sedoglavic
   (arXiv:2506.13242), as tabulated by the Fast Matrix Multiplication catalogue.
   Its trace convention transposes the output coefficient matrix. -/

noncomputable def u : Fin 48 → Fin 4 → Fin 4 → ℝ :=
  ![
    ![![-1, 1, 1, 1], ![-1, 1, 1, 1], ![1, -1, -1, -1], ![-1, 1, 1, 1]],
    ![![-1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, -1, 0], ![0, 0, -1, 0]],
    ![![0, 0, -1, -1], ![0, 0, -1, -1], ![0, 0, 1, -1], ![0, 0, 1, -1]],
    ![![-1, -1, -1, 1], ![1, 1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, 1]],
    ![![1, 1, -1, 1], ![-1, -1, 1, -1], ![-1, -1, 1, -1], ![1, 1, -1, 1]],
    ![![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, 0, -1], ![0, 0, 0, -1]],
    ![![-1, -1, -1, 1], ![1, 1, 1, -1], ![-1, -1, -1, 1], ![1, 1, 1, -1]],
    ![![0, 0, 1, 1], ![0, 0, -1, -1], ![1, -1, 0, 0], ![1, -1, 0, 0]],
    ![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0]],
    ![![-1, -1, -1, 1], ![1, 1, 1, -1], ![1, 1, 1, -1], ![-1, -1, -1, 1]],
    ![![0, 1, 0, 1], ![-1, 0, 1, 0], ![0, 1, 0, 1], ![-1, 0, 1, 0]],
    ![![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]],
    ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, -1, 0]],
    ![![-1, 0, -1, 0], ![-1, 0, 1, 0], ![1, 0, 1, 0], ![-1, 0, 1, 0]],
    ![![-1, -1, 1, -1], ![1, 1, -1, 1], ![-1, -1, 1, -1], ![1, 1, -1, 1]],
    ![![1, 1, 0, 0], ![1, 1, 0, 0], ![-1, 1, 0, 0], ![-1, 1, 0, 0]],
    ![![-1, 1, 1, 1], ![-1, 1, 1, 1], ![1, -1, -1, -1], ![1, -1, -1, -1]],
    ![![0, 1, 0, 1], ![-1, 0, 1, 0], ![0, -1, 0, -1], ![1, 0, -1, 0]],
    ![![-1, 1, -1, -1], ![-1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, 1]],
    ![![0, 0, 1, 0], ![0, 0, -1, 0], ![0, 0, -1, 0], ![0, 0, 1, 0]],
    ![![1, 0, 1, 0], ![0, -1, 0, 1], ![1, 0, 1, 0], ![0, -1, 0, 1]],
    ![![0, 0, 0, -1], ![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, 0, -1]],
    ![![1, -1, 1, 1], ![-1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, 1]],
    ![![1, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, -1], ![0, 0, 1, -1]],
    ![![1, -1, 1, 1], ![1, -1, 1, 1], ![1, -1, 1, 1], ![-1, 1, -1, -1]],
    ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]],
    ![![0, 0, -1, -1], ![0, 0, -1, -1], ![-1, 1, 0, 0], ![1, -1, 0, 0]],
    ![![1, -1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, 1, 1], ![-1, 1, 1, 1]],
    ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]],
    ![![-1, 0, -1, 0], ![0, 1, 0, -1], ![1, 0, 1, 0], ![0, -1, 0, 1]],
    ![![-1, -1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, 1], ![1, 1, -1, 1]],
    ![![0, 0, 1, 1], ![0, 0, -1, -1], ![0, 0, -1, 1], ![0, 0, 1, -1]],
    ![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, -1, 1]],
    ![![1, -1, 1, 1], ![1, -1, 1, 1], ![1, -1, 1, 1], ![1, -1, 1, 1]],
    ![![0, -1, 0, 0], ![0, -1, 0, 0], ![0, -1, 0, 0], ![0, 1, 0, 0]],
    ![![0, 1, 0, 1], ![0, 1, 0, -1], ![0, 1, 0, 1], ![0, -1, 0, 1]],
    ![![0, -1, 0, 0], ![0, -1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]],
    ![![1, 1, 0, 0], ![-1, -1, 0, 0], ![-1, 1, 0, 0], ![1, -1, 0, 0]],
    ![![1, -1, -1, -1], ![1, -1, -1, -1], ![1, -1, -1, -1], ![1, -1, -1, -1]],
    ![![0, 0, 0, 1], ![0, 0, 0, -1], ![0, 0, 0, 1], ![0, 0, 0, -1]],
    ![![-1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0], ![-1, 0, 0, 0]],
    ![![1, 0, 1, 0], ![1, 0, -1, 0], ![1, 0, 1, 0], ![-1, 0, 1, 0]],
    ![![-1, -1, 1, -1], ![-1, -1, 1, -1], ![1, 1, -1, 1], ![-1, -1, 1, -1]],
    ![![1, 1, 1, -1], ![1, 1, 1, -1], ![1, 1, 1, -1], ![-1, -1, -1, 1]],
    ![![-1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, -1], ![0, 1, 0, -1]]]

noncomputable def v : Fin 48 → Fin 4 → Fin 4 → ℝ :=
  ![
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 0]],
    ![![0, 1, 0, 1], ![0, -1, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 0, -1, 0]],
    ![![1, 0, -1, -1], ![1, 0, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, 1]],
    ![![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0]],
    ![![1, 0, 0, -1], ![0, 0, 0, 0], ![1, 0, 0, -1], ![0, 0, 0, 0]],
    ![![-1, -1, 1, 1], ![1, 1, -1, -1], ![1, -1, -1, -1], ![1, -1, -1, -1]],
    ![![0, 1, 1, 1], ![0, 0, 0, 0], ![0, -1, -1, -1], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, -1]],
    ![![-1, -1, -1, 1], ![1, -1, -1, -1], ![1, 1, 1, -1], ![1, -1, -1, -1]],
    ![![1, 0, -1, -1], ![0, 0, 0, 0], ![-1, 0, 1, 1], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0]],
    ![![0, 1, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0]],
    ![![1, 0, 0, -1], ![0, 0, 0, 0], ![-1, 0, 0, 1], ![0, 0, 0, 0]],
    ![![0, -1, -1, 0], ![1, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]],
    ![![1, -1, -1, -1], ![1, 1, -1, 1], ![-1, 1, 1, 1], ![1, 1, -1, 1]],
    ![![0, 0, 0, 0], ![-1, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 1], ![0, 1, 0, 1]],
    ![![1, 1, 1, -1], ![-1, 1, 1, 1], ![1, 1, 1, -1], ![1, -1, -1, -1]],
    ![![0, 0, 0, 0], ![1, 0, -1, -1], ![0, 0, 0, 0], ![1, 0, -1, -1]],
    ![![1, 0, -1, -1], ![-1, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![1, 1, -1, -1], ![1, 1, -1, -1], ![-1, 1, 1, 1], ![1, -1, -1, -1]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -1, -1, -1], ![0, -1, -1, -1]],
    ![![0, -1, -1, 0], ![0, -1, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![-1, 1, 1, 1], ![1, -1, -1, -1], ![-1, -1, -1, -1], ![-1, -1, -1, -1]],
    ![![0, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -1, -1, 0], ![0, 1, 1, 0]],
    ![![1, 0, 0, -1], ![-1, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![-1, 1, 1, 1], ![-1, -1, 1, -1], ![-1, 1, 1, 1], ![1, 1, -1, 1]],
    ![![0, -1, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, -1], ![0, -1, 0, -1]],
    ![![1, -1, -1, -1], ![1, -1, -1, -1], ![1, 1, 1, 1], ![-1, -1, -1, -1]],
    ![![0, -1, -1, 0], ![0, 0, 0, 0], ![0, -1, -1, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, -1, -1, -1], ![0, 0, 0, 0], ![0, -1, -1, -1]],
    ![![0, 0, 0, 0], ![1, 0, -1, -1], ![0, 0, 0, 0], ![0, -1, -1, -1]],
    ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0]],
    ![![-1, 0, 0, 1], ![0, -1, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 1, 1, 0], ![0, 0, 0, 0], ![0, -1, -1, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, -1], ![1, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]],
    ![![-1, 0, 1, 1], ![0, 0, 0, 0], ![0, -1, -1, -1], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -1, -1, -1], ![0, 1, 1, 1]],
    ![![1, 0, -1, 0], ![1, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]]]

noncomputable def w : Fin 48 → Fin 4 → Fin 4 → ℝ :=
  ![
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![(1/4), (-1/4), 0, (1/4)], ![(-1/4), (1/4), 0, (-1/4)]],
    ![![(-1/2), 0, 0, (-1/2)], ![(1/2), 0, 0, (1/2)], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, (-1/2), (1/2), 0], ![0, 0, 0, 0], ![0, (-1/2), (1/2), 0]],
    ![![0, (-1/2), (1/4), (1/4)], ![0, (-1/2), (1/4), (1/4)], ![0, 0, (1/4), (-1/4)], ![0, 0, (1/4), (-1/4)]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, (1/4)], ![0, 0, 0, (1/4)]],
    ![![0, 0, 0, 0], ![(1/4), (-1/4), (1/4), 0], ![0, 0, 0, 0], ![(-1/4), (1/4), (-1/4), 0]],
    ![![0, (1/2), 0, (-1/2)], ![0, 0, 0, 0], ![0, (-1/2), 0, (1/2)], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, (-1/4)], ![0, 0, 0, 0], ![0, 0, 0, (-1/4)]],
    ![![(1/8), (-1/8), (-1/8), (1/8)], ![(-1/8), (1/8), (1/8), (-1/8)], ![(1/8), (-1/8), (1/8), (1/8)], ![(1/8), (-1/8), (1/8), (1/8)]],
    ![![(1/2), 0, 0, (1/2)], ![0, 0, 0, 0], ![(1/2), 0, 0, (1/2)], ![0, 0, 0, 0]],
    ![![0, 0, 0, (-1/4)], ![0, 0, 0, 0], ![0, 0, 0, (1/4)], ![0, 0, 0, 0]],
    ![![(1/4), (-1/4), (1/8), (1/8)], ![0, 0, (1/8), (-1/8)], ![(1/4), (-1/4), (1/8), (1/8)], ![0, 0, (1/8), (-1/8)]],
    ![![0, (-1/2), (1/2), 0], ![0, 0, 0, 0], ![0, (-1/2), (1/2), 0], ![0, 0, 0, 0]],
    ![![0, (1/2), (-1/2), 0], ![0, (1/2), (-1/2), 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![(1/4), (-1/4), (1/4), (1/4)], ![(-1/4), (-1/4), (1/4), (-1/4)], ![(-1/4), (1/4), (-1/4), (-1/4)], ![(-1/4), (-1/4), (1/4), (-1/4)]],
    ![![(-1/4), (1/4), (-1/4), 0], ![0, 0, 0, 0], ![(-1/4), (1/4), (-1/4), 0], ![0, 0, 0, 0]],
    ![![0, 0, (-1/4), (1/4)], ![0, 0, (-1/4), (1/4)], ![(1/2), 0, (1/4), (1/4)], ![(1/2), 0, (1/4), (1/4)]],
    ![![0, 0, 0, 0], ![(1/4), (-1/4), 0, (1/4)], ![0, 0, 0, 0], ![(-1/4), (1/4), 0, (-1/4)]],
    ![![0, 0, (-1/8), (1/8)], ![(-1/4), (1/4), (-1/8), (-1/8)], ![0, 0, (1/8), (-1/8)], ![(1/4), (-1/4), (1/8), (1/8)]],
    ![![0, 0, (1/4), 0], ![0, 0, 0, 0], ![0, 0, (-1/4), 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, (-1/2), (1/2), 0], ![0, (1/2), (-1/2), 0]],
    ![![0, 0, (1/8), (-1/8)], ![0, 0, (-1/8), (-1/8)], ![0, 0, (1/8), (-1/8)], ![0, 0, (-1/8), (-1/8)]],
    ![![0, 0, 0, 0], ![0, (1/2), 0, (-1/2)], ![0, 0, 0, 0], ![0, (-1/2), 0, (1/2)]],
    ![![0, 0, (-1/4), 0], ![0, 0, (1/4), 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![(-1/8), (1/8), (-1/8), (-1/8)], ![(1/8), (-1/8), (1/8), (1/8)], ![(-1/8), (1/8), (-1/8), (1/8)], ![(-1/8), (1/8), (-1/8), (1/8)]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, (-1/4), 0], ![0, 0, (1/4), 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![(-1/2), 0, (-1/2), 0], ![(-1/2), 0, (-1/2), 0]],
    ![![(1/8), (-1/8), (1/8), (1/8)], ![(1/8), (-1/8), (1/8), (1/8)], ![(1/8), (-1/8), (-1/8), (1/8)], ![(-1/8), (1/8), (1/8), (-1/8)]],
    ![![(1/4), (-1/4), 0, (1/4)], ![(-1/4), (1/4), 0, (-1/4)], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, (1/2), 0, (-1/2)], ![0, (1/2), 0, (-1/2)], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![(-1/2), 0, (-1/2), 0], ![(1/2), 0, (1/2), 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, (-1/8), (-1/8)], ![0, 0, (1/8), (-1/8)], ![0, 0, (1/8), (1/8)], ![0, 0, (-1/8), (1/8)]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![(1/4), (-1/4), (1/4), 0], ![(1/4), (-1/4), (1/4), 0]],
    ![![0, 0, (1/4), (-1/4)], ![0, 0, (-1/4), (1/4)], ![0, (-1/2), (1/4), (1/4)], ![0, (1/2), (-1/4), (-1/4)]],
    ![![(1/8), (-1/8), (1/8), (-1/8)], ![(1/8), (-1/8), (1/8), (-1/8)], ![(1/8), (-1/8), (1/8), (1/8)], ![(-1/8), (1/8), (-1/8), (-1/8)]],
    ![![0, 0, 0, 0], ![0, 0, (-1/4), 0], ![0, 0, 0, 0], ![0, 0, (-1/4), 0]],
    ![![0, 0, 0, 0], ![(1/2), 0, (1/2), 0], ![0, 0, 0, 0], ![(-1/2), 0, (-1/2), 0]],
    ![![(-1/4), (1/4), (-1/4), (-1/4)], ![(1/4), (1/4), (1/4), (-1/4)], ![(-1/4), (1/4), (-1/4), (-1/4)], ![(-1/4), (-1/4), (-1/4), (1/4)]],
    ![![(-1/2), 0, (-1/2), 0], ![0, 0, 0, 0], ![(1/2), 0, (1/2), 0], ![0, 0, 0, 0]],
    ![![(-1/2), 0, (-1/4), (-1/4)], ![(1/2), 0, (1/4), (1/4)], ![0, 0, (1/4), (-1/4)], ![0, 0, (-1/4), (1/4)]],
    ![![(-1/4), (1/4), 0, (-1/4)], ![0, 0, 0, 0], ![(-1/4), (1/4), 0, (-1/4)], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, (1/2), 0, (-1/2)], ![0, (-1/2), 0, (1/2)]],
    ![![0, 0, 0, 0], ![(-1/2), 0, 0, (-1/2)], ![0, 0, 0, 0], ![(-1/2), 0, 0, (-1/2)]],
    ![![(-1/4), (-1/4), (1/4), (-1/4)], ![(1/4), (-1/4), (1/4), (1/4)], ![(-1/4), (-1/4), (1/4), (-1/4)], ![(-1/4), (1/4), (-1/4), (-1/4)]],
    ![![(-1/4), (1/4), (-1/4), 0], ![(-1/4), (1/4), (-1/4), 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, (-1/4)], ![0, 0, 0, (-1/4)], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 0], ![(1/2), 0, 0, (1/2)], ![(1/2), 0, 0, (1/2)]],
    ![![(1/4), (1/4), (1/4), (-1/4)], ![(-1/4), (1/4), (-1/4), (-1/4)], ![(-1/4), (-1/4), (-1/4), (1/4)], ![(-1/4), (1/4), (-1/4), (-1/4)]]]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell00 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 0 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 0 j * B j 0 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 0 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell01 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 0 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 0 j * B j 1 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 0 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell02 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 0 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 0 j * B j 2 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 0 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell03 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 0 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 0 j * B j 3 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 0 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell10 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 1 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 1 j * B j 0 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 1 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell11 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 1 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 1 j * B j 1 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 1 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell12 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 1 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 1 j * B j 2 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 1 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell13 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 1 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 1 j * B j 3 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 1 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell20 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 2 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 2 j * B j 0 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 2 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell21 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 2 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 2 j * B j 1 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 2 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell22 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 2 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 2 j * B j 2 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 2 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell23 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 2 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 2 j * B j 3 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 2 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell30 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 3 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 3 j * B j 0 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 3 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell31 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 3 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 3 j * B j 1 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 3 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell32 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 3 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 3 j * B j 2 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 3 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell33 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 48, w t 3 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ j : Fin 4, A 3 j * B j 3 := by
  let X (t : Fin 48) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 48) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 48, w t 3 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v]
  ring

end RankFortyEight

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of an explicit rank-`r` bilinear tensor decomposition
    for `4×4` by `4×4` matrix multiplication over `ℝ` with `r ≤ R`. -/
def target_pred (R : ℝ) : Prop :=
  ∃ (r : ℕ)
    (U : Fin r → Fin 4 → Fin 4 → ℝ)
    (V : Fin r → Fin 4 → Fin 4 → ℝ)
    (W : Fin r → Fin 4 → Fin 4 → ℝ),
    (r : ℝ) ≤ R ∧
    ∀ (A : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ)
      (i : Fin 4) (k : Fin 4),
      (∑ t : Fin r,
        W t i k * (∑ a : Fin 4, ∑ b : Fin 4, U t a b * A a b) *
          (∑ b : Fin 4, ∑ c : Fin 4, V t b c * B b c)) =
      ∑ j : Fin 4, A i j * B j k

theorem target_bound : target_pred (48 : ℝ) := by
  refine ⟨48, RankFortyEight.u, RankFortyEight.v, RankFortyEight.w, by norm_num, ?_⟩
  intro A B i k
  fin_cases i <;> fin_cases k
  · exact RankFortyEight.cell00 A B
  · exact RankFortyEight.cell01 A B
  · exact RankFortyEight.cell02 A B
  · exact RankFortyEight.cell03 A B
  · exact RankFortyEight.cell10 A B
  · exact RankFortyEight.cell11 A B
  · exact RankFortyEight.cell12 A B
  · exact RankFortyEight.cell13 A B
  · exact RankFortyEight.cell20 A B
  · exact RankFortyEight.cell21 A B
  · exact RankFortyEight.cell22 A B
  · exact RankFortyEight.cell23 A B
  · exact RankFortyEight.cell30 A B
  · exact RankFortyEight.cell31 A B
  · exact RankFortyEight.cell32 A B
  · exact RankFortyEight.cell33 A B

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
