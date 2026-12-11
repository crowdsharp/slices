import Lib.General.Analysis.HolomorphicIntegral
import New.RealPlace.FrameNorm

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Definition of open-cell section, its domain, differentiability, norm and derivative
bounds. -/

noncomputable section


open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape
variable {𝔰 : Shape} (x) (Z : 𝔰.FrameMat)

/-- For a complex n×n matrix Z, n = ϱ + 1 the length of the frame, the last diagonal entry ξ of
Z⁻¹. -/
def invCorner := Z⁻¹ 𝔰.top 𝔰.top

/-- The set Ω of invertible complex (ϱ+1)×(ϱ+1) matrices Z such that the last diagonal entry ξ
of Z⁻¹ satisfies |ξ| < 1. -/
def Shape.openCell := {Z : 𝔰.FrameMat | det Z ≠ 0 ∧ ‖invCorner Z‖ < 1}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number 1 − |ξ|², ξ the last diagonal entry of
Z⁻¹. -/
def cornerDefect := 1 - ‖invCorner Z‖ ^ 2

/-- Z lies in Ω (`Shape.openCell`), and ‖Z‖, ‖Z⁻¹‖ (operator norms) and δ^{−1/2} are at most P,
where δ = 1 − |ξ|², ξ the last diagonal entry of Z⁻¹. -/
def IsBoundedInCell P := Z ∈ openCell ∧ ‖Z⁻¹‖ ≤ P ∧ ‖Z‖ ≤ P ∧ (√(cornerDefect Z))⁻¹ ≤ P

/-- For a complex number x, the (ϱ+1)×(ϱ+1) diagonal matrix diag(1, …, 1, x). -/
def diagLast : 𝔰.FrameMat := diagonal (snoc 1 x)

variable (W := Zᴴ) (s := (1 - invCorner Z * invCorner W).sqrt)

/-- For Z and W (by default Zᴴ), the matrix with last row (0, …, 0, −1) and other entries
−(W⁻¹)_{a,last}(Z⁻¹)_{last,b}, halved unless b is last. -/
def sectionCoeff := diagLast (𝔰 := 𝔰) 0 - 1 - diagLast (𝔰 :=
  𝔰) 0 * W⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹ * diagLast (𝔰 := 𝔰) 2

/-- The matrix (F·Y + F'·diag(1, …, 1, s))·Z, with F the frame, F' = (e*₁, …, e*_ϱ, x_{k₀}), Y =
`sectionCoeff`; its columns are the images of the frame under γ_Z. -/
def sectionFrame := (𝔰.frameCols * sectionCoeff Z W + 𝔰.dualFrameCols * @diagLast 𝔰 s) * Z

/-- The matrix 1 − FFᴴ − F'F'ᴴ + SFᴴ + (FW⁻¹ − S·Y(W, Z))·diag(1, …, 1, s⁻¹)·F'ᴴ, with S =
`sectionFrame`, Y = `sectionCoeff`; by default W = Zᴴ, s = √δ. -/
def sectionMatrix := 1 + (sectionFrame Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ + ((𝔰.frameCols * W⁻¹ -
  sectionFrame Z W * sectionCoeff W Z) * @diagLast 𝔰 s⁻¹ - 𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ

variable {Z} (h : Z ∈ 𝔰.openCell)
attribute [local simp] gramDiscReal frameDisc cornerDefect mul_conj' forall_fin_succ' diagLast
  l2_opNorm_conjTranspose openCell invCorner
  dist_eq_norm isUnit_iff_isUnit_det slitPlane_ne_zero mem_slitPlane_of_norm_lt_one Complex.sqrt
attribute [local simp ←] conjTranspose_nonsing_inv ofReal_pow

lemma gramDiscReal_eq (h : det Z ≠ 0) : gramDiscReal Z = ‖det Z‖ ^ 2 * cornerDefect Z := by
  simp [Z.inv_def, adjugate_fin_succ_eq_det_submatrix', field]; rfl

lemma mem_openCell_iff :
  Z ∈ openCell ↔ 0 < gramDiscReal Z := by by_cases Z.det = 0 <;> simp_all [↓gramDiscReal_eq]

@[fun_prop] lemma continuous_gramDiscReal :
  Continuous (@gramDiscReal 𝔰) := by fun_prop [gramDiscReal, frameDisc, leadingMinor]

/-- The open cell, the domain of the double coset section, is an open set. -/
lemma isOpen_openCell : IsOpen 𝔰.openCell := by
  convert (isOpen_Ioi (a := (0 : ℝ))).preimage (@continuous_gramDiscReal 𝔰) using 1
  exact Set.ext fun _ => mem_openCell_iff

include h

set_option maxHeartbeats 4000000 in
lemma differentiableAt_sectionMatrix_uncurry (o : W ∈ openCell) :
  DifferentiableAt ℂ (sectionMatrix · ·).uncurry (Z, W) := by
  let P := 𝔰.FrameMat × 𝔰.FrameMat
  have hEntry {F : P → 𝔰.FrameMat} (hf : DifferentiableAt ℂ F (Z,W)) (i j) :
      DifferentiableAt ℂ (fun p => F p i j) (Z,W) := by fun_prop
  have dInv {F : P → 𝔰.FrameMat} (hf : DifferentiableAt ℂ F (Z,W))
      (h0 : det (F (Z,W)) ≠ 0) (i j) : DifferentiableAt ℂ (fun p => (F p)⁻¹ i j) (Z,W) := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact hEntry (hf.inverse (by simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using h0)) i j
  have h₁ := dInv (F := Prod.fst) differentiableAt_fst h.1
  have h₂ := dInv (F := Prod.snd) differentiableAt_snd o.1
  have hp : ‖invCorner Z * invCorner W‖ < 1 :=
    (norm_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h.2 o.2.le)
  have hslit : 1 - invCorner Z * invCorner W ∈ slitPlane := by
    simpa only [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one
      (z := -(invCorner Z * invCorner W)) (by simpa only [norm_neg] using hp)
  have hd : DifferentiableAt ℂ (fun p : P => 1 - invCorner p.1 * invCorner p.2) (Z,W) :=
    ((h₁ 𝔰.top 𝔰.top).mul (h₂ 𝔰.top 𝔰.top)).const_sub 1
  have hS : DifferentiableAt ℂ (fun p : P => (1 - invCorner p.1 * invCorner p.2).sqrt) (Z,W) :=
    DifferentiableAt.comp (Z,W) (g := fun z : ℂ => z ^ ((2 : ℂ)⁻¹))
      (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.differentiableAt hd
  have hS' := hS.inv (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hslit)))
  have hdg i j : Differentiable ℂ (@diagLast 𝔰 · i j) := by
    by_cases hij : i = j
    · subst j
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [diagLast, diagonal]
    · simp [diagLast, diagonal, hij]
  let D {m n : Type} (F : P → Matrix m n ℂ) : Prop :=
    ∀ i j, DifferentiableAt ℂ (fun p => F p i j) (Z, W)
  have dDiag {f : P → ℂ} (hf : DifferentiableAt ℂ f (Z,W)) :
      D (fun p => diagLast (𝔰 := 𝔰) (f p)) :=
    fun i j => (hdg i j).differentiableAt.comp _ hf
  have dconst {m n : Type} (A : Matrix m n ℂ) : D (fun _ => A) :=
    fun _ _ => differentiableAt_const _
  have dadd {m n : Type} {F G : P → Matrix m n ℂ} (hf : D F) (hg : D G) :
      D (fun p => F p + G p) := fun i j => (hf i j).add (hg i j)
  have dsub {m n : Type} {F G : P → Matrix m n ℂ} (hf : D F) (hg : D G) :
      D (fun p => F p - G p) := fun i j => (hf i j).sub (hg i j)
  have dmul {m n k : Type} [Fintype k] {F : P → Matrix m k ℂ} {G : P → Matrix k n ℂ}
      (hf : D F) (hg : D G) : D (fun p => F p * G p) :=
    fun i j => DifferentiableAt.fun_sum fun a _ => (hf i a).mul (hg a j)
  have dc {F G : P → 𝔰.FrameMat} (hf : D (fun p => (F p)⁻¹))
      (hg : D (fun p => (G p)⁻¹)) : D (fun p => sectionCoeff (F p) (G p)) := by
    unfold sectionCoeff
    exact dsub (dsub (dconst _) (dconst _))
      (dmul (dmul (dmul (dmul (dconst _) hg) (dconst _)) hf) (dconst _))
  have dF : D (fun p : P => sectionFrame p.1 p.2 (1 - invCorner p.1 * invCorner p.2).sqrt) := by
    unfold sectionFrame
    exact dmul (dadd (dmul (dconst _) (dc h₁ h₂)) (dmul (dconst _) (dDiag hS))) (hEntry (F := Prod.fst) differentiableAt_fst)
  have dM : D (fun p : P => sectionMatrix p.1 p.2 (1 - invCorner p.1 * invCorner p.2).sqrt) := by
    unfold sectionMatrix
    exact dadd (dadd (dconst _) (dmul (dsub dF (dconst _)) (dconst _)))
      (dmul (dsub (dmul (dsub (dmul (dconst _) h₂) (dmul dF (dc h₂ h₁))) (dDiag hS')) (dconst _)) (dconst _))
  exact differentiableAt_pi.2 fun i => differentiableAt_pi.2 (dM i)

lemma cornerDefect_pos : 0 < cornerDefect Z := by aesop

@[simp] lemma sqrt_eq_sqrt_cornerDefect : (1 - invCorner Z * invCorner Zᴴ).sqrt = √(cornerDefect
  Z) := by simp_all [sqrt_eq_rpow, ofReal_cpow, le_of_lt]

/-- For Z in the open set Ω (Z invertible, with last diagonal entry of Z⁻¹ of absolute value
less than 1), the matrix-valued map `sectionMatrix`, as a function of its matrix argument,
is real-differentiable at Z. -/
lemma differentiableAt_sectionMatrix : DifferentiableAt ℝ sectionMatrix Z :=
  .comp Z (f := fun Z ↦ (Z, star Z))
  ((differentiableAt_sectionMatrix_uncurry Zᴴ h (by simpa)).restrictScalars ℝ) (by fun_prop)

omit h in
/-- Let r > 0, P ≥ 8, and let every y within r of Z lie in Ω with ‖y⁻¹‖, ‖y‖, δ(y)^{−1/2} ≤ P.
Then the matrix of γ_Z has norm ≤ P¹², and its real derivative in Z has norm ≤ 2P¹²/r. -/
lemma norm_sectionMatrix_le (_ : Z ∈ 𝔰.openCell) {P r} (hr : 0 < r) (hP : 8 ≤ P)
  (H : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
  ‖sectionMatrix Z‖ ≤ P ^ 12 ∧ ‖fderiv ℝ sectionMatrix Z‖ ≤ 2 * P ^ 12 / r :=
  have b {x y} (hp : (x, y) ∈ ball (Z, Zᴴ) r) : _ ∧ ‖sectionMatrix x y‖ ≤ P ^ 12 := by
    simp [IsBoundedInCell, ← (y - _).l2_opNorm_conjTranspose] at hp H
    obtain ⟨⟨o, _, _, q⟩, _, o', _, -⟩ := H _ hp.1, (by simp [pi_norm_le_iff_of_nonempty] :
      ∀ s, ‖diagLast (𝔰 := 𝔰) s‖ ≤ 1 + ‖s‖), by simpa using H _ hp.2
    use differentiableAt_sectionMatrix_uncurry _ o o'; delta sectionMatrix sectionFrame
      sectionCoeff; trans; repeat' first
      | apply_assumption (transparency := .reducible) [mul_le_mul_of_nonneg, norm_add_le_of_le,
        norm_sub_le_of_le, norm_inclMatrix_le_one, (l2_opNorm_mul ..).trans] | positivity | simp
              [Injective, norm_cpow_of_imp, ← by simpa using sqrt_eq_rpow] | rfl
    grw [← (_ : 4⁻¹ * cornerDefect x ≤ ‖_‖), norm_sub_le, norm_mul, o.2, o'.2,
      sqrt_le_self_iff.2] <;> simp [o]; grw [q, ← sub_nonneg]
    obtain ⟨t, _, rfl⟩ := exists_nonneg_add_of_le hP; ring; bound
    grw [← norm_sub_norm_le, norm_mul, o'.2, norm_one]; nlinarith
  ⟨(b (by simpa)).2, norm_fderiv_le_of_lip' ℝ (by bound) (.mono (ball_mem_nhds Z hr) fun y ↦
    by simpa [two_mul, ← conjTranspose_sub] using
    norm_sub_le_of_holomorphic_bdd (Prod.rec @b) (y, yᴴ))⟩
