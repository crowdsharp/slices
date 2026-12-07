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
  have he : 𝔰.openCell = gramDiscReal ⁻¹' Set.Ioi (0 : ℝ) :=
    Set.ext fun _ ↦ mem_openCell_iff
  rw [he]
  exact isOpen_Ioi.preimage continuous_gramDiscReal

include h

set_option maxHeartbeats 4000000 in
lemma differentiableAt_sectionMatrix_uncurry (o : W ∈ openCell) :
  DifferentiableAt ℂ (sectionMatrix · ·).uncurry (Z, W) := by
  let P := 𝔰.FrameMat × 𝔰.FrameMat
  have hEntry {F : P → 𝔰.FrameMat} (hf : DifferentiableAt ℂ F (Z,W)) (i j) :
      DifferentiableAt ℂ (fun p => F p i j) (Z,W) := by
    erw [differentiableAt_pi] at hf
    have hi := hf i
    erw [differentiableAt_pi] at hi
    exact hi j
  have hf₁ : DifferentiableAt ℂ (fun p : P => p.1) (Z,W) := differentiableAt_fst
  have hf₂ : DifferentiableAt ℂ (fun p : P => p.2) (Z,W) := differentiableAt_snd
  have dDet {F : P → 𝔰.FrameMat}
      (hF : ∀ i j, DifferentiableAt ℂ (fun p => F p i j) (Z,W)) :
      DifferentiableAt ℂ (fun p => (F p).det) (Z,W) := by
    simp only [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    have hp (s : Finset (Fin (𝔰.ϱ + 1))) :
        DifferentiableAt ℂ (fun p => ∏ j ∈ s, F p (σ j) j) (Z,W) := by
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.prod_empty] using (differentiableAt_const (c := (1 : ℂ)))
      | cons j s hj ih =>
        have heq : (fun p : P => ∏ k ∈ Finset.cons j s hj, F p (σ k) k) =
            (fun p : P => F p (σ j) j * ∏ k ∈ s, F p (σ k) k) := by
          funext p
          simp only [Finset.prod_cons]
        rw [heq]
        exact (hF (σ j) j).mul ih
    exact hp Finset.univ
  have dInv {F : P → 𝔰.FrameMat}
      (hF : ∀ i j, DifferentiableAt ℂ (fun p => F p i j) (Z,W))
      (h0 : det (F (Z,W)) ≠ 0) (i j) :
      DifferentiableAt ℂ (fun p => (F p)⁻¹ i j) (Z,W) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
    apply ((dDet hF).inv h0).mul
    apply dDet
    intro a b
    by_cases ha : a = j
    · simp only [Matrix.updateRow_apply, if_pos ha]
      exact differentiableAt_const _
    · simpa only [Matrix.updateRow_apply, if_neg ha] using hF a b
  have h₁ := dInv (hEntry hf₁) h.1
  have h₂ := dInv (hEntry hf₂) o.1
  have hp : ‖invCorner Z * invCorner W‖ < 1 := by
    calc
      ‖invCorner Z * invCorner W‖ = ‖invCorner Z‖ * ‖invCorner W‖ := norm_mul _ _
      _ ≤ ‖invCorner Z‖ * 1 := mul_le_mul_of_nonneg_left o.2.le (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using h.2
  have hslit : 1 - invCorner Z * invCorner W ∈ slitPlane := by
    have hg := mem_slitPlane_of_norm_lt_one (z := -(invCorner Z * invCorner W))
      (by simpa only [norm_neg] using hp)
    simpa only [sub_eq_add_neg] using hg
  have hd : DifferentiableAt ℂ (fun p : P => 1 - invCorner p.1 * invCorner p.2) (Z,W) :=
    ((h₁ 𝔰.top 𝔰.top).mul (h₂ 𝔰.top 𝔰.top)).const_sub 1
  have hSbase : DifferentiableAt ℂ (fun z : ℂ => z ^ ((2 : ℂ)⁻¹))
      (1 - invCorner Z * invCorner W) :=
    (Complex.hasStrictDerivAt_cpow_const (c := (2 : ℂ)⁻¹) hslit).hasDerivAt.differentiableAt
  have hS : DifferentiableAt ℂ (fun p : P => (1 - invCorner p.1 * invCorner p.2).sqrt) (Z,W) := by
    change DifferentiableAt ℂ ((fun z : ℂ => z ^ ((2 : ℂ)⁻¹)) ∘
      (fun p : P => 1 - invCorner p.1 * invCorner p.2)) (Z,W)
    exact hSbase.comp (Z,W) hd
  have hn : (1 - invCorner Z * invCorner W).sqrt ≠ 0 := by
    change (1 - invCorner Z * invCorner W) ^ ((2 : ℂ)⁻¹) ≠ 0
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hslit))
  have hS' := hS.inv hn
  have hdg i j : Differentiable ℂ (@diagLast 𝔰 · i j) := by
    by_cases hij : i = j
    · subst j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [diagLast, diagonal]
      · simp [diagLast, diagonal]
    · simp [diagLast, diagonal, hij]
  have hd₁ (i j) : DifferentiableAt ℂ (fun p : P =>
      diagLast (𝔰 := 𝔰) (1 - invCorner p.1 * invCorner p.2).sqrt i j) (Z,W) :=
    (hdg i j).differentiableAt.comp (Z,W) hS
  have hd₂ (i j) : DifferentiableAt ℂ (fun p : P =>
      diagLast (𝔰 := 𝔰) (1 - invCorner p.1 * invCorner p.2).sqrt⁻¹ i j) (Z,W) :=
    (hdg i j).differentiableAt.comp (Z,W) hS'
  let D {m n : Type} (F : P → Matrix m n ℂ) : Prop :=
    ∀ i j, DifferentiableAt ℂ (fun p => F p i j) (Z, W)
  have dconst {m n : Type} (A : Matrix m n ℂ) : D (fun _ => A) :=
    fun _ _ => differentiableAt_const _
  have dadd {m n : Type} {F G : P → Matrix m n ℂ} (hf : D F) (hg : D G) :
      D (fun p => F p + G p) := fun i j => (hf i j).add (hg i j)
  have dsub {m n : Type} {F G : P → Matrix m n ℂ} (hf : D F) (hg : D G) :
      D (fun p => F p - G p) := fun i j => (hf i j).sub (hg i j)
  have dmul {m n k : Type} [Fintype k] {F : P → Matrix m k ℂ} {G : P → Matrix k n ℂ}
      (hf : D F) (hg : D G) : D (fun p => F p * G p) := by
    intro i j
    change DifferentiableAt ℂ (fun p => ∑ a, F p i a * G p a j) (Z,W)
    exact DifferentiableAt.fun_sum fun a _ => (hf i a).mul (hg a j)
  have dfst : D (fun p : P => p.1) := by
    have hf : DifferentiableAt ℂ (fun p : P => p.1) (Z,W) := differentiableAt_fst
    erw [differentiableAt_pi] at hf
    intro i j
    have hfi := hf i
    erw [differentiableAt_pi] at hfi
    exact hfi j
  have dc {F G : P → 𝔰.FrameMat} (hf : D (fun p => (F p)⁻¹))
      (hg : D (fun p => (G p)⁻¹)) : D (fun p => sectionCoeff (F p) (G p)) := by
    unfold sectionCoeff
    exact dsub (dsub (dconst _) (dconst _))
      (dmul (dmul (dmul (dmul (dconst _) hg) (dconst _)) hf) (dconst _))
  have dC₁ : D (fun p : P => sectionCoeff p.1 p.2) := dc h₁ h₂
  have dC₂ : D (fun p : P => sectionCoeff p.2 p.1) := dc h₂ h₁
  have dF : D (fun p : P => sectionFrame p.1 p.2 (1 - invCorner p.1 * invCorner p.2).sqrt) := by
    unfold sectionFrame
    exact dmul (dadd (dmul (dconst _) dC₁) (dmul (dconst _) hd₁)) dfst
  have dM : D (fun p : P => sectionMatrix p.1 p.2 (1 - invCorner p.1 * invCorner p.2).sqrt) := by
    unfold sectionMatrix
    exact dadd (dadd (dconst _) (dmul (dsub dF (dconst _)) (dconst _)))
      (dmul (dsub (dmul (dsub (dmul (dconst _) h₂) (dmul dF dC₂)) hd₂) (dconst _)) (dconst _))
  repeat erw [differentiableAt_pi] <;> intro
  apply dM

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
