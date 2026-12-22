import FrameBall
import PriceCompact
import Mathlib.Data.Matrix.ColumnRowPartitioned
/-! **Frames with a given overlap.** A frame `W` of `ℝᵈ` splits along a fixed frame `W₀` and an
orthonormal basis `P` of the complement as `W = W₀ R + P Q T`, where `R = W₀ᵀ W` is the overlap,
`T` is the square root of `1 - Rᵀ R` and `Q` is a frame of the smaller space. -/
open Set Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {d m k r : ℕ}

theorem lin_norm (A : Matrix (Fin m) (Fin r) ℝ) (x : Fin r → ℝ) : ‖Matrix.toEuclideanLin A (toLp 2 x)‖ ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  have e : ∀ z : Fin m → ℝ, ∑ i, (toLp 2 z : EuclideanSpace ℝ (Fin m)) i ^ 2 = z ⬝ᵥ z := fun z => by simp [dotProduct, sq]
  have h : Matrix.toEuclideanLin A (toLp 2 x) = toLp 2 (A *ᵥ x) := rfl
  rw [EuclideanSpace.real_norm_sq_eq, h, e, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

/-- Two maps with the same norms differ by an isometry of the target. -/
theorem exists_turn {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f g : E →ₗ[ℝ] V) (h : ∀ x, ‖f x‖ = ‖g x‖) : ∃ φ : V →ₗᵢ[ℝ] V, ∀ x, φ (f x) = g x := by
  have hk : LinearMap.ker f ≤ LinearMap.ker g := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, ← h, hx, norm_zero]
  let L₀ : LinearMap.range f →ₗ[ℝ] V := ((LinearMap.ker f).liftQ g hk) ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  have hL (x : E) : L₀ ⟨f x, LinearMap.mem_range_self f x⟩ = g x := by
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact (LinearMap.ker f).liftQ_apply g x
  let L : LinearMap.range f →ₗᵢ[ℝ] V := ⟨L₀, fun z => by
    obtain ⟨x, hx⟩ := z.2
    have hz : z = ⟨f x, LinearMap.mem_range_self f x⟩ := Subtype.ext hx.symm
    rw [hz, hL, ← h]
    rfl⟩
  exact ⟨L.extend, fun x => (L.extend_apply ⟨f x, LinearMap.mem_range_self f x⟩).trans (hL x)⟩

/-- Matrices with the same Gram matrix differ by a rotation. -/
theorem exists_rotation {A B : Matrix (Fin m) (Fin r) ℝ} (h : Aᵀ * A = Bᵀ * B) : ∃ R : Matrix (Fin m) (Fin m) ℝ, Rᵀ * R = 1 ∧ R * B = A := by
  obtain ⟨T, hT⟩ := exists_turn (Matrix.toEuclideanLin B) (Matrix.toEuclideanLin A) (fun x => by
    obtain ⟨x, rfl⟩ := toLp_surjective 2 x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lin_norm, lin_norm, h])
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.toEuclideanLin.symm T.toLinearMap
  have hR : Matrix.toEuclideanLin R = T.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hRa (x : Fin m → ℝ) : (toLp 2 (R *ᵥ x) : EuclideanSpace ℝ (Fin m)) = T (toLp 2 x) := congrArg (fun f => f (toLp 2 x)) hR
  refine ⟨R, ?_, ?_⟩
  · ext i j
    have h1 : inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1)) =
        inner ℝ (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j (1:ℝ)) := T.inner_map_map _ _
    have h2 (i : Fin m) : T (EuclideanSpace.single i 1) = toLp 2 fun k => R k i := by
      have := hRa (Pi.single i 1)
      rw [mulVec_single_one] at this
      exact this.symm
    rw [h2, h2, EuclideanSpace.inner_single_left] at h1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, one_mul] at h1
    rw [mul_apply]
    simp only [transpose_apply]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (R k i) (R k j), h1]
    simp [Matrix.one_apply]
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    have h1 := hT (toLp 2 (Pi.single j 1))
    have h2 : T (toLp 2 (B *ᵥ Pi.single j 1)) = toLp 2 (A *ᵥ Pi.single j 1) := h1
    rw [← hRa, mulVec_mulVec] at h2
    exact toLp_injective 2 h2

/-- The frame of the first coordinates. -/
def base (h : r ≤ m) : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

theorem base_unit (h : r ≤ m) : (base h)ᵀ * base h = 1 := by
  ext i j
  simp only [base, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply, Fin.castLE_inj]

/-- **The polar decomposition, also for singular matrices.** -/
theorem exists_polar (h : r ≤ m) {S : Matrix (Fin m) (Fin r) ℝ} {T : Matrix (Fin r) (Fin r) ℝ} (e : Sᵀ * S = Tᵀ * T) :
    ∃ Q : Matrix (Fin m) (Fin r) ℝ, Qᵀ * Q = 1 ∧ Q * T = S := by
  obtain ⟨R, hR, hS⟩ := exists_rotation (A := S) (B := base h * T) (by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (base h)ᵀ, base_unit, Matrix.one_mul, e])
  refine ⟨R * base h, ?_, by rw [Matrix.mul_assoc, hS]⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, base_unit]

/-- **An orthonormal basis of the complement of a frame.** -/
theorem exists_complement (h : k + m = d) {W₀ : Matrix (Fin d) (Fin k) ℝ} (h₀ : W₀ᵀ * W₀ = 1) :
    ∃ P : Matrix (Fin d) (Fin m) ℝ, Pᵀ * P = 1 ∧ W₀ᵀ * P = 0 ∧ W₀ * W₀ᵀ + P * Pᵀ = 1 := by
  subst h
  let e := (finSumFinEquiv (m := k) (n := m)).symm
  let E : Matrix (Fin (k + m)) (Fin k) ℝ := (fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin m) (Fin k) ℝ)).submatrix e id
  let F : Matrix (Fin (k + m)) (Fin m) ℝ := (fromRows (0 : Matrix (Fin k) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix e id
  have a : Eᵀ * E = 1 := by
    simp only [E, transpose_submatrix, submatrix_mul_equiv, transpose_fromRows, fromCols_mul_fromRows]
    simp
  have b : Fᵀ * F = 1 := by
    simp only [F, transpose_submatrix, submatrix_mul_equiv, transpose_fromRows, fromCols_mul_fromRows]
    simp
  have c : Eᵀ * F = 0 := by
    simp only [E, F, transpose_submatrix, submatrix_mul_equiv, transpose_fromRows, fromCols_mul_fromRows]
    simp
  have s : E * Eᵀ + F * Fᵀ = 1 := by
    have e1 : E * Eᵀ = (fromBlocks 1 0 0 0 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ).submatrix e e := by
      simp only [E, transpose_submatrix, transpose_fromRows]
      rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols]
      simp
    have e2 : F * Fᵀ = (fromBlocks 0 0 0 1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ).submatrix e e := by
      simp only [F, transpose_submatrix, transpose_fromRows]
      rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols]
      simp
    rw [e1, e2]
    change (fromBlocks 1 0 0 0 + fromBlocks 0 0 0 1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ).submatrix e e = 1
    rw [fromBlocks_add]
    simp
  obtain ⟨O, hO, hE⟩ := transitive h₀ a
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  refine ⟨O * F, ?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul, b]
  · rw [← hE, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul, c]
  · rw [← hE, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc E, ← Matrix.mul_assoc F, ← Matrix.mul_add, ← Matrix.add_mul, s, Matrix.one_mul, hO']

/-- The overlaps. -/
def overlaps (k r : ℕ) : Set (Matrix (Fin k) (Fin r) ℝ) := {R | Rᵀ * R ≤ 1}

/-- The residual scale `(1 - Rᵀ R)^{1/2}`. -/
def remnant (R : Matrix (Fin k) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (1 - Rᵀ * R)

theorem remnant_symm (R : Matrix (Fin k) (Fin r) ℝ) : (remnant R)ᵀ = remnant R := by
  have h := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Rᵀ * R))).isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem remnant_sq {R : Matrix (Fin k) (Fin r) ℝ} (h : R ∈ overlaps k r) : remnant R * remnant R = 1 - Rᵀ * R :=
  CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h)

variable {W₀ : Matrix (Fin d) (Fin k) ℝ} {P : Matrix (Fin d) (Fin m) ℝ}

/-- The frame with overlap `R` and residual frame `Q`. -/
def join (W₀ : Matrix (Fin d) (Fin k) ℝ) (P : Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  W₀ * R + P * (Q * remnant R)

theorem join_overlap (h₀ : W₀ᵀ * W₀ = 1) (hP : W₀ᵀ * P = 0) (R : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin m) (Fin r) ℝ) : W₀ᵀ * join W₀ P R Q = R := by
  rw [join, Matrix.mul_add, ← Matrix.mul_assoc, h₀, Matrix.one_mul, ← Matrix.mul_assoc, hP, Matrix.zero_mul, add_zero]

theorem join_unit (h₀ : W₀ᵀ * W₀ = 1) (h₁ : Pᵀ * P = 1) (hP : W₀ᵀ * P = 0) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    (join W₀ P R Q)ᵀ * join W₀ P R Q = 1 := by
  have hP' : Pᵀ * W₀ = 0 := by rw [← transpose_transpose W₀, ← transpose_mul, hP, transpose_zero]
  have a : Pᵀ * join W₀ P R Q = Q * remnant R := by
    rw [join, Matrix.mul_add, ← Matrix.mul_assoc, hP', Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
  nth_rewrite 1 [join]
  rw [transpose_add, Matrix.add_mul, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, join_overlap h₀ hP, a, transpose_mul, remnant_symm,
    Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, remnant_sq hR, add_sub_cancel]

/-- **Every frame is of this form.** -/
theorem exists_join (h : r ≤ m) (hs : W₀ * W₀ᵀ + P * Pᵀ = 1) {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) :
    W₀ᵀ * W ∈ overlaps k r ∧ ∃ Q : Matrix (Fin m) (Fin r) ℝ, Qᵀ * Q = 1 ∧ join W₀ P (W₀ᵀ * W) Q = W := by
  have e : (W₀ᵀ * W)ᵀ * (W₀ᵀ * W) + (Pᵀ * W)ᵀ * (Pᵀ * W) = 1 := by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc W₀, ← Matrix.mul_assoc P,
      ← Matrix.mul_add, ← Matrix.add_mul, hs, Matrix.one_mul, hW]
  have hR : W₀ᵀ * W ∈ overlaps k r := by
    change (W₀ᵀ * W)ᵀ * (W₀ᵀ * W) ≤ 1
    rw [← e]
    refine le_add_of_nonneg_right ?_
    rw [nonneg_iff_posSemidef]
    simpa using posSemidef_conjTranspose_mul_self (Pᵀ * W)
  obtain ⟨Q, hQ, hS⟩ := exists_polar h (S := Pᵀ * W) (T := remnant (W₀ᵀ * W)) (by
    rw [remnant_symm, remnant_sq hR]
    exact eq_sub_of_add_eq' e)
  refine ⟨hR, Q, hQ, ?_⟩
  rw [join, hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hs, Matrix.one_mul]

/-- The scores of a frame with overlap `R`. -/
theorem join_score (R : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin m) (Fin r) ℝ) (x : Fin d → ℝ) :
    (join W₀ P R Q)ᵀ *ᵥ x = Rᵀ *ᵥ (W₀ᵀ *ᵥ x) + remnant R *ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ x)) := by
  rw [join, transpose_add, transpose_mul, transpose_mul, transpose_mul, remnant_symm, add_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
end Projection.Teacher
#print axioms Projection.Teacher.exists_polar
#print axioms Projection.Teacher.exists_complement
#print axioms Projection.Teacher.exists_join
#print axioms Projection.Teacher.join_unit
#print axioms Projection.Teacher.join_score
