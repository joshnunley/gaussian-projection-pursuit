import CostPass
import Cool
import Compare
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
/-! **Costs under a congruence.** A schedule of total covariance one and a schedule of total covariance
`T²` have related costs when the increments are `a` and `T a T`, also when `T` is singular. -/
open MeasureTheory Set Filter Matrix
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {r : ℕ}

theorem congr_psd {a T : Mt r} (ha : a.PosSemidef) (hT : T.IsHermitian) : (T * a * T).PosSemidef := by
  have := ha.mul_mul_conjTranspose_same T
  rwa [hT.eq] at this

theorem psd_factor {a : Mt r} (ha : a.PosSemidef) : ∃ B : Mt r, a = Bᴴ * B := by
  obtain ⟨q, h1, h2⟩ := sq_tilt ha
  exact ⟨q, by rw [h1.eq, h2]⟩

/-- A congruence with extra room lowers the price. -/
theorem compress_inv {X T : Mt r} (hX : X.PosDef) (hT : T.IsHermitian) {δ : ℝ} (hδ : 0 < δ) : (X⁻¹ - T * (T * X * T + δ • 1)⁻¹ * T).PosSemidef := by
  have hW : (T * X * T + δ • 1).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul hδ).add_posSemidef (congr_psd hX.posSemidef hT)
  have i1 : Invertible X⁻¹ := hX.inv.isUnit.invertible
  have i2 : Invertible (T * X * T + δ • 1) := hW.isUnit.invertible
  have dX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have a := (hX.inv.fromBlocks₁₁ T (T * X * T + δ • 1)).mpr (by
    rw [hT.eq, nonsing_inv_nonsing_inv _ dX, add_sub_cancel_left]
    exact (PosDef.one.smul hδ).posSemidef)
  have b := (hW.fromBlocks₂₂ X⁻¹ T).mp a
  rwa [hT.eq] at b

/-- Matrices with prescribed images under a congruence, of total one. -/
theorem root_split {T : Mt r} (hT : T.PosSemidef) {m : ℕ} (hm : 0 < m) {b : ℕ → Mt r} (hb : ∀ j, (b j).PosSemidef) (sum : ∑ j ∈ Finset.range m, b j = T * T) :
    ∃ a : ℕ → Mt r, (∀ j, (a j).PosSemidef) ∧ (∀ j ∈ Finset.range m, T * a j * T = b j) ∧ ∑ j ∈ Finset.range m, a j = 1 := by
  have sa : IsSelfAdjoint T := hT.1
  have fin (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) := (Matrix.finite_real_spectrum (A := T)).continuousOn f
  set S : Mt r := cfc (fun x : ℝ => x⁻¹) T with hS
  have eT : cfc (fun x : ℝ => x) T = T := cfc_id' ℝ T
  have mul (f g : ℝ → ℝ) : cfc f T * cfc g T = cfc (fun x => f x * g x) T := (cfc_mul f g T (fin _) (fin _)).symm
  have TS : T * S = cfc (fun x : ℝ => x * x⁻¹) T := by
    calc T * S = cfc (fun x : ℝ => x) T * S := by rw [eT]
      _ = _ := mul _ _
  have ST : S * T = cfc (fun x : ℝ => x * x⁻¹) T := by
    calc S * T = S * cfc (fun x : ℝ => x) T := by rw [eT]
      _ = _ := mul _ _
      _ = _ := congrArg (fun f : ℝ → ℝ => cfc f T) (funext fun x => mul_comm _ _)
  set P : Mt r := cfc (fun x : ℝ => x * x⁻¹) T with hP
  have PT : P * T = T := by
    calc P * T = P * cfc (fun x : ℝ => x) T := by rw [eT]
      _ = _ := mul _ _
      _ = cfc (fun x : ℝ => x) T := congrArg (fun f : ℝ → ℝ => cfc f T) (funext fun x => mul_inv_mul_cancel x)
      _ = T := eT
  have hSh : S.IsHermitian := (cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => x⁻¹) T :)
  have hPh : P.IsHermitian := (cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => x * x⁻¹) T :)
  have TP : T * P = T := by
    have := congrArg conjTranspose PT
    rwa [conjTranspose_mul, hPh.eq, hT.1.eq] at this
  have PP : P * P = P := by
    conv_lhs => rw [← TS, Matrix.mul_assoc, ← Matrix.mul_assoc S T S, ST, ← Matrix.mul_assoc, TP]
    exact TS
  set Q : Mt r := 1 - P with hQ
  have hQh : Q.IsHermitian := isHermitian_one.sub hPh
  have TQ : T * Q = 0 := by rw [hQ, Matrix.mul_sub, TP, Matrix.mul_one, sub_self]
  have QT : Q * T = 0 := by rw [hQ, Matrix.sub_mul, PT, Matrix.one_mul, sub_self]
  have QQ : Q * Q = Q := by rw [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, PP]; simp
  have Qpsd : Q.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Q
    rwa [hQh.eq, QQ] at this
  have bQ (j) (hj : j ∈ Finset.range m) : b j * Q = 0 := by
    have total : ∑ i ∈ Finset.range m, Q * b i * Q = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum, ← Matrix.mul_assoc, QT, Matrix.zero_mul, Matrix.zero_mul]
    have z : Q * b j * Q = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nonneg_iff_posSemidef.mpr (congr_psd (hb i) hQh)).mp total j hj
    obtain ⟨B, hB⟩ := psd_factor (hb j)
    have w : (B * Q)ᴴ * (B * Q) = 0 := by
      rw [conjTranspose_mul, hQh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← hB, ← Matrix.mul_assoc, z]
    rw [hB, Matrix.mul_assoc, conjTranspose_mul_self_eq_zero.mp w, Matrix.mul_zero]
  have bP (j) (hj : j ∈ Finset.range m) : b j * P = b j := by
    have := bQ j hj
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have Pb (j) (hj : j ∈ Finset.range m) : P * b j = b j := by
    have := congrArg conjTranspose (bP j hj)
    rwa [conjTranspose_mul, hPh.eq, (hb j).1.eq] at this
  refine ⟨fun j => S * b j * S + if j = 0 then Q else 0, fun j => (congr_psd (hb j) hSh).add ?_, fun j hj => ?_, ?_⟩
  · split_ifs
    · exact Qpsd
    · exact PosSemidef.zero
  · have e : T * (if j = 0 then Q else 0) * T = 0 := by
      split_ifs
      · rw [TQ, Matrix.zero_mul]
      · rw [Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, e, add_zero]
    calc T * (S * b j * S) * T = T * S * b j * (S * T) := by simp only [Matrix.mul_assoc]
      _ = b j := by rw [TS, ST, Pb j hj, bP j hj]
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum, Finset.sum_ite_eq' (Finset.range m) 0 fun _ => Q, if_pos (Finset.mem_range.mpr hm)]
    calc S * (T * T) * S + Q = S * T * (T * S) + Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [TS, ST, PP, hQ, add_sub_cancel]

/-- The determinant that appears in a parallel sum. -/
theorem parallel_det {D X : Mt r} (hD : D.PosSemidef) (hX : X.PosSemidef) : (1 + D * X).det ≠ 0 := by
  obtain ⟨B, hB⟩ := psd_factor hX
  have e : (1 + D * X).det = (1 + B * D * Bᴴ).det := by
    rw [hB, ← Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact (PosDef.one.add_posSemidef (hD.mul_mul_conjTranspose_same B)).det_pos.ne'

theorem parallel_inv {D X : Mt r} (hD : D.PosSemidef) (hX : X.PosDef) : (X⁻¹ + D)⁻¹ = X * (1 + D * X)⁻¹ := by
  have dX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have d : IsUnit (1 + D * X).det := (parallel_det hD hX.posSemidef).isUnit
  apply inv_eq_right_inv
  have e : X⁻¹ + D = (1 + D * X) * X⁻¹ := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ dX, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc X⁻¹, nonsing_inv_mul _ dX, Matrix.one_mul, mul_nonsing_inv _ d]

/-- The parallel sum at a singular matrix `T C⁻¹ T`. -/
theorem parallel_zero {C D T : Mt r} (hC : C.PosDef) (hD : D.PosSemidef) (hT : T.IsHermitian) :
    T * C⁻¹ * T * (1 + D * (T * C⁻¹ * T))⁻¹ = T * (C + T * D * T)⁻¹ * T := by
  have d : IsUnit (1 + D * (T * C⁻¹ * T)).det := (parallel_det hD (congr_psd hC.inv.posSemidef hT)).isUnit
  have dC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hW : (C + T * D * T).PosDef := hC.add_posSemidef (congr_psd hD hT)
  have dW : IsUnit (C + T * D * T).det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have e : T * (C + T * D * T)⁻¹ * T * (1 + D * (T * C⁻¹ * T)) = T * C⁻¹ * T := by
    have a : T * (1 + D * (T * C⁻¹ * T)) = (C + T * D * T) * C⁻¹ * T := by
      rw [Matrix.add_mul C, mul_nonsing_inv _ dC, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_assoc (T * _), a, Matrix.mul_assoc (C + T * D * T), Matrix.mul_assoc T, ← Matrix.mul_assoc (C + T * D * T)⁻¹, nonsing_inv_mul _ dW, Matrix.one_mul, ← Matrix.mul_assoc]
  calc _ = T * (C + T * D * T)⁻¹ * T * (1 + D * (T * C⁻¹ * T)) * (1 + D * (T * C⁻¹ * T))⁻¹ := by rw [e]
    _ = _ := by rw [Matrix.mul_assoc _ (1 + _), mul_nonsing_inv _ d, Matrix.mul_one]

/-- The cost of one segment with increment `a`, coefficient `l` and inverse price `F` at its end. -/
def segment (F : Mt r) (l : ℝ) (a : Mt r) : ℝ := ∫ s in (0:ℝ)..1, ((F + s • (l • a))⁻¹ * a).trace

theorem segment_cont {F a : Mt r} (hF : F.PosDef) (ha : a.PosSemidef) {l : ℝ} (hl : 0 ≤ l) : Continuous fun s : ℝ => ((F + part s • (l • a))⁻¹ * a).trace := by
  have c : Continuous fun s : ℝ => F + part s • (l • a) := continuous_const.add (part_continuous.smul continuous_const)
  exact ((cont_inv c fun s => hF.add_posSemidef ((ha.smul hl).smul (part_nonneg s))).matrix_mul continuous_const).matrix_trace

theorem segment_part {F a : Mt r} {l : ℝ} : segment F l a = ∫ s in (0:ℝ)..1, ((F + part s • (l • a))⁻¹ * a).trace := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  simp only [part_of_mem hs.1 hs.2]

/-- **A congruence with extra terminal room does not raise the cost.** -/
theorem segment_compress {C E a T : Mt r} (hC : C.PosDef) (hE : E.PosSemidef) (ha : a.PosSemidef) (hT : T.IsHermitian) {l δ : ℝ} (hl : 0 ≤ l) (hδ : 0 < δ) :
    segment (T * C * T + δ • 1 + T * E * T) l (T * a * T) ≤ segment (C + E) l a := by
  have hF : (T * C * T + δ • 1 + T * E * T).PosDef := by
    have : (δ • (1 : Mt r)).PosDef := PosDef.one.smul hδ
    exact ((add_comm (δ • (1 : Mt r)) _) ▸ this.add_posSemidef (congr_psd hC.posSemidef hT)).add_posSemidef (congr_psd hE hT)
  have hF' : (C + E).PosDef := hC.add_posSemidef hE
  rw [segment_part, segment_part]
  refine intervalIntegral.integral_mono_on zero_le_one ((segment_cont hF (congr_psd ha hT) hl).intervalIntegrable _ _) ((segment_cont hF' ha hl).intervalIntegrable _ _) fun s _ => ?_
  have hX : (C + E + part s • (l • a)).PosDef := hF'.add_posSemidef ((ha.smul hl).smul (part_nonneg s))
  have e : T * C * T + δ • 1 + T * E * T + part s • (l • (T * a * T)) = T * (C + E + part s • (l • a)) * T + δ • 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  have k := trace_mul_nonneg (compress_inv hX hT hδ) ha
  rw [Matrix.sub_mul, trace_sub] at k
  have c : ((T * (C + E + part s • (l • a)) * T + δ • 1)⁻¹ * (T * a * T)).trace = (T * (T * (C + E + part s • (l • a)) * T + δ • 1)⁻¹ * T * a).trace := by
    rw [Matrix.mul_assoc T a T, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e, c]
  linarith

/-- The terminal matrix that stands for `C` before the congruence. -/
def lifted (T C : Mt r) (κ : ℝ) : Mt r := (T * C⁻¹ * T + κ • 1)⁻¹

theorem lifted_pos {T C : Mt r} (hC : C.PosDef) (hT : T.IsHermitian) {κ : ℝ} (hκ : 0 < κ) : (T * C⁻¹ * T + κ • 1).PosDef := by
  rw [add_comm]
  exact (PosDef.one.smul hκ).add_posSemidef (congr_psd hC.inv.posSemidef hT)

/-- **The cost before a congruence tends to the cost after it.** -/
theorem segment_lift {C E a T : Mt r} (hC : C.PosDef) (hE : E.PosSemidef) (ha : a.PosSemidef) (hT : T.IsHermitian) {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun κ => segment (lifted T C κ + E) l a) (𝓝[>] 0) (𝓝 (segment (C + T * E * T) l (T * a * T))) := by
  let X (κ : ℝ) : Mt r := T * C⁻¹ * T + max 0 κ • 1
  let D (s : ℝ) : Mt r := E + part s • (l • a)
  have hD (s) : (D s).PosSemidef := hE.add ((ha.smul hl).smul (part_nonneg s))
  have hX (κ) : (X κ).PosSemidef := (congr_psd hC.inv.posSemidef hT).add (PosSemidef.one.smul (le_max_left _ _))
  have cX : Continuous X := continuous_const.add ((continuous_const.max continuous_id).smul continuous_const)
  have cD : Continuous D := continuous_const.add (part_continuous.smul continuous_const)
  have cG : Continuous (Function.uncurry fun κ s => (X κ * (1 + D s * X κ)⁻¹ * a).trace) := by
    have c1 : Continuous fun p : ℝ × ℝ => X p.1 := cX.comp continuous_fst
    have c2 : Continuous fun p : ℝ × ℝ => 1 + D p.2 * X p.1 := continuous_const.add ((cD.comp continuous_snd).matrix_mul c1)
    have c3 : Continuous fun p : ℝ × ℝ => (1 + D p.2 * X p.1)⁻¹ := by
      have h : (fun p : ℝ × ℝ => (1 + D p.2 * X p.1)⁻¹) = fun p => (1 + D p.2 * X p.1).det⁻¹ • (1 + D p.2 * X p.1).adjugate := by
        funext p; rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [h]
      exact (c2.matrix_det.inv₀ fun p => parallel_det (hD _) (hX _)).smul c2.matrix_adjugate
    exact ((c1.matrix_mul c3).matrix_mul continuous_const).matrix_trace
  have lim := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cG 0 1 (μ := volume)).tendsto 0
  have e0 : ∫ s in (0:ℝ)..1, (X 0 * (1 + D s * X 0)⁻¹ * a).trace = segment (C + T * E * T) l (T * a * T) := by
    rw [segment_part]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have x0 : X 0 = T * C⁻¹ * T := by simp [X]
    have d : C + T * E * T + part s • (l • (T * a * T)) = C + T * D s * T := by
      simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      abel
    simp only [x0]
    rw [parallel_zero hC (hD s) hT, d]
    rw [Matrix.mul_assoc T a T, ← Matrix.mul_assoc _ T, Matrix.trace_mul_comm _ (a * T), Matrix.mul_assoc a, Matrix.trace_mul_comm a]
    simp only [Matrix.mul_assoc]
  rw [e0] at lim
  refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ' : 0 < κ := hκ
  rw [segment_part]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have x : X κ = T * C⁻¹ * T + κ • 1 := by simp only [X]; rw [max_eq_right hκ'.le]
  have p := parallel_inv (hD s) (lifted_pos hC hT hκ')
  simp only [x]
  rw [← p, lifted, add_assoc]
end Projection.Teacher
#print axioms Projection.Teacher.root_split
#print axioms Projection.Teacher.segment_compress
#print axioms Projection.Teacher.segment_lift
