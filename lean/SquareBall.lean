import SureMarks
import OpSure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
/-! **Laws of bounded second moment** form a compact set, and almost surely it contains the
empirical laws of marks and scores of all frames at all large sizes. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

/-- The laws with second moment at most `C`. -/
def ball (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] (C : ℝ) : Set (ProbabilityMeasure T) :=
  {ν | ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(ν : Measure T) ≤ ENNReal.ofReal C}

theorem ball_finite {C : ℝ} {ν : ProbabilityMeasure T} (h : ν ∈ ball T C) : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure T) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq (lintegral_congr fun y => ?_)) h)
  rw [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem ball_integrable {C : ℝ} {ν : ProbabilityMeasure T} (h : ν ∈ ball T C) : Integrable (fun y => ‖y‖ ^ 2) (ν : Measure T) := square_integrable (ball_finite h)

theorem ball_closed {C : ℝ} {μ : ℕ → ProbabilityMeasure T} {ν : ProbabilityMeasure T} (h : Tendsto μ atTop (𝓝 ν)) (hμ : ∀ᶠ k in atTop, μ k ∈ ball T C) : ν ∈ ball T C := by
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μs := fun j => (μ j : Measure T)) (continuous_norm.pow 2) (fun y => sq_nonneg _)
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun a ha => by
    obtain ⟨j, hj, hj'⟩ := (ha.and hμ).exists
    exact hj.trans hj'

theorem ball_compact (C : ℝ) : IsCompact (closure (ball T C)) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have a3 : Tendsto (fun R : ℝ => ENNReal.ofReal C / ENNReal.ofReal (R ^ 2)) atTop (𝓝 0) :=
    ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop two_ne_zero)) (Or.inr ENNReal.ofReal_ne_top) |> fun h => by simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a3 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine iSup₂_le fun π hπ => ?_
  obtain ⟨ν, hν, rfl⟩ := hπ
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono fun z hz => ?_) _) ((mul_meas_ge_le_lintegral ((continuous_norm.pow 2).measurable.ennreal_ofReal) (ENNReal.ofReal (R ^ 2))).trans hν)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le (le_of_lt hz) 2)

/-- Bounded second moments give a convergent subsequence. -/
theorem ball_subseq {C : ℝ} {μ : ℕ → ProbabilityMeasure T} (h : ∀ᶠ k in atTop, μ k ∈ ball T C) :
    ∃ (ν : ProbabilityMeasure T) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure T)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨ν, _, φ, hφ, hl⟩ := (ball_compact (T := T) C).tendsto_subseq (x := fun k => μ (k + N)) fun k => subset_closure (hN _ (by omega))
  exact ⟨ν, fun k => φ k + N, fun a b hab => Nat.add_lt_add_right (hφ hab) N, hl⟩

theorem law_mem_ball {n : ℕ} [NeZero n] {w : Fin n → T} {C : ℝ} (h : (n:ℝ)⁻¹ * ∑ i, ‖w i‖ ^ 2 ≤ C) : law w ∈ ball T C := by
  change ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂(law w : Measure T) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (law_integrable w _) (Eventually.of_forall fun y => sq_nonneg _), law_average w fun y => ‖y‖ ^ 2]
  exact ENNReal.ofReal_le_ofReal h

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] {r : ℕ}

/-- The second moment of marks and scores. -/
theorem sample_square {n d : ℕ} [NeZero n] (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) {M : ℝ} (hX : Op M X) {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (n:ℝ)⁻¹ * ∑ i, ‖sample θ U X i‖ ^ 2 ≤ (n:ℝ)⁻¹ * ∑ i, ‖θ i‖ ^ 2 + M ^ 2 * r := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have e (i) : ‖sample θ U X i‖ ^ 2 = ‖θ i‖ ^ 2 + ‖(toLp 2 (Uᵀ *ᵥ X i) : EuclideanSpace ℝ (Fin r))‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have a := score_energy hX U
  rw [vec_frame hU, Real.sq_sqrt (Nat.cast_nonneg r)] at a
  simp_rw [e]
  rw [Finset.sum_add_distrib, mul_add]
  refine add_le_add le_rfl ?_
  rw [inv_mul_le_iff₀ n0]
  linarith

variable {n d : ℕ → ℕ} [∀ k, NeZero (n k)] {K : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}

/-- **Almost surely the empirical laws of all frames stay in one ball.** -/
theorem sample_ball (hθ : ∀ᵐ ω ∂μ, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i, ‖θ k ω i‖ ^ 2) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂ρ)))
    (hX : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, Op (opConst K) (X k ω)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 → law (sample (θ k ω) U (X k ω)) ∈ ball (Joint Θ r) (∫ y, ‖y‖ ^ 2 ∂ρ + 1 + opConst K ^ 2 * r) := by
  filter_upwards [hθ, hX] with ω h1 h2
  filter_upwards [h1.eventually (gt_mem_nhds (show ∫ y, ‖y‖ ^ 2 ∂ρ < ∫ y, ‖y‖ ^ 2 ∂ρ + 1 by linarith)), h2] with k hk1 hk2 U hU
  exact law_mem_ball ((sample_square (θ k ω) (X k ω) hk2 hU).trans (add_le_add hk1.le le_rfl))
end Projection.Teacher
#print axioms Projection.Teacher.ball_subseq
#print axioms Projection.Teacher.ball_closed
#print axioms Projection.Teacher.sample_ball
