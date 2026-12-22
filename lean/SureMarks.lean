import CompleteAverage
import WeakMoment
import Feasible
/-! **The marks converge almost surely in quadratic transport**, in every coupling of the sizes,
when they have a fourth moment. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
section general
variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {n : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → Z} (hm : ∀ k, AEMeasurable (θ k) μ) (hl : ∀ k, μ.map (θ k) = Measure.pi fun _ : Fin (n k) => ρ)
include hc hn hm hl

/-- **The strong law in every coupling.** -/
theorem average_sure {V : Z → ℝ} (mV : Measurable V) (hV : Integrable (fun z => V z ^ 2) ρ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i, V (θ k ω i)) atTop (𝓝 (∫ z, V z ∂ρ)) := by
  have each (m : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, |(n k : ℝ)⁻¹ * ∑ i, V (θ k ω i) - ∫ z, V z ∂ρ| < 1 / ((m:ℝ) + 1) := by
    obtain ⟨K, hK⟩ := average_complete (ρ := ρ) mV hV hc hn (show (0:ℝ) < 1 / ((m:ℝ) + 1) by positivity)
    let S (k : ℕ) : Set (Fin (n k) → Z) := {x | 1 / ((m:ℝ) + 1) ≤ |(n k : ℝ)⁻¹ * ∑ i, V (x i) - ∫ z, V z ∂ρ|}
    have mS (k) : MeasurableSet (S k) := measurableSet_le measurable_const
      (((Finset.measurable_sum _ fun i _ => mV.comp (measurable_pi_apply i)).const_mul _).sub_const _).abs
    have e (k) : μ {ω | θ k ω ∈ S k} = (Measure.pi fun _ : Fin (n k) => ρ) (S k) := by
      rw [← hl k, Measure.map_apply_of_aemeasurable (hm k) (mS k)]; rfl
    have g : ∑' k, μ {ω | θ (k + K) ω ∈ S (k + K)} ≠ ⊤ := by simp_rw [e]; exact hK
    filter_upwards [ae_eventually_notMem g] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    filter_upwards [eventually_ge_atTop (N + K)] with k hk
    have := hN (k - K) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact not_le.mp this
  rw [← ae_all_iff] at each
  filter_upwards [each] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
  exact (hω m).mono fun k hk => by rw [Real.dist_eq]; exact hk.trans hm'
end general

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] {ρ : Measure T} [IsProbabilityMeasure ρ]
  {n : ℕ → ℕ} [∀ k, NeZero (n k)] {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → T} (hm : ∀ k, AEMeasurable (θ k) μ) (hl : ∀ k, μ.map (θ k) = Measure.pi fun _ : Fin (n k) => ρ)
include hc hn hm hl

/-- **The marks.** -/
theorem marks_sure (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => W2 (emp (θ k ω)) ρ) atTop (𝓝 0) ∧ Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i, ‖θ k ω i‖ ^ 2) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂ρ)) := by
  have : ProperSpace T := FiniteDimensional.proper ℝ T
  have i2 : Integrable (fun y => ‖y‖ ^ 2) ρ := by
    refine (h4.add (integrable_const (1:ℝ))).mono' (continuous_norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖y‖ ^ 2 ≤ ‖y‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖y‖ ^ 2 - 1), sq_nonneg (‖y‖ ^ 2)]
  have a := average_sure hc hn hm hl (V := fun y => ‖y‖ ^ 2) (continuous_norm.pow 2).measurable (by simpa only [← pow_mul] using h4)
  have b : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ j, member (denseSeq T) i (θ k ω j)) atTop (𝓝 (∫ y, member (denseSeq T) i y ∂ρ)) := by
    rw [ae_all_iff]
    intro i
    have f := member_BL (denseSeq T) i
    refine average_sure hc hn hm hl f.lipschitz.continuous.measurable (Integrable.of_bound (f.lipschitz.continuous.measurable.pow_const 2).aestronglyMeasurable ((i.1:ℝ) ^ 2) (Eventually.of_forall fun y => ?_))
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (f.bdd y) 2
  filter_upwards [a, b] with ω h1 h2
  refine ⟨transport_of_weak (ν := ⟨ρ, inferInstance⟩) (square_finite i2) (member_converge (denseRange_denseSeq T) fun i => ?_) h1, h1⟩
  simp_rw [law_average]
  exact h2 i
end Projection.Teacher
#print axioms Projection.Teacher.average_sure
#print axioms Projection.Teacher.marks_sure
