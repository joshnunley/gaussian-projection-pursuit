import Transport
import SplitRow
import JointResponse
/-! From law-level restoration and old-array convergence to the first and
distinct-observation second moments, along a step refinement. -/
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Replica
open Projection.Observation
variable {L : ℝ} {d : ℕ → Batch ℝ} {p z : ℝ → ℝ}

structure Rows (d : ℕ → Batch ℝ) (L : ℝ) where
  step : ℕ → Split L
  score : ℕ → ℝ → ℝ
  score_m : ∀ n, Measurable (score n)
  gm : ∀ n i, Measurable ((d n).g i)
  match₁ : ∀ f : ℝ →ᵇ ℝ, Match (fun n => (d n).μ)
    (fun n w => (d n).g (d n).a w * f ((d n).x w)) (fun n => (step n).oneLaw)
    (fun n => (step n).one (score n) f)
  match₂ : Match (fun n => (d n).μ)
    (fun n w => (d n).g (d n).a w * (d n).g (d n).b w * (1:ℝ))
    (fun n => (step n).twoLaw) (fun n => (step n).two)

namespace Rows
variable (r : Rows d L)

def Selected (p z : ℝ → ℝ) : Prop :=
  ∀ᵐ s ∂uniform, Tendsto (fun n => (r.step n).p s) atTop (𝓝 (p s)) ∧
    Tendsto (fun n => r.score n s) atTop (𝓝 (z s))

theorem bounded (h : r.Selected p z) : ∀ᵐ s ∂uniform, ‖p s‖ ≤ L*L :=
  h.mono fun s hs => le_of_tendsto hs.1.norm (Eventually.of_forall fun n => (r.step n).p_bound s)

theorem first (h : r.Selected p z) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => (d n).one f (d n).a) atTop (𝓝 (∫ s, p s * f (z s) ∂uniform)) := by
  have a := (r.match₁ f).means
    (fun n => (r.gm n _).mul (f.continuous.measurable.comp (d n).meas))
    (fun n => (r.step n).meas_one (r.score_m n) f)
  refine transfer a (fun n => (r.step n).one_mean (r.score_m n) f) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => L*L*‖f‖)
    (fun n => ((r.step n).p_meas.mul
      (f.continuous.measurable.comp (r.score_m n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul ((r.step n).p_bound s) (f.norm_coe_le_norm _)
      (norm_nonneg _) (mul_self_nonneg _)
  exact h.mono fun s hs => hs.1.mul ((f.continuous.tendsto _).comp hs.2)

theorem second (h : r.Selected p z) :
    Tendsto (fun n => (d n).two 1 (d n).a (d n).b) atTop
      (𝓝 (∫ s, p s * p s ∂uniform)) := by
  have a := r.match₂.means (fun n => ((r.gm n _).mul (r.gm n _)).mul_const _)
    (fun n => (r.step n).meas_two)
  refine transfer a (fun n => (r.step n).two_mean) ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => L*L*(L*L))
    (fun n => ((r.step n).p_meas.mul (r.step n).p_meas).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards with s
    rw [norm_mul]
    exact mul_self_le_mul_self (norm_nonneg _) ((r.step n).p_bound s)
  exact h.mono fun s hs => hs.1.mul hs.1
end Rows
end Projection.Replica
#print axioms Projection.Replica.Rows.bounded
#print axioms Projection.Replica.Rows.first
#print axioms Projection.Replica.Rows.second
