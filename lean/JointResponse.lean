import Empirical
/-! Entrywise response in any joint weak limit of arrays and row averages.
Only bounded continuous joint tests, exchangeability, a gradient bound
and the limits of the distinct marked-row tests are needed. -/
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology
noncomputable section
namespace Projection.Replica
variable {X Ω : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {d : ℕ → Batch X} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x : Ω → X} {P : Ω → ℝ} {p : X → ℝ} {C : ℝ}

def Joint (d : ℕ → Batch X) (μ : Measure Ω) (x : Ω → X) (P : Ω → ℝ) : Prop :=
  ∀ h : X × ℝ → ℝ, Continuous h → (∃ B, ∀ z, ‖h z‖ ≤ B) →
    Tendsto (fun n => ∫ w, h ((d n).x w,(d n).avg w) ∂(d n).μ)
      atTop (𝓝 (∫ w, h (x w,P w) ∂μ))

def trim (C y : ℝ) := max (-C) (min C y)
theorem trim_cont (C : ℝ) : Continuous (trim C) := by unfold trim; fun_prop

theorem trim_self {y : ℝ} (hy : ‖y‖ ≤ C) : trim C y = y := by
  rw [Real.norm_eq_abs,abs_le] at hy
  rw [trim,min_eq_right hy.2,max_eq_right hy.1]

theorem trim_bound (hc : 0 < C) (y : ℝ) : ‖trim C y‖ ≤ C := by
  rw [Real.norm_eq_abs,abs_le,trim]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

omit [BorelSpace X] in
theorem Joint.support (h : Joint d μ x P) (hm : Measurable P)
    (hb : ∀ n, ∀ᵐ w ∂(d n).μ, ∀ i, ‖(d n).g i w‖ ≤ C) :
    ∀ᵐ w ∂μ, ‖P w‖ ≤ C := by
  let g (y : ℝ) := min 1 (max 0 (‖y‖ - C))
  have hg : Continuous g := by unfold g; fun_prop
  have hn (y) : 0 ≤ g y := le_min zero_le_one (le_max_left _ _)
  have h1 (y) : ‖g y‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact min_le_left _ _
  have e (n) : (∫ w, g ((d n).avg w) ∂(d n).μ) = 0 := by
    rw [← integral_zero (μ:=(d n).μ) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [(d n).avg_bound (hb n)] with w hw
    simp only [g,max_eq_left (sub_nonpos.mpr hw),min_eq_right zero_le_one]
  have hz : (∫ w, g (P w) ∂μ) = 0 := by
    have t := h (fun z => g z.2) (hg.comp continuous_snd) ⟨1,fun z => h1 z.2⟩
    simp only [e] at t
    exact tendsto_nhds_unique t tendsto_const_nhds
  have hi : Integrable (fun w => g (P w)) μ := Integrable.of_bound
    (hg.measurable.comp hm).aestronglyMeasurable 1 (Eventually.of_forall fun _ => h1 _)
  have hh := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => hn _) hi).mp hz
  filter_upwards [hh] with w hw
  by_contra! h'
  have hp : 0 < g (P w) := lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr h'))
  exact hp.ne' hw

theorem Joint.first (h : Joint d μ x P) (hm : Measurable P)
    (hc : 0 < C) (hb : ∀ n, ∀ᵐ w ∂(d n).μ, ∀ i, ‖(d n).g i w‖ ≤ C)
    (f : X →ᵇ ℝ) :
    Tendsto (fun n => (d n).one f (d n).a) atTop (𝓝 (∫ w, P w * f (x w) ∂μ)) := by
  have t := h (fun z => trim C z.2 * f z.1)
    (((trim_cont _).comp continuous_snd).mul (f.continuous.comp continuous_fst))
    ⟨C*‖f‖,fun z => by
      rw [norm_mul]
      exact mul_le_mul (trim_bound hc _) (f.norm_coe_le_norm _) (norm_nonneg _) hc.le⟩
  have e : (∫ w, trim C (P w) * f (x w) ∂μ) = ∫ w, P w * f (x w) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h.support hm hb] with w hw
    rw [trim_self hw]
  rw [e] at t
  apply t.congr' (Eventually.of_forall fun n => ?_)
  rw [← Batch.avg_first]
  apply integral_congr_ae
  filter_upwards [(d n).avg_bound (hb n)] with w hw
  rw [trim_self hw]

omit [BorelSpace X] in
theorem Joint.second (h : Joint d μ x P) (hm : Measurable P)
    (hc : 0 < C) (hb : ∀ n, ∀ᵐ w ∂(d n).μ, ∀ i, ‖(d n).g i w‖ ≤ C) :
    Tendsto (fun n => ∫ w, (d n).avg w * (d n).avg w ∂(d n).μ)
      atTop (𝓝 (∫ w, P w * P w ∂μ)) := by
  have t := h (fun z => trim C z.2 * trim C z.2)
    (((trim_cont _).comp continuous_snd).mul ((trim_cont _).comp continuous_snd))
    ⟨C*C,fun z => by rw [norm_mul]; exact mul_self_le_mul_self (norm_nonneg _) (trim_bound hc _)⟩
  have e : (∫ w, trim C (P w) * trim C (P w) ∂μ) = ∫ w, P w * P w ∂μ := by
    apply integral_congr_ae
    filter_upwards [h.support hm hb] with w hw
    rw [trim_self hw]
  rw [e] at t
  apply t.congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [(d n).avg_bound (hb n)] with w hw
  rw [trim_self hw]

theorem sampled_response [NormalSpace X] [Measure.WeaklyRegular (μ.map x)]
    (h : Joint d μ x P) (hm : Measurable P) (hx : Measurable x)
    (hp : Integrable p (μ.map x)) (hc : 0 < C)
    (hb : ∀ n, ∀ᵐ w ∂(d n).μ, ∀ i, ‖(d n).g i w‖ ≤ C)
    (hpb : ∀ᵐ w ∂μ, ‖p (x w)‖ ≤ C)
    (hM : Tendsto (fun n => (d n).M) atTop atTop)
    (one : ∀ f : X →ᵇ ℝ, Tendsto (fun n => (d n).one f (d n).a)
      atTop (𝓝 (∫ w, p (x w) * f (x w) ∂μ)))
    (two : Tendsto (fun n => (d n).two 1 (d n).a (d n).b)
      atTop (𝓝 (∫ w, p (x w) * p (x w) ∂μ))) :
    P =ᵐ[μ] p ∘ x := by
  have hs := h.support hm hb
  have hi := Integrable.of_bound hm.aestronglyMeasurable _ hs
  refine response hx hp hi hc hs hpb (fun f =>
    tendsto_nhds_unique (h.first hm hc hb f) (one f)) ?_
  exact tendsto_nhds_unique (h.second hm hc hb)
    (Batch.second_limit hM (fun n => Batch.diagonal ((hb n).mono fun _ hg => hg _)) two)
end Projection.Replica
#print axioms Projection.Replica.Joint.support
#print axioms Projection.Replica.Joint.first
#print axioms Projection.Replica.Joint.second
#print axioms Projection.Replica.sampled_response
