import Sandwich
import PriceCost
import PriceEndpointBound
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ENNReal
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered

variable {x : ℕ → ℝ} {b : ℝ}

/-- No independence between dimensions is required. -/
theorem concentration {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → ℝ}
    (h : Tendsto x atTop (𝓝 b))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ n, μ {w | ε ≤ |F n w - x n|} ≤ ENNReal.ofReal (C * Real.exp (n * (-c)))) :
    ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 b) := by
  have hp (ε : ℝ) (he : 0 < ε) :
      ∀ᵐ w ∂μ, ∀ᶠ n in atTop, |F n w - x n| < ε := by
    obtain ⟨C,c,hC,hc,hb⟩ := ht ε he
    have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)).mul_left C
    have e : ∑' n, μ {w | ε ≤ |F n w - x n|} ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hC (Real.exp_pos _).le) hs]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_notMem e).mono fun _ hw => hw.mono fun _ hn => lt_of_not_ge hn
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => hp (1/(k+1)) (by positivity))] with w hw
  have e : Tendsto (fun n => F n w - x n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    filter_upwards [hw k] with n hn
    rw [Real.dist_eq,sub_zero]
    exact hn.trans hk
  simpa using e.add h

/-- Remove a uniformly approximating regularization on both sides. -/
theorem smooth_limit
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : ℕ → ℝ, ∃ c : ℝ,
      Tendsto y atTop (𝓝 c) ∧ |c-b| ≤ ε ∧ ∀ᶠ n in atTop, |x n - y n| ≤ ε) :
    Tendsto x atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,c,hc,hb,hy⟩ := h (ε/3) (by linarith)
  filter_upwards [hy,Metric.tendsto_nhds.mp hc (ε/3) (by linarith)] with n hn hn'
  rw [Real.dist_eq] at hn' ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hn).1,(abs_lt.mp hn').1,(abs_le.mp hb).1],
    by linarith [(abs_le.mp hn).2,(abs_lt.mp hn').2,(abs_le.mp hb).2]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A Φ : Curves ι → ℝ} {α L : ℝ} {Q : Set (Curves ι)}

/-- Data needed for one grid in the upper comparison. The endpoint uses the
trial source expression at the selector precision. -/
structure Trial (Q : Set (Curves ι)) (A Φ : Curves ι → ℝ) (α : ℝ)
    (J : ℕ) (x : ℕ → ℝ) where
  u : Curves ι
  member : u ∈ Q
  min_grid : ∀ q ∈ Q, objective A Φ α u ≤ objective A Φ α (grid J q)
  price : Curves ι
  response : Curves ι
  selector : Curves ι
  hp : Path response
  min_segment : ∀ r ∈ Ioc (0:ℝ) 1, objective A Φ α u ≤ objective A Φ α (segment u selector r)
  source : Curves ι
  L₀ : Mat ι
  M₀ : Mat ι
  spin_trial : Direct.Pair source u L₀
  spin_selector : Direct.Pair price selector M₀
  spin_slope : SpinSlope A u selector source
  trial_cost : A u = Direct.spin u
  slope : ChannelSlope Φ u selector response
  matching : price = α • response
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  time : Ω → ℝ
  positive : ∀ᵐ w ∂μ, 0 < time w
  correction : ℕ → Ω → ℝ
  integrable : ∀ n, Integrable (correction n) μ
  c : ℝ
  bound : ∀ n, ∀ᵐ w ∂μ, c ≤ correction n w
  refinements : ∀ f : ℕ → ℕ, StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ᵐ w ∂μ, ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
        Nonempty (ArrayLimit price u α (time w) (fun n => correction (f (g (i (j n)))) w))
  lo : ℕ → ℝ
  endpoint : Upper lo (α * Φ u + Direct.source price M₀)
  differentiation : Tendsto
    (fun n => 2*(x n-lo n) - (bil price u - ∫ w, correction n w ∂μ)) atTop (𝓝 0)

attribute [instance] Trial.ms Trial.prob

theorem Trial.upper {J : ℕ} (T : Trial Q A Φ α J x) :
    Upper x (objective A Φ α T.u) := by
  have eq := identify T.spin_trial T.spin_selector T.min_segment T.spin_slope T.slope T.matching
  have h : Supports A (fun _ => Direct.source T.price T.M₀) T.price T.u := by
    have ei : bil T.price T.u = bil T.price T.selector := by
      apply integral_congr_ae
      filter_upwards [inside] with s hs
      rw [eq hs]
    rw [Supports,ei,T.trial_cost,Direct.spin_eq eq]
    exact T.spin_selector.cost
  have k := integrated_sign T.spin_selector eq T.time T.positive T.integrable T.bound T.refinements
  exact interpolation h T.endpoint k T.differentiation

theorem Trial.compact [Nonempty ι] {J : ℕ} (T : Trial Q A Φ α J x)
    {P V : Mat ι} {L : ℝ} (hα : 0 ≤ α)
    (ha : Tendsto T.price (𝓝[<] 1) (𝓝 P)) (hq : Tendsto T.u (𝓝[<] 1) (𝓝 V))
    (hm : MonotoneOn T.u (Ico 0 1)) (hb : ∀ s ∈ Ico (0:ℝ) 1, T.u s ≤ 1)
    (hr : ∀ s ∈ Ico (0:ℝ) 1, ‖T.response s‖ ≤ L^2) :
    (1+2*(α*L^2))⁻¹ • (1:Mat ι) ≤ 1-V := by
  have e := identify T.spin_trial T.spin_selector T.min_segment T.spin_slope T.slope T.matching
  apply T.spin_selector.compact ha
  · exact hq.congr' (eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) fun _ ht => e ht)
  · intro s hs t ht he
    rw [←e hs,←e ht]
    exact hm hs ht he
  · intro s hs
    rw [←e hs]
    exact hb s hs
  · intro s hs
    rw [T.matching,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (hr s hs) hα
end Projection.Pressure
#print axioms Projection.Pressure.Trial.compact
#print axioms Projection.Pressure.concentration
#print axioms Projection.Pressure.smooth_limit
#print axioms Projection.Pressure.Trial.upper
