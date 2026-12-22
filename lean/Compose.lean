import Endpoints
/-! End-to-end composition of the analytic pressure comparison. The lower
input is pointwise before integrating the row rounding and amplitudes.
The upper input is per-grid and pre-averaging in the derivative correction. -/
open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Pressure
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A S Φ : Curves ι → ℝ} {α L b : ℝ} {Q : Set (Curves ι)} {x : ℕ → ℝ}

structure Dimensions (Q : Set (Curves ι)) (A Φ : Curves ι → ℝ) (α : ℝ) (x : ℕ → ℝ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  D : Ω → ℕ → ℕ → ℝ
  rows_int : ∀ w n, Integrable (fun v => D w n (rows α n v)) offset
  avg_int : ∀ n, Integrable (fun w => countMean α (D w) n) μ
  c : ℝ
  bound : ∀ n, ∀ᵐ w ∂μ, c ≤ countMean α (D w) (n+1) - countMean α (D w) n
  refinements : ∀ f : ℕ → ℕ, StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧
    ∀ᵐ w ∂μ, ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
      ∃ q ∈ Q, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        Coordinate α (D w) (f (g (i (j k)))) (A q - ε) (Φ q - ε)
  change : Tendsto (fun n => x n - (∫ w, countMean α (D w) n ∂μ) / n) atTop (𝓝 0)

attribute [instance] Dimensions.ms Dimensions.prob

theorem smooth_pressure (h : Domain Q A S Φ α L b)
    (d : Dimensions Q A Φ α x) (t : ∀ J : ℕ, 2 ≤ J → Trial Q A Φ α J x) :
    Tendsto x atTop (𝓝 b) := by
  apply mean_pressure h _ d.change
  · intro J hJ
    let r := t J hJ
    exact ⟨r.u,r.member,r.min_grid,r.upper⟩
  · apply dimension_lower d.μ h.alpha d.D A Φ b d.c d.rows_int d.avg_int d.bound
    intro f hf
    obtain ⟨g,hg,hw⟩ := d.refinements f hf
    refine ⟨g,hg,?_⟩
    filter_upwards [hw] with w hw'
    intro i hi
    obtain ⟨j,hj,q,hq,hq'⟩ := hw' i hi
    exact ⟨j,hj,q,h.inf q hq,hq'⟩

/-- A certificate for one smooth approximation, of the same fixed rank. -/
structure Smooth (ι : Type) [Fintype ι] [DecidableEq ι] (α L b : ℝ) (x : ℕ → ℝ) where
  Q : Set (Curves ι)
  A : Curves ι → ℝ
  S : Curves ι → ℝ
  Φ : Curves ι → ℝ
  domain : Domain Q A S Φ α L b
  lower : Dimensions Q A Φ α x
  upper : ∀ J : ℕ, 2 ≤ J → Trial Q A Φ α J x

theorem pressure_reduction (ι : Type) [Fintype ι] [DecidableEq ι] (α L : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : ℕ → ℝ, ∃ c : ℝ, Nonempty (Smooth ι α L c y) ∧
      |c-b| ≤ ε ∧ ∀ᶠ n in atTop, |(∫ w, F n w ∂μ) - y n| ≤ ε)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ n, μ {w | ε ≤ |F n w - ∫ v, F n v ∂μ|} ≤ ENNReal.ofReal (C * Real.exp (n * (-c)))) :
    Tendsto (fun n => ∫ w, F n w ∂μ) atTop (𝓝 b) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => F n w) atTop (𝓝 b) := by
  have e : Tendsto (fun n => ∫ w, F n w ∂μ) atTop (𝓝 b) := by
    apply smooth_limit
    intro ε he
    obtain ⟨y,c,⟨r⟩,h₁,h₂⟩ := h ε he
    exact ⟨y,c,smooth_pressure r.domain r.lower r.upper,h₁,h₂⟩
  exact ⟨e,concentration e ht⟩
end Projection.Pressure
#print axioms Projection.Pressure.smooth_pressure
#print axioms Projection.Pressure.pressure_reduction
