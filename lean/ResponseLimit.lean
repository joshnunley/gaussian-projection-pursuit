import RowTransfer
import TraceScore
/-! Apply the one- and two-row transfers to the empirical cross gradient.
The hidden index is uniform, but the finite tests see only the score. -/
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Replica.Rows
open Projection.Observation Projection.Ordered
variable {L : ℝ} {d : ℕ → Batch ℝ} {p z : ℝ → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {v P : Ω → ℝ}
variable (r : Rows d L)

theorem identify (h : r.Selected p z) (hz : Score z) (hp : Measurable p)
    (he : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, z s = z t → p s = p t)
    (hv : MeasurePreserving v μ uniform) (j : Joint d μ (z ∘ v) P) (hm : Measurable P)
    (hb : ∀ n, ∀ᵐ w ∂(d n).μ, ∀ i, ‖(d n).g i w‖ ≤ L*L)
    (hM : Tendsto (fun n => (d n).M) atTop atTop) :
    P =ᵐ[μ] p ∘ v := by
  let y := p ∘ index z
  obtain ⟨hy,hf⟩ := hz.factor hp he
  have hx := hz.meas.comp hv.measurable
  have h0 : 0 < L*L+1 := by nlinarith [sq_nonneg L]
  have hu : ∀ᵐ s ∂uniform, ‖y (z s)‖ ≤ L*L+1 := by
    filter_upwards [r.bounded h,hf] with s hs heq
    change p s = y (z s) at heq
    rw [←heq]
    exact hs.trans (le_add_of_nonneg_right zero_le_one)
  have ha : ∀ᵐ w ∂μ, ‖y ((z ∘ v) w)‖ ≤ L*L+1 := hv.quasiMeasurePreserving.ae hu
  have hi : Integrable y (μ.map (z ∘ v)) :=
    (integrable_map_measure hy.aestronglyMeasurable hx.aemeasurable).mpr
      (Integrable.of_bound (hy.comp hx).aestronglyMeasurable _ ha)
  have ht (f : ℝ → ℝ) (hmf : Measurable f) :
      (∫ w, f (v w) ∂μ) = ∫ s, f s ∂uniform :=
    (integral_map hv.measurable.aemeasurable hmf.aestronglyMeasurable).symm.trans (by rw [hv.map_eq])
  have heq {a b : ℝ} {g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 a)) (e : a = b) : Tendsto g atTop (𝓝 b) := e ▸ h
  refine (sampled_response j hm hx hi h0 (fun n => (hb n).mono fun _ hg i =>
    (hg i).trans (le_add_of_nonneg_right zero_le_one)) ha hM (fun f => ?_) ?_).trans ?_
  · have e := ht (fun s => y (z s) * f (z s))
      ((hy.comp hz.meas).mul (f.continuous.measurable.comp hz.meas))
    refine heq (r.first h f) ?_
    refine Eq.trans (integral_congr_ae ?_) e.symm
    filter_upwards [hf] with s hs
    exact congrArg (· * f (z s)) hs
  · have e := ht (fun s => y (z s) * y (z s))
      ((hy.comp hz.meas).mul (hy.comp hz.meas))
    refine heq (r.second h) ?_
    refine Eq.trans (integral_congr_ae ?_) e.symm
    filter_upwards [hf] with s hs
    exact congrArg (fun x => x*x) hs
  exact hv.quasiMeasurePreserving.ae (show ∀ᵐ s ∂uniform, y (z s) = p s from hf.symm)

theorem gradient {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : ℝ → Mat ι} {ρ : ℝ → ℝ} (h : r.Selected p (Ordered.score q ρ))
    (hq : Path q) (mon : MonotoneOn q (Ico 0 1)) (hr : Right q) (hρ : Score ρ)
    (hp : Measurable p)
    (he : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, q s = q t → ρ s = ρ t → p s = p t)
    (hv : MeasurePreserving v μ uniform) (j : Joint d μ ((Ordered.score q ρ) ∘ v) P)
    (hm : Measurable P) (hb : ∀ n, ∀ᵐ w ∂(d n).μ, ∀ i, ‖(d n).g i w‖ ≤ L*L)
    (hM : Tendsto (fun n => (d n).M) atTop atTop) :
    P =ᵐ[μ] p ∘ v :=
  r.identify h (score_ok hq mon hr hρ) hp (fun s hs t ht e =>
    let k := score_separates mon hρ hs ht e
    he s hs t ht k.1 k.2) hv j hm hb hM

end Projection.Replica.Rows
#print axioms Projection.Replica.Rows.identify
#print axioms Projection.Replica.Rows.gradient
