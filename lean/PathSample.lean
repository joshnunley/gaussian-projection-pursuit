import PathAverage
/-! Pair law at the physical tilt. Both replicas use the same
normalizer, the same fresh tree and independent terminal variables.
The right side reads only the old sampling weights and the explicit
shared-prefix recursion initialized by Read.tip. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Path
open Projection.Replica
variable {c : ℝ} (m : Model c)
  {ℓ : m.J → m.J → ℕ} {R : m.J → (m.P × m.A) × m.V → Values}
  {y : One m.P} {q : Pair m.P}

def postRead (w : m.J → m.J → ℝ≥0∞) (R : m.J → (m.P × m.A) × m.V → Values)
    (z : m.P × m.A) (v : (m.J × m.V) × (m.J × m.V)) :=
  w v.1.1 v.2.1 * ((R v.1.1 (z,v.1.2)).1 * (R v.2.1 (z,v.2.2)).2)

theorem postRead_meas (w : m.J → m.J → ℝ≥0∞) (hr : ∀ i, Measurable (R i)) (z : m.P × m.A) :
    Measurable (postRead m w R z) := by
  have b : Measurable (fun x : m.J × m.V => R x.1 (z,x.2)) :=
    measurable_from_prod_countable_right fun i => (hr i).comp measurable_prodMk_left
  exact ((measurable_of_countable (Function.uncurry w)).comp
    (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      ((b.fst.comp measurable_fst).mul (b.snd.comp measurable_snd))

def oldPoint (z : m.B × I) (x : I × m.V) := (m.draw.pick z.1 x.1,x.2)
def oldRead (w : m.J → m.J → ℝ≥0∞) (R : m.J → (m.P × m.A) × m.V → Values)
    (z : m.B × I) := postRead m w R (m.refresh.sample z) ∘ Prod.map (oldPoint m z) (oldPoint m z)

def sample (ℓ : m.J → m.J → ℕ) (R : m.J → (m.P × m.A) × m.V → Values)
    (g : ℕ → ℝ≥0∞) :=
  ∫⁻ z, let μ := tilt m.system.base (m.system.L z)
         ∫⁻ v, oldRead m (fun i j => g (ℓ i j)) R z v ∂μ.prod μ
    ∂m.d.bare.prod (volume : Measure I)

theorem doubled {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {F : X → Y} (h : MeasurePreserving F μ ν) (a : IsProbabilityMeasure μ) :
    MeasurePreserving (Prod.map F F) (μ.prod μ) (ν.prod ν) := by
  have : IsProbabilityMeasure ν := by rw [← h.map_eq]; exact Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  exact h.prod h

theorem Read.sampled (r : Read m.ν c m.d m.w m.f ℓ R y q) (g : ℕ → ℝ≥0∞) :
    sample m ℓ R g = ∫⁻ p, answer m (fun i j => g (ℓ i j)) ℓ q p ∂m.initial := by
  let w := fun i j => g (ℓ i j)
  have a := (average_meas m w).comp ((m.d.measurable.comp measurable_snd).prodMk r.paired.meas)
  refine Eq.trans ?_ ((m.fresh_law.lintegral_comp a).trans (anneal m w r.paired))
  have e := (m.d.coupled m.initial).2.comp m.refresh.law
  apply lintegral_congr_ae
  filter_upwards [m.samples r.agrees,e.quasiMeasurePreserving.ae m.draw.law] with z hz hd
  obtain ⟨π,hπ,h,_⟩ := hz
  have law : IsProbabilityMeasure (tilt m.system.base (m.system.L z)) :=
    tilt_prob m.system.pos (m.system.measL _) (m.system.bd _)
  have : IsProbabilityMeasure (m.after (m.fresh z)) := by
    rw [← h.map_eq]
    exact @Measure.isProbabilityMeasure_map _ _ _ _ _ law _ h.measurable.aemeasurable
  have b := postRead_meas m w r.meas (m.fresh z)
  refine Eq.trans ?_ (((doubled h law).lintegral_comp b).trans
    ((lintegral_prod _ b.aemeasurable).trans (two_draws m (m.fresh z) hd r.meas w)))
  apply lintegral_congr
  rintro ⟨x,y'⟩
  have read (v : I × m.V) := hπ.read (π.symm (m.draw.pick z.1 v.1)) v.2
  have level := hπ.level (π.symm (m.draw.pick z.1 x.1)) (π.symm (m.draw.pick z.1 y'.1))
  simp only [Equiv.apply_symm_apply] at level
  have rx := read x
  have ry := read y'
  rw [Equiv.apply_symm_apply] at rx ry
  change g (ℓ (m.draw.pick z.1 x.1) (m.draw.pick z.1 y'.1)) *
    ((R (m.draw.pick z.1 x.1) (m.refresh.sample z,x.2)).1 * (R (m.draw.pick z.1 y'.1) (m.refresh.sample z,y'.2)).2) = _
  rw [level,rx,ry]
  rfl

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.postRead_meas
#print axioms Projection.Cascade.Path.Read.sampled
