import PathDraw
/-! The averaging identity on the relabelled tree. The random
indices depend on the bare tree, so first establish independence
of the entire vector of conditional means. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Path
variable {c : ℝ} (m : Model c) (w : m.J → m.J → ℝ≥0∞)
    {H : m.P × m.A → Labels m.J} {ℓ : m.J → m.J → ℕ}
    {y : One m.P} {q : Pair m.P}

def weight (i j : m.J) (z : Labels m.J) := w i j * ((z i).1 * (z j).2)

theorem weight_meas :
    Measurable (fun a : (m.J × m.J) × Labels m.J => weight m w a.1.1 a.1.2 a.2) :=
  measurable_from_prod_countable_right fun a =>
    by
      have e (i : m.J) : Measurable (fun z : Labels m.J => z i) := measurable_pi_apply i
      exact ((e a.1).fst.mul (e a.2).snd).const_mul (w a.1 a.2)

theorem average_meas : Measurable (Function.uncurry (average m w)) := by
  let G (x : ((m.B × Labels m.J) × I) × I) :=
    weight m w (m.draw.pick x.1.1.1 x.1.2) (m.draw.pick x.1.1.1 x.2) x.1.1.2
  have k : Measurable G :=
    (weight_meas m w).comp (((m.draw.meas.comp
      (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk (m.draw.meas.comp
        (measurable_fst.fst.fst.prodMk measurable_snd))).prodMk measurable_fst.fst.snd)
  exact k.lintegral_prod_right'.lintegral_prod_right'

def answer (ℓ : m.J → m.J → ℕ) (q : Pair m.P) (p : m.P) :=
  ∫⁻ b, ∫⁻ u, ∫⁻ v, let i := m.draw.pick b u
                      let j := m.draw.pick b v
                      w i j * q p (ℓ i j) ∂(volume : Measure I) ∂(volume : Measure I) ∂m.d.bare

theorem evaluate (r : Law m.d true ℓ H y q) (p : m.P) :
    (∫⁻ a, average m w (m.d.forget a) (H (p,a)) ∂m.d.tilted p) = answer m w ℓ q p := by
  have k := r.separate p
  let K := (tree m.d true p).map (fun a => H (p,a))
  have mk : Measurable (fun a => H (p,a)) := r.meas.comp measurable_prodMk_left
  have : IsProbabilityMeasure K := Measure.isProbabilityMeasure_map mk.aemeasurable
  have mk' : MeasurePreserving (fun a => H (p,a)) (tree m.d true p) K := ⟨mk,rfl⟩
  refine (k.lintegral_comp (average_meas m w)).trans ?_
  refine (lintegral_prod _ (average_meas m w).aemeasurable).trans ?_
  apply lintegral_congr
  intro b
  let f (z : Labels m.J) (u v : I) := weight m w (m.draw.pick b u) (m.draw.pick b v) z
  have mf : Measurable (fun x : (Labels m.J × I) × I => f x.1.1 x.1.2 x.2) :=
    (weight_meas m w).comp ((((m.pick_meas b).comp measurable_fst.snd).prodMk
      ((m.pick_meas b).comp measurable_snd)).prodMk measurable_fst.fst)
  have a : Measurable (Function.uncurry (fun z u => ∫⁻ v, f z u v ∂(volume : Measure I))) :=
    mf.lintegral_prod_right'
  refine (lintegral_lintegral_swap (μ:=K) a.aemeasurable).trans ?_
  apply lintegral_congr
  intro u
  have e : Measurable (Function.uncurry (fun z v => f z u v)) :=
    mf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine (lintegral_lintegral_swap e.aemeasurable).trans ?_
  apply lintegral_congr
  intro v
  let i := m.draw.pick b u
  let j := m.draw.pick b v
  have mw : Measurable (fun z => (z i).1 * (z j).2 : Labels m.J → ℝ≥0∞) :=
    (measurable_pi_apply i).fst.mul (measurable_pi_apply j).snd
  exact (lintegral_const_mul (w i j) mw).trans
    (congrArg (w i j * ·) ((mk'.lintegral_comp mw).symm.trans (r.split p i j)))

theorem anneal (r : Law m.d true ℓ H y q) :
    (∫⁻ z, average m w (m.d.forget z.2) (H z) ∂m.initial ⊗ₘ m.d.tilted) =
      ∫⁻ p, answer m w ℓ q p ∂m.initial := by
  have ma := (average_meas m w).comp ((m.d.measurable.comp measurable_snd).prodMk r.meas)
  exact (Measure.lintegral_compProd ma).trans (lintegral_congr (evaluate m w r))

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.average_meas
#print axioms Projection.Cascade.Path.evaluate
#print axioms Projection.Cascade.Path.anneal
