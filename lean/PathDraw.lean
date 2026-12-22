import PathTip
/-! Integrate the terminal density separately for each replica. This
lemma starts from the exact mass-one posterior on path and terminal seed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Path
variable {c : ℝ} (m : Model c) (y : m.P × m.A)
  (hd : ∀ i, (Measure.map (m.draw.pick (m.d.forget y.2)) volume).real {i} =
    m.prob (m.d.forget y.2) i)

include hd
theorem terminal_draw {R : m.J × m.V → ℝ≥0∞} (hr : Measurable R) (a : m.J → ℝ≥0∞) :
    (∫⁻ v, a v.1 * R v ∂m.after y) =
    ∫⁻ u, let i := m.draw.pick (m.d.forget y.2) u
          a i * ∫⁻ v, ENNReal.ofReal (m.post y (i,v)) * R (i,v) ∂m.ν ∂(volume : Measure I) := by
  have e := count_prod_push (m.pick_meas _) hd (Equiv.refl _) m.ν
  have p := (m.post_meas y).ennreal_ofReal
  have q : Measurable (fun x : m.J × m.V => a x.1 * R x) :=
    ((measurable_of_countable a).comp measurable_fst).mul hr
  unfold Model.after conditional
  rw [lintegral_withDensity_eq_lintegral_mul _ p q]
  refine (e.lintegral_comp (p.mul q)).symm.trans ?_
  refine (lintegral_prod _ ((p.mul q).comp e.measurable).aemeasurable).trans ?_
  apply lintegral_congr
  intro u
  let i := m.draw.pick (m.d.forget y.2) u
  have k : Measurable (fun v => ENNReal.ofReal (m.post y (i,v)) * R (i,v)) :=
    (p.mul hr).comp measurable_prodMk_left
  refine Eq.trans ?_ (lintegral_const_mul (a i) k)
  apply lintegral_congr
  intro v
  exact mul_left_comm _ _ _

def average (m : Model c) (f : m.J → m.J → ℝ≥0∞) (b : m.B) (z : Labels m.J) :=
  ∫⁻ u, ∫⁻ v, let i := m.draw.pick b u
               let j := m.draw.pick b v
               f i j * ((z i).1 * (z j).2) ∂(volume : Measure I) ∂(volume : Measure I)

theorem two_draws {R : m.J → (m.P × m.A) × m.V → Values}
    (hr : ∀ i, Measurable (R i)) (w : m.J → m.J → ℝ≥0∞) :
    (∫⁻ a, ∫⁻ b, w a.1 b.1 * ((R a.1 (y,a.2)).1 * (R b.1 (y,b.2)).2)
      ∂m.after y ∂m.after y) =
    average m w (m.d.forget y.2) (means m.ν m.f R y) := by
  let B := m.d.forget y.2
  let e := means m.ν m.f R y
  let F (z : m.J × m.V) := (R z.1 (y,z.2)).1
  let G (z : m.J × m.V) := (R z.1 (y,z.2)).2
  have p : Measurable F := measurable_from_prod_countable_right fun i =>
    (hr i).fst.comp measurable_prodMk_left
  have q : Measurable G := measurable_from_prod_countable_right fun i =>
    (hr i).snd.comp measurable_prodMk_left
  let a (i : m.J) := ∫⁻ v, w i (m.draw.pick B v) * (e (m.draw.pick B v)).2 ∂(volume : Measure I)
  refine Eq.trans ?_ ((terminal_draw m y hd p a).trans ?_)
  · apply lintegral_congr
    intro x
    refine Eq.trans ?_ ((lintegral_mul_const (F x)
      (show Measurable (fun b : m.J × m.V => w x.1 b.1 * G b) from
        ((measurable_of_countable _).comp measurable_fst).mul q)).trans
        (congrArg (· * F x) (terminal_draw m y hd q (w x.1))))
    exact lintegral_congr fun b => by dsimp only [F,G]; ac_rfl
  apply lintegral_congr
  intro u
  let i := m.draw.pick B u
  have r : Measurable (fun v => w i (m.draw.pick B v) * (e (m.draw.pick B v)).2) :=
    (measurable_of_countable (fun j => w i j * (e j).2)).comp (m.pick_meas B)
  refine (lintegral_mul_const (e i).1 r).symm.trans ?_
  exact lintegral_congr fun v => by dsimp only [i,e,B]; ac_rfl

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.terminal_draw
#print axioms Projection.Cascade.Path.two_draws
