import PathSample
/-! Put the two path draws in the exact posterior measure used by
the insertion theorem. Nonnegative tests can be unbounded. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Path
open Projection.Replica

theorem posterior {l u : ℝ} (s : System l u) {F : s.Worlds → s.Seed × s.Seed → ℝ≥0∞}
    (h : Measurable (Function.uncurry F)) :
    (∫⁻ z, F z.1 (z.2 0,z.2 1) ∂s.posterior 2) =
     ∫⁻ w, let μ := tilt s.base (s.L w)
             ∫⁻ v, F w v ∂μ.prod μ ∂s.noise := by
  have a : Measurable (fun z : s.Sample 2 => F z.1 (z.2 0,z.2 1)) :=
    h.comp (measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd)))
  have b := (s.density_meas 2).ennreal_ofReal
  rw [System.posterior,lintegral_withDensity_eq_lintegral_mul _ b a]
  refine (lintegral_prod _ (b.mul a).aemeasurable).trans ?_
  apply lintegral_congr
  intro w
  let μ := tilt s.base (s.L w)
  have : IsProbabilityMeasure μ := tilt_prob s.pos (s.measL _) (s.bd _)
  have m : Measurable (F w) := h.comp measurable_prodMk_left
  have e := (measurePreserving_piFinTwo (fun _ => μ)).lintegral_comp m
  refine Eq.trans ?_ e
  change _ = ∫⁻ v, F w (v 0,v 1) ∂copies (tilt s.base (s.L w)) (Fin 2)
  have p : Measurable (fun z : Fin 2 → s.Seed => ENNReal.ofReal
      (∏ i, s.L w (z i) / ∫ x, s.L w x ∂s.base)) :=
    (Finset.measurable_prod _ fun i _ => ((s.measL w).comp (measurable_pi_apply i)).div_const
      (∫ x, s.L w x ∂s.base)).ennreal_ofReal
  have q : Measurable (fun z : Fin 2 → s.Seed => F w (z 0,z 1)) :=
    m.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  rw [tilt_iid s.pos (s.measL w) (s.bd w),lintegral_withDensity_eq_lintegral_mul _ p q]
  exact lintegral_congr fun v => by
    simp only [Pi.mul_apply,System.density,System.weights,System.Z,Finset.prod_div_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [div_eq_mul_inv]

variable {c : ℝ} (m : Model c)
  {ℓ : m.J → m.J → ℕ} {R : m.J → (m.P × m.A) × m.V → Values}
  {y : One m.P} {q : Pair m.P}

theorem oldRead_meas (w : m.J → m.J → ℝ≥0∞) (hr : ∀ i, Measurable (R i)) :
    Measurable (Function.uncurry (oldRead m w R)) := by
  have a : Measurable (Function.uncurry R) := measurable_from_prod_countable_right hr
  let Z := (m.B × I) × ((I × m.V) × (I × m.V))
  have p : Measurable (fun z : Z => m.draw.pick z.1.1 z.2.1.1) :=
    m.draw.meas.comp (measurable_fst.fst.prodMk measurable_snd.fst.fst)
  have b : Measurable (fun z : Z => m.draw.pick z.1.1 z.2.2.1) :=
    m.draw.meas.comp (measurable_fst.fst.prodMk measurable_snd.snd.fst)
  have k : Measurable (fun z : Z => m.refresh.sample z.1) := m.refresh.law.measurable.comp measurable_fst
  exact ((measurable_of_countable (Function.uncurry w)).comp (p.prodMk b)).mul
    ((a.fst.comp (p.prodMk (k.prodMk measurable_snd.fst.snd))).mul
      (a.snd.comp (b.prodMk (k.prodMk measurable_snd.snd.snd))))

def observable (ℓ : m.J → m.J → ℕ) (R : m.J → (m.P × m.A) × m.V → Values)
    (g : ℕ → ℝ≥0∞) (z : m.system.Sample 2) :=
  oldRead m (fun i j => g (ℓ i j)) R z.1 (z.2 0,z.2 1)

theorem Read.posterior_pair (r : Read m.ν c m.d m.w m.f ℓ R y q) (g : ℕ → ℝ≥0∞) :
    (∫⁻ z, observable m ℓ R g z ∂m.system.posterior 2) =
      ∫⁻ p, answer m (fun i j => g (ℓ i j)) ℓ q p ∂m.initial :=
  (posterior m.system (F:=oldRead m (fun i j => g (ℓ i j)) R)
    (oldRead_meas m _ r.meas)).trans (r.sampled m g)

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.posterior
#print axioms Projection.Cascade.Path.Read.posterior_pair
