import PathPosterior
/-! Generate each level from one diffuse source and a mark transition.
Real-valued expectation at the same Gibbs posterior as insertion.
The integrability control is obtained separately by boundedness or
through System.of_raw. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Path
open Projection.Replica
section
variable {P X A B J V : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V] {s t c : ℝ}
  {ν : Measure V} [IsProbabilityMeasure ν]
  [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X] [Countable J]
  {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}
  {ℓ : J → J → ℕ} {R : J → ((P × X) × A) × V → Values}
  {y : One (P × X)} {q : Pair (P × X)}

theorem Read.prepend (r : Read ν c d w f ℓ R y q) (hs : 0 < s) (ht : s < t)
    (K : Kernel P X) [IsMarkovKernel K] (src : Rank.Source s) :
    ∃ h : RawLevel d s, h.mark = K ∧
    Read ν c (build (h.level r.grown) (Classical.choice sorter_exists))
      (paths w) (scores f) (depth ℓ) (branchRead R)
      (advance (transition (h.level r.grown) true) y)
      (couple (transition (h.level r.grown) true) y q) := by
  obtain ⟨h,e⟩ := Rank.raw r.grown hs K src ht
  exact ⟨h,e,r.node _ _ src⟩
end

variable {c : ℝ} (m : Model c) {ℓ : m.J → m.J → ℕ}
    {R : m.J → (m.P × m.A) × m.V → Values} {y : One m.P} {q : Pair m.P}

def test (ℓ : m.J → m.J → ℕ) (R : m.J → (m.P × m.A) × m.V → Values)
    (g : ℕ → ℝ≥0∞) : m.system.Test 2 :=
  fun w z => (observable m ℓ R g (w,z)).toReal

theorem observable_meas (ℓ : m.J → m.J → ℕ) (hr : ∀ i, Measurable (R i)) (g : ℕ → ℝ≥0∞) :
    Measurable (observable m ℓ R g) :=
  (oldRead_meas m (fun i j => g (ℓ i j)) hr).comp
    (measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd)))

theorem Read.gibbs {B : ℝ} (r : Read m.ν c m.d m.w m.f ℓ R y q) (g : ℕ → ℝ≥0∞)
    (fin : ∀ᵐ z ∂m.system.posterior 2, observable m ℓ R g z < ⊤)
    (bd : m.system.Control (test m ℓ R g) B) :
    Gibbs m.system (test m ℓ R g) =
      (∫⁻ p, answer m (fun i j => g (ℓ i j)) ℓ q p ∂m.initial).toReal := by
  rw [← System.posterior_integral bd,← r.posterior_pair m g]
  exact integral_toReal (observable_meas m ℓ r.meas g).aemeasurable fin

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.Read.prepend
#print axioms Projection.Cascade.Path.observable_meas
#print axioms Projection.Cascade.Path.Read.gibbs
