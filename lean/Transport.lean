import Posterior
/-! A system transports a statistic if its *law* is realized after
restoration. The comparison of expectations uses only old-law encodings. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Projection.Replica
variable {l u : ℝ} {m : ℕ}

structure Realization {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → ℝ)
    (l u : ℝ) (m : ℕ) where
  s : System l u
  F : s.Test m
  mf : Measurable (Function.uncurry F)
  law : (s.posterior m).map (Function.uncurry F) = μ.map T

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → ℝ} {B : ℝ}

theorem Realization.mean (h : Realization μ T l u m) (hm : Measurable T)
    (hi : h.s.Control h.F B) :
    Gibbs h.s h.F = ∫ w, T w ∂μ := by
  rw [←System.posterior_integral hi]
  calc
    _ = ∫ x, x ∂(h.s.posterior m).map (Function.uncurry h.F) :=
      (integral_map h.mf.aemeasurable measurable_id.aestronglyMeasurable).symm
    _ = _ := by
      rw [h.law]
      exact integral_map hm.aemeasurable measurable_id.aestronglyMeasurable

/-- Varying sample spaces permit both changing dimensions and increasing
depths. The unweighted test and each fixed weighted test have their own
finite covariance encodings, as in insertion. -/
structure Match {Ω Ψ : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ψ n)] (μ : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ)
    (ν : ∀ n, Measure (Ψ n)) (V : ∀ n, Ψ n → ℝ) where
  l : ℝ
  u : ℝ
  m : ℕ
  left : ∀ n, Realization (μ n) (T n) l u m
  right : ∀ n, Realization (ν n) (V n) l u m
  d : Channel
  g : d.Test
  ra : ∀ n, System.Encoding (s:=(left n).s) ((left n).s.raw (left n).F) g
  rb : ∀ n, System.Encoding (s:=(right n).s) ((right n).s.raw (right n).F) g
  weighted : ∀ k, Comparison (a:=fun n => (left n).s) (b:=fun n => (right n).s)
    (fun n => (left n).F) (fun n => (right n).F) k

theorem Match.means {Ω Ψ : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ψ n)] {μ : ∀ n, Measure (Ω n)} {T : ∀ n, Ω n → ℝ}
    {ν : ∀ n, Measure (Ψ n)} {V : ∀ n, Ψ n → ℝ} (p : Match μ T ν V)
    (hT : ∀ n, Measurable (T n)) (hV : ∀ n, Measurable (V n)) :
    Tendsto (fun n => (∫ w, T n w ∂μ n) - ∫ w, V n w ∂ν n) atTop (𝓝 0) := by
  obtain ⟨B,hB,hg⟩ := p.g.first_bound
  have a := fun n => System.of_raw (p.left n).mf (p.ra n) hg
  have b := fun n => System.of_raw (p.right n).mf (p.rb n) hg
  have t := inserted (a:=fun n => (p.left n).s) (b:=fun n => (p.right n).s)
    (F:=fun n => (p.left n).F) (G:=fun n => (p.right n).F) hB a b p.weighted
  exact t.congr' (Eventually.of_forall fun n => congrArg₂ (· - ·)
    ((p.left n).mean (hT n) (a n)) ((p.right n).mean (hV n) (b n)))
end Projection.Replica
#print axioms Projection.Replica.Realization.mean
#print axioms Projection.Replica.Match.means
