import FreshScore
import FrameExist
/-! **Theorem 9.** Gaussian rows `x`, a hidden frame `W₀`, labels `φ (W₀ᵀ x) e` with independent noise.
Almost surely the possible laws of labels and fitted scores, and the best average scores, are as in
the paper, at every overlap, for every admissible score function at once. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → Y}

/-- The labels of the rows. -/
def answer {n d : ℕ} (φ : (Fin k → ℝ) → E → Y) (W₀ : Matrix (Fin d) (Fin k) ℝ) (e : Fin n → E) (X : Fin n → Fin d → ℝ) (i : Fin n) : Y := φ (W₀ᵀ *ᵥ X i) (e i)

/-- A fourth moment of the label gives one of the mark. -/
theorem mark_moment (hφ : Measurable (Function.uncurry φ)) (h4 : Integrable (fun p : E × (Fin k → ℝ) => ‖φ p.2 p.1‖ ^ 4) (η.prod (gauss (Fin k)))) : Integrable (fun y => ‖y‖ ^ 4) (markLaw η φ) := by
  have cn : Continuous fun y : Mark k Y => ‖y‖ ^ 4 := continuous_norm.pow 4
  rw [markLaw, integrable_map_measure cn.aestronglyMeasurable (tag_meas hφ).aemeasurable]
  have a := (((gauss_moment k 4).comp_snd η).const_mul 2).add (h4.const_mul 2)
  refine a.mono' (cn.measurable.comp (tag_meas hφ)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have e := WithLp.prod_norm_sq_eq_of_L2 (tag φ p)
  change ‖‖tag φ p‖ ^ 4‖ ≤ 2 * ‖(tag φ p).fst‖ ^ 4 + 2 * ‖(tag φ p).snd‖ ^ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have q : ‖tag φ p‖ ^ 4 = (‖(tag φ p).fst‖ ^ 2 + ‖(tag φ p).snd‖ ^ 2) ^ 2 := by rw [← e]; ring
  rw [q]
  nlinarith [sq_nonneg (‖(tag φ p).fst‖ ^ 2 - ‖(tag φ p).snd‖ ^ 2)]

/-- The ratio is unchanged when `k` columns are removed. -/
theorem ratio_minus {n d m : ℕ → ℕ} {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ j : ℕ in atTop, c * j ≤ n j) (hα : 0 < α) (hd : Tendsto (fun j => (n j : ℝ) / d j) atTop (𝓝 α)) (hm : ∀ j, k + m j = d j) :
    Tendsto (fun j => (n j : ℝ) / m j) atTop (𝓝 α) := by
  have nt : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_atTop_mono' _ hn (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have inv : Tendsto (fun j => (d j : ℝ) / n j) atTop (𝓝 α⁻¹) := (hd.inv₀ hα.ne').congr fun j => inv_div _ _
  have small : Tendsto (fun j => (k : ℝ) / n j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop nt
  have a : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 α⁻¹) := by
    have := inv.sub small
    rw [sub_zero] at this
    refine this.congr fun j => ?_
    rw [← sub_div, ← hm j]
    push_cast
    ring
  have b := a.inv₀ (inv_ne_zero hα.ne')
  rw [inv_inv] at b
  exact b.congr fun j => inv_div _ _

variable [Nonempty (Fin r)] {n d : ℕ → ℕ} [∀ j, NeZero (n j)] {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ j : ℕ in atTop, c * j ≤ n j) (hα : 0 < α)
  (hd : Tendsto (fun j => (n j : ℝ) / d j) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (room : ∀ j, k + r ≤ d j)
  {W₀ : ∀ j, Matrix (Fin (d j)) (Fin k) ℝ} (h₀ : ∀ j, (W₀ j)ᵀ * W₀ j = 1)
  (hφ : Measurable (Function.uncurry φ)) (h4 : Integrable (fun p : E × (Fin k → ℝ) => ‖φ p.2 p.1‖ ^ 4) (η.prod (gauss (Fin k))))
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {e : ∀ j, Ω → Fin (n j) → E} {X : ∀ j, Ω → Fin (n j) → Fin (d j) → ℝ}
  (hm : ∀ j, AEMeasurable (fun ω => (e j ω, X j ω)) μ) (hlaw : ∀ j, μ.map (fun ω => (e j ω, X j ω)) = (Measure.pi fun _ : Fin (n j) => η).prod (gaussMatrix (n j) (d j)))
  (Z : Systems r (markLaw η φ))
include hc hn hα hd hu room h₀ hφ h4 hm hlaw

/-- The hidden columns can be removed, almost surely for all sizes at once. -/
theorem model_nice : ∃ s : Setup n d (fun j => d j - k) k r Y, s.W₀ = W₀ ∧ ∃ C : ℝ, ∀ᵐ ω ∂μ,
    Nice Z u C (fun j => tags (W₀ j) φ (e j ω) (X j ω)) fun j => cross (s.P j) (X j ω) := by
  have hk (j) : k + (d j - k) = d j := Nat.add_sub_cancel' ((Nat.le_add_right k r).trans (room j))
  have hr (j) : r ≤ d j - k := Nat.le_sub_of_add_le' (room j)
  choose P h₁ h₂ h₃ using fun j => exists_complement (hk j) (h₀ j)
  refine ⟨⟨W₀, P, h₀, h₁, h₂, h₃, hr⟩, rfl, radius (markLaw η φ) α r, ?_⟩
  let _ : ∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ) := fun _ => borel _
  have _ : ∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ) := fun _ => ⟨rfl⟩
  choose σ pσ hσ using fun j => Rotation.exists_invariant (hr j)
  have pρ := markLaw_prob (η := η) hφ
  have t (j) := teacher_law (n := n j) (η := η) (φ := φ) (hk j) (h₃ j) hφ
  refine nice_sure hc hn hα (ratio_minus hc hn hα hd hk) hσ hu (θ := fun j ω => tags (W₀ j) φ (e j ω) (X j ω)) (X := fun j ω => cross (P j) (X j ω)) (fun j => (t j).measurable.comp_aemeasurable (hm j)) (fun j => ?_) (mark_moment hφ h4) Z
  have a := AEMeasurable.map_map_of_aemeasurable (t j).measurable.aemeasurable (hm j)
  rw [hlaw j, (t j).map_eq] at a
  exact a.symm

/-- **Theorem 9, part 1.** The possible weak limits of the empirical laws of labels and fitted scores
are the laws `merge R ξ` for an overlap `R` and a feasible law `ξ`, and each is approached along the
full sequence in quadratic transport. The same holds at a fixed overlap `R`, for frames with that
overlap or with overlaps that tend to it. -/
theorem hidden_laws : ∀ᵐ ω ∂μ,
    (∀ ν : ProbabilityMeasure (Joint Y r), List.TFAE [
      ∃ R ∈ overlaps k r, ∃ ξ ∈ Feasible Z u, ν = merge R ξ,
      ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧
        Tendsto (fun j => W2 (emp (sample (answer φ (W₀ j) (e j ω) (X j ω)) (W j) (X j ω))) (ν : Measure (Joint Y r))) atTop (𝓝 0),
      ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => law (sample (answer φ (W₀ j) (e j ω) (X j ω)) (W j) (X j ω))) atTop (𝓝 ν),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : ∀ j, Matrix (Fin (d (ψ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧
        Tendsto (fun j => law (sample (answer φ (W₀ (ψ j)) (e (ψ j) ω) (X (ψ j) ω)) (W j) (X (ψ j) ω))) atTop (𝓝 ν)]) ∧
    (∀ R ∈ overlaps k r, ∀ ν : ProbabilityMeasure (Joint Y r), List.TFAE [
      ∃ ξ ∈ Feasible Z u, ν = merge R ξ,
      ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (W₀ j)ᵀ * W j = R) ∧
        Tendsto (fun j => W2 (emp (sample (answer φ (W₀ j) (e j ω) (X j ω)) (W j) (X j ω))) (ν : Measure (Joint Y r))) atTop (𝓝 0),
      ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (W₀ j)ᵀ * W j = R) ∧
        Tendsto (fun j => law (sample (answer φ (W₀ j) (e j ω) (X j ω)) (W j) (X j ω))) atTop (𝓝 ν),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : ∀ j, Matrix (Fin (d (ψ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => (W₀ (ψ j))ᵀ * W j) atTop (𝓝 R) ∧
        Tendsto (fun j => law (sample (answer φ (W₀ (ψ j)) (e (ψ j) ω) (X (ψ j) ω)) (W j) (X (ψ j) ω))) atTop (𝓝 ν)]) := by
  obtain ⟨s, rfl, C, h⟩ := model_nice hc hn hα hd hu room h₀ hφ h4 hm hlaw Z
  filter_upwards [h] with ω N
  exact ⟨fun ν => laws_all s (fun _ _ => rfl) N ν, fun R hR ν => laws_overlap s (fun _ _ => rfl) N hR ν⟩

omit [IsProbabilityMeasure μ] hc hn hα hd hu h₀ hφ h4 hm hlaw in
/-- **A fit that sees only labels and data.** For a prescribed law one measurable rule chooses the
frames from the labels and the matrix, without the hidden frame, and its laws converge in quadratic
transport. -/
theorem hidden_fit [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] (ν : ProbabilityMeasure (Joint Y r)) : ∃ F : ∀ j, (Fin (n j) → Y) × (Fin (n j) → Fin (d j) → ℝ) → Matrix (Fin (d j)) (Fin r) ℝ,
    (∀ j, Measurable (F j)) ∧ (∀ j p, (F j p)ᵀ * F j p = 1) ∧ ∀ j p, W2 (emp (sample p.1 (F j p) p.2)) (ν : Measure (Joint Y r)) ≤ best (ν : Measure (Joint Y r)) p.1 p.2 + ((j:ℝ≥0∞) + 1)⁻¹ := by
  choose F h1 h2 h3 using fun j => exists_fit (n := n j) (d := d j) (ν : Measure (Joint Y r)) ((Nat.le_add_left r k).trans (room j)) (ε := ((j:ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.mpr (by finiteness))
  exact ⟨F, h1, h2, h3⟩

/-- Every law of part 1 is reached by such a rule. -/
theorem hidden_fit_sure {F : ∀ j, (Fin (n j) → Y) × (Fin (n j) → Fin (d j) → ℝ) → Matrix (Fin (d j)) (Fin r) ℝ} {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r)
    {ξ : ProbabilityMeasure (Joint (Mark k Y) r)} (hξ : ξ ∈ Feasible Z u)
    (hF : ∀ j p, W2 (emp (sample p.1 (F j p) p.2)) (merge R ξ : Measure (Joint Y r)) ≤ best (merge R ξ : Measure (Joint Y r)) p.1 p.2 + ((j:ℝ≥0∞) + 1)⁻¹) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => W2 (emp (sample (answer φ (W₀ j) (e j ω) (X j ω)) (F j (answer φ (W₀ j) (e j ω) (X j ω), X j ω)) (X j ω))) (merge R ξ : Measure (Joint Y r))) atTop (𝓝 0) := by
  obtain ⟨s, rfl, C, h⟩ := model_nice hc hn hα hd hu room h₀ hφ h4 hm hlaw Z
  filter_upwards [h] with ω N
  exact laws_fit s (θ := fun j => tags (s.W₀ j) φ (e j ω) (X j ω)) (fun _ _ => rfl) N hR hξ fun j => hF j (answer φ (s.W₀ j) (e j ω) (X j ω), X j ω)

/-- **Theorem 9, part 2.** Almost surely, for every continuous score `h` with
`-c (1 + |y|² + ‖z‖²) ≤ h(y, z) ≤ c`, all conclusions listed in `BestScores` hold. -/
theorem hidden_risk : ∀ᵐ ω ∂μ, ∀ (h : Joint Y r → ℝ) (c : ℝ), Continuous h → (∀ x, -(c * (1 + ‖x‖ ^ 2)) ≤ h x) → (∀ x, h x ≤ c) →
    BestScores η φ W₀ (Feasible Z u) (fun j => answer φ (W₀ j) (e j ω) (X j ω)) (fun j => X j ω) h := by
  have pρ := markLaw_prob (η := η) hφ
  have hu0 : u ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hu
    exact (inv_pos.mpr hα).ne hu
  obtain ⟨s, rfl, C, hN⟩ := model_nice hc hn hα hd hu room h₀ hφ h4 hm hlaw Z
  have hk (j) : k + (d j - k) = d j := Nat.add_sub_cancel' ((Nat.le_add_right k r).trans (room j))
  have m4 := mark_moment hφ h4
  have m2 : Integrable (fun y : Mark k Y => ‖y‖ ^ 2) (markLaw η φ) := second_of_fourth (Θ := Mark k Y) (ρ := markLaw η φ) m4
  filter_upwards [hN] with ω N h c ch low top
  exact best_scores s hk hφ hu0 (θ := fun j => tags (s.W₀ j) φ (e j ω) (X j ω)) (fun _ _ => rfl) N ch low top m2
end Projection.Teacher
#print axioms Projection.Teacher.hidden_laws
#print axioms Projection.Teacher.hidden_fit
#print axioms Projection.Teacher.hidden_fit_sure
#print axioms Projection.Teacher.hidden_risk
