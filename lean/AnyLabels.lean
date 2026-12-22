import CodedFormula
/-! **Corollary 10.** Real labels of any law, without a moment assumption. Almost surely the possible
weak limits of the laws of labels and fitted scores, the best average scores for every bounded
continuous score, and the fresh scores are as in Theorem 9, and the value is given by formula (25). -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {k r : ℕ} {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → ℝ}

/-- **A fit that sees only labels and data.** For a prescribed law `ν` one measurable rule chooses the
frames from the labels and the matrix, without the hidden frame. It compares laws of coded labels. -/
theorem any_fit [Nonempty (Fin r)] {n d : ℕ → ℕ} [∀ j, NeZero (n j)] (room : ∀ j, k + r ≤ d j) [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] (ν : ProbabilityMeasure (Joint ℝ r)) :
    ∃ F : ∀ j, (Fin (n j) → ℝ) × (Fin (n j) → Fin (d j) → ℝ) → Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, Measurable (F j)) ∧ (∀ j p, (F j p)ᵀ * F j p = 1) ∧
      ∀ j p, W2 (emp (sample (fun i => Real.arctan (p.1 i)) (F j p) p.2)) (codeLaw ν : Measure (Joint ℝ r)) ≤ best (codeLaw ν : Measure (Joint ℝ r)) (fun i => Real.arctan (p.1 i)) p.2 + ((j:ℝ≥0∞) + 1)⁻¹ := by
  obtain ⟨F, h1, h2, h3⟩ := hidden_fit (n := n) (d := d) (k := k) room (codeLaw ν)
  have m (j) : Measurable fun p : (Fin (n j) → ℝ) × (Fin (n j) → Fin (d j) → ℝ) => ((fun i => Real.arctan (p.1 i), p.2) : (Fin (n j) → ℝ) × (Fin (n j) → Fin (d j) → ℝ)) :=
    (measurable_pi_lambda _ fun i => Real.continuous_arctan.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd
  exact ⟨fun j p => F j (fun i => Real.arctan (p.1 i), p.2), fun j => (h1 j).comp (m j), fun j p => h2 j _, fun j p => h3 j (fun i => Real.arctan (p.1 i), p.2)⟩

variable [Nonempty (Fin r)] {n d : ℕ → ℕ} [∀ j, NeZero (n j)] {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ j : ℕ in atTop, c * j ≤ n j) (hα : 0 < α)
  (hd : Tendsto (fun j => (n j : ℝ) / d j) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (room : ∀ j, k + r ≤ d j)
  {W₀ : ∀ j, Matrix (Fin (d j)) (Fin k) ℝ} (h₀ : ∀ j, (W₀ j)ᵀ * W₀ j = 1) (hφ : Measurable (Function.uncurry φ))
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {e : ∀ j, Ω → Fin (n j) → E} {X : ∀ j, Ω → Fin (n j) → Fin (d j) → ℝ}
  (hm : ∀ j, AEMeasurable (fun ω => (e j ω, X j ω)) μ) (hlaw : ∀ j, μ.map (fun ω => (e j ω, X j ω)) = (Measure.pi fun _ : Fin (n j) => η).prod (gaussMatrix (n j) (d j)))
  (Z : Systems r (markLaw η (coded φ)))
include hc hn hα hd hu room h₀ hφ hm hlaw

/-- **Corollary 10, the weak limits.** For a real label of any law the possible weak limits of the
empirical laws of labels and fitted scores are the laws `merge R ξ` with `ξ ∈ Coded Z u`, the laws that
pass the tests with the label `Y` represented by `arctan Y`. The same holds at a fixed overlap. -/
theorem any_laws : ∀ᵐ ω ∂μ,
    (∀ ν : ProbabilityMeasure (Joint ℝ r), List.TFAE [
      ∃ R ∈ overlaps k r, ∃ ξ ∈ Coded Z u, ν = merge R ξ,
      ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => law (sample (answer φ (W₀ j) (e j ω) (X j ω)) (W j) (X j ω))) atTop (𝓝 ν),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : ∀ j, Matrix (Fin (d (ψ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧
        Tendsto (fun j => law (sample (answer φ (W₀ (ψ j)) (e (ψ j) ω) (X (ψ j) ω)) (W j) (X (ψ j) ω))) atTop (𝓝 ν)]) ∧
    (∀ R ∈ overlaps k r, ∀ ν : ProbabilityMeasure (Joint ℝ r), List.TFAE [
      ∃ ξ ∈ Coded Z u, ν = merge R ξ,
      ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (W₀ j)ᵀ * W j = R) ∧
        Tendsto (fun j => law (sample (answer φ (W₀ j) (e j ω) (X j ω)) (W j) (X j ω))) atTop (𝓝 ν),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : ∀ j, Matrix (Fin (d (ψ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => (W₀ (ψ j))ᵀ * W j) atTop (𝓝 R) ∧
        Tendsto (fun j => law (sample (answer φ (W₀ (ψ j)) (e (ψ j) ω) (X (ψ j) ω)) (W j) (X (ψ j) ω))) atTop (𝓝 ν)]) := by
  obtain ⟨s, rfl, C, H⟩ := model_nice hc hn hα hd hu room h₀ (coded_meas hφ) (coded_moment hφ) hm hlaw Z
  filter_upwards [H] with ω N
  exact ⟨fun ν => coded_all s hφ (fun _ _ => rfl) N (y := fun j => answer φ (s.W₀ j) (e j ω) (X j ω)) (fun _ _ => rfl) ν,
    fun R hR ν => coded_overlap s hφ (fun _ _ => rfl) N (y := fun j => answer φ (s.W₀ j) (e j ω) (X j ω)) (fun _ _ => rfl) hR ν⟩

/-- Every law in `any_laws` is reached by a rule as in `any_fit`. -/
theorem any_fit_sure {F : ∀ j, (Fin (n j) → ℝ) × (Fin (n j) → Fin (d j) → ℝ) → Matrix (Fin (d j)) (Fin r) ℝ} {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r)
    {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ ∈ Coded Z u)
    (hF : ∀ j p, W2 (emp (sample (fun i => Real.arctan (p.1 i)) (F j p) p.2)) (codeLaw (merge R ξ) : Measure (Joint ℝ r)) ≤ best (codeLaw (merge R ξ) : Measure (Joint ℝ r)) (fun i => Real.arctan (p.1 i)) p.2 + ((j:ℝ≥0∞) + 1)⁻¹) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => law (sample (answer φ (W₀ j) (e j ω) (X j ω)) (F j (answer φ (W₀ j) (e j ω) (X j ω), X j ω)) (X j ω))) atTop (𝓝 (merge R ξ)) := by
  obtain ⟨s, rfl, C, H⟩ := model_nice hc hn hα hd hu room h₀ (coded_meas hφ) (coded_moment hφ) hm hlaw Z
  have hξ' : lockLaw ξ ∈ Feasible Z u := hξ
  filter_upwards [H] with ω N
  let W (j : ℕ) := F j (answer φ (s.W₀ j) (e j ω) (X j ω), X j ω)
  have l := laws_fit s (θ := fun j => tags (s.W₀ j) (coded φ) (e j ω) (X j ω)) (fun _ _ => rfl) N hR hξ' (W := W) fun j => by
    rw [merge_lock]
    exact hF j (answer φ (s.W₀ j) (e j ω) (X j ω), X j ω)
  have fin : ∫⁻ y, edist y 0 ^ 2 ∂(merge R (lockLaw ξ) : Measure (Joint ℝ r)) ≠ ⊤ := by
    obtain ⟨j, hj⟩ := (l.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal 1 by simp))).exists
    exact finite_of_transport hj
  obtain ⟨w, -⟩ := weak_of_transport fin l
  refine code_reflect ?_
  rw [← merge_lock]
  exact w.congr fun j => (coded_sample s hφ (fun _ _ => rfl) N (y := fun j => answer φ (s.W₀ j) (e j ω) (X j ω)) (fun _ _ => rfl) j (W j)).symm

/-- **Corollary 10, the best scores.** Almost surely, for every bounded continuous score, all
conclusions listed in `BestScores` hold with the original label, and formula (25) gives the value. -/
theorem any_risk : ∀ᵐ ω ∂μ, ∀ (h : Joint ℝ r → ℝ) (B : ℝ), Continuous h → (∀ x, |h x| ≤ B) →
    BestScores η φ W₀ (Coded Z u) (fun j => answer φ (W₀ j) (e j ω) (X j ω)) (fun j => X j ω) h ∧
    ∀ R ∈ overlaps k r, value (Coded Z u) h R = ⨅ P : Coefficients (1 - Rᵀ * R), P.reward η φ α h R := by
  have hk (j) : k + (d j - k) = d j := Nat.add_sub_cancel' ((Nat.le_add_right k r).trans (room j))
  obtain ⟨s, rfl, C, H⟩ := model_nice hc hn hα hd hu room h₀ (coded_meas hφ) (coded_moment hφ) hm hlaw Z
  filter_upwards [H] with ω N h B ch hB
  exact ⟨coded_scores s hφ (fun _ _ => rfl) N (fun _ _ => rfl) hα hu ch hB hk, fun R hR => coded_inf Z hφ hα hu hR ch hB⟩
end Projection.Teacher
#print axioms Projection.Teacher.any_fit
#print axioms Projection.Teacher.any_laws
#print axioms Projection.Teacher.any_fit_sure
#print axioms Projection.Teacher.any_risk
