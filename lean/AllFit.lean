import QuadFit
/-! **All feasible laws at once.** Almost surely every limit law of a sequence of frames is feasible,
every feasible law is approached in quadratic transport along the full sequence, and all laws stay
in one ball. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs

/-- Points that are approached by sets form a closed set. -/
theorem approach_closed {M : Type*} [PseudoMetricSpace M] {A : ℕ → Set M} {D : Set M} (h : ∀ y ∈ D, Tendsto (fun k => Metric.infDist y (A k)) atTop (𝓝 0)) {y : M} (hy : y ∈ closure D) :
    Tendsto (fun k => Metric.infDist y (A k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  filter_upwards [(h z hz).eventually (gt_mem_nhds (half_pos hε))] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  have := Metric.infDist_le_infDist_add_dist (s := A k) (x := y) (y := z)
  linarith

theorem approach_choose {M : Type*} [PseudoMetricSpace M] {A : ℕ → Set M} (hA : ∀ k, (A k).Nonempty) {y : M} (h : Tendsto (fun k => Metric.infDist y (A k)) atTop (𝓝 0)) :
    ∃ x : ℕ → M, (∀ k, x k ∈ A k) ∧ Tendsto x atTop (𝓝 y) := by
  have e (k : ℕ) : ∃ x ∈ A k, dist y x < Metric.infDist y (A k) + 1 / ((k:ℝ) + 1) := (Metric.infDist_lt_iff (hA k)).mp (lt_add_of_pos_right _ (by positivity))
  choose x hx hd using e
  refine ⟨x, hx, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have t := h.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at t
  exact squeeze_zero (fun k => dist_nonneg) (fun k => by rw [dist_comm]; exact (hd k).le) t

variable {r : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] {ρ : Measure Θ}
  {n d : ℕ → ℕ} [∀ k, NeZero (n k)]

/-- A law with its second moment. -/
def withSquare (ν : ProbabilityMeasure (Joint Θ r)) : ProbabilityMeasure (Joint Θ r) × ℝ := (ν, ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (Joint Θ r)))

/-- The laws of all frames at one size, with second moments. -/
def reach {n d : ℕ} [NeZero n] (r : ℕ) (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) : Set (ProbabilityMeasure (Joint Θ r) × ℝ) :=
  {p | ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ p = withSquare (law (sample θ U X))}

/-- What holds almost surely for the marks and the matrix. -/
structure Nice (Z : Systems r ρ) (u C : ℝ) (θ : ∀ k, Fin (n k) → Θ) (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) : Prop where
  bound : ∀ᶠ k in atTop, ∀ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 → law (sample (θ k) U (X k)) ∈ ball (Joint Θ r) C
  limits : ∀ ν : ProbabilityMeasure (Joint Θ r), ∀ φ : ℕ → ℕ, StrictMono φ → ∀ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (U j)ᵀ * U j = 1) →
    Tendsto (fun j => law (sample (θ (φ j)) (U j) (X (φ j)))) atTop (𝓝 ν) → ν ∈ Feasible Z u
  fits : ∀ ξ ∈ Feasible Z u, ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
    Tendsto (fun k => W2 (emp (sample (θ k) (U k) (X k))) (ξ : Measure (Joint Θ r))) atTop (𝓝 0)
  inside : Feasible Z u ⊆ ball (Joint Θ r) C

variable [Nonempty (Fin r)] [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]
  {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α) (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Rotation.Invariant (σ k))
  [IsProbabilityMeasure ρ] {u : ℝ} (hu : u ^ 2 = α⁻¹)

/-- The bound for the second moments. -/
def radius (ρ : Measure Θ) (α : ℝ) (r : ℕ) : ℝ := ∫ y, ‖y‖ ^ 2 ∂ρ + 1 + opConst (2 / α) ^ 2 * r

include hα hd in
theorem dims_le : ∀ᶠ k in atTop, (d k : ℝ) ≤ 2 / α * n k := by
  filter_upwards [hd.eventually (lt_mem_nhds (half_lt_self hα))] with k hk
  rcases Nat.eq_zero_or_pos (d k) with h | h
  · rw [h, Nat.cast_zero]; positivity
  have h' : (0:ℝ) < d k := Nat.cast_pos.mpr h
  rw [lt_div_iff₀ h'] at hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith

section one
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
  (hm : ∀ k, AEMeasurable (fun ω => (θ k ω, X k ω)) μ) (hlaw : ∀ k, μ.map (fun ω => (θ k ω, X k ω)) = (Measure.pi fun _ : Fin (n k) => ρ).prod (gaussMatrix (n k) (d k)))

include hc hn hα hd hσ hm hlaw in
theorem ball_sure (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 → law (sample (θ k ω) U (X k ω)) ∈ ball (Joint Θ r) (radius ρ α r) := by
  have a (k) : AEMeasurable (θ k) μ := measurable_fst.comp_aemeasurable (hm k)
  have b (k) : μ.map (θ k) = Measure.pi fun _ : Fin (n k) => ρ := by
    have b := AEMeasurable.map_map_of_aemeasurable (measurable_fst (α := Fin (n k) → Θ) (β := Fin (n k) → Fin (d k) → ℝ)).aemeasurable (hm k)
    rw [hlaw k, Measure.map_fst_prod, measure_univ, one_smul] at b
    exact b.symm
  exact sample_ball ((marks_sure hc hn a b h4).mono fun ω h => h.2)
    (op_sure hc hn (by positivity) (dims_le hα hd) (fun k => (rows_only hc hn hα hd hσ hm hlaw k).1) fun k => (rows_only hc hn hα hd hσ hm hlaw k).2)
end one

include hc hn hα hd hσ hu in
/-- Feasible laws have bounded second moments. -/
theorem feasible_ball (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) (Z : Systems r ρ) : Feasible Z u ⊆ ball (Joint Θ r) (radius ρ α r) := by
  intro ξ hξ
  have a := world_weak hc hn hα hd hσ hu Z hξ
  have b := ball_sure hc hn hα hd hσ (μ := world ρ n d) (θ := fun k z => z.1 k) (X := fun k z => z.2 k)
    (fun k => (world_law (ρ := ρ) k).measurable.aemeasurable) (fun k => (world_law (ρ := ρ) k).map_eq) h4
  obtain ⟨z, ⟨U, hU, ht⟩, hb⟩ := (a.and b).exists
  exact ball_closed ht (hb.mono fun k hk => hk (U k) (hU k))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
  (hm : ∀ k, AEMeasurable (fun ω => (θ k ω, X k ω)) μ) (hlaw : ∀ k, μ.map (fun ω => (θ k ω, X k ω)) = (Measure.pi fun _ : Fin (n k) => ρ).prod (gaussMatrix (n k) (d k)))
include hc hn hα hd hσ hu hm hlaw

/-- **Almost surely all of this holds.** -/
theorem nice_sure (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) (Z : Systems r ρ) : ∀ᵐ ω ∂μ, Nice Z u (radius ρ α r) (fun k => θ k ω) fun k => X k ω := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (Joint Θ r))
  have inside := feasible_ball hc hn hα hd hσ hu h4 Z
  have sep : IsSeparable (withSquare '' Feasible Z u) := by
    have a : IsSeparable (closure (ball (Joint Θ r) (radius ρ α r)) ×ˢ (univ : Set ℝ)) := (ball_compact _).isSeparable.prod (.of_separableSpace _)
    refine a.mono ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨subset_closure (inside hξ), mem_univ _⟩
  obtain ⟨t, ts, tc, td⟩ := sep.exists_countable_dense_subset
  have pick : ∀ p ∈ t, ∀ᵐ ω ∂μ, Tendsto (fun k => best (p.1 : Measure (Joint Θ r)) (θ k ω) (X k ω)) atTop (𝓝 0) := fun p hp => by
    obtain ⟨ξ, hξ, rfl⟩ := ts hp
    exact best_sure hc hn hα hd hσ hu hm hlaw h4 Z hξ (ball_finite (inside hξ))
  filter_upwards [(ae_ball_iff tc).mpr pick, ball_sure hc hn hα hd hσ hm hlaw h4, possible_laws_sure hc hn hα hd hσ hm hlaw hu Z] with ω h1 h2 h3
  have ne (k) : (reach r (θ k ω) (X k ω)).Nonempty := by
    obtain ⟨U, hU⟩ := (hσ k).frame.exists
    exact ⟨_, U, hU, rfl⟩
  refine ⟨h2, fun ν φ hφ U hU h => by
    have a := (h3 ν).out 2 0
    exact a.mp ⟨φ, hφ, U, hU, h⟩, fun ξ hξ => ?_, inside⟩
  have key : ∀ p ∈ t, Tendsto (fun k => Metric.infDist p (reach r (θ k ω) (X k ω))) atTop (𝓝 0) := fun p hp => by
    have hb := h1 p hp
    obtain ⟨ζ, hζ, rfl⟩ := ts hp
    have e (k : ℕ) : ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ W2 (emp (sample (θ k ω) U (X k ω))) (ζ : Measure (Joint Θ r)) ≤ best (ζ : Measure (Joint Θ r)) (θ k ω) (X k ω) + ((k:ℝ≥0∞) + 1)⁻¹ := by
      by_cases ht : best (ζ : Measure (Joint Θ r)) (θ k ω) (X k ω) = ⊤
      · obtain ⟨U, hU⟩ := (hσ k).frame.exists
        exact ⟨U, hU, by rw [ht, top_add]; exact le_top⟩
      · have lt : best (ζ : Measure (Joint Θ r)) (θ k ω) (X k ω) < best (ζ : Measure (Joint Θ r)) (θ k ω) (X k ω) + ((k:ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.lt_add_right ht (ENNReal.inv_ne_zero.mpr (by finiteness))
        obtain ⟨U, hU, h⟩ := best_attained lt
        exact ⟨U, hU, h.le⟩
    choose U hU hW using e
    have inv : Tendsto (fun k : ℕ => ((k:ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    have lim : Tendsto (fun k => W2 (emp (sample (θ k ω) (U k) (X k ω))) (ζ : Measure (Joint Θ r))) atTop (𝓝 0) := by
      have := hb.add inv
      rw [add_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le) hW
    obtain ⟨w1, w2⟩ := weak_of_transport (ball_finite (inside hζ)) lim
    have pt : Tendsto (fun k => withSquare (law (sample (θ k ω) (U k) (X k ω)))) atTop (𝓝 (withSquare ζ)) := by
      refine w1.prodMk_nhds (w2.congr fun k => ?_)
      exact (law_average (sample (θ k ω) (U k) (X k ω)) fun y => ‖y‖ ^ 2).symm
    refine squeeze_zero (fun k => Metric.infDist_nonneg) (fun k => ?_) (tendsto_iff_dist_tendsto_zero.mp pt)
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem ⟨U k, hU k, rfl⟩
  obtain ⟨x, hx, hl⟩ := approach_choose ne (approach_closed key (td (mem_image_of_mem _ hξ)))
  choose U hU he using hx
  refine ⟨U, hU, transport_of_weak (ball_finite (inside hξ)) ?_ ?_⟩
  · refine ((continuous_fst.tendsto _).comp hl).congr fun k => ?_
    rw [Function.comp_apply, he k]; rfl
  · refine ((continuous_snd.tendsto _).comp hl).congr fun k => ?_
    rw [Function.comp_apply, he k]
    exact law_average (sample (θ k ω) (U k) (X k ω)) fun y => ‖y‖ ^ 2
end Projection.Teacher
#print axioms Projection.Teacher.nice_sure
