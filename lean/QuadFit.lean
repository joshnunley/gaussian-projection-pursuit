import SquareBall
import FreeCoupling
import MarkedFormula
/-! **Every feasible law is approached in quadratic transport**, almost surely and in every
coupling of the sizes. Conditionally on the marks the trimming lemma applies. The condition is
removed with the independent coupling. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {r : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- The laws that pass the price inequality for every schedule and compatible price. -/
def Feasible {ρ : Measure Θ} (Z : Systems r ρ) (u : ℝ) : Set (ProbabilityMeasure (Joint Θ r)) :=
  {ν | ∀ S : Sched r, (Z.sys S).least u (ν : Measure (Joint Θ r)) ≤ ENNReal.ofReal S.budget}

/-- The least transport error over frames. -/
def best {n d : ℕ} (ξ : Measure (Joint Θ r)) (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) : ℝ≥0∞ :=
  ⨅ (U : Matrix (Fin d) (Fin r) ℝ) (_ : Uᵀ * U = 1), W2 (emp (sample θ U X)) ξ

theorem transport_cont {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] {n : ℕ} [NeZero n] (ν : Measure T) :
    Continuous fun w : Fin n → T => W2 (emp w) ν := by
  refine continuous_of_le_add_edist 1 ENNReal.one_ne_top fun w v => ?_
  rw [one_mul, add_comm]
  exact W2_emp_sup ν fun i => edist_le_pi_edist w v i

theorem sample_cont {n d : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : Continuous fun p : (Fin n → Θ) × (Fin n → Fin d → ℝ) => sample p.1 U p.2 := by
  refine continuous_pi fun i => ?_
  have a : Continuous fun p : (Fin n → Θ) × (Fin n → Fin d → ℝ) => Uᵀ *ᵥ p.2 i := continuous_const.matrix_mulVec ((continuous_apply i).comp continuous_snd)
  have b : Continuous fun p : (Fin n → Θ) × (Fin n → Fin d → ℝ) => p.1 i := (continuous_apply i).comp continuous_fst
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (b.prodMk ((PiLp.continuous_toLp 2 _).comp a))

theorem best_meas {n d : ℕ} [NeZero n] (ξ : Measure (Joint Θ r)) : Measurable fun p : (Fin n → Θ) × (Fin n → Fin d → ℝ) => best ξ p.1 p.2 := by
  refine UpperSemicontinuous.measurable ?_
  refine upperSemicontinuous_iInf fun U => upperSemicontinuous_iInf fun _ => ?_
  exact ((transport_cont ξ).comp (sample_cont U)).upperSemicontinuous

/-- A frame that nearly attains the least error. -/
theorem best_attained {n d : ℕ} {ξ : Measure (Joint Θ r)} {θ : Fin n → Θ} {X : Fin n → Fin d → ℝ} {ε : ℝ≥0∞} (h : best ξ θ X < ε) :
    ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ W2 (emp (sample θ U X)) ξ < ε := by
  simpa only [best, iInf_lt_iff, exists_prop] using h

theorem best_le {n d : ℕ} (ξ : Measure (Joint Θ r)) {θ : Fin n → Θ} {X : Fin n → Fin d → ℝ} {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) : best ξ θ X ≤ W2 (emp (sample θ U X)) ξ :=
  iInf₂_le U hU

/-- **A measurable fit.** The first frame of a dense sequence whose error is within `ε` of the best. -/
theorem exists_fit {n d : ℕ} [NeZero n] (ξ : Measure (Joint Θ r)) (h : r ≤ d) {ε : ℝ≥0∞} (hε : 0 < ε) [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] :
    ∃ F : (Fin n → Θ) × (Fin n → Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ, Measurable F ∧ (∀ p, (F p)ᵀ * F p = 1) ∧ ∀ p, W2 (emp (sample p.1 (F p) p.2)) ξ ≤ best ξ p.1 p.2 + ε := by
  classical
  let S := {U : Matrix (Fin d) (Fin r) ℝ // Uᵀ * U = 1}
  have ne : Nonempty S := by
    let U : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0
    refine ⟨U, ?_⟩
    ext i j
    simp only [U, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply, Fin.castLE_inj]
  have second : SecondCountableTopology (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (SecondCountableTopology (Fin d → Fin r → ℝ))
  have sub : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology {U : Matrix (Fin d) (Fin r) ℝ | Uᵀ * U = 1}
  have sep : SeparableSpace S := SecondCountableTopology.to_separableSpace
  let v : ℕ → S := denseSeq S
  have ex (p : (Fin n → Θ) × (Fin n → Fin d → ℝ)) : ∃ i, W2 (emp (sample p.1 (v i).1 p.2)) ξ ≤ best ξ p.1 p.2 + ε := by
    by_cases ht : best ξ p.1 p.2 = ⊤
    · exact ⟨0, by rw [ht, top_add]; exact le_top⟩
    obtain ⟨U, hU, hl⟩ := best_attained (ENNReal.lt_add_right ht hε.ne')
    have c : Continuous fun V : S => W2 (emp (sample p.1 V.1 p.2)) ξ := by
      refine (transport_cont ξ).comp (continuous_pi fun i => ?_)
      have a : Continuous fun V : S => V.1ᵀ *ᵥ p.2 i := continuous_subtype_val.matrix_transpose.matrix_mulVec continuous_const
      exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp a))
    obtain ⟨i, hi⟩ := (denseRange_denseSeq S).exists_mem_open (isOpen_lt c continuous_const) ⟨⟨U, hU⟩, hl⟩
    exact ⟨i, le_of_lt hi⟩
  refine ⟨fun p => (v (Nat.find (ex p))).1, ?_, fun p => (v _).2, fun p => Nat.find_spec (ex p)⟩
  refine Measurable.find (f := fun i _ => (v i).1) (fun i => measurable_const) (fun i => ?_) ex
  exact measurableSet_le ((transport_cont ξ).comp (sample_cont (v i).1)).measurable ((best_meas ξ).add_const ε)

theorem trimming_best {n d : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k)
    {θ : ∀ k, Fin (n k) → Θ} {ρ : Measure Θ} (hρ : ∫⁻ y, edist y 0 ^ 2 ∂ρ ≠ ⊤)
    (hθ : Tendsto (fun k => W2 (emp (θ k)) ρ) atTop (𝓝 0))
    {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (Joint Θ r)) ≠ ⊤)
    (hfit : ∀ N ∈ 𝓝 ν, Tendsto (fun k => gaussMatrix (n k) (d k)
      {X | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∃ P ∈ N, (P : Measure (Joint Θ r)) = emp (sample (θ k) U X)}) atTop (𝓝 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => best (ν : Measure (Joint Θ r)) (θ k) (X k ω)) atTop (𝓝 0) :=
  trimming_frames hc hn hρ hθ hν hfit hX hlaw

attribute [irreducible] best

variable [Nonempty (Fin r)] {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]
  {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α) (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Rotation.Invariant (σ k))
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {u : ℝ} (hu : u ^ 2 = α⁻¹)
include hc hn hα hd hσ hu

/-- Marks and matrices of all sizes, all independent. -/
abbrev world (ρ : Measure Θ) (n d : ℕ → ℕ) : Measure ((∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ)) :=
  free (fun k => Measure.pi fun _ : Fin (n k) => ρ) fun k => gaussMatrix (n k) (d k)

omit hα hd hσ hu in
/-- The conditional trimming lemma at fixed marks. -/
theorem best_given {ξ : ProbabilityMeasure (Joint Θ r)} (hm : ∫⁻ y, edist y 0 ^ 2 ∂(ξ : Measure (Joint Θ r)) ≠ ⊤) (h2 : Integrable (fun y => ‖y‖ ^ 2) ρ)
    {a : ∀ k, Fin (n k) → Θ} (ha : Tendsto (fun k => W2 (emp (a k)) ρ) atTop (𝓝 0))
    (app : ∀ᵐ b ∂(Measure.infinitePi fun k => gaussMatrix (n k) (d k)), ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
      Tendsto (fun k => empP (sample (a k) (U k) (b k))) atTop (𝓝 ξ)) :
    ∀ᵐ b ∂(Measure.infinitePi fun k => gaussMatrix (n k) (d k)), Tendsto (fun k => best (ξ : Measure (Joint Θ r)) (a k) (b k)) atTop (𝓝 0) := by
  refine trimming_best hc hn (square_finite h2) ha (ν := ξ) hm (fun N hN => ?_) (fun k => (measurable_pi_apply k).aemeasurable) fun k => Measure.infinitePi_map_eval _ k
  refine hit_prob (fun k => gaussMatrix (n k) (d k)) (G := fun k => {X | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∃ P ∈ N,
    (P : Measure (WithLp 2 (Θ × EuclideanSpace ℝ (Fin r)))) = emp (sample (a k) U X)}) ?_
  filter_upwards [app] with b hb
  obtain ⟨U, hU, h⟩ := hb
  filter_upwards [h.eventually hN] with k hk
  exact ⟨U k, hU k, _, hk, rfl⟩

omit [Nonempty (Fin r)] hc hn hα hd hσ hu in
theorem second_of_fourth (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) : Integrable (fun y => ‖y‖ ^ 2) ρ := by
  refine (h4.add (integrable_const (1:ℝ))).mono' (continuous_norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖y‖ ^ 2 ≤ ‖y‖ ^ 4 + 1
  nlinarith [sq_nonneg (‖y‖ ^ 2 - 1), sq_nonneg (‖y‖ ^ 2)]

omit [Nonempty (Fin r)] hc hn hα hd hσ hu in
theorem world_law (k : ℕ) : MeasurePreserving (fun z : (∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ) => (z.1 k, z.2 k)) (world ρ n d)
    ((Measure.pi fun _ : Fin (n k) => ρ).prod (gaussMatrix (n k) (d k))) :=
  free_law (fun k => Measure.pi fun _ : Fin (n k) => ρ) (fun k => gaussMatrix (n k) (d k)) k

omit [Nonempty (Fin r)] hc hn hα hd hσ hu in
theorem world_best (ξ : Measure (Joint Θ r)) (k : ℕ) : Measurable fun z : (∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ) => best ξ (z.1 k) (z.2 k) :=
  (best_meas (n := n k) (d := d k) ξ).comp (f := fun z : (∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ) => (z.1 k, z.2 k)) (((measurable_pi_apply k).comp measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd))

omit [Nonempty (Fin r)] hc hn hα hd hσ hu in
theorem world_marks (k : ℕ) : MeasurePreserving (fun z : (∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ) => z.1 k) (world ρ n d) (Measure.pi fun _ : Fin (n k) => ρ) :=
  measurePreserving_fst.comp (world_law k)

omit hα hd hσ hu in
/-- The marks of the independent sizes. -/
theorem world_transport (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) : ∀ᵐ z ∂world ρ n d, Tendsto (fun k => W2 (emp (z.1 k)) ρ) atTop (𝓝 0) := by
  have j := marks_sure hc hn (μ := world ρ n d) (θ := fun k z => z.1 k) (fun k => (world_marks (ρ := ρ) k).measurable.aemeasurable) (fun k => (world_marks (ρ := ρ) k).map_eq) h4
  exact j.mono fun z hz => hz.1

/-- Weak approach for the independent sizes. -/
theorem world_weak (Z : Systems r ρ) {ξ : ProbabilityMeasure (Joint Θ r)} (hξ : ξ ∈ Feasible Z u) :
    ∀ᵐ z ∂world ρ n d, ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧ Tendsto (fun k => empP (sample (z.1 k) (U k) (z.2 k))) atTop (𝓝 ξ) := by
  have j := possible_laws_sure hc hn hα hd hσ (μ := world ρ n d) (θ := fun k z => z.1 k) (X := fun k z => z.2 k)
    (fun k => (world_law (ρ := ρ) k).measurable.aemeasurable) (fun k => (world_law (ρ := ρ) k).map_eq) hu Z
  exact j.mono fun z hz => ((hz ξ).out 0 1).mp hξ

/-- All sizes independent. -/
theorem best_world (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) (Z : Systems r ρ) {ξ : ProbabilityMeasure (Joint Θ r)} (hξ : ξ ∈ Feasible Z u)
    (hm : ∫⁻ y, edist y 0 ^ 2 ∂(ξ : Measure (Joint Θ r)) ≠ ⊤) :
    ∀ᵐ z ∂world ρ n d, Tendsto (fun k => best (ξ : Measure (Joint Θ r)) (z.1 k) (z.2 k)) atTop (𝓝 0) := by
  have mT : MeasurableSet {z : (∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ) | Tendsto (fun k => best (ξ : Measure (Joint Θ r)) (z.1 k) (z.2 k)) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 (0:ℝ≥0∞)) (f := fun k (z : (∀ k, Fin (n k) → Θ) × (∀ k, Fin (n k) → Fin (d k) → ℝ)) => best (ξ : Measure (Joint Θ r)) (z.1 k) (z.2 k)) (world_best _)
  refine (Measure.ae_prod_iff_ae_ae mT).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (world_weak hc hn hα hd hσ hu Z hξ), Measure.ae_ae_of_ae_prod (world_transport (d := d) hc hn h4)] with a h1 h2
  obtain ⟨b, hb⟩ := h2.exists
  exact best_given hc hn hm (second_of_fourth h4) hb h1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
  (hm : ∀ k, AEMeasurable (fun ω => (θ k ω, X k ω)) μ) (hlaw : ∀ k, μ.map (fun ω => (θ k ω, X k ω)) = (Measure.pi fun _ : Fin (n k) => ρ).prod (gaussMatrix (n k) (d k)))
include hm hlaw

/-- **Every feasible law is approached in quadratic transport, in every coupling.** -/
theorem best_sure (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) (Z : Systems r ρ) {ξ : ProbabilityMeasure (Joint Θ r)} (hξ : ξ ∈ Feasible Z u)
    (hs : ∫⁻ y, edist y 0 ^ 2 ∂(ξ : Measure (Joint Θ r)) ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => best (ξ : Measure (Joint Θ r)) (θ k ω) (X k ω)) atTop (𝓝 0) := by
  have w := best_world hc hn hα hd hσ hu h4 Z hξ hs
  have each (j : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, best (ξ : Measure (Joint Θ r)) (θ k ω) (X k ω) ≤ ((j:ℝ≥0∞) + 1)⁻¹ := by
    refine transfer (fun k => Measure.pi fun _ : Fin (n k) => ρ) (fun k => gaussMatrix (n k) (d k)) (S := fun k => {p | best (ξ : Measure (Joint Θ r)) p.1 p.2 ≤ ((j:ℝ≥0∞) + 1)⁻¹})
      (fun k => measurableSet_le (best_meas _) measurable_const) ?_ hm hlaw
    filter_upwards [w] with z hz
    exact ENNReal.tendsto_nhds_zero.mp hz _ (ENNReal.inv_pos.mpr (by finiteness))
  rw [← ae_all_iff] at each
  filter_upwards [each] with ω hω
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  refine (hω j).mono fun k hk => hk.trans (le_trans (ENNReal.inv_le_inv.mpr le_self_add) hj.le)
end Projection.Teacher
#print axioms Projection.Teacher.best_world
#print axioms Projection.Teacher.best_sure
#print axioms Projection.Teacher.exists_fit
