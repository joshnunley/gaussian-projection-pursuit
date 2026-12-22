import LabelLaws
import SequenceUniform
/-! **Best scores and their limits.** The best average score of a frame with overlap `R`, and what
follows when its limits are known from above along subsequences and from below: uniform convergence in
the overlap, the best score over all frames, and the overlaps of asymptotic maximizers. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

theorem overlaps_nonempty : (overlaps k r).Nonempty := ⟨0, by
  change (0 : Matrix (Fin k) (Fin r) ℝ)ᵀ * (0 : Matrix (Fin k) (Fin r) ℝ) ≤ 1
  rw [Matrix.mul_zero]
  exact zero_le_one⟩

/-- The value of an overlap. -/
def value (H : Set (ProbabilityMeasure (Joint (Mark k Y) r))) (h : Joint Y r → ℝ) (R : Matrix (Fin k) (Fin r) ℝ) : ℝ :=
  sSup ((fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))) '' H)

/-- The average score of a frame. -/
def score {n d : ℕ} (h : Joint Y r → ℝ) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) (W : Matrix (Fin d) (Fin r) ℝ) : ℝ := (n:ℝ)⁻¹ * ∑ i, h (sample y W X i)

/-- The best average score with overlap `R`. -/
def train {n d : ℕ} (h : Joint Y r → ℝ) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) (W₀ : Matrix (Fin d) (Fin k) ℝ) (R : Matrix (Fin k) (Fin r) ℝ) : ℝ :=
  sSup (score h y X '' {W | Wᵀ * W = 1 ∧ W₀ᵀ * W = R})

/-- The best average score. -/
def trainAll {n d : ℕ} (h : Joint Y r → ℝ) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) : ℝ := sSup (score h y X '' {W : Matrix (Fin d) (Fin r) ℝ | Wᵀ * W = 1})

theorem score_cont {n d : ℕ} {h : Joint Y r → ℝ} (ch : Continuous h) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) : Continuous (score h y X) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ch.comp ?_)
  have a : Continuous fun W : Matrix (Fin d) (Fin r) ℝ => Wᵀ *ᵥ X i := continuous_id.matrix_transpose.matrix_mulVec continuous_const
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp a))

theorem frames_compact {d : ℕ} : IsCompact {W : Matrix (Fin d) (Fin r) ℝ | Wᵀ * W = 1} := by
  refine (overlaps_compact (k := d) (r := r)).of_isClosed_subset ?_ fun W hW => ?_
  · exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  · change Wᵀ * W ≤ 1
    rw [show Wᵀ * W = 1 from hW]

/-- The best score is attained. -/
theorem trainAll_attained {n d : ℕ} {h : Joint Y r → ℝ} (ch : Continuous h) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) (ne : {W : Matrix (Fin d) (Fin r) ℝ | Wᵀ * W = 1}.Nonempty) :
    IsGreatest (score h y X '' {W : Matrix (Fin d) (Fin r) ℝ | Wᵀ * W = 1}) (trainAll h y X) :=
  (frames_compact.image (score_cont ch y X)).isGreatest_sSup (ne.image _)

theorem train_attained {n d : ℕ} {h : Joint Y r → ℝ} (ch : Continuous h) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) {W₀ : Matrix (Fin d) (Fin k) ℝ} {R : Matrix (Fin k) (Fin r) ℝ}
    (ne : {W : Matrix (Fin d) (Fin r) ℝ | Wᵀ * W = 1 ∧ W₀ᵀ * W = R}.Nonempty) : IsGreatest (score h y X '' {W | Wᵀ * W = 1 ∧ W₀ᵀ * W = R}) (train h y X W₀ R) := by
  have c : IsCompact {W : Matrix (Fin d) (Fin r) ℝ | Wᵀ * W = 1 ∧ W₀ᵀ * W = R} :=
    frames_compact.inter_right (isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const)
  exact (c.image (score_cont ch y X)).isGreatest_sSup (ne.image _)

variable {n d m : ℕ → ℕ} [∀ j, NeZero (n j)] (s : Setup n d m k r Y)

theorem overlap_nonempty (j : ℕ) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) : {W : Matrix (Fin (d j)) (Fin r) ℝ | Wᵀ * W = 1 ∧ (s.W₀ j)ᵀ * W = R}.Nonempty :=
  ⟨join (s.W₀ j) (s.P j) R (base (s.room j)), join_unit (s.unit j) (s.unit' j) (s.cross j) hR (base_unit _), join_overlap (s.unit j) (s.cross j) _ _⟩

/-- A function `v` of the overlap that no sequence of frames exceeds in the limit, and that some frames
approach at any convergent overlaps. -/
structure Approached (y : ∀ j, Fin (n j) → Y) (X : ∀ j, Fin (n j) → Fin (d j) → ℝ) (h : Joint Y r → ℝ) (v : Matrix (Fin k) (Fin r) ℝ → ℝ) : Prop where
  upper : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ W : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) → ∀ R ∈ overlaps k r,
    Tendsto (fun j => (s.W₀ (φ j))ᵀ * W j) atTop (𝓝 R) → ∀ a, (∀ j, a ≤ score h (y (φ j)) (X (φ j)) (W j)) → a ≤ v R
  lower : ∀ R' : ℕ → Matrix (Fin k) (Fin r) ℝ, (∀ j, R' j ∈ overlaps k r) → ∀ R ∈ overlaps k r, Tendsto R' atTop (𝓝 R) → ∀ ε > 0,
    ∀ᶠ j in atTop, v R - ε ≤ train h (y j) (X j) (s.W₀ j) (R' j)

namespace Approached
variable {s} {y : ∀ j, Fin (n j) → Y} {X : ∀ j, Fin (n j) → Fin (d j) → ℝ} {h : Joint Y r → ℝ} {v : Matrix (Fin k) (Fin r) ℝ → ℝ} (A : Approached s y X h v) (ch : Continuous h)
include A ch

/-- The best score at convergent overlaps. -/
theorem along {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) (lim : Tendsto R' atTop (𝓝 R)) :
    Tendsto (fun j => train h (y j) (X j) (s.W₀ j) (R' j)) atTop (𝓝 (v R)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have up : ∀ᶠ j in atTop, train h (y j) (X j) (s.W₀ j) (R' j) < v R + ε := by
    by_contra hc
    rw [not_eventually] at hc
    obtain ⟨φ, hφ, hx⟩ := extraction_of_frequently_atTop hc
    have a (j) := (train_attained ch (y (φ j)) (X (φ j)) (overlap_nonempty s (φ j) (hR' (φ j)))).1
    choose W hW e using a
    have := A.upper φ hφ W (fun j => (hW j).1) R hR ((lim.comp hφ.tendsto_atTop).congr fun j => (hW j).2.symm)
      (v R + ε) fun j => by rw [e]; exact not_lt.mp (hx j)
    linarith
  filter_upwards [up, A.lower _ hR' _ hR lim _ (half_pos hε)] with j h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Equation (24)**, and the continuity of the value. -/
theorem uniform : ContinuousOn (v) (overlaps k r) ∧
    TendstoUniformlyOn (fun j => train h (y j) (X j) (s.W₀ j)) (v) atTop (overlaps k r) := by
  have H (x : ℕ → Matrix (Fin k) (Fin r) ℝ) (hx : ∀ j, x j ∈ overlaps k r) (a) (ha : a ∈ overlaps k r) (l : Tendsto x atTop (𝓝 a)) := A.along ch hx ha l
  exact ⟨limit_continuous H, limit_uniform H overlaps_compact⟩

/-- **The best score over all frames.** -/
theorem all : Tendsto (fun j => trainAll h (y j) (X j)) atTop (𝓝 (sSup (v '' overlaps k r))) := by
  obtain ⟨cv, hv⟩ := A.uniform ch
  have ne : (overlaps k r).Nonempty := overlaps_nonempty
  obtain ⟨⟨R, hR, e⟩, g⟩ := (overlaps_compact.image_of_continuousOn cv).isGreatest_sSup (ne.image _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε] with j hj
  have fr : {W : Matrix (Fin (d j)) (Fin r) ℝ | Wᵀ * W = 1}.Nonempty := (overlap_nonempty s j hR).mono fun W hW => hW.1
  have A := trainAll_attained ch (y j) (X j) fr
  obtain ⟨⟨W, hW, eW⟩, gW⟩ := A
  have oW := (exists_join (s.room j) (s.sum j) hW).1
  have a1 : trainAll h (y j) (X j) ≤ train h (y j) (X j) (s.W₀ j) ((s.W₀ j)ᵀ * W) := by
    rw [← eW]
    exact (train_attained ch _ _ (overlap_nonempty s j oW)).2 ⟨W, ⟨hW, rfl⟩, rfl⟩
  have a2 : train h (y j) (X j) (s.W₀ j) R ≤ trainAll h (y j) (X j) := by
    obtain ⟨V, hV, eV⟩ := (train_attained ch (y j) (X j) (overlap_nonempty s j hR)).1
    rw [← eV]
    exact gW ⟨V, hV.1, rfl⟩
  have b1 := abs_lt.mp (by have := hj _ oW; rwa [Real.dist_eq] at this)
  have b2 := abs_lt.mp (by have := hj _ hR; rwa [Real.dist_eq] at this)
  have b3 := g ⟨_, oW, rfl⟩
  rw [Real.dist_eq, abs_lt]
  rw [← e] at b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **Limit points of the overlaps of asymptotic maximizers maximize the value.** -/
theorem argmax {W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1)
    (near : Tendsto (fun j => trainAll h (y j) (X j) - score h (y j) (X j) (W j)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Matrix (Fin k) (Fin r) ℝ} (lim : Tendsto (fun j => (s.W₀ (φ j))ᵀ * W (φ j)) atTop (𝓝 R)) :
    R ∈ overlaps k r ∧ IsMaxOn (v) (overlaps k r) R := by
  have o (j) := (exists_join (s.room j) (s.sum j) (hW j)).1
  have hR : R ∈ overlaps k r := overlaps_closed.mem_of_tendsto lim (Eventually.of_forall fun j => o _)
  refine ⟨hR, fun R₁ h₁ => ?_⟩
  obtain ⟨cv, _⟩ := A.uniform ch
  have bdd := (overlaps_compact.image_of_continuousOn cv).bddAbove
  have t : Tendsto (fun j => score h (y j) (X j) (W j)) atTop (𝓝 (sSup (v '' overlaps k r))) := by
    simpa using (A.all ch).sub near
  refine (le_csSup bdd ⟨R₁, h₁, rfl⟩).trans (le_of_forall_pos_le_add fun ε hε => ?_)
  have ev := (t.comp hφ.tendsto_atTop).eventually (lt_mem_nhds (sub_lt_self _ hε))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ev
  have := A.upper (fun j => φ (j + J)) (fun a b hab => hφ (Nat.add_lt_add_right hab J)) (fun j => W (φ (j + J))) (fun j => hW _) R hR
    (lim.comp (tendsto_add_atTop_nat J)) (sSup (v '' overlaps k r) - ε) fun j => (hJ (j + J) (by omega)).le
  linarith
end Approached
end Projection.Teacher
#print axioms Projection.Teacher.trainAll_attained
#print axioms Projection.Teacher.Approached.uniform
#print axioms Projection.Teacher.Approached.all
#print axioms Projection.Teacher.Approached.argmax
