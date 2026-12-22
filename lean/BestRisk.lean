import LabelLaws
import SequenceUniform
import Polygon
/-! **The best training score uniformly in the overlap.** For a continuous score that is bounded above
and has at most quadratic decrease, the best average over frames with overlap `R` converges, uniformly
in `R`, to the largest value of a feasible law. -/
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

/-- Feasible laws are closed under weak limits. -/
theorem feasible_closed {Θ : Type} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ] [Nonempty (Fin r)]
    {Z : Systems r ρ} {u : ℝ} (hu : u ≠ 0) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)} (h : Tendsto ν' atTop (𝓝 ν)) (hν : ∀ j, ν' j ∈ Feasible Z u) : ν ∈ Feasible Z u := by
  intro S
  have pos : 0 < S.m := Nat.pos_of_ne_zero fun h0 => by
    have a := S.sum
    rw [h0, Finset.sum_range_zero] at a
    exact zero_ne_one a
  refine (System.least_lsc (Y := Z.sys S) pos hu h).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun a ha => by
    obtain ⟨j, hj⟩ := ha.exists
    exact hj.trans (hν j S)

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

variable {ρ : Measure (Mark k Y)} [IsProbabilityMeasure ρ] [Nonempty (Fin r)] {Z : Systems r ρ} {u C : ℝ} (hu : u ≠ 0)
  {θ : ∀ j, Fin (n j) → Mark k Y} {X : ∀ j, Fin (n j) → Fin (d j) → ℝ} (hθ : ∀ j i, (θ j i).fst = toLp 2 ((s.W₀ j)ᵀ *ᵥ X j i))
  (N : Nice Z u C θ fun j => cross (s.P j) (X j))
  {h : Joint Y r → ℝ} (ch : Continuous h) {c : ℝ} (low : ∀ x, -(c * (1 + ‖x‖ ^ 2)) ≤ h x) (top : ∀ x, h x ≤ c)
include N

omit hu hθ ch low top in
theorem feasible_nonempty : (Feasible Z u).Nonempty := by
  obtain ⟨ξ, ψ, hψ, hl⟩ := ball_subseq (N.bound.mono fun j hj => hj (base (s.room j)) (base_unit _))
  exact ⟨ξ, N.limits ξ ψ hψ (fun j => base (s.room _)) (fun j => base_unit _) hl⟩

omit N in
include low top in
theorem growth (x : Joint Y r) : |h x| ≤ c * (1 + ‖x‖ ^ 2) := by
  have c0 : 0 ≤ c := by
    have a := low 0
    have b := top 0
    rw [norm_zero] at a
    linarith
  refine abs_le.mpr ⟨low x, (top x).trans ?_⟩
  nlinarith [sq_nonneg ‖x‖]

omit hu in
include ch low top in
theorem feasible_integrable (R : Matrix (Fin k) (Fin r) ℝ) {ξ : ProbabilityMeasure (Joint (Mark k Y) r)} (hξ : ξ ∈ Feasible Z u) : Integrable h (merge R ξ : Measure (Joint Y r)) := by
  have a := ball_integrable (N.inside hξ)
  have b := merge_integrable R a
  have g := growth low top
  exact growth_integrable b ch g

include hu ch low top

/-- The value is attained by a feasible law. -/
theorem value_attained (R : Matrix (Fin k) (Fin r) ℝ) (hR : R ∈ overlaps k r) : IsGreatest ((fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))) '' Feasible Z u) (value (Feasible Z u) h R) := by
  have inth {ξ : ProbabilityMeasure (Joint (Mark k Y) r)} (hξ : ξ ∈ Feasible Z u) : Integrable h (merge R ξ : Measure (Joint Y r)) := feasible_integrable s N ch low top R hξ
  have bdd : BddAbove ((fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))) '' Feasible Z u) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    calc ∫ x, h x ∂(merge R ξ : Measure (Joint Y r)) ≤ ∫ _, c ∂(merge R ξ : Measure (Joint Y r)) := integral_mono (inth hξ) (integrable_const c) top
      _ = c := by simp
  have ne := (feasible_nonempty s N).image fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))
  refine ⟨?_, fun a ha => le_csSup bdd ha⟩
  obtain ⟨v, _, hv, hm⟩ := exists_seq_tendsto_sSup ne bdd
  choose ξ' hξ' e using hm
  obtain ⟨ξ, ψ, hψ, hl⟩ := ball_subseq (Eventually.of_forall fun j => N.inside (hξ' j))
  have hξ : ξ ∈ Feasible Z u := feasible_closed hu hl fun j => hξ' _
  refine ⟨ξ, hξ, le_antisymm (le_csSup bdd ⟨ξ, hξ, rfl⟩) (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  have a := upper_average (merge_weak (R' := fun _ => R) (fun _ => hR) hR tendsto_const_nhds hl) ch top (fun j => inth (hξ' (ψ j))) (inth hξ) hε
  exact le_of_tendsto (hv.comp hψ.tendsto_atTop) (a.mono fun j hj => by rw [Function.comp_apply, ← e]; exact hj)

include hθ

/-- **No sequence of frames does better.** -/
theorem risk_upper {φ : ℕ → ℕ} (hφ : StrictMono φ) {W : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r)
    (lim : Tendsto (fun j => (s.W₀ (φ j))ᵀ * W j) atTop (𝓝 R)) {a : ℝ} (ha : ∀ j, a ≤ score h (labels (θ (φ j))) (X (φ j)) (W j)) : a ≤ value (Feasible Z u) h R := by
  obtain ⟨ξ, hξ, ψ, hψ, hl⟩ := laws_upper s hθ N hφ hW lim
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have g := upper_average hl ch top (fun j => law_integrable _ _) (feasible_integrable s N ch low top R hξ) hε
  obtain ⟨j, hj⟩ := g.exists
  rw [law_average] at hj
  exact (ha (ψ j)).trans (hj.trans (add_le_add ((value_attained s hu N ch low top R hR).2 ⟨ξ, hξ, rfl⟩) le_rfl))

/-- **Some frames do as well**, at any overlaps that converge. -/
theorem risk_lower {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) (lim : Tendsto R' atTop (𝓝 R)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, value (Feasible Z u) h R - ε ≤ train h (labels (θ j)) (X j) (s.W₀ j) (R' j) := by
  obtain ⟨ξ, hξ, e⟩ := (value_attained s hu N ch low top R hR).1
  have e' : value (Feasible Z u) h R = ∫ x, h x ∂(merge R ξ : Measure (Joint Y r)) := e.symm
  obtain ⟨W, hW, ho, hl⟩ := laws_lower s hθ N hξ hR' lim
  have i0 := ball_integrable (N.inside hξ)
  have i := merge_integrable R i0
  obtain ⟨w1, w2⟩ := weak_of_transport (square_finite i) hl
  have w3 : Tendsto (fun j => ∫ y, ‖y‖ ^ 2 ∂(law (sample (labels (θ j)) (W j) (X j)) : Measure (Joint Y r))) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(merge R ξ : Measure (Joint Y r)))) :=
    w2.congr fun j => (law_average _ fun y => ‖y‖ ^ 2).symm
  have g0 := growth low top
  have g := quad_low w1 w3 (fun j => law_integrable _ _) i ch g0 hε
  filter_upwards [g] with j hj
  have t := (train_attained ch (labels (θ j)) (X j) (overlap_nonempty s j (hR' j))).2 (mem_image_of_mem _ (show W j ∈ {V | Vᵀ * V = 1 ∧ (s.W₀ j)ᵀ * V = R' j} from ⟨hW j, ho j⟩))
  have q : ∫ x, h x ∂(law (sample (labels (θ j)) (W j) (X j)) : Measure (Joint Y r)) = score h (labels (θ j)) (X j) (W j) := law_average _ _
  rw [e']
  rw [q] at hj
  exact hj.trans t

/-- The best score at convergent overlaps. -/
theorem risk_along {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) (lim : Tendsto R' atTop (𝓝 R)) :
    Tendsto (fun j => train h (labels (θ j)) (X j) (s.W₀ j) (R' j)) atTop (𝓝 (value (Feasible Z u) h R)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have up : ∀ᶠ j in atTop, train h (labels (θ j)) (X j) (s.W₀ j) (R' j) < value (Feasible Z u) h R + ε := by
    by_contra hc
    rw [not_eventually] at hc
    obtain ⟨φ, hφ, hx⟩ := extraction_of_frequently_atTop hc
    have a (j) := (train_attained ch (labels (θ (φ j))) (X (φ j)) (overlap_nonempty s (φ j) (hR' (φ j)))).1
    choose W hW e using a
    have := risk_upper s hu hθ N ch low top hφ (fun j => (hW j).1) hR ((lim.comp hφ.tendsto_atTop).congr fun j => (hW j).2.symm)
      (a := value (Feasible Z u) h R + ε) fun j => by rw [e]; exact not_lt.mp (hx j)
    linarith
  filter_upwards [up, risk_lower s hu hθ N ch low top hR' hR lim (half_pos hε)] with j h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Equation (24)**, and the continuity of the value. -/
theorem risk_uniform : ContinuousOn (value (Feasible Z u) h) (overlaps k r) ∧
    TendstoUniformlyOn (fun j => train h (labels (θ j)) (X j) (s.W₀ j)) (value (Feasible Z u) h) atTop (overlaps k r) := by
  have H (x : ℕ → Matrix (Fin k) (Fin r) ℝ) (hx : ∀ j, x j ∈ overlaps k r) (a) (ha : a ∈ overlaps k r) (l : Tendsto x atTop (𝓝 a)) := risk_along s hu hθ N ch low top hx ha l
  exact ⟨limit_continuous H, limit_uniform H overlaps_compact⟩

/-- **The best score over all frames.** -/
theorem risk_all : Tendsto (fun j => trainAll h (labels (θ j)) (X j)) atTop (𝓝 (sSup (value (Feasible Z u) h '' overlaps k r))) := by
  obtain ⟨cv, hv⟩ := risk_uniform s hu hθ N ch low top
  have ne : (overlaps k r).Nonempty := overlaps_nonempty
  obtain ⟨⟨R, hR, e⟩, g⟩ := (overlaps_compact.image_of_continuousOn cv).isGreatest_sSup (ne.image _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε] with j hj
  have fr : {W : Matrix (Fin (d j)) (Fin r) ℝ | Wᵀ * W = 1}.Nonempty := (overlap_nonempty s j hR).mono fun W hW => hW.1
  have A := trainAll_attained ch (labels (θ j)) (X j) fr
  obtain ⟨⟨W, hW, eW⟩, gW⟩ := A
  have oW := (exists_join (s.room j) (s.sum j) hW).1
  have a1 : trainAll h (labels (θ j)) (X j) ≤ train h (labels (θ j)) (X j) (s.W₀ j) ((s.W₀ j)ᵀ * W) := by
    rw [← eW]
    exact (train_attained ch _ _ (overlap_nonempty s j oW)).2 ⟨W, ⟨hW, rfl⟩, rfl⟩
  have a2 : train h (labels (θ j)) (X j) (s.W₀ j) R ≤ trainAll h (labels (θ j)) (X j) := by
    obtain ⟨V, hV, eV⟩ := (train_attained ch (labels (θ j)) (X j) (overlap_nonempty s j hR)).1
    rw [← eV]
    exact gW ⟨V, hV.1, rfl⟩
  have b1 := abs_lt.mp (by have := hj _ oW; rwa [Real.dist_eq] at this)
  have b2 := abs_lt.mp (by have := hj _ hR; rwa [Real.dist_eq] at this)
  have b3 := g ⟨_, oW, rfl⟩
  rw [Real.dist_eq, abs_lt]
  rw [← e] at b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **Limit points of the overlaps of asymptotic maximizers maximize the value.** -/
theorem risk_argmax {W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1)
    (near : Tendsto (fun j => trainAll h (labels (θ j)) (X j) - score h (labels (θ j)) (X j) (W j)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Matrix (Fin k) (Fin r) ℝ} (lim : Tendsto (fun j => (s.W₀ (φ j))ᵀ * W (φ j)) atTop (𝓝 R)) :
    R ∈ overlaps k r ∧ IsMaxOn (value (Feasible Z u) h) (overlaps k r) R := by
  have o (j) := (exists_join (s.room j) (s.sum j) (hW j)).1
  have hR : R ∈ overlaps k r := overlaps_closed.mem_of_tendsto lim (Eventually.of_forall fun j => o _)
  refine ⟨hR, fun R₁ h₁ => ?_⟩
  obtain ⟨cv, _⟩ := risk_uniform s hu hθ N ch low top
  have bdd := (overlaps_compact.image_of_continuousOn cv).bddAbove
  have t : Tendsto (fun j => score h (labels (θ j)) (X j) (W j)) atTop (𝓝 (sSup (value (Feasible Z u) h '' overlaps k r))) := by
    simpa using (risk_all s hu hθ N ch low top).sub near
  refine (le_csSup bdd ⟨R₁, h₁, rfl⟩).trans (le_of_forall_pos_le_add fun ε hε => ?_)
  have ev := (t.comp hφ.tendsto_atTop).eventually (lt_mem_nhds (sub_lt_self _ hε))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ev
  have := risk_upper s hu hθ N ch low top (φ := fun j => φ (j + J)) (fun a b hab => hφ (Nat.add_lt_add_right hab J)) (W := fun j => W (φ (j + J))) (fun j => hW _) hR
    (lim.comp (tendsto_add_atTop_nat J)) (a := sSup (value (Feasible Z u) h '' overlaps k r) - ε) fun j => (hJ (j + J) (by omega)).le
  linarith
end Projection.Teacher
#print axioms Projection.Teacher.value_attained
#print axioms Projection.Teacher.risk_uniform
#print axioms Projection.Teacher.risk_all
#print axioms Projection.Teacher.risk_argmax
