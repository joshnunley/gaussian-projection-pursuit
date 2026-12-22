import BestLimit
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

variable {n d m : ℕ → ℕ} [∀ j, NeZero (n j)] (s : Setup n d m k r Y)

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

/-- Both bounds together. -/
theorem risk_approached : Approached s (fun j => labels (θ j)) X h (value (Feasible Z u) h) :=
  ⟨fun _ hφ _ hW _ hR lim _ ha => risk_upper s hu hθ N ch low top hφ hW hR lim ha, fun _ hR' _ hR lim _ hε => risk_lower s hu hθ N ch low top hR' hR lim hε⟩

/-- **Equation (24)**, and the continuity of the value. -/
theorem risk_uniform : ContinuousOn (value (Feasible Z u) h) (overlaps k r) ∧
    TendstoUniformlyOn (fun j => train h (labels (θ j)) (X j) (s.W₀ j)) (value (Feasible Z u) h) atTop (overlaps k r) :=
  (risk_approached s hu hθ N ch low top).uniform ch

/-- **The best score over all frames.** -/
theorem risk_all : Tendsto (fun j => trainAll h (labels (θ j)) (X j)) atTop (𝓝 (sSup (value (Feasible Z u) h '' overlaps k r))) :=
  (risk_approached s hu hθ N ch low top).all ch

/-- **Limit points of the overlaps of asymptotic maximizers maximize the value.** -/
theorem risk_argmax {W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1)
    (near : Tendsto (fun j => trainAll h (labels (θ j)) (X j) - score h (labels (θ j)) (X j) (W j)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Matrix (Fin k) (Fin r) ℝ} (lim : Tendsto (fun j => (s.W₀ (φ j))ᵀ * W (φ j)) atTop (𝓝 R)) :
    R ∈ overlaps k r ∧ IsMaxOn (value (Feasible Z u) h) (overlaps k r) R :=
  (risk_approached s hu hθ N ch low top).argmax ch hW near hφ lim
end Projection.Teacher
#print axioms Projection.Teacher.value_attained
#print axioms Projection.Teacher.risk_uniform
#print axioms Projection.Teacher.risk_all
#print axioms Projection.Teacher.risk_argmax
