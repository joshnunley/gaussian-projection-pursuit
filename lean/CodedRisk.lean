import CodedLabels
import HiddenRisk
import OverlapValue
/-! **Possible laws and best scores for labels of any law.** The coded labels satisfy Theorem 9. The
conclusions for bounded continuous scores pass to the original labels, since weak limits decode. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs

/-- Averages of a bounded continuous function at a weak limit. -/
theorem weak_average {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] {μ : ℕ → ProbabilityMeasure T} {ν : ProbabilityMeasure T} (l : Tendsto μ atTop (𝓝 ν))
    {h : T → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) : Tendsto (fun j => ∫ x, h x ∂(μ j : Measure T)) atTop (𝓝 (∫ x, h x ∂(ν : Measure T))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp l) (BoundedContinuousFunction.ofNormedAddCommGroup h ch B fun x => by rw [Real.norm_eq_abs]; exact hB x)

theorem average_bound {T : Type*} [MeasurableSpace T] (ν : ProbabilityMeasure T) {h : T → ℝ} (mh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) : ∫ x, h x ∂(ν : Measure T) ≤ B := by
  have a := integral_mono (Integrable.of_bound mh.aestronglyMeasurable B (Eventually.of_forall hB) : Integrable h (ν : Measure T)) (integrable_const B) fun x => (abs_le.mp (hB x)).2
  simpa using a

/-- Every feasible law is attained in the weak sense, at any overlaps that converge. -/
theorem weak_lower {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {n d m : ℕ → ℕ} [∀ j, NeZero (n j)] (s : Setup n d m k r Y)
    {ρ : Measure (Mark k Y)} {Z : Systems r ρ} {u C : ℝ} {θ : ∀ j, Fin (n j) → Mark k Y} {X : ∀ j, Fin (n j) → Fin (d j) → ℝ} (hθ : ∀ j i, (θ j i).fst = toLp 2 ((s.W₀ j)ᵀ *ᵥ X j i))
    (N : Nice Z u C θ fun j => cross (s.P j) (X j)) {ζ : ProbabilityMeasure (Joint (Mark k Y) r)} (hζ : ζ ∈ Feasible Z u) {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r)
    {R : Matrix (Fin k) (Fin r) ℝ} (lim : Tendsto R' atTop (𝓝 R)) :
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R' j) ∧ Tendsto (fun j => law (sample (labels (θ j)) (W j) (X j))) atTop (𝓝 (merge R ζ)) := by
  obtain ⟨W, hW, ho, l⟩ := laws_lower s hθ N hζ hR' lim
  have fin : ∫⁻ y, edist y 0 ^ 2 ∂(merge R ζ : Measure (Joint Y r)) ≠ ⊤ := by
    obtain ⟨j, hj⟩ := (l.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal 1 by simp))).exists
    exact finite_of_transport hj
  obtain ⟨w, -⟩ := weak_of_transport fin l
  exact ⟨W, hW, ho, w⟩

variable {k r : ℕ} {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → ℝ}

section Sets
variable [Nonempty (Fin r)] {α u : ℝ} (hφ : Measurable (Function.uncurry φ)) (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (Z : Systems r (markLaw η (coded φ)))
include hφ hα hu

/-- Sequential compactness of the laws at a fixed overlap. -/
theorem coded_subseq (ξ' : ℕ → ProbabilityMeasure (Joint (Mark k ℝ) r)) (hξ : ∀ j, ξ' j ∈ Coded Z u) : ∃ ξ ∈ Coded Z u, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ R ∈ overlaps k r, Tendsto (fun j => merge R (ξ' (ψ j))) atTop (𝓝 (merge R ξ)) := by
  have pρ := markLaw_prob (η := η) (coded_meas hφ)
  obtain ⟨_, cpt, _⟩ := feasible_value (Θ := Mark k ℝ) (ρ := markLaw η (coded φ)) (r := r) hα hu (mark_moment (coded_meas hφ) (coded_moment hφ)) Z
  obtain ⟨ζ, hζ, ψ, hψ, l⟩ := cpt (fun j => lockLaw (ξ' j)) hξ
  obtain ⟨ξ, hξ', rfl⟩ := exists_lock hφ hζ
  exact ⟨ξ, hξ', ψ, hψ, fun R hR => coded_reflect (R' := fun _ => R) (ξ' := fun j => ξ' (ψ j)) (fun _ => hR) hR tendsto_const_nhds l⟩

theorem coded_nonempty : (Coded Z u).Nonempty := by
  have pρ := markLaw_prob (η := η) (coded_meas hφ)
  obtain ⟨_, _, best⟩ := feasible_value (Θ := Mark k ℝ) (ρ := markLaw η (coded φ)) (r := r) hα hu (mark_moment (coded_meas hφ) (coded_moment hφ)) Z
  have z : BL 0 0 (fun _ : Joint (Mark k ℝ) r => (0:ℝ)) := BL.zero
  obtain ⟨ζ, hζ, _⟩ := (best _ _ _ z).1
  obtain ⟨ξ, hξ, _⟩ := exists_lock hφ hζ
  exact ⟨ξ, hξ⟩

/-- **The value is attained**, for every bounded continuous score. -/
theorem coded_attained {h : Joint ℝ r → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) :
    IsGreatest ((fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint ℝ r))) '' Coded Z u) (value (Coded Z u) h R) := by
  set I := (fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint ℝ r))) '' Coded Z u with hI
  have ne : I.Nonempty := (coded_nonempty hφ hα hu Z).image _
  have bdd : BddAbove I := by
    refine ⟨B, ?_⟩
    rintro _ ⟨ξ, _, rfl⟩
    exact average_bound _ ch.measurable hB
  refine ⟨?_, fun a ha => le_csSup bdd ha⟩
  obtain ⟨a, _, la, ha⟩ := exists_seq_tendsto_sSup ne bdd
  choose ξ' hξ' e using ha
  obtain ⟨ξ, hξ, ψ, hψ, l⟩ := coded_subseq hφ hα hu Z ξ' hξ'
  refine ⟨ξ, hξ, tendsto_nhds_unique (weak_average (l R hR) ch hB) ?_⟩
  exact (la.comp hψ.tendsto_atTop).congr fun j => (e (ψ j)).symm
end Sets

variable {n d m : ℕ → ℕ} [∀ j, NeZero (n j)] (s : Setup n d m k r ℝ) {Z : Systems r (markLaw η (coded φ))} {u C : ℝ} (hφ : Measurable (Function.uncurry φ))
  {θ : ∀ j, Fin (n j) → Mark k ℝ} {X : ∀ j, Fin (n j) → Fin (d j) → ℝ} (hθ : ∀ j i, (θ j i).fst = toLp 2 ((s.W₀ j)ᵀ *ᵥ X j i))
  (N : Nice Z u C θ fun j => cross (s.P j) (X j)) {y : ∀ j, Fin (n j) → ℝ} (hy : ∀ j i, (θ j i).snd = Real.arctan (y j i))
include hφ hθ N hy

theorem coded_sample (j : ℕ) (W : Matrix (Fin (d j)) (Fin r) ℝ) : codeLaw (law (sample (y j) W (X j))) = law (sample (labels (θ j)) W (X j)) := by
  rw [codeLaw_law]
  refine congrArg law (funext fun i => ?_)
  change (toLp 2 (Real.arctan (y j i), toLp 2 (Wᵀ *ᵥ X j i)) : Joint ℝ r) = toLp 2 ((θ j i).snd, toLp 2 (Wᵀ *ᵥ X j i))
  rw [hy]

theorem coded_upper {φ' : ℕ → ℕ} (hφ' : StrictMono φ') {W : ∀ j, Matrix (Fin (d (φ' j))) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1) {R : Matrix (Fin k) (Fin r) ℝ}
    (lim : Tendsto (fun j => (s.W₀ (φ' j))ᵀ * W j) atTop (𝓝 R)) :
    ∃ ξ ∈ Coded Z u, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => law (sample (y (φ' (ψ j))) (W (ψ j)) (X (φ' (ψ j))))) atTop (𝓝 (merge R ξ)) := by
  obtain ⟨ζ, hζ, ψ, hψ, l⟩ := laws_upper s hθ N hφ' hW lim
  obtain ⟨ξ, hξ, rfl⟩ := exists_lock hφ hζ
  refine ⟨ξ, hξ, ψ, hψ, code_reflect ?_⟩
  rw [← merge_lock]
  exact l.congr fun j => (coded_sample s hφ hθ N hy _ _).symm

theorem coded_lower {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ ∈ Coded Z u) {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) {R : Matrix (Fin k) (Fin r) ℝ}
    (lim : Tendsto R' atTop (𝓝 R)) :
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R' j) ∧ Tendsto (fun j => law (sample (y j) (W j) (X j))) atTop (𝓝 (merge R ξ)) := by
  have hξ' : lockLaw ξ ∈ Feasible Z u := hξ
  obtain ⟨W, hW, ho, w⟩ := weak_lower s hθ N hξ' hR' lim
  refine ⟨W, hW, ho, code_reflect ?_⟩
  rw [← merge_lock]
  exact w.congr fun j => (coded_sample s hφ hθ N hy _ _).symm

/-- **Corollary 10, the possible laws at a fixed overlap.** -/
theorem coded_overlap {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) (ν : ProbabilityMeasure (Joint ℝ r)) : List.TFAE [
    ∃ ξ ∈ Coded Z u, ν = merge R ξ,
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R) ∧
      Tendsto (fun j => law (sample (y j) (W j) (X j))) atTop (𝓝 ν),
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : ∀ j, Matrix (Fin (d (ψ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => (s.W₀ (ψ j))ᵀ * W j) atTop (𝓝 R) ∧
      Tendsto (fun j => law (sample (y (ψ j)) (W j) (X (ψ j)))) atTop (𝓝 ν)] := by
  tfae_have 1 → 2 := by
    rintro ⟨ξ, hξ, rfl⟩
    exact coded_lower s hφ hθ N hy hξ (R' := fun _ => R) (fun _ => hR) tendsto_const_nhds
  tfae_have 2 → 3 := fun ⟨W, hW, he, h⟩ => ⟨id, strictMono_id, W, hW, tendsto_const_nhds.congr fun j => (he j).symm, h⟩
  tfae_have 3 → 1 := by
    rintro ⟨φ', hφ', W, hW, lim, h⟩
    obtain ⟨ξ, hξ, ψ, hψ, l⟩ := coded_upper s hφ hθ N hy hφ' hW lim
    exact ⟨ξ, hξ, tendsto_nhds_unique (h.comp hψ.tendsto_atTop) l⟩
  tfae_finish

/-- **Corollary 10, the possible laws of all frames.** -/
theorem coded_all (ν : ProbabilityMeasure (Joint ℝ r)) : List.TFAE [
    ∃ R ∈ overlaps k r, ∃ ξ ∈ Coded Z u, ν = merge R ξ,
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => law (sample (y j) (W j) (X j))) atTop (𝓝 ν),
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : ∀ j, Matrix (Fin (d (ψ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧
      Tendsto (fun j => law (sample (y (ψ j)) (W j) (X (ψ j)))) atTop (𝓝 ν)] := by
  tfae_have 1 → 2 := fun ⟨R, hR, h⟩ => by
    obtain ⟨W, hW, _, l⟩ := ((coded_overlap s hφ hθ N hy hR ν).out 0 1).mp h
    exact ⟨W, hW, l⟩
  tfae_have 2 → 3 := fun ⟨W, hW, h⟩ => ⟨id, strictMono_id, W, hW, h⟩
  tfae_have 3 → 1 := fun ⟨φ', hφ', W, hW, h⟩ => by
    obtain ⟨R, hR, χ, hχ, lim⟩ := (overlaps_compact (k := k) (r := r)).tendsto_subseq (x := fun j => (s.W₀ (φ' j))ᵀ * W j) fun j => (exists_join (s.room (φ' j)) (s.sum (φ' j)) (hW j)).1
    obtain ⟨ξ, hξ, ψ, hψ, l⟩ := coded_upper s hφ hθ N hy (hφ'.comp hχ) (W := fun j => W (χ j)) (fun j => hW _) lim
    exact ⟨R, hR, ξ, hξ, tendsto_nhds_unique (h.comp (hχ.comp hψ).tendsto_atTop) l⟩
  tfae_finish

variable [Nonempty (Fin r)] {α : ℝ} (hα : 0 < α) (hu : u ^ 2 = α⁻¹) {h : Joint ℝ r → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
include hα hu ch hB

/-- Both bounds for the best scores. -/
theorem coded_approached : Approached s y X h (value (Coded Z u) h) where
  upper φ' hφ' W hW R hR lim a ha := by
    obtain ⟨ξ, hξ, ψ, _, l⟩ := coded_upper s hφ hθ N hy hφ' hW lim
    refine (ge_of_tendsto' (weak_average l ch hB) fun j => ?_).trans ((coded_attained hφ hα hu Z ch hB hR).2 ⟨ξ, hξ, rfl⟩)
    exact (ha (ψ j)).trans_eq (law_average _ _).symm
  lower R' hR' R hR lim ε hε := by
    obtain ⟨ξ, hξ, e⟩ := (coded_attained hφ hα hu Z ch hB hR).1
    obtain ⟨W, hW, ho, l⟩ := coded_lower s hφ hθ N hy hξ hR' lim
    have e' : ∫ x, h x ∂(merge R ξ : Measure (Joint ℝ r)) = value (Coded Z u) h R := e
    have g := weak_average l ch hB
    rw [e'] at g
    filter_upwards [g.eventually (lt_mem_nhds (sub_lt_self _ hε))] with j hj
    have t := (train_attained ch (y j) (X j) (overlap_nonempty s j (hR' j))).2 (mem_image_of_mem _ (show W j ∈ {V | Vᵀ * V = 1 ∧ (s.W₀ j)ᵀ * V = R' j} from ⟨hW j, ho j⟩))
    exact (hj.le.trans_eq (law_average _ _)).trans t

/-- **Corollary 10, the best scores.** -/
theorem coded_scores (hs : ∀ j, k + m j = d j) : BestScores η φ s.W₀ (Coded Z u) y X h where
  value_max R hR := coded_attained hφ hα hu Z ch hB hR
  value_cont := ((coded_approached s hφ hθ N hy hα hu ch hB).uniform ch).1
  train_max j R hR := train_attained ch _ _ (overlap_nonempty s j hR)
  uniform := ((coded_approached s hφ hθ N hy hα hu ch hB).uniform ch).2
  all := by
    have A := coded_approached s hφ hθ N hy hα hu ch hB
    exact ⟨A.all ch, (overlaps_compact.image_of_continuousOn (A.uniform ch).1).isGreatest_sSup (overlaps_nonempty.image _)⟩
  limits W hW near ψ hψ R lim := by
    have b := (coded_approached s hφ hθ N hy hα hu ch hB).argmax ch hW near hψ lim
    have pρ := markLaw_prob (η := η) hφ
    have o (j) := (exists_join (s.room (ψ j)) (s.sum (ψ j)) (hW (ψ j))).1
    have t := weak_average (merge_weak o b.1 lim (tendsto_const_nhds (x := fresh r (markLaw η φ)))) ch hB
    rw [fresh_average hφ R ch] at t
    exact ⟨b.1, b.2, t.congr fun j => newRow_average (hs (ψ j)) (s.room (ψ j)) hφ (s.unit (ψ j)) (hW (ψ j)) ch⟩
end Projection.Teacher
#print axioms Projection.Teacher.coded_attained
#print axioms Projection.Teacher.coded_overlap
#print axioms Projection.Teacher.coded_all
#print axioms Projection.Teacher.coded_scores
