import HiddenRisk
import BackwardValue
import OverlapValue
import Majorant
/-! **Formula (25)** for bounded continuous scores and step coefficients. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → Y} [Nonempty (Fin r)] {α u : ℝ}

/-- **Formula (25).** The value of an overlap `R`, for a bounded continuous score `h`, is the infimum
over step coefficients `M`, `λ`, `C` with `∫ M = 1 - Rᵀ R` of
`E f_Y(0, Rᵀ G) + (2 α)⁻¹ ∫₀¹ tr [M(t) (C + ∫ₜ¹ λ(s) M(s) ds)⁻¹] dt`. The overlap may be singular. The value is
attained by a feasible law. -/
theorem value_formula (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hφ : Measurable (Function.uncurry φ)) (h4 : Integrable (fun p : E × (Fin k → ℝ) => ‖φ p.2 p.1‖ ^ 4) (η.prod (gauss (Fin k))))
    (Z : Systems r (markLaw η φ)) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) {h : Joint Y r → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    IsGreatest ((fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))) '' Feasible Z u) (value (Feasible Z u) h R) ∧
    IsGLB (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R) (value (Feasible Z u) h R) := by
  have pρ := markLaw_prob (η := η) hφ
  obtain ⟨reg, cpt, best⟩ := feasible_value (Θ := Mark k Y) (ρ := markLaw η φ) (r := r) hα hu (mark_moment hφ h4) Z
  set F := Feasible Z u with hF
  let I (g : Joint Y r → ℝ) (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) : ℝ := ∫ x, g (blend R x) ∂(ξ : Measure (Joint (Mark k Y) r))
  have hm : Mild B h := ⟨ch, hB⟩
  -- bounds and convergence of averages
  have int {B : ℝ} {g : Joint Y r → ℝ} (hg : Mild B g) (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) : Integrable (fun x => g (blend R x)) (ξ : Measure (Joint (Mark k Y) r)) :=
    Integrable.of_bound (hg.cont.comp (blend_cont R)).aestronglyMeasurable B (Eventually.of_forall fun x => hg.bdd _)
  have mono {B B' : ℝ} {g g' : Joint Y r → ℝ} (hg : Mild B g) (hg' : Mild B' g') (le : ∀ x, g x ≤ g' x) (ξ) : I g ξ ≤ I g' ξ := integral_mono (int hg ξ) (int hg' ξ) fun x => le _
  have weak {B : ℝ} {g : Joint Y r → ℝ} (hg : Mild B g) {ξ' : ℕ → ProbabilityMeasure (Joint (Mark k Y) r)} {ξ : ProbabilityMeasure (Joint (Mark k Y) r)} (l : Tendsto ξ' atTop (𝓝 ξ)) :
      Tendsto (fun j => I g (ξ' j)) atTop (𝓝 (I g ξ)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp l) (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g (blend R x)) (hg.cont.comp (blend_cont R)) B fun x => by rw [Real.norm_eq_abs]; exact hg.bdd _)
  have dom {g : ℕ → Joint Y r → ℝ} (hg : ∀ n, Mild B (g n)) (l : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (h x))) (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) : Tendsto (fun n => I (g n) ξ) atTop (𝓝 (I h ξ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => (int (hg n) ξ).aestronglyMeasurable) (integrable_const B) (fun n => Eventually.of_forall fun x => (hg n).bdd _) (Eventually.of_forall fun x => l _)
  have avg (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) : ∫ x, h x ∂(merge R ξ : Measure (Joint Y r)) = I h ξ := merge_average R ξ ch
  have im : (fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))) '' F = I h '' F := image_congr fun ξ _ => avg ξ
  -- the formula for bounded Lipschitz scores
  have lip {n : ℕ} {g : Joint Y r → ℝ} (hg : BL n B g) := zero_coefficients (η := η) hφ hα hu reg hR (Nat.cast_nonneg n) hg
  have top {n : ℕ} {g : Joint Y r → ℝ} (hg : BL n B g) := best _ _ _ (blend_BL R (Nat.cast_nonneg n) hg)
  -- approximation from both sides
  let up (n : ℕ) : Joint Y r → ℝ := majorant h n
  have hup (n : ℕ) : BL n B (up n) := majorant_BL hB n
  have hB' (x) : |(fun x => -h x) x| ≤ B := by rw [abs_neg]; exact hB x
  let dn (n : ℕ) (x : Joint Y r) : ℝ := -majorant (fun x => -h x) n x
  have hdn (n : ℕ) : BL n B (dn n) := by
    have a := (majorant_BL hB' n).scale (-1)
    rw [abs_neg, abs_one, one_mul, one_mul] at a
    exact (funext fun x => (neg_one_mul _).symm : dn n = _) ▸ a
  have below (P : Coefficients (1 - Rᵀ * R)) (ξ) (hξ : ξ ∈ F) : I h ξ ≤ P.reward η φ α h R := by
    have l : Tendsto (fun n => I (dn n) ξ) atTop (𝓝 (I h ξ)) := dom (fun n => (hdn n).mild) (fun x => by
      have := (majorant_tendsto hB' ch.neg x).neg
      simpa [dn] using this) ξ
    refine le_of_tendsto' l fun n => ?_
    have a := (top (hdn n)).2 ⟨ξ, hξ, rfl⟩
    have b := (lip (hdn n)).1 ⟨P, rfl⟩
    have c := P.reward_mono (η := η) (α := α) hφ (hdn n).mild hm (fun x => by
      have := le_majorant hB' n x
      simp only [dn]; linarith) R
    exact a.trans (b.trans c)
  have above {b : ℝ} (hb : b ∈ lowerBounds (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R)) : ∃ ξ ∈ F, b ≤ I h ξ := by
    have s (n : ℕ) : ∃ ξ ∈ F, b ≤ I (up n) ξ := by
      obtain ⟨ξ, hξ, e⟩ := (top (hup n)).1
      refine ⟨ξ, hξ, ?_⟩
      change I (up n) ξ = _ at e
      rw [e]
      refine (lip (hup n)).2 ?_
      rintro _ ⟨P, rfl⟩
      exact (hb ⟨P, rfl⟩).trans (P.reward_mono (η := η) (α := α) hφ hm (hup n).mild (le_majorant hB n) R)
    choose ξ' hξ' hle using s
    obtain ⟨ξ, hξ, ψ, hψ, l⟩ := cpt ξ' hξ'
    refine ⟨ξ, hξ, ge_of_tendsto' (dom (fun n => (hup n).mild) (fun x => majorant_tendsto hB ch x) ξ) fun m => ?_⟩
    refine ge_of_tendsto (weak (hup m).mild l) ((eventually_ge_atTop m).mono fun j hj => ?_)
    exact (hle (ψ j)).trans (mono (hup _).mild (hup m).mild (majorant_anti hB (hj.trans (hψ.id_le j))) _)
  -- the value is attained
  have ne : F.Nonempty := by
    obtain ⟨ξ, hξ, _⟩ := (top (hup 0)).1
    exact ⟨ξ, hξ⟩
  have bdd : BddAbove (I h '' F) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨ξ, _, rfl⟩
    have a := integral_mono (int hm ξ) (integrable_const B) fun x => (abs_le.mp (hB (blend R x))).2
    simpa using a
  have v : value F h R = sSup (I h '' F) := by rw [value, im]
  have g : IsGLB (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R) (value F h R) := by
    rw [v]
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨P, rfl⟩
      refine csSup_le (ne.image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact below P ξ hξ
    · obtain ⟨ξ, hξ, le⟩ := above hb
      exact le.trans (le_csSup bdd ⟨ξ, hξ, rfl⟩)
  refine ⟨?_, g⟩
  rw [im]
  obtain ⟨ξ, hξ, le⟩ := above g.1
  have mem := le_csSup bdd ⟨ξ, hξ, rfl⟩
  rw [← v] at mem
  exact ⟨⟨ξ, hξ, le_antisymm mem le⟩, fun a ha => v ▸ le_csSup bdd ha⟩

/-- Formula (25) with an infimum. -/
theorem value_inf (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hφ : Measurable (Function.uncurry φ)) (h4 : Integrable (fun p : E × (Fin k → ℝ) => ‖φ p.2 p.1‖ ^ 4) (η.prod (gauss (Fin k))))
    (Z : Systems r (markLaw η φ)) {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) {h : Joint Y r → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    value (Feasible Z u) h R = ⨅ P : Coefficients (1 - Rᵀ * R), P.reward η φ α h R := by
  have g := (value_formula hα hu hφ h4 Z hR ch hB).2
  have ne : (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    rw [e, isGLB_empty_iff] at g
    exact not_isTop _ g
  exact (g.csInf_eq ne).symm

/-- The value of a bounded continuous score with free overlap, the dual form of the conjecture. -/
theorem value_all (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hφ : Measurable (Function.uncurry φ)) (h4 : Integrable (fun p : E × (Fin k → ℝ) => ‖φ p.2 p.1‖ ^ 4) (η.prod (gauss (Fin k))))
    (Z : Systems r (markLaw η φ)) {h : Joint Y r → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    sSup (value (Feasible Z u) h '' overlaps k r) = ⨆ R : overlaps k r, ⨅ P : Coefficients (1 - (R : Matrix (Fin k) (Fin r) ℝ)ᵀ * (R : Matrix (Fin k) (Fin r) ℝ)), P.reward η φ α h (R : Matrix (Fin k) (Fin r) ℝ) := by
  rw [sSup_image']
  exact iSup_congr fun R => value_inf hα hu hφ h4 Z R.2 ch hB
end Projection.Teacher
#print axioms Projection.Teacher.value_formula
#print axioms Projection.Teacher.value_inf
#print axioms Projection.Teacher.value_all
