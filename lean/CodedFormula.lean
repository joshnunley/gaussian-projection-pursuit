import CodedRisk
import ValueFormula
import LabelTransfer
/-! **Formula (25) for labels of any law.** The score is cut off at coded labels beyond `arctan K`. Both
sides of the formula change by at most `2 B P(|Y| > K)`, uniformly in the laws and in the coefficients. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {k r : ℕ}

/-- The score at the coded label, cut off at `K`. -/
def clip (K : ℕ) (h : Joint ℝ r → ℝ) (x : Joint ℝ r) : ℝ := h (toLp 2 (Labels.decode K x.fst, x.snd))

theorem clip_mild (K : ℕ) {h : Joint ℝ r → ℝ} {B : ℝ} (hh : Mild B h) : Mild B (clip K h) := by
  have a : Continuous fun x : Joint ℝ r => x.fst := by fun_prop
  have b : Continuous fun x : Joint ℝ r => x.snd := by fun_prop
  exact ⟨hh.cont.comp ((WithLp.prod_continuous_toLp 2 _ _).comp (((Labels.decode_continuous K).comp a).prodMk b)), fun x => hh.bdd _⟩

theorem clip_code {K : ℕ} (h : Joint ℝ r → ℝ) {x : Joint ℝ r} (hx : |x.fst| ≤ K) : clip K h (code x) = h x := by
  change h (toLp 2 (Labels.decode K (Real.arctan x.fst), x.snd)) = h x
  rw [Labels.decode_correct hx]
  rfl

theorem back_clip {Q : Mt r} (P : Coefficients Q) {K : ℕ} (h : Joint ℝ r → ℝ) {y : ℝ} (hy : |y| ≤ K) : P.back (clip K h) (Real.arctan y) = P.back h y := by
  have e : terminal P.C (clip K h) (Real.arctan y) = terminal P.C h y := by
    funext x
    refine iSup_congr fun z => ?_
    congr 1
    exact clip_code h (x := toLp 2 (y, x + z)) hy
  rw [Coefficients.back, Coefficients.back, e]

variable {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → ℝ}

/-- `P(|Y| > K)`. -/
def beyond (η : Measure E) (φ : (Fin k → ℝ) → E → ℝ) (K : ℕ) : ℝ := Labels.tail (η.prod (gauss (Fin k))) (fun p => φ p.2 p.1) K

theorem reward_clip (hφ : Measurable (Function.uncurry φ)) {Q : Mt r} (P : Coefficients Q) (α : ℝ) {h : Joint ℝ r → ℝ} {B : ℝ} (hh : Mild B h) (K : ℕ) (R : Matrix (Fin k) (Fin r) ℝ) :
    |P.reward η φ α h R - P.reward η (coded φ) α (clip K h) R| ≤ 2 * B * beyond η φ K := by
  obtain ⟨_, b1⟩ := P.back_meas hφ hh R
  obtain ⟨_, b2⟩ := P.back_meas (coded_meas hφ) (clip_mild K hh) R
  have a := Labels.integral_cost (η.prod (gauss (Fin k))) (Y := fun p => φ p.2 p.1) (hφ.comp measurable_swap) (k := K) (P.back_int (η := η) hφ hh R) (P.back_int (η := η) (coded_meas hφ) (clip_mild K hh) R) b1 b2
    fun p hp => congrFun (back_clip P h hp).symm _
  rw [Coefficients.reward, Coefficients.reward, add_sub_add_right_eq_sub]
  exact a

variable {Z : Systems r (markLaw η (coded φ))} {u : ℝ}

theorem label_meas : Measurable fun x : Joint (Mark k ℝ) r => x.fst.snd := by
  have a : Continuous fun x : Joint (Mark k ℝ) r => x.fst.snd := by fun_prop
  exact a.measurable

theorem law_tail (hφ : Measurable (Function.uncurry φ)) {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ ∈ Coded Z u) (K : ℕ) :
    Labels.tail (ξ : Measure (Joint (Mark k ℝ) r)) (fun x => x.fst.snd) K = beyond η φ K := by
  have b : Continuous fun y : Mark k ℝ => y.snd := by fun_prop
  have m : MeasurableSet {y : Mark k ℝ | (K:ℝ) < |y.snd|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp b.measurable)
  have e1 := map_measureReal_apply (μ := (ξ : Measure (Joint (Mark k ℝ) r))) fst_meas m
  have e2 := map_measureReal_apply (μ := η.prod (gauss (Fin k))) (tag_meas hφ) m
  rw [coded_mark hφ hξ] at e1
  exact e1.symm.trans e2

theorem average_clip (hφ : Measurable (Function.uncurry φ)) {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ ∈ Coded Z u) {h : Joint ℝ r → ℝ} {B : ℝ} (hh : Mild B h) (K : ℕ) (R : Matrix (Fin k) (Fin r) ℝ) :
    |(∫ x, h x ∂(merge R ξ : Measure (Joint ℝ r))) - ∫ x, clip K h x ∂(merge R (lockLaw ξ) : Measure (Joint ℝ r))| ≤ 2 * B * beyond η φ K := by
  have ch := clip_mild K hh
  have c1 : Continuous fun x : Joint (Mark k ℝ) r => h (blend R x) := hh.cont.comp (blend_cont R)
  have c2 : Continuous fun x : Joint (Mark k ℝ) r => clip K h (code (blend R x)) := ch.cont.comp (code_cont.comp (blend_cont R))
  have e : ∫ x, clip K h x ∂(merge R (lockLaw ξ) : Measure (Joint ℝ r)) = ∫ x, clip K h (code (blend R x)) ∂(ξ : Measure (Joint (Mark k ℝ) r)) := by
    rw [merge_lock]
    change ∫ x, clip K h x ∂((merge R ξ : Measure (Joint ℝ r)).map code) = _
    rw [integral_map code_cont.measurable.aemeasurable ch.cont.aestronglyMeasurable]
    exact merge_average R ξ (h := fun x => clip K h (code x)) (ch.cont.comp code_cont)
  rw [merge_average R ξ hh.cont, e, ← law_tail hφ hξ K]
  exact Labels.integral_cost _ label_meas (Integrable.of_bound c1.aestronglyMeasurable B (Eventually.of_forall fun x => hh.bdd _)) (Integrable.of_bound c2.aestronglyMeasurable B (Eventually.of_forall fun x => ch.bdd _))
    (fun x => hh.bdd _) (fun x => ch.bdd _) fun x hx => (clip_code h (x := blend R x) hx).symm

variable [Nonempty (Fin r)] {α : ℝ} (hφ : Measurable (Function.uncurry φ)) (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (Z)
  {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) {h : Joint ℝ r → ℝ} (ch : Continuous h) {B : ℝ} (hB : ∀ x, |h x| ≤ B)
include hφ hα hu hR ch hB

theorem value_clip (K : ℕ) : |value (Coded Z u) h R - value (Feasible Z u) (clip K h) R| ≤ 2 * B * beyond η φ K := by
  have hh : Mild B h := ⟨ch, hB⟩
  have cl := clip_mild K hh
  have a := (coded_attained hφ hα hu Z ch hB hR).isLUB
  have b := (value_formula hα hu (coded_meas hφ) (coded_moment hφ) Z hR cl.cont cl.bdd).1.isLUB
  have e : (fun ξ => ∫ x, clip K h x ∂(merge R ξ : Measure (Joint ℝ r))) '' Feasible Z u = range fun ξ : Coded Z u => ∫ x, clip K h x ∂(merge R (lockLaw ξ.1) : Measure (Joint ℝ r)) := by
    ext a
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := exists_lock hφ hζ
      exact ⟨⟨ξ, hξ⟩, rfl⟩
    · rintro ⟨⟨ξ, hξ⟩, rfl⟩
      exact ⟨lockLaw ξ, hξ, rfl⟩
  rw [image_eq_range] at a
  rw [e] at b
  exact Labels.abs_sup a b fun ξ => average_clip hφ ξ.2 hh K R

/-- **Corollary 10, formula (25).** For a real label of any law and a bounded continuous score the
value is given by formula (25) with the original label. -/
theorem coded_formula : IsGLB (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R) (value (Coded Z u) h R) := by
  have hh : Mild B h := ⟨ch, hB⟩
  have z : Tendsto (fun K => 2 * B * beyond η φ K) atTop (𝓝 0) := by
    have := (Labels.tail_zero (η.prod (gauss (Fin k))) (Y := fun p => φ p.2 p.1) (hφ.comp measurable_swap)).const_mul (2 * B)
    rwa [mul_zero] at this
  have g (K : ℕ) := (value_formula hα hu (coded_meas hφ) (coded_moment hφ) Z hR (clip_mild K hh).cont (clip_mild K hh).bdd).2
  have v (K : ℕ) := abs_le.mp (value_clip Z hφ hα hu hR ch hB K)
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨P, rfl⟩
    have l : Tendsto (fun K => P.reward η φ α h R + 2 * (2 * B * beyond η φ K)) atTop (𝓝 (P.reward η φ α h R)) := by simpa using (z.const_mul 2).const_add (P.reward η φ α h R)
    refine ge_of_tendsto' l fun K => ?_
    have a := (g K).1 ⟨P, rfl⟩
    have c := abs_le.mp (reward_clip (η := η) hφ P α hh K R)
    dsimp only at a
    linarith [(v K).2, c.1]
  · have l : Tendsto (fun K => value (Coded Z u) h R + 2 * (2 * B * beyond η φ K)) atTop (𝓝 (value (Coded Z u) h R)) := by simpa using (z.const_mul 2).const_add (value (Coded Z u) h R)
    refine ge_of_tendsto' l fun K => ?_
    have a : b - 2 * B * beyond η φ K ≤ value (Feasible Z u) (clip K h) R := by
      refine (g K).2 ?_
      rintro _ ⟨P, rfl⟩
      have c := abs_le.mp (reward_clip (η := η) hφ P α hh K R)
      have q : b ≤ P.reward η φ α h R := hb ⟨P, rfl⟩
      dsimp only
      linarith [c.2]
    linarith [(v K).1]

/-- Formula (25) with an infimum. -/
theorem coded_inf : value (Coded Z u) h R = ⨅ P : Coefficients (1 - Rᵀ * R), P.reward η φ α h R := by
  have g := coded_formula Z hφ hα hu hR ch hB
  have ne : (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    rw [e, isGLB_empty_iff] at g
    exact not_isTop _ g
  exact (g.csInf_eq ne).symm
end Projection.Teacher
#print axioms Projection.Teacher.reward_clip
#print axioms Projection.Teacher.value_clip
#print axioms Projection.Teacher.coded_formula
#print axioms Projection.Teacher.coded_inf
