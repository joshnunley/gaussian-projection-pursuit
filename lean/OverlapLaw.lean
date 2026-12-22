import Overlap
import TeacherLaw
import WeakMoment
import SquareBall
import Mathlib.MeasureTheory.Measure.DiracProba
/-! **The law of labels and scores at a given overlap.** A law `ξ` of `((g, y), z)` and an overlap `R`
give the law of `(y, Rᵀ g + (1 - Rᵀ R)^{1/2} z)`. It depends continuously on both, for weak
convergence and for weak convergence with second moments. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
section averages
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
  {ν' : ℕ → ProbabilityMeasure T} {ν : ProbabilityMeasure T}

theorem growth_integrable {ν : ProbabilityMeasure T} (i : Integrable (fun y => ‖y‖ ^ 2) (ν : Measure T)) {h : T → ℝ} (ch : Continuous h) {c : ℝ} (hh : ∀ x, |h x| ≤ c * (1 + ‖x‖ ^ 2)) :
    Integrable h (ν : Measure T) :=
  (((integrable_const (1:ℝ)).add i).const_mul c).mono' ch.aestronglyMeasurable (Eventually.of_forall hh)

/-- Averages with a lower bound of quadratic growth can only drop in the limit. -/
theorem quad_low (hν : Tendsto ν' atTop (𝓝 ν)) (h2 : Tendsto (fun j => ∫ y, ‖y‖ ^ 2 ∂(ν' j : Measure T)) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(ν : Measure T))))
    (i' : ∀ j, Integrable (fun y => ‖y‖ ^ 2) (ν' j : Measure T)) (i : Integrable (fun y => ‖y‖ ^ 2) (ν : Measure T))
    {h : T → ℝ} (ch : Continuous h) {c : ℝ} (hh : ∀ x, |h x| ≤ c * (1 + ‖x‖ ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∫ x, h x ∂(ν : Measure T) - ε ≤ ∫ x, h x ∂(ν' j : Measure T) := by
  have cg : Continuous fun x => h x + c * (1 + ‖x‖ ^ 2) := ch.add (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))
  have split (μ : ProbabilityMeasure T) (iμ : Integrable (fun y => ‖y‖ ^ 2) (μ : Measure T)) :
      Integrable (fun x => h x + c * (1 + ‖x‖ ^ 2)) (μ : Measure T) ∧ ∫ x, (h x + c * (1 + ‖x‖ ^ 2)) ∂(μ : Measure T) = ∫ x, h x ∂(μ : Measure T) + c * (1 + ∫ y, ‖y‖ ^ 2 ∂(μ : Measure T)) := by
    have a : Integrable (fun x => c * (1 + ‖x‖ ^ 2)) (μ : Measure T) := ((integrable_const (1:ℝ)).add iμ).const_mul c
    refine ⟨(growth_integrable iμ ch hh).add a, ?_⟩
    rw [integral_add (growth_integrable iμ ch hh) a, integral_const_mul, integral_add (integrable_const _) iμ]
    simp
  have a := lower_average hν cg (fun x => by linarith [neg_abs_le (h x), hh x]) (fun j => (split _ (i' j)).1) (split _ i).1 (half_pos hε)
  have t : Tendsto (fun j => c * (1 + ∫ y, ‖y‖ ^ 2 ∂(ν' j : Measure T))) atTop (𝓝 (c * (1 + ∫ y, ‖y‖ ^ 2 ∂(ν : Measure T)))) := (h2.const_add 1).const_mul c
  filter_upwards [a, t.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with j h1 h3
  rw [(split _ i).2, (split _ (i' j)).2] at h1
  linarith

/-- Averages of quadratic growth converge. -/
theorem quad_average (hν : Tendsto ν' atTop (𝓝 ν)) (h2 : Tendsto (fun j => ∫ y, ‖y‖ ^ 2 ∂(ν' j : Measure T)) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(ν : Measure T))))
    (i' : ∀ j, Integrable (fun y => ‖y‖ ^ 2) (ν' j : Measure T)) (i : Integrable (fun y => ‖y‖ ^ 2) (ν : Measure T))
    {h : T → ℝ} (ch : Continuous h) {c : ℝ} (hh : ∀ x, |h x| ≤ c * (1 + ‖x‖ ^ 2)) :
    Tendsto (fun j => ∫ x, h x ∂(ν' j : Measure T)) atTop (𝓝 (∫ x, h x ∂(ν : Measure T))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [quad_low hν h2 i' i ch hh (half_pos hε), quad_low hν h2 i' i ch.neg (fun x => by rw [Pi.neg_apply, abs_neg]; exact hh x) (half_pos hε)] with j a b
  simp only [Pi.neg_apply, integral_neg] at b
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Averages of a function that is bounded above can only grow in a weak limit. -/
theorem upper_average (hν : Tendsto ν' atTop (𝓝 ν)) {h : T → ℝ} (ch : Continuous h) {c : ℝ} (hc : ∀ x, h x ≤ c) (i' : ∀ j, Integrable h (ν' j : Measure T)) (i : Integrable h (ν : Measure T))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∫ x, h x ∂(ν' j : Measure T) ≤ ∫ x, h x ∂(ν : Measure T) + ε := by
  have a := lower_average (g := fun x => c - h x) hν (continuous_const.sub ch) (fun x => sub_nonneg.mpr (hc x)) (fun j => (integrable_const c).sub (i' j)) ((integrable_const c).sub i) hε
  filter_upwards [a] with j hj
  rw [integral_sub (integrable_const _) i, integral_sub (integrable_const _) (i' j)] at hj
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hj
  linarith
end averages

variable {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

theorem remnant_cont : ContinuousOn (remnant : Matrix (Fin k) (Fin r) ℝ → Matrix (Fin r) (Fin r) ℝ) (overlaps k r) := by
  refine CFC.continuousOn_sqrt.comp ?_ fun R hR => by
    change (0 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 - Rᵀ * R
    exact sub_nonneg.mpr hR
  exact (continuous_const.sub (continuous_id.matrix_transpose.matrix_mul continuous_id)).continuousOn

/-- The coefficients of the two parts of a score. -/
abbrev Coeffs (k r : ℕ) := (Fin k → Fin r → ℝ) × (Fin r → Fin r → ℝ)

/-- Labels with the combined scores. -/
def mixing (p : Coeffs k r × Joint (Mark k Y) r) : Joint Y r :=
  toLp 2 (p.2.fst.snd, toLp 2 ((Matrix.of p.1.1)ᵀ *ᵥ p.2.fst.fst.ofLp + Matrix.of p.1.2 *ᵥ p.2.snd.ofLp))

theorem mixing_cont : Continuous (mixing : Coeffs k r × Joint (Mark k Y) r → Joint Y r) := by
  have a : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.2.fst := by fun_prop
  have b : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.2.snd := by fun_prop
  have c : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.2.fst.snd := by fun_prop
  have d : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.2.fst.fst.ofLp := by fun_prop
  have e : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.2.snd.ofLp := by fun_prop
  have f : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => (Matrix.of p.1.1)ᵀ := (continuous_fst.comp continuous_fst : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.1.1).matrix_transpose
  have g : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => Matrix.of p.1.2 := (continuous_snd.comp continuous_fst : Continuous fun p : Coeffs k r × Joint (Mark k Y) r => p.1.2)
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (c.prodMk ((PiLp.continuous_toLp 2 _).comp ((f.matrix_mulVec d).add (g.matrix_mulVec e))))

/-- The label and the score at overlap `R`. -/
def blend (R : Matrix (Fin k) (Fin r) ℝ) (x : Joint (Mark k Y) r) : Joint Y r := mixing ((R, remnant R), x)

theorem blend_cont (R : Matrix (Fin k) (Fin r) ℝ) : Continuous (blend R : Joint (Mark k Y) r → Joint Y r) := mixing_cont.comp (continuous_const.prodMk continuous_id)

/-- The law of the label and the score at overlap `R`. -/
def merge (R : Matrix (Fin k) (Fin r) ℝ) (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) : ProbabilityMeasure (Joint Y r) := ξ.map (blend_cont R).measurable.aemeasurable

theorem merge_average (R : Matrix (Fin k) (Fin r) ℝ) (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) {h : Joint Y r → ℝ} (ch : Continuous h) :
    ∫ x, h x ∂(merge R ξ : Measure (Joint Y r)) = ∫ x, h (blend R x) ∂(ξ : Measure (Joint (Mark k Y) r)) :=
  integral_map (blend_cont R).measurable.aemeasurable ch.aestronglyMeasurable

variable {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} {R : Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) (hR : R ∈ overlaps k r) (lim : Tendsto R' atTop (𝓝 R))
  {ξ' : ℕ → ProbabilityMeasure (Joint (Mark k Y) r)} {ξ : ProbabilityMeasure (Joint (Mark k Y) r)}

include hR' hR lim in
theorem remnant_lim : Tendsto (fun j => remnant (R' j)) atTop (𝓝 (remnant R)) :=
  (remnant_cont R hR).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall hR'⟩)

include hR' hR lim in
/-- **Weak convergence at convergent overlaps.** -/
theorem merge_weak (hξ : Tendsto ξ' atTop (𝓝 ξ)) : Tendsto (fun j => merge (R' j) (ξ' j)) atTop (𝓝 (merge R ξ)) := by
  let s (R : Matrix (Fin k) (Fin r) ℝ) : Coeffs k r := (R, remnant R)
  have hs : Tendsto (fun j => s (R' j)) atTop (𝓝 (s R)) := Tendsto.prodMk_nhds lim (remnant_lim hR' hR lim)
  have a := (ProbabilityMeasure.continuous_prod (α := Coeffs k r) (β := Joint (Mark k Y) r)).continuousAt.tendsto.comp
    (((continuous_diracProba.tendsto (s R)).comp hs).prodMk_nhds hξ)
  have b := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ a mixing_cont
  have e (R : Matrix (Fin k) (Fin r) ℝ) (ξ : ProbabilityMeasure (Joint (Mark k Y) r)) : ((diracProba (s R)).prod ξ).map mixing_cont.measurable.aemeasurable = merge R ξ := by
    refine Subtype.ext ?_
    change (((Measure.dirac (s R)).prod (ξ : Measure (Joint (Mark k Y) r))).map mixing) = (ξ : Measure (Joint (Mark k Y) r)).map (blend R)
    rw [Measure.dirac_prod, Measure.map_map mixing_cont.measurable measurable_prodMk_left]
    rfl
  rw [← e R ξ]
  exact b.congr fun j => e (R' j) (ξ' j)

theorem mark_norms (x : Joint (Mark k Y) r) : ‖x.fst.fst‖ ≤ ‖x‖ ∧ ‖x.snd‖ ≤ ‖x‖ := by
  have a := WithLp.prod_norm_sq_eq_of_L2 x
  have b := WithLp.prod_norm_sq_eq_of_L2 x.fst
  constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> nlinarith [sq_nonneg ‖x.fst.snd‖, sq_nonneg ‖x.fst.fst‖, sq_nonneg ‖x.snd‖]

theorem apply_norm {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (x : EuclideanSpace ℝ (Fin b)) : ‖(toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin a))‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x

/-- The change with the overlap. -/
theorem blend_diff (R S : Matrix (Fin k) (Fin r) ℝ) (x : Joint (Mark k Y) r) : ‖blend R x - blend S x‖ ≤ (‖Rᵀ - Sᵀ‖ + ‖remnant R - remnant S‖) * ‖x‖ := by
  have e : ‖blend R x - blend S x‖ = ‖(toLp 2 ((Rᵀ - Sᵀ) *ᵥ x.fst.fst.ofLp) : EuclideanSpace ℝ (Fin r)) + toLp 2 ((remnant R - remnant S) *ᵥ x.snd.ofLp)‖ := by
    have h : blend R x - blend S x = toLp 2 ((0 : Y), (toLp 2 ((Rᵀ - Sᵀ) *ᵥ x.fst.fst.ofLp) : EuclideanSpace ℝ (Fin r)) + toLp 2 ((remnant R - remnant S) *ᵥ x.snd.ofLp)) := by
      rw [sub_mulVec, sub_mulVec]
      refine WithLp.ofLp_injective 2 (Prod.ext (sub_self _) ?_)
      change (toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp + remnant R *ᵥ x.snd.ofLp) : EuclideanSpace ℝ (Fin r)) - toLp 2 (Sᵀ *ᵥ x.fst.fst.ofLp + remnant S *ᵥ x.snd.ofLp) = _
      rw [← WithLp.toLp_sub, ← WithLp.toLp_add]
      congr 1
      abel
    rw [h, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [e, add_mul]
  obtain ⟨a, b⟩ := mark_norms x
  exact (norm_add_le _ _).trans (add_le_add ((apply_norm _ _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))) ((apply_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))))

theorem blend_norm (R : Matrix (Fin k) (Fin r) ℝ) (x : Joint (Mark k Y) r) : ‖blend R x‖ ≤ (1 + ‖Rᵀ‖ + ‖remnant R‖) * ‖x‖ := by
  have h : blend R x = toLp 2 (x.fst.snd, (0 : EuclideanSpace ℝ (Fin r))) + toLp 2 ((0 : Y), (toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp) : EuclideanSpace ℝ (Fin r)) + toLp 2 (remnant R *ᵥ x.snd.ofLp)) := by
    refine WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm ?_)
    change (toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp + remnant R *ᵥ x.snd.ofLp) : EuclideanSpace ℝ (Fin r)) = 0 + _
    rw [zero_add]
    rfl
  have n1 : ‖(toLp 2 (x.fst.snd, (0 : EuclideanSpace ℝ (Fin r))) : Joint Y r)‖ ≤ ‖x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have a := WithLp.prod_norm_sq_eq_of_L2 x
    have b := WithLp.prod_norm_sq_eq_of_L2 x.fst
    have c : ‖(toLp 2 (x.fst.snd, (0 : EuclideanSpace ℝ (Fin r))) : Joint Y r)‖ ^ 2 = ‖x.fst.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [c]
    nlinarith [sq_nonneg ‖x.fst.fst‖, sq_nonneg ‖x.snd‖]
  have n2 : ‖(toLp 2 ((0 : Y), (toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp) : EuclideanSpace ℝ (Fin r)) + toLp 2 (remnant R *ᵥ x.snd.ofLp)) : Joint Y r)‖ ≤ (‖Rᵀ‖ + ‖remnant R‖) * ‖x‖ := by
    have e : ‖(toLp 2 ((0 : Y), (toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp) : EuclideanSpace ℝ (Fin r)) + toLp 2 (remnant R *ᵥ x.snd.ofLp)) : Joint Y r)‖ = ‖(toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp) : EuclideanSpace ℝ (Fin r)) + toLp 2 (remnant R *ᵥ x.snd.ofLp)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [e, add_mul]
    obtain ⟨a, b⟩ := mark_norms x
    exact (norm_add_le _ _).trans (add_le_add ((apply_norm _ _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))) ((apply_norm _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))))
  rw [h]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem blend_square (R : Matrix (Fin k) (Fin r) ℝ) (x : Joint (Mark k Y) r) : |‖blend R x‖ ^ 2| ≤ (1 + ‖Rᵀ‖ + ‖remnant R‖) ^ 2 * (1 + ‖x‖ ^ 2) := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have a := pow_le_pow_left₀ (norm_nonneg _) (blend_norm R x) 2
  rw [mul_pow] at a
  nlinarith [sq_nonneg (1 + ‖Rᵀ‖ + ‖remnant R‖)]

theorem merge_integrable (R : Matrix (Fin k) (Fin r) ℝ) (i : Integrable (fun y => ‖y‖ ^ 2) (ξ : Measure (Joint (Mark k Y) r))) : Integrable (fun y => ‖y‖ ^ 2) (merge R ξ : Measure (Joint Y r)) := by
  change Integrable _ ((ξ : Measure (Joint (Mark k Y) r)).map (blend R))
  have cn : Continuous fun y : Joint Y r => ‖y‖ ^ 2 := continuous_norm.pow 2
  rw [integrable_map_measure cn.aestronglyMeasurable (blend_cont R).measurable.aemeasurable]
  exact growth_integrable i ((blend_cont R).norm.pow 2) (blend_square R)

include hR' hR lim in
/-- **Second moments at convergent overlaps.** -/
theorem merge_square (hξ : Tendsto ξ' atTop (𝓝 ξ)) (h2 : Tendsto (fun j => ∫ y, ‖y‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r))) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(ξ : Measure (Joint (Mark k Y) r)))))
    (i' : ∀ j, Integrable (fun y => ‖y‖ ^ 2) (ξ' j : Measure (Joint (Mark k Y) r))) (i : Integrable (fun y => ‖y‖ ^ 2) (ξ : Measure (Joint (Mark k Y) r))) :
    Tendsto (fun j => ∫ y, ‖y‖ ^ 2 ∂(merge (R' j) (ξ' j) : Measure (Joint Y r))) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(merge R ξ : Measure (Joint Y r)))) := by
  have cn : Continuous fun y : Joint Y r => ‖y‖ ^ 2 := continuous_norm.pow 2
  simp_rw [merge_average _ _ cn]
  have a := quad_average hξ h2 i' i ((blend_cont R).norm.pow 2) (blend_square R)
  let C := 1 + ‖Rᵀ‖ + ‖remnant R‖
  let e (j : ℕ) : ℝ := ‖(R' j)ᵀ - Rᵀ‖ + ‖remnant (R' j) - remnant R‖
  have he : Tendsto e atTop (𝓝 0) := by
    have t1 : Tendsto (fun j => (R' j)ᵀ - Rᵀ) atTop (𝓝 0) := by
      have := ((continuous_id.matrix_transpose.tendsto R).comp lim).sub_const Rᵀ
      simpa using this
    have t2 : Tendsto (fun j => remnant (R' j) - remnant R) atTop (𝓝 0) := by
      have := (remnant_lim hR' hR lim).sub_const (remnant R)
      simpa using this
    simpa using t1.norm.add t2.norm
  have b : Tendsto (fun j => e j * (e j + 2 * C) * ∫ y, ‖y‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r))) atTop (𝓝 0) := by
    have := (he.mul (he.add_const (2 * C))).mul h2
    simpa using this
  have c (j : ℕ) : |∫ x, ‖blend (R' j) x‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r)) - ∫ x, ‖blend R x‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r))| ≤ e j * (e j + 2 * C) * ∫ y, ‖y‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r)) := by
    have i1 : Integrable (fun x => ‖blend (R' j) x‖ ^ 2) (ξ' j : Measure (Joint (Mark k Y) r)) := growth_integrable (i' j) ((blend_cont (Y := Y) (R' j)).norm.pow 2) (blend_square (R' j))
    have i2 : Integrable (fun x => ‖blend R x‖ ^ 2) (ξ' j : Measure (Joint (Mark k Y) r)) := growth_integrable (i' j) ((blend_cont (Y := Y) R).norm.pow 2) (blend_square R)
    rw [← integral_sub i1 i2, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i' j).const_mul _) (Eventually.of_forall fun x => ?_)
    have d := blend_diff (R' j) R x
    have n := blend_norm R x
    have e0 : 0 ≤ e j := by positivity
    have t := norm_sub_norm_le (blend (R' j) x) (blend R x)
    have t' := norm_sub_norm_le (blend R x) (blend (R' j) x)
    rw [norm_sub_rev] at t'
    have k1 : |‖blend (R' j) x‖ - ‖blend R x‖| ≤ e j * ‖x‖ := abs_le.mpr ⟨by linarith, by linarith⟩
    have k2 : ‖blend (R' j) x‖ + ‖blend R x‖ ≤ (e j + 2 * C) * ‖x‖ := by
      have : ‖blend (R' j) x‖ ≤ e j * ‖x‖ + C * ‖x‖ := by linarith
      change _ ≤ (e j + 2 * C) * ‖x‖
      have n' : ‖blend R x‖ ≤ C * ‖x‖ := n
      nlinarith
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc _ ≤ ((e j + 2 * C) * ‖x‖) * (e j * ‖x‖) := mul_le_mul k2 k1 (abs_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans k2)
      _ = _ := by ring
  have z : Tendsto (fun j => ∫ x, ‖blend (R' j) x‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r)) - ∫ x, ‖blend R x‖ ^ 2 ∂(ξ' j : Measure (Joint (Mark k Y) r))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact c j) b
  simpa using z.add a

/-- The empirical law at an overlap. -/
theorem merge_law {n : ℕ} [NeZero n] (R : Matrix (Fin k) (Fin r) ℝ) (w : Fin n → Joint (Mark k Y) r) : merge R (law w) = law fun i => blend R (w i) := by
  refine Subtype.ext ?_
  change (emp w).map (blend R) = emp fun i => blend R (w i)
  have m : Measurable (blend R : Joint (Mark k Y) r → Joint Y r) := (blend_cont R).measurable
  rw [emp, emp, Measure.map_smul]
  congr 1
  rw [← Measure.mapₗ_apply_of_measurable m, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Measure.mapₗ_apply_of_measurable m, Measure.map_dirac' m]
end Projection.Teacher
#print axioms Projection.Teacher.quad_average
#print axioms Projection.Teacher.upper_average
#print axioms Projection.Teacher.merge_weak
#print axioms Projection.Teacher.merge_square
#print axioms Projection.Teacher.merge_law
