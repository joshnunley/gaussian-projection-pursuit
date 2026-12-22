import CodedLabels
import HiddenRisk
import OverlapValue
import BackwardValue
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Real.Pi.Bounds
/-! **The set of possible laws need not be convex.** With one hidden direction, one fitted score, the
label `Y = G` and `u² < 2 - 4/π`, the laws of `(G, G)` and `(G, -G)` are possible, but their equal
mixture is not. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal NNReal Topology MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs

/-- `E |G| = (2/π)^{1/2}`. -/
theorem mean_abs : ∫ x, |x| ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e (x : ℝ) : gaussianPDFReal 0 1 x • |x| = (√(2 * Real.pi))⁻¹ * (fun y : ℝ => y ^ (1:ℝ) * Real.exp (-(1/2) * y ^ (2:ℝ))) |x| := by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, Real.rpow_one, Real.rpow_two, sq_abs]
    rw [mul_assoc, mul_comm (Real.exp _)]
    congr 3
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_comp_abs (f := fun y : ℝ => y ^ (1:ℝ) * Real.exp (-(1/2) * y ^ (2:ℝ))), integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  have g : Real.Gamma ((1 + 1) / 2) = 1 := by norm_num
  have p : ((1:ℝ) / 2) ^ (-(1 + 1) / 2 : ℝ) = 2 := by
    rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [g, p]
  have hp := Real.pi_pos
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
  have s2 : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2 : √(2:ℝ) ≠ 0 := by positivity
  have h3 : √Real.pi ≠ 0 := by positivity
  field_simp
  nlinarith

/-- The inequality behind the example, on any probability space. -/
theorem residual_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G b d W : Ω → ℝ} {ρ t u m : ℝ} (hG : MemLp G 2 μ) (hb : MemLp b 2 μ) (hd : MemLp d 2 μ) (hW : MemLp W 2 μ)
    (e : ∀ᵐ ω ∂μ, W ω = ρ * G ω + t * (b ω + u * d ω)) (sq : ∀ᵐ ω ∂μ, W ω ^ 2 = G ω ^ 2) (ht : 0 ≤ t) (hρ : ρ ^ 2 + t ^ 2 = 1)
    (g2 : ∫ ω, G ω ^ 2 ∂μ = 1) (b2 : ∫ ω, b ω ^ 2 ∂μ = 1) (wg : ∫ ω, W ω * G ω ∂μ = 0) (gb : ∫ ω, G ω * b ω ∂μ = 0) (m1 : ∫ ω, |G ω| * |b ω| ∂μ = m) :
    2 - 2 * t * m ≤ t ^ 2 * u ^ 2 * ∫ ω, d ω ^ 2 ∂μ := by
  have iG := hG.integrable_sq
  have ib := hb.integrable_sq
  have id := hd.integrable_sq
  have iWG : Integrable (fun ω => W ω * G ω) μ := hW.integrable_mul hG
  have iGb : Integrable (fun ω => G ω * b ω) μ := hG.integrable_mul hb
  have ia : Integrable (fun ω => |G ω| * |b ω|) μ := hG.abs.integrable_mul hb.abs
  have i1 := ((((iG.const_mul (1 + ρ ^ 2)).add (ib.const_mul (t ^ 2))).sub (iWG.const_mul (2 * ρ))).sub (ia.const_mul (2 * t))).add (iGb.const_mul (2 * ρ * t))
  have a := integral_mono_ae i1 (id.const_mul (t ^ 2 * u ^ 2)) (by
    filter_upwards [e, sq] with ω h1 h2
    simp only [Pi.add_apply, Pi.sub_apply]
    have h3 : t * u * d ω = W ω - ρ * G ω - t * b ω := by rw [h1]; ring
    have h4 : t ^ 2 * u ^ 2 * d ω ^ 2 = (W ω - ρ * G ω - t * b ω) ^ 2 := by rw [← h3]; ring
    have h5 : W ω * b ω ≤ |G ω| * |b ω| := by
      calc W ω * b ω ≤ |W ω * b ω| := le_abs_self _
        _ = |G ω| * |b ω| := by rw [abs_mul, (sq_eq_sq_iff_abs_eq_abs _ _).mp h2]
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h5 ht])
  have c := integral_add ((((iG.const_mul (1 + ρ ^ 2)).add (ib.const_mul (t ^ 2))).sub (iWG.const_mul (2 * ρ))).sub (ia.const_mul (2 * t))) (iGb.const_mul (2 * ρ * t))
  have c1 := integral_sub (((iG.const_mul (1 + ρ ^ 2)).add (ib.const_mul (t ^ 2))).sub (iWG.const_mul (2 * ρ))) (ia.const_mul (2 * t))
  have c2 := integral_sub ((iG.const_mul (1 + ρ ^ 2)).add (ib.const_mul (t ^ 2))) (iWG.const_mul (2 * ρ))
  have c3 := integral_add (iG.const_mul (1 + ρ ^ 2)) (ib.const_mul (t ^ 2))
  simp only [integral_const_mul, g2, b2, wg, gb, m1] at a c c1 c2 c3
  simp only [Pi.add_apply, Pi.sub_apply] at a c c1 c2 c3
  linarith

/-- The schedule of one segment with the constant price `I`. -/
def flat (r : ℕ) : Sched r where
  m := 1
  a _ := 1
  lam _ := 0
  final := 1
  psd _ := PosSemidef.one
  sum := by simp
  nonneg _ := le_rfl
  mono := monotone_const
  pos := PosDef.one

theorem flat_price (r : ℕ) (t : ℝ) : (flat r).price t = 1 := by simp [Sched.price, Sched.inv, flat]

theorem flat_budget (r : ℕ) : (flat r).budget = r := by
  rw [Sched.budget]
  change ∑ j ∈ Finset.range 1, ∫ t in (j:ℝ)..(j + 1), ((flat r).price t * 1).trace = (r:ℝ)
  simp [flat_price, trace_one]

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]

theorem flat_cost {ρ : Measure Θ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Y : System (flat 1) ρ μ) (D : Ω → Ev 1) : Y.cost D = ∫ ω, D ω 0 ^ 2 ∂μ := by
  rw [System.cost, flat_price, one_mul]
  have z : ∑ j ∈ Finset.range (flat 1).m, (flat 1).lam j * ∫ t in (j:ℝ)..(j + 1), ((flat 1).price t * (flat 1).a j * (flat 1).price t * Y.res D t).trace = 0 := Finset.sum_eq_zero fun j _ => zero_mul _
  rw [z, add_zero, trace_fin_one, second, of_apply]
  exact integral_congr_ae (Eventually.of_forall fun ω => (sq _).symm)

/-- The law of the first coordinate of a standard Gaussian vector. -/
theorem gau_coord : (gau (1 : Mt 1)).map (fun x => x 0) = gaussianReal 0 1 := by
  have a : gau (1 : Mt 1) = stdGaussian (Ev 1) := by
    rw [gau, multivariateGaussian, CFC.sqrt_one, map_one]
    have : (fun x : Ev 1 => (0 : Ev 1) + (1 : Ev 1 →L[ℝ] Ev 1) x) = id := by funext x; simp
    rw [this, Measure.map_id]
  have m : Measurable fun x : Ev 1 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  rw [a, ← map_pi_eq_stdGaussian, Measure.map_map m (WithLp.measurable_toLp 2 _)]
  exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq

variable {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η]

/-- The label `Y = G`. -/
def first (g : Fin 1 → ℝ) (_ : E) : ℝ := g 0

theorem first_meas : Measurable (Function.uncurry (first : (Fin 1 → ℝ) → E → ℝ)) := (measurable_pi_apply 0).comp measurable_fst

/-- The mark `(G, G)`. -/
def twin (x : ℝ) : Mark 1 ℝ := toLp 2 (toLp 2 fun _ => x, x)

theorem twin_cont : Continuous twin := (WithLp.prod_continuous_toLp 2 _ _).comp (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)).prodMk continuous_id)

theorem first_law : markLaw η first = (gaussianReal 0 1).map twin := by
  have m := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).comp (measurePreserving_snd (μ := η) (ν := gauss (Fin 1)))
  have e : tag first = twin ∘ (Function.eval 0 ∘ Prod.snd : E × (Fin 1 → ℝ) → ℝ) := by
    funext p
    have h : p.2 = fun _ => p.2 0 := funext fun i => by rw [Subsingleton.elim i 0]
    change (toLp 2 (toLp 2 p.2, p.2 0) : Mark 1 ℝ) = toLp 2 (toLp 2 fun _ => p.2 0, p.2 0)
    rw [← h]
  rw [markLaw, e, ← Measure.map_map twin_cont.measurable m.measurable, m.map_eq]

/-- The law of `(G, s G)`. -/
def diag (s : ℝ) : Measure (Joint ℝ 1) := (gaussianReal 0 1).map fun x => toLp 2 (x, toLp 2 fun _ => s * x)

theorem diag_cont (s : ℝ) : Continuous fun x : ℝ => (toLp 2 (x, toLp 2 fun _ => s * x) : Joint ℝ 1) :=
  (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_const.mul continuous_id)))

variable {Z : Systems 1 (markLaw η first)} {α u : ℝ}

theorem merge_diag {ξ : ProbabilityMeasure (Joint (Mark 1 ℝ) 1)} (hξ : (ξ : Measure (Joint (Mark 1 ℝ) 1)).map (fun x => x.fst) = markLaw η first) {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : remnant R = 0) :
    (merge R ξ : Measure (Joint ℝ 1)) = diag (R 0 0) := by
  let f (y : Mark 1 ℝ) : Joint ℝ 1 := toLp 2 (y.snd, toLp 2 (Rᵀ *ᵥ y.fst.ofLp))
  have cf : Continuous f := by
    have a : Continuous fun y : Mark 1 ℝ => y.fst.ofLp := by fun_prop
    have b : Continuous fun y : Mark 1 ℝ => y.snd := by fun_prop
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (b.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec a)))
  have e : (blend R : Joint (Mark 1 ℝ) 1 → Joint ℝ 1) = f ∘ fun x => x.fst := by
    funext x
    change (toLp 2 (x.fst.snd, toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp) + act (remnant R) x.snd) : Joint ℝ 1) = _
    rw [hR, act, map_zero, _root_.zero_apply, add_zero]
    rfl
  change (ξ : Measure (Joint (Mark 1 ℝ) 1)).map (blend R) = _
  rw [e, ← Measure.map_map cf.measurable fst_meas, hξ, first_law, Measure.map_map cf.measurable twin_cont.measurable, diag]
  refine congrArg (fun g => (gaussianReal 0 1).map g) (funext fun x => ?_)
  change (toLp 2 (x, toLp 2 (Rᵀ *ᵥ fun _ => x)) : Joint ℝ 1) = _
  refine congrArg (fun z => (toLp 2 (x, toLp 2 z) : Joint ℝ 1)) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  simp [mulVec, dotProduct]

/-- Averages over the mixture. -/
def mixture : Measure (Joint ℝ 1) := (2⁻¹ : ℝ≥0∞) • diag 1 + (2⁻¹ : ℝ≥0∞) • diag (-1)

theorem mixture_product : ∫ x, x.snd 0 * x.fst ∂mixture = 0 := by
  have c : Continuous fun x : Joint ℝ 1 => x.snd 0 * x.fst := by fun_prop
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have v (s : ℝ) : Integrable (fun x : Joint ℝ 1 => x.snd 0 * x.fst) (diag s) ∧ ∫ x, x.snd 0 * x.fst ∂(diag s) = s * ∫ x, x ^ 2 ∂(gaussianReal 0 1) := by
    have e (x : ℝ) : s * x * x = s * x ^ 2 := by ring
    constructor
    · refine (integrable_map_measure c.aestronglyMeasurable (diag_cont s).measurable.aemeasurable).mpr ?_
      exact (i2.const_mul s).congr (Eventually.of_forall fun x => (e x).symm)
    · rw [diag, integral_map (diag_cont s).measurable.aemeasurable c.aestronglyMeasurable, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall e)
  rw [mixture, integral_add_measure ((v 1).1.smul_measure (by simp)) ((v (-1)).1.smul_measure (by simp)), integral_smul_measure, integral_smul_measure, (v 1).2, (v (-1)).2]
  simp

theorem mixture_square : ∀ᵐ x ∂mixture, x.snd 0 ^ 2 = x.fst ^ 2 := by
  have m : MeasurableSet {x : Joint ℝ 1 | x.snd 0 ^ 2 = x.fst ^ 2} := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have v (s : ℝ) (hs : s ^ 2 = 1) : ∀ᵐ x ∂(diag s), x.snd 0 ^ 2 = x.fst ^ 2 := by
    refine (ae_map_iff (diag_cont s).measurable.aemeasurable m).mpr (Eventually.of_forall fun x => ?_)
    change (s * x) ^ 2 = x ^ 2
    rw [mul_pow, hs, one_mul]
  rw [mixture, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (v 1 (by norm_num)) _, Measure.ae_smul_measure (v (-1) (by norm_num)) _⟩

theorem gaussian_two : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  simpa using h

/-- The mixture fails the test with the constant price `I`. -/
theorem mixture_fails (hu0 : u ≠ 0) (hu : u ^ 2 < 2 - 4 / Real.pi) {ξ : ProbabilityMeasure (Joint (Mark 1 ℝ) 1)} (hξ : ξ ∈ Feasible Z u) {R : Matrix (Fin 1) (Fin 1) ℝ} (hR : R ∈ overlaps 1 1) :
    (merge R ξ : Measure (Joint ℝ 1)) ≠ mixture := by
  intro hm
  let Y := Z.sys (flat 1)
  have u2 : 0 < u ^ 2 := by positivity
  let c : ℝ := (2 - 4 / Real.pi) / u ^ 2
  have hc : 1 < c := (one_lt_div u2).mpr hu
  have a : (Z.sys (flat 1)).least u ξ < ENNReal.ofReal c := (hξ (flat 1)).trans_lt (by
    rw [flat_budget, Nat.cast_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc)
  simp only [System.least, iInf_lt_iff] at a
  obtain ⟨D, ⟨h1, h2, h3⟩, h4⟩ := a
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith), flat_cost] at h4
  -- the variables
  have leF (t : ℝ) := (Z.sys (flat 1)).F.le t
  have one : ((flat 1).m : ℝ) = 1 := Nat.cast_one
  have mB : Measurable ((Z.sys (flat 1)).B (flat 1).m) := ((Z.sys (flat 1)).adapted _ (Nat.cast_nonneg _) le_rfl).mono (leF _) le_rfl
  have mD : Measurable D := h1.mono (leF _) le_rfl
  have mm : Measurable (Z.sys (flat 1)).mark := (Z.sys (flat 1)).mark_meas.mono (leF _) le_rfl
  have cs : Continuous fun y : Mark 1 ℝ => y.snd := by fun_prop
  have cf : Continuous fun y : Mark 1 ℝ => y.fst 0 := by fun_prop
  have c0 : Continuous fun x : Ev 1 => x 0 := by fun_prop
  let G ω := ((Z.sys (flat 1)).mark ω).snd
  let b ω := (Z.sys (flat 1)).B (flat 1).m ω 0
  let V ω : Joint ℝ 1 := blend R (toLp 2 ((Z.sys (flat 1)).mark ω, (Z.sys (flat 1)).B (flat 1).m ω + u • D ω))
  have mG : Measurable G := cs.measurable.comp mm
  have mb : Measurable b := c0.measurable.comp mB
  have mv : Measurable fun ω => (toLp 2 ((Z.sys (flat 1)).mark ω, (Z.sys (flat 1)).B (flat 1).m ω + u • D ω) : Joint (Mark 1 ℝ) 1) := (WithLp.measurable_toLp 2 _).comp (mm.prodMk (mB.add (mD.const_smul u)))
  have mV : Measurable V := (blend_cont R).measurable.comp mv
  have lV : (Z.μ (flat 1)).map V = mixture := by
    rw [← hm]
    change _ = (ξ : Measure (Joint (Mark 1 ℝ) 1)).map (blend R)
    rw [← h3, Measure.map_map (blend_cont R).measurable mv]
    rfl
  -- the laws of the label and of the endpoint
  have lG : (Z.μ (flat 1)).map G = gaussianReal 0 1 := by
    have h : ((Z.μ (flat 1)).map (Z.sys (flat 1)).mark).map (fun y => y.snd) = (Z.μ (flat 1)).map G := Measure.map_map cs.measurable mm
    rw [← h, (Z.sys (flat 1)).mark_law, first_law, Measure.map_map cs.measurable twin_cont.measurable]
    exact Measure.map_id
  have same : ∀ᵐ ω ∂(Z.μ (flat 1)), ((Z.sys (flat 1)).mark ω).fst 0 = G ω := by
    have h : ∀ᵐ y ∂((Z.μ (flat 1)).map (Z.sys (flat 1)).mark), y.fst 0 = y.snd := by
      rw [(Z.sys (flat 1)).mark_law, first_law]
      exact (ae_map_iff twin_cont.measurable.aemeasurable (isClosed_eq cf cs).measurableSet).mpr (Eventually.of_forall fun x => rfl)
    exact ae_of_ae_map mm.aemeasurable h
  have zero : (Z.sys (flat 1)).B (flat 1).m - (Z.sys (flat 1)).B 0 = (Z.sys (flat 1)).B (flat 1).m := by rw [(Z.sys (flat 1)).start, sub_zero]
  have lb : (Z.μ (flat 1)).map b = gaussianReal 0 1 := by
    have h := (Z.sys (flat 1)).law 0 (flat 1).m le_rfl (Nat.cast_nonneg _) le_rfl
    have q : (flat 1).cov (flat 1).m - (flat 1).cov 0 = 1 := by
      rw [one]
      simp [Sched.cov, flat, part]
    rw [zero, q] at h
    rw [← gau_coord, ← h, Measure.map_map c0.measurable mB]
    rfl
  have ind : IndepFun G b (Z.μ (flat 1)) := by
    have h := (Z.sys (flat 1)).indep 0 (flat 1).m le_rfl (Nat.cast_nonneg _) le_rfl
    rw [zero] at h
    have l1 : MeasurableSpace.comap b inferInstance ≤ MeasurableSpace.comap ((Z.sys (flat 1)).B (flat 1).m) inferInstance :=
      measurable_iff_comap_le.mp (c0.measurable.comp (comap_measurable _))
    have l2 : MeasurableSpace.comap G inferInstance ≤ (Z.sys (flat 1)).F 0 := measurable_iff_comap_le.mp (cs.measurable.comp (Z.sys (flat 1)).mark_meas)
    exact (indep_of_indep_of_le_right (indep_of_indep_of_le_left h l1) l2).symm
  have EG {f : ℝ → ℝ} (hf : Continuous f) : ∫ ω, f (G ω) ∂(Z.μ (flat 1)) = ∫ x, f x ∂(gaussianReal 0 1) := by
    rw [← lG, integral_map mG.aemeasurable hf.aestronglyMeasurable]
  have Eb {f : ℝ → ℝ} (hf : Continuous f) : ∫ ω, f (b ω) ∂(Z.μ (flat 1)) = ∫ x, f x ∂(gaussianReal 0 1) := by
    rw [← lb, integral_map mb.aemeasurable hf.aestronglyMeasurable]
  have hG : MemLp G 2 (Z.μ (flat 1)) := by
    have h : MemLp id 2 ((Z.μ (flat 1)).map G) := by rw [lG]; exact memLp_id_gaussianReal 2
    exact h.comp_of_map mG.aemeasurable
  have hb : MemLp b 2 (Z.μ (flat 1)) := by
    have h : MemLp id 2 ((Z.μ (flat 1)).map b) := by rw [lb]; exact memLp_id_gaussianReal 2
    exact h.comp_of_map mb.aemeasurable
  have hd : MemLp (fun ω => D ω 0) 2 (Z.μ (flat 1)) := MemLp.continuousLinearMap_comp (f := D) h2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have e : ∀ᵐ ω ∂(Z.μ (flat 1)), (V ω).snd 0 = R 0 0 * G ω + remnant R 0 0 * (b ω + u * D ω 0) := by
    filter_upwards [same] with ω hω
    change (Rᵀ *ᵥ ((Z.sys (flat 1)).mark ω).fst.ofLp + remnant R *ᵥ ((Z.sys (flat 1)).B (flat 1).m ω + u • D ω).ofLp) 0 = _
    rw [← hω]
    simp [mulVec, dotProduct, b]
  have hW : MemLp (fun ω => (V ω).snd 0) 2 (Z.μ (flat 1)) := (memLp_congr_ae e).mpr ((hG.const_mul _).add ((hb.add (hd.const_mul u)).const_mul _))
  have sq : ∀ᵐ ω ∂(Z.μ (flat 1)), (V ω).snd 0 ^ 2 = G ω ^ 2 := ae_of_ae_map (p := fun x : Joint ℝ 1 => x.snd 0 ^ 2 = x.fst ^ 2) mV.aemeasurable (by rw [lV]; exact mixture_square)
  have wg : ∫ ω, (V ω).snd 0 * G ω ∂(Z.μ (flat 1)) = 0 := by
    have c : Continuous fun x : Joint ℝ 1 => x.snd 0 * x.fst := by fun_prop
    rw [← mixture_product, ← lV, integral_map mV.aemeasurable c.aestronglyMeasurable]
    rfl
  have ht : 0 ≤ remnant R 0 0 := (remnant_herm R).diag_nonneg
  have hρ : R 0 0 ^ 2 + remnant R 0 0 ^ 2 = 1 := by
    have h := congrFun (congrFun (remnant_sq hR) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.sub_apply, one_apply_eq, transpose_apply] at h
    linarith
  have gb : ∫ ω, G ω * b ω ∂(Z.μ (flat 1)) = 0 := by
    have h := ind.integral_mul_eq_mul_integral mG.aestronglyMeasurable mb.aestronglyMeasurable
    have z : ∫ ω, G ω ∂(Z.μ (flat 1)) = 0 := (EG continuous_id).trans (by simp)
    rw [z, zero_mul] at h
    exact h
  have m1 : ∫ ω, |G ω| * |b ω| ∂(Z.μ (flat 1)) = 2 / Real.pi := by
    have h := (ind.comp measurable_abs measurable_abs).integral_mul_eq_mul_integral mG.abs.aestronglyMeasurable mb.abs.aestronglyMeasurable
    refine h.trans ?_
    have z1 : ∫ ω, |G ω| ∂(Z.μ (flat 1)) = _ := (EG continuous_abs).trans mean_abs
    have z2 : ∫ ω, |b ω| ∂(Z.μ (flat 1)) = _ := (Eb continuous_abs).trans mean_abs
    change (∫ ω, |G ω| ∂(Z.μ (flat 1))) * ∫ ω, |b ω| ∂(Z.μ (flat 1)) = _
    rw [z1, z2, Real.mul_self_sqrt (by positivity)]
  have key := residual_bound (u := u) hG hb hd hW e sq ht hρ ((EG (continuous_pow 2)).trans gaussian_two) ((Eb (continuous_pow 2)).trans gaussian_two) wg gb m1
  -- the contradiction
  set t := remnant R 0 0 with t_def
  set I := ∫ ω, D ω 0 ^ 2 ∂(Z.μ (flat 1)) with I_def
  have h5 : u ^ 2 * I < 2 - 4 / Real.pi := by
    have := (lt_div_iff₀ u2).mp h4
    linarith
  have t1 : t ≤ 1 := by nlinarith [sq_nonneg (R 0 0)]
  have p3 := Real.pi_gt_three
  have s0 : 0 < 4 / Real.pi := by positivity
  have s2 : 4 / Real.pi < 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have k1 : 2 * t * (2 / Real.pi) = t * (4 / Real.pi) := by ring
  have k2 : t ^ 2 * u ^ 2 * I = t ^ 2 * (u ^ 2 * I) := by ring
  rw [k1, k2] at key
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0] at key
    norm_num at key
  · have h6 := mul_lt_mul_of_pos_left h5 (pow_pos h0 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr t1) (by nlinarith : (0:ℝ) ≤ 2 * (1 + t) - t * (4 / Real.pi))]

/-- **The example of a nonconvex set of possible laws.** Here `k = r = 1` and `Y = G`, and
`u² < 2 - 4/π`. The laws of `(G, G)` and `(G, -G)` are possible, and their equal mixture is not. -/
theorem not_convex (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hu' : u ^ 2 < 2 - 4 / Real.pi) (Z : Systems 1 (markLaw η first)) :
    (∃ R ∈ overlaps 1 1, ∃ ξ ∈ Feasible Z u, (merge R ξ : Measure (Joint ℝ 1)) = diag 1) ∧ (∃ R ∈ overlaps 1 1, ∃ ξ ∈ Feasible Z u, (merge R ξ : Measure (Joint ℝ 1)) = diag (-1)) ∧
    ∀ R ∈ overlaps 1 1, ∀ ξ ∈ Feasible Z u, (merge R ξ : Measure (Joint ℝ 1)) ≠ (2⁻¹ : ℝ≥0∞) • diag 1 + (2⁻¹ : ℝ≥0∞) • diag (-1) := by
  have pρ := markLaw_prob (η := η) first_meas
  have u0 : u ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hu
    exact (inv_pos.mpr hα).ne hu
  have h4 : Integrable (fun p : E × (Fin 1 → ℝ) => ‖first p.2 p.1‖ ^ 4) (η.prod (gauss (Fin 1))) := by
    have a := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
    have m := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).comp (measurePreserving_snd (μ := η) (ν := gauss (Fin 1)))
    exact m.integrable_comp_of_integrable a
  obtain ⟨_, _, best⟩ := feasible_value (Θ := Mark 1 ℝ) (ρ := markLaw η first) (r := 1) hα hu (mark_moment first_meas h4) Z
  have z : BL 0 0 (fun _ : Joint (Mark 1 ℝ) 1 => (0:ℝ)) := BL.zero
  obtain ⟨ξ, hξ, _⟩ := (best _ _ _ z).1
  have d (s : ℝ) (hs : s * s = 1) : ∃ R ∈ overlaps 1 1, ∃ ξ ∈ Feasible Z u, (merge R ξ : Measure (Joint ℝ 1)) = diag s := by
    have q : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ * (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
      rw [transpose_smul, transpose_one, smul_mul_smul_comm, hs, one_smul, mul_one, sub_self]
    refine ⟨s • 1, (overlaps_iff _).mpr (by rw [q]; exact PosSemidef.zero), ξ, hξ, ?_⟩
    rw [merge_diag (feasible_mark hξ) (by rw [remnant, q, CFC.sqrt_zero])]
    simp
  exact ⟨d 1 (by norm_num), d (-1) (by norm_num), fun R hR ξ hξ => mixture_fails u0 hu' hξ hR⟩
end Projection.Teacher
#print axioms Projection.Teacher.mean_abs
#print axioms Projection.Teacher.residual_bound
#print axioms Projection.Teacher.flat_cost
#print axioms Projection.Teacher.gau_coord
#print axioms Projection.Teacher.merge_diag
#print axioms Projection.Teacher.mixture_product
#print axioms Projection.Teacher.mixture_square
#print axioms Projection.Teacher.mixture_fails
#print axioms Projection.Teacher.not_convex
