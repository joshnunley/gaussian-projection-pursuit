import Trimming
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! **Quadratic transport and weak convergence.** Empirical laws converge in quadratic transport
exactly when they converge weakly with their second moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law

section general
variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [OpensMeasurableSpace S] [HasOuterApproxClosed S]

/-- Averages of a nonnegative continuous function can only drop in a weak limit. -/
theorem lower_average {μ : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S} (h : Tendsto μ atTop (𝓝 ν)) {g : S → ℝ} (cg : Continuous g) (g0 : ∀ x, 0 ≤ g x)
    (iμ : ∀ k, Integrable g (μ k : Measure S)) (iν : Integrable g (ν : Measure S)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∫ x, g x ∂(ν : Measure S) - ε ≤ ∫ x, g x ∂(μ k : Measure S) := by
  have a := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μ := (ν : Measure S)) (μs := fun k => (μ k : Measure S)) cg g0
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  rw [← ofReal_integral_eq_lintegral_ofReal iν (Eventually.of_forall g0)] at a
  by_cases hz : ∫ x, g x ∂(ν : Measure S) - ε < 0
  · exact Eventually.of_forall fun k => hz.le.trans (integral_nonneg g0)
  have b : ENNReal.ofReal (∫ x, g x ∂(ν : Measure S) - ε) < liminf (fun k => ∫⁻ x, ENNReal.ofReal (g x) ∂(μ k : Measure S)) atTop :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hz)).mpr (by linarith)) a
  filter_upwards [eventually_lt_of_lt_liminf b] with k hk
  rw [← ofReal_integral_eq_lintegral_ofReal (iμ k) (Eventually.of_forall g0)] at hk
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg g0)).mp hk.le
end general

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]

theorem emp_isProb {n : ℕ} [NeZero n] (w : Fin n → T) : IsProbabilityMeasure (emp w) := by
  constructor
  rw [emp, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top _)

/-- The empirical law. -/
def law {n : ℕ} [NeZero n] (w : Fin n → T) : ProbabilityMeasure T := ⟨emp w, emp_isProb w⟩

theorem law_average {n : ℕ} [NeZero n] (w : Fin n → T) (f : T → ℝ) : ∫ x, f x ∂(law w : Measure T) = (n:ℝ)⁻¹ * ∑ i, f (w i) := by
  change ∫ x, f x ∂(emp w) = _
  rw [emp, integral_smul_measure, integral_finsetSum_measure]
  · simp
  · exact fun i _ => integrable_dirac (by simp)

theorem law_integrable {n : ℕ} [NeZero n] (w : Fin n → T) (f : T → ℝ) : Integrable f (law w : Measure T) := by
  change Integrable f (emp w)
  rw [emp]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (by simp [NeZero.ne n]))
  exact integrable_finsetSum_measure.mpr fun i _ => integrable_dirac (by simp)

/-- A finite second moment. -/
theorem square_integrable {ν : Measure T} [IsProbabilityMeasure ν] (h : ∫⁻ y, edist y 0 ^ 2 ∂ν ≠ ⊤) : Integrable (fun y => ‖y‖ ^ 2) ν := by
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg _)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) h.lt_top
  rw [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem square_lintegral {ν : Measure T} [IsProbabilityMeasure ν] (h : ∫⁻ y, edist y 0 ^ 2 ∂ν ≠ ⊤) : ∫⁻ y, edist y 0 ^ 2 ∂ν = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal (square_integrable h) (Eventually.of_forall fun y => sq_nonneg _)]
  refine lintegral_congr fun y => ?_
  rw [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem square_finite {ν : Measure T} (h : Integrable (fun y => ‖y‖ ^ 2) ν) : ∫⁻ y, edist y 0 ^ 2 ∂ν ≠ ⊤ := by
  have a := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y : T => sq_nonneg ‖y‖)).mp h.2
  refine ne_top_of_le_ne_top a.ne (le_of_eq (lintegral_congr fun y => ?_))
  rw [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The square cut at level `j`. -/
def cutSquare (j : ℕ) : T →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (‖x‖ ^ 2) j) ((continuous_norm.pow 2).min continuous_const) j fun x => by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg j))]
  exact min_le_right _ _

theorem cutSquare_tail {ν : Measure T} [IsProbabilityMeasure ν] (h : Integrable (fun y => ‖y‖ ^ 2) ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∫ y, ‖y‖ ^ 2 ∂ν - ∫ y, cutSquare j y ∂ν < ε := by
  have t : Tendsto (fun j : ℕ => ∫ y, cutSquare j y ∂ν) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖y‖ ^ 2) (fun j => (cutSquare j).continuous.aestronglyMeasurable) h (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · change ‖min (‖y‖ ^ 2) (j:ℝ)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg j))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖y‖ ^ 2⌉₊] with j hj
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hj))).symm
  obtain ⟨j, hj⟩ := (t.eventually (lt_mem_nhds (show ∫ y, ‖y‖ ^ 2 ∂ν - ε < ∫ y, ‖y‖ ^ 2 ∂ν by linarith))).exists
  exact ⟨j, by linarith⟩

variable {n : ℕ → ℕ} [∀ k, NeZero (n k)] {w : ∀ k, Fin (n k) → T} {ν : ProbabilityMeasure T}

/-- **Weak convergence with second moments gives convergence in quadratic transport.** -/
theorem transport_of_weak (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure T) ≠ ⊤) (h : Tendsto (fun k => law (w k)) atTop (𝓝 ν))
    (h2 : Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i, ‖w k i‖ ^ 2) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(ν : Measure T)))) : Tendsto (fun k => W2 (emp (w k)) (ν : Measure T)) atTop (𝓝 0) := by
  classical
  set m := ∫ y, ‖y‖ ^ 2 ∂(ν : Measure T) with hm
  have m0 : 0 ≤ m := integral_nonneg fun y => sq_nonneg _
  have key : Tendsto (fun k => W2sq (emp (w k)) (ν : Measure T)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun τ' hτ' => ?_
    obtain ⟨τ, hτ, hle⟩ : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ τ' := by
      by_cases ht : τ' = ⊤
      · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
      · exact ⟨τ'.toReal, ENNReal.toReal_pos hτ'.ne' ht, by rw [ENNReal.ofReal_toReal ht]⟩
    obtain ⟨j, hj⟩ := cutSquare_tail (square_integrable hν) (show 0 < τ / 8 by positivity)
    set q : ℝ := 1 + 2 * j + 2 * m with hq
    have q1 : 1 ≤ q := by
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      rw [hq]; linarith
    set ε : ℝ := min (1 / 2) (τ / (4 * q)) with hε
    have ε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have ε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have εq : ε * q ≤ τ / 4 := by
      calc ε * q ≤ τ / (4 * q) * q := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = _ := by field_simp
    obtain ⟨U, hU, near⟩ := near_fit ν 0 hν ε0 ε1
    have c1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (cutSquare j)
    have c2 := (h2.sub c1).eventually (gt_mem_nhds hj)
    filter_upwards [h.eventually hU, c2] with k hk1 hk2
    obtain ⟨S, hS, hc, hd⟩ := near (n k) (w k) (law (w k)) (NeZero.ne _) rfl hk1
    have n0 : (0:ℝ) < n k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [law_average, ← mul_sub, ← Finset.sum_sub_distrib] at hk2
    have pt (x : T) : ‖x‖ ^ 2 ≤ j + (‖x‖ ^ 2 - cutSquare j x) := by
      have : cutSquare j x ≤ j := min_le_right _ _
      linarith
    have pt0 (x : T) : 0 ≤ ‖x‖ ^ 2 - cutSquare j x := sub_nonneg.mpr (min_le_left _ _)
    have small : (n k : ℝ)⁻¹ * ∑ i ∈ Sᶜ, ‖w k i‖ ^ 2 ≤ ε * j + τ / 8 := by
      have a : ∑ i ∈ Sᶜ, ‖w k i‖ ^ 2 ≤ Sᶜ.card * j + ∑ i, (‖w k i‖ ^ 2 - cutSquare j (w k i)) := by
        refine (Finset.sum_le_sum fun i _ => pt (w k i)).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => pt0 _)
      have b : (n k : ℝ)⁻¹ * (Sᶜ.card * j) ≤ ε * j := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg j)
        rw [inv_mul_le_iff₀ n0]; linarith
      calc _ ≤ (n k : ℝ)⁻¹ * (Sᶜ.card * j + ∑ i, (‖w k i‖ ^ 2 - cutSquare j (w k i))) := mul_le_mul_of_nonneg_left a (inv_nonneg.mpr n0.le)
        _ ≤ _ := by rw [mul_add]; exact add_le_add b hk2.le
    refine ((W2sq_emp_split (ν := (ν : Measure T)) (w k) S hS).trans (add_le_add hd le_rfl)).trans ?_
    have r (i : Fin (n k)) : ∫⁻ y, edist (w k i) y ^ 2 ∂(ν : Measure T) ≤ ENNReal.ofReal (2 * ‖w k i‖ ^ 2 + 2 * m) := by
      refine (moment_shift (ν : Measure T) (w k i) 0).trans (le_of_eq ?_)
      rw [square_lintegral hν, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      simp [hm]
    have s1 : (Fintype.card (Fin (n k)) : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ∫⁻ y, edist (w k i) y ^ 2 ∂(ν : Measure T) ≤ ENNReal.ofReal ((n k : ℝ)⁻¹ * ∑ i ∈ Sᶜ, (2 * ‖w k i‖ ^ 2 + 2 * m)) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr n0.le), ENNReal.ofReal_inv_of_pos n0, ENNReal.ofReal_natCast, Fintype.card_fin, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      exact mul_le_mul_right (Finset.sum_le_sum fun i _ => r i) _
    refine (add_le_add le_rfl s1).trans ?_
    rw [← ENNReal.ofReal_add ε0.le (mul_nonneg (inv_nonneg.mpr n0.le) (Finset.sum_nonneg fun i _ => by positivity))]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hle
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_add]
    have b : (n k : ℝ)⁻¹ * (Sᶜ.card * (2 * m)) ≤ ε * (2 * m) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [inv_mul_le_iff₀ n0]; linarith
    have e : (n k : ℝ)⁻¹ * (2 * ∑ i ∈ Sᶜ, ‖w k i‖ ^ 2) = 2 * ((n k : ℝ)⁻¹ * ∑ i ∈ Sᶜ, ‖w k i‖ ^ 2) := by ring
    rw [e]
    have eq' : ε * q = ε + 2 * (ε * j) + ε * (2 * m) := by rw [hq]; ring
    linarith
  have c := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp key
  simpa [W2, Function.comp_def] using c

/-- A coupling of small cost. -/
theorem exists_coupling {μ' ν' : Measure T} {δ : ℝ} (hδ : 0 < δ) (h : W2 μ' ν' < ENNReal.ofReal δ) :
    ∃ π : Measure (T × T), Couples π μ' ν' ∧ ∫⁻ p, edist p.1 p.2 ^ 2 ∂π < ENNReal.ofReal (δ ^ 2) := by
  have a : W2sq μ' ν' < ENNReal.ofReal (δ ^ 2) := by
    rw [← W2_sq, ENNReal.ofReal_pow hδ.le]
    exact ENNReal.pow_lt_pow_left two_ne_zero h
  rw [W2sq] at a
  simp only [iInf_lt_iff] at a
  obtain ⟨π, hπ, hc⟩ := a
  exact ⟨π, hπ, hc⟩

theorem coupling_facts {μ' ν' : Measure T} [IsProbabilityMeasure ν'] {π : Measure (T × T)} (hπ : Couples π μ' ν') {δ : ℝ} (h : ∫⁻ p, edist p.1 p.2 ^ 2 ∂π < ENNReal.ofReal (δ ^ 2)) :
    IsProbabilityMeasure π ∧ Integrable (fun p => dist p.1 p.2 ^ 2) π ∧ ∫ p, dist p.1 p.2 ^ 2 ∂π ≤ δ ^ 2 := by
  have pπ : IsProbabilityMeasure π := by
    constructor
    have := congrArg (fun m : Measure T => m univ) hπ.2
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using this
  have e : ∫⁻ p, edist p.1 p.2 ^ 2 ∂π = ∫⁻ p, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π := lintegral_congr fun p => by rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
  rw [e] at h
  have i : Integrable (fun p : T × T => dist p.1 p.2 ^ 2) π := by
    refine ⟨(continuous_dist.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg _)]
    exact h.trans ENNReal.ofReal_lt_top
  refine ⟨pπ, i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun y => sq_nonneg _)] at h
  exact ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg δ)).mp h.le)

/-- **Convergence in quadratic transport gives weak convergence and second moments.** -/
theorem weak_of_transport (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure T) ≠ ⊤) (h : Tendsto (fun k => W2 (emp (w k)) (ν : Measure T)) atTop (𝓝 0)) :
    Tendsto (fun k => law (w k)) atTop (𝓝 ν) ∧ Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i, ‖w k i‖ ^ 2) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(ν : Measure T))) := by
  have near {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, W2 (emp (w k)) (ν : Measure T) < ENNReal.ofReal δ := h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  have iν := square_integrable hν
  constructor
  · rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro f ⟨C, hC⟩ ⟨L, hL⟩
    have bf : ∃ B, ∀ x, |f x| ≤ B := ⟨|f 0| + C, fun x => by
      have := hC x 0
      rw [Real.dist_eq] at this
      have t := abs_add_le (f x - f 0) (f 0)
      rw [sub_add_cancel] at t
      linarith⟩
    obtain ⟨B, hB⟩ := bf
    rw [Metric.tendsto_nhds]
    intro ε hε
    have L0 : (0:ℝ) ≤ L := L.2
    set δ : ℝ := ε / (2 * (L + 1)) with hδd
    have hδ : 0 < δ := by positivity
    filter_upwards [near hδ] with k hk
    obtain ⟨π, hπ, hc⟩ := exists_coupling hδ hk
    obtain ⟨pπ, i, b⟩ := coupling_facts hπ hc
    have mf : Measurable f := hL.continuous.measurable
    have e1 : ∫ x, f x ∂(law (w k) : Measure T) = ∫ p, f p.1 ∂π := by
      change ∫ x, f x ∂(emp (w k)) = _
      rw [← hπ.1, integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]
    have e2 : ∫ x, f x ∂(ν : Measure T) = ∫ p, f p.2 ∂π := by
      rw [← hπ.2, integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
    have i1 : Integrable (fun p : T × T => f p.1) π := Integrable.of_bound (mf.comp measurable_fst).aestronglyMeasurable B (Eventually.of_forall fun p => hB _)
    have i2 : Integrable (fun p : T × T => f p.2) π := Integrable.of_bound (mf.comp measurable_snd).aestronglyMeasurable B (Eventually.of_forall fun p => hB _)
    rw [e1, e2, Real.dist_eq, ← integral_sub i1 i2]
    have c : |∫ p, (f p.1 - f p.2) ∂π| ≤ ∫ p, (L * (dist p.1 p.2 ^ 2 / (2 * δ) + δ / 2)) ∂π := by
      refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs (((i.div_const _).add (integrable_const _)).const_mul _) fun p => ?_)
      have a1 := hL.dist_le_mul p.1 p.2
      rw [Real.dist_eq] at a1
      refine a1.trans (mul_le_mul_of_nonneg_left ?_ L0)
      have : dist p.1 p.2 * (2 * δ) ≤ dist p.1 p.2 ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg (dist p.1 p.2 - δ)]
      rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith
    refine c.trans_lt ?_
    rw [integral_const_mul, integral_add (i.div_const _) (integrable_const _), integral_div, integral_const, probReal_univ, one_smul]
    have d : (∫ p, dist p.1 p.2 ^ 2 ∂π) / (2 * δ) + δ / 2 ≤ δ := by
      have : (∫ p, dist p.1 p.2 ^ 2 ∂π) / (2 * δ) ≤ δ ^ 2 / (2 * δ) := div_le_div_of_nonneg_right b (by positivity)
      have e : δ ^ 2 / (2 * δ) = δ / 2 := by field_simp
      linarith
    calc _ ≤ (L:ℝ) * δ := mul_le_mul_of_nonneg_left d L0
      _ < ε := by
        rw [hδd, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
  · set m := ∫ y, ‖y‖ ^ 2 ∂(ν : Measure T) with hm
    have m0 : 0 ≤ m := integral_nonneg fun y => sq_nonneg _
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- a slope for the cross term
    set t : ℝ := min 1 (ε / (4 * (m + 1))) with ht
    have t0 : 0 < t := lt_min one_pos (by positivity)
    have t1 : t ≤ 1 := min_le_left _ _
    have tm : t * (m + 1) ≤ ε / 4 := by
      calc _ ≤ ε / (4 * (m + 1)) * (m + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = _ := by field_simp
    have hδ : 0 < min 1 (t * ε / 16) := lt_min one_pos (by positivity)
    set δ : ℝ := min 1 (t * ε / 16) with hδd
    have δ1 : δ ^ 2 ≤ t * ε / 16 := by
      calc δ ^ 2 = δ * δ := sq δ
        _ ≤ 1 * (t * ε / 16) := mul_le_mul (min_le_left _ _) (min_le_right _ _) hδ.le zero_le_one
        _ = _ := one_mul _
    filter_upwards [near hδ] with k hk
    obtain ⟨π, hπ, hc⟩ := exists_coupling hδ hk
    obtain ⟨pπ, i, b⟩ := coupling_facts hπ hc
    have cs : Continuous fun x : T => ‖x‖ ^ 2 := continuous_norm.pow 2
    have e1 : (n k : ℝ)⁻¹ * ∑ i, ‖w k i‖ ^ 2 = ∫ p, ‖p.1‖ ^ 2 ∂π := by
      rw [← law_average (w k) fun x => ‖x‖ ^ 2]
      change ∫ x, ‖x‖ ^ 2 ∂(emp (w k)) = _
      rw [← hπ.1, integral_map measurable_fst.aemeasurable cs.aestronglyMeasurable]
    have e2 : m = ∫ p, ‖p.2‖ ^ 2 ∂π := by
      rw [hm, ← hπ.2, integral_map measurable_snd.aemeasurable cs.aestronglyMeasurable]
    have i2 : Integrable (fun p : T × T => ‖p.2‖ ^ 2) π := by
      have : Integrable (fun y : T => ‖y‖ ^ 2) (π.map Prod.snd) := by rw [hπ.2]; exact iν
      exact this.comp_measurable measurable_snd
    have i1 : Integrable (fun p : T × T => ‖p.1‖ ^ 2) π := by
      have a := law_integrable (w k) fun x => ‖x‖ ^ 2
      have : Integrable (fun y : T => ‖y‖ ^ 2) (π.map Prod.fst) := by rw [hπ.1]; exact a
      exact this.comp_measurable measurable_fst
    have cross (x y : T) : ‖x‖ ^ 2 ≤ (1 + t) * ‖y‖ ^ 2 + 2 / t * dist x y ^ 2 := by
      have a : ‖x‖ ≤ ‖y‖ + dist x y := by
        have := norm_add_le y (x - y)
        rw [add_sub_cancel] at this
        rwa [dist_eq_norm]
      have a2 : ‖x‖ ^ 2 ≤ (‖y‖ + dist x y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a 2
      have s : 2 * (‖y‖ * dist x y) ≤ t * ‖y‖ ^ 2 + 1 / t * dist x y ^ 2 := by
        have : 0 ≤ (t * ‖y‖ - dist x y) ^ 2 / t := by positivity
        have e : (t * ‖y‖ - dist x y) ^ 2 / t = t * ‖y‖ ^ 2 + 1 / t * dist x y ^ 2 - 2 * (‖y‖ * dist x y) := by field_simp; ring
        linarith
      have u : dist x y ^ 2 ≤ 1 / t * dist x y ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by rw [le_div_iff₀ t0]; linarith)
      have e2 : 2 / t * dist x y ^ 2 = 1 / t * dist x y ^ 2 + 1 / t * dist x y ^ 2 := by ring
      nlinarith
    have dd : 2 / t * ∫ p, dist p.1 p.2 ^ 2 ∂π ≤ ε / 8 := by
      calc _ ≤ 2 / t * (t * ε / 16) := mul_le_mul_of_nonneg_left (b.trans δ1) (by positivity)
        _ = _ := by field_simp; norm_num
    have u1 : ∫ p, ‖p.1‖ ^ 2 ∂π ≤ (1 + t) * m + ε / 8 := by
      have := integral_mono i1 ((i2.const_mul (1 + t)).add (i.const_mul (2 / t))) fun p => cross p.1 p.2
      rw [integral_add' (i2.const_mul _) (i.const_mul _), integral_const_mul, integral_const_mul, ← e2] at this
      linarith
    have u2 : m ≤ (1 + t) * ∫ p, ‖p.1‖ ^ 2 ∂π + ε / 8 := by
      have := integral_mono i2 ((i1.const_mul (1 + t)).add (i.const_mul (2 / t))) fun p => by
        have := cross p.2 p.1
        rwa [dist_comm] at this
      rw [integral_add' (i1.const_mul _) (i.const_mul _), integral_const_mul, integral_const_mul, ← e2] at this
      linarith
    rw [e1, Real.dist_eq, abs_lt]
    set A := ∫ p, ‖p.1‖ ^ 2 ∂π with hA
    have A0 : 0 ≤ A := integral_nonneg fun p => sq_nonneg _
    constructor
    · by_cases hAm : A ≤ m
      · nlinarith
      · linarith [not_le.mp hAm]
    · nlinarith
end Projection.Teacher
#print axioms Projection.Teacher.lower_average
#print axioms Projection.Teacher.transport_of_weak
#print axioms Projection.Teacher.weak_of_transport
