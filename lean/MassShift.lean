import LipLimit
import Merge
import Perturb
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.MGFAnalytic
/-! **Moving mass in the recursion.** If the mass of a Gaussian step of covariance `a` goes up from
`m` to `m'`, then the logarithmic mean of an `L`-Lipschitz function goes up by at most
`(m' - m) L² tr a / 2`. The step is cut into many small ones, and on each of them the variance under
the tilted law is close to the variance under the Gaussian law. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
section one
variable {X : Type*} [MeasurableSpace X] {γ : Measure X} [IsProbabilityMeasure γ] {u : X → ℝ}

theorem lm_cgf {m : ℝ} (h : m ≠ 0) : lm m γ u = m⁻¹ * cgf u γ m := by rw [lm, if_neg h]; rfl

theorem all_exp (hu : Bdd u) : interior (integrableExpSet u γ) = univ := by
  have : integrableExpSet u γ = univ := eq_univ_of_forall fun t => (hu.exp t).int
  rw [this, interior_univ]

/-- A bound for the variance under the tilted laws bounds the slope in the mass. -/
theorem lm_rise (hu : Bdd u) {K : ℝ} (hK : ∀ s ∈ Icc (0:ℝ) 1, Var[u; γ.tilted fun x => s * u x] ≤ K) {m m' : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ m') (h2 : m' ≤ 1) :
    lm m' γ u ≤ lm m γ u + (m' - m) * (K / 2) := by
  have hall (t : ℝ) : t ∈ interior (integrableExpSet u γ) := by rw [all_exp hu]; trivial
  let h (t : ℝ) : ℝ := cgf u γ t - K / 2 * t ^ 2
  have d1 (t : ℝ) : HasDerivAt h (deriv (cgf u γ) t - K * t) t := by
    have a := (analyticAt_cgf (hall t)).differentiableAt.hasDerivAt
    have b := ((hasDerivAt_pow 2 t).const_mul (K / 2))
    refine (a.sub b).congr_deriv ?_
    norm_num; ring
  have e1 : deriv h = fun t => deriv (cgf u γ) t - K * t := funext fun t => (d1 t).deriv
  have d2 (t : ℝ) : HasDerivAt (deriv h) (iteratedDeriv 2 (cgf u γ) t - K) t := by
    rw [e1]
    have a : HasDerivAt (deriv (cgf u γ)) (iteratedDeriv 2 (cgf u γ) t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (analyticAt_cgf (hall t)).deriv.differentiableAt.hasDerivAt
    exact (a.sub ((hasDerivAt_id' t).const_mul K)).congr_deriv (by ring)
  have conc : ConcaveOn ℝ (Icc 0 1) h := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (fun t _ => (d1 t).continuousAt.continuousWithinAt) (fun t _ => (d1 t).differentiableAt.differentiableWithinAt)
      (fun t _ => (d2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    change deriv (deriv h) t ≤ 0
    rw [(d2 t).deriv, ← variance_tilted_mul (hall t)]
    linarith [hK t ⟨ht.1.le, ht.2.le⟩]
  have z : h 0 = 0 := by simp [h]
  have pos {s : ℝ} (s0 : 0 < s) (s1 : s ≤ m') : lm m' γ u ≤ lm s γ u + (m' - s) * (K / 2) := by
    have m0 : 0 < m' := s0.trans_le s1
    have c := conc.2 (left_mem_Icc.mpr zero_le_one) (show m' ∈ Icc (0:ℝ) 1 from ⟨m0.le, h2⟩) (show (0:ℝ) ≤ 1 - s / m' by rw [sub_nonneg, div_le_one m0]; exact s1) (div_nonneg s0.le m0.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, z] at c
    rw [div_mul_cancel₀ _ m0.ne'] at c
    rw [lm_cgf m0.ne', lm_cgf s0.ne']
    have a : m'⁻¹ * h m' ≤ s⁻¹ * h s := by
      rw [← sub_nonneg]
      have : s⁻¹ * h s - m'⁻¹ * h m' = s⁻¹ * (h s - s / m' * h m') := by field_simp
      rw [this]
      exact mul_nonneg (inv_nonneg.mpr s0.le) (sub_nonneg.mpr c)
    have b (t : ℝ) (t0 : t ≠ 0) : t⁻¹ * h t = t⁻¹ * cgf u γ t - t * (K / 2) := by simp only [h]; field_simp
    rw [b _ m0.ne', b _ s0.ne'] at a
    linarith
  rcases h0.eq_or_lt with rfl | h0
  · rcases h1.eq_or_lt with rfl | h1
    · simp
    · have lim : Tendsto (fun s => lm s γ u + (m' - s) * (K / 2)) (𝓝[>] 0) (𝓝 (lm 0 γ u + (m' - 0) * (K / 2))) := by
        refine Tendsto.add ?_ (((tendsto_const_nhds.sub tendsto_id).mul_const _).mono_left nhdsWithin_le_nhds)
        have a := (analyticAt_cgf (hall 0)).differentiableAt.hasDerivAt.tendsto_slope_zero_right
        rw [deriv_cgf_zero (hall 0)] at a
        rw [lm, if_pos rfl]
        simp only [probReal_univ, div_one, zero_add, cgf_zero, sub_zero, smul_eq_mul] at a
        exact a.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; rw [lm_cgf (ne_of_gt hs)])
      exact ge_of_tendsto lim (by filter_upwards [Ioc_mem_nhdsGT h1] with s hs; exact pos hs.1 hs.2)
  · exact pos h0 h1

theorem lm_shift_const {m c : ℝ} (hm : 0 ≤ m) (hu : Bdd u) : lm m γ (fun x => u x - c) = lm m γ u - c := by
  have a := lm_le (γ := γ) (v := u) (c := -c) hm (hu.sub (Bdd.const c)) hu fun x => by linarith
  have b := lm_le (γ := γ) (v := fun x => u x - c) (c := c) hm hu (hu.sub (Bdd.const c)) fun x => by linarith
  linarith
end one

section space
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {γ : Measure E} [IsProbabilityMeasure γ] {v : E → ℝ} {L b : ℝ}

/-- The variance under a tilted law from three moments. -/
theorem tilt_var (mv : Measurable v) (h1 : ∀ x, |v x| ≤ L * ‖x‖) (h2 : ∀ x, |v x| ≤ b) (i1 : Integrable (fun x : E => ‖x‖) γ) (i2 : Integrable (fun x : E => ‖x‖ ^ 2) γ)
    (i3 : Integrable (fun x : E => ‖x‖ ^ 3) γ) (small : L * ∫ x, ‖x‖ ∂γ < 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Var[v; γ.tilted fun x => s * v x] ≤ (L ^ 2 * ∫ x, ‖x‖ ^ 2 ∂γ + Real.exp b * (L ^ 3 * ∫ x, ‖x‖ ^ 3 ∂γ)) / (1 - L * ∫ x, ‖x‖ ∂γ) := by
  have bv : Bdd v := ⟨mv, b, h2⟩
  have hp : IsProbabilityMeasure (γ.tilted fun x => s * v x) := isProbabilityMeasure_tilted (bv.exp s).int
  refine (variance_le_expectation_sq mv.aestronglyMeasurable).trans ?_
  rw [integral_tilted]
  simp only [smul_eq_mul, Pi.pow_apply, div_mul_eq_mul_div]
  rw [integral_div]
  have low : 1 - L * ∫ x, ‖x‖ ∂γ ≤ ∫ x, Real.exp (s * v x) ∂γ := by
    have e : 1 - L * ∫ x, ‖x‖ ∂γ = ∫ x, (1 - L * ‖x‖) ∂γ := by
      rw [integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul]; simp
    rw [e]
    refine integral_mono ((integrable_const _).sub (i1.const_mul _)) (bv.exp s).int fun x => ?_
    have a := Real.add_one_le_exp (s * v x)
    have c : -(L * ‖x‖) ≤ s * v x := by
      have := abs_le.mp ((abs_mul s (v x)).le.trans (mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (h1 x) (abs_nonneg _) zero_le_one))
      linarith [this.1]
    change 1 - L * ‖x‖ ≤ Real.exp (s * v x)
    linarith
  have up : ∫ x, Real.exp (s * v x) * v x ^ 2 ∂γ ≤ L ^ 2 * ∫ x, ‖x‖ ^ 2 ∂γ + Real.exp b * (L ^ 3 * ∫ x, ‖x‖ ^ 3 ∂γ) := by
    have e : L ^ 2 * ∫ x, ‖x‖ ^ 2 ∂γ + Real.exp b * (L ^ 3 * ∫ x, ‖x‖ ^ 3 ∂γ) = ∫ x, (L ^ 2 * ‖x‖ ^ 2 + Real.exp b * (L ^ 3 * ‖x‖ ^ 3)) ∂γ := by
      rw [integral_add (i2.const_mul _) ((i3.const_mul _).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
    rw [e]
    refine integral_mono ((bv.exp s).mul (bv.comp (f := fun t => t ^ 2) (by fun_prop))).int ((i2.const_mul _).add ((i3.const_mul _).const_mul _)) fun x => ?_
    change Real.exp (s * v x) * v x ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2 + Real.exp b * (L ^ 3 * ‖x‖ ^ 3)
    have q : |s * v x| ≤ |v x| := by rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (abs_nonneg _) hs.2
    have p : Real.exp (s * v x) ≤ 1 + |v x| * Real.exp b := by
      set t := s * v x
      have k : Real.exp t * (1 - t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      have w : Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ((le_abs_self t).trans (q.trans (h2 x)))
      have k2 : t * Real.exp t ≤ |v x| * Real.exp b := (mul_le_mul_of_nonneg_right ((le_abs_self t).trans q) (Real.exp_pos t).le).trans (mul_le_mul_of_nonneg_left w (abs_nonneg _))
      linarith
    have s2 : v x ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2 := by rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 x) 2
    have s3 : |v x| ^ 3 ≤ L ^ 3 * ‖x‖ ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 x) 3
    calc Real.exp (s * v x) * v x ^ 2 ≤ (1 + |v x| * Real.exp b) * v x ^ 2 := mul_le_mul_of_nonneg_right p (sq_nonneg _)
      _ = v x ^ 2 + Real.exp b * |v x| ^ 3 := by rw [← sq_abs]; ring
      _ ≤ _ := add_le_add s2 (mul_le_mul_of_nonneg_left s3 (Real.exp_pos b).le)
  have n0 : 0 ≤ ∫ x, Real.exp (s * v x) * v x ^ 2 ∂γ := integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact div_le_div₀ (n0.trans up) up (by linarith) low
end space

variable {r : ℕ} {L b : ℝ} {f : Ev r → ℝ}

theorem gau_moment (a : Mt r) (k : ℕ) : Integrable (fun x : Ev r => ‖x‖ ^ k) (gau a) :=
  (IsGaussian.memLp_id (gau a) k (ENNReal.natCast_ne_top k)).integrable_norm_pow'

theorem gau_scale {a : Mt r} (ha : a.PosSemidef) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : ∫ x, ‖x‖ ^ k ∂gau (h • a) = Real.sqrt h ^ k * ∫ x, ‖x‖ ^ k ∂gau a := by
  have hT : (Real.sqrt h • (1 : Mt r)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have e := gau_map ha hT
  rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hh] at e
  rw [← e, integral_map (act _).continuous.measurable.aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : act (Real.sqrt h • (1 : Mt r)) x = Real.sqrt h • x := by rw [act, map_smul, map_one]; rfl
  simp only [this]
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg h)]

theorem gau_trace {a : Mt r} (ha : a.PosSemidef) : ∫ x, ‖x‖ ^ 2 ∂gau a = a.trace := by
  have m (i : Fin r) : MemLp (fun x : Ev r => x i) 2 (gau a) :=
    MemLp.continuousLinearMap_comp (f := fun x : Ev r => x) (IsGaussian.memLp_two_id (μ := gau a)) (EuclideanSpace.proj (𝕜 := ℝ) i)
  have e (x : Ev r) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (m i).integrable_sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have v := variance_eval_multivariateGaussian (μ := (0 : Ev r)) ha i
  have z : ∫ x : Ev r, x i ∂gau a = 0 := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (IsGaussian.integrable_id (μ := gau a))
    simp only [id_eq, integral_id_multivariateGaussian] at this
    simpa using this
  rw [variance_of_integral_eq_zero (m i).aestronglyMeasurable.aemeasurable z] at v
  exact v

/-- Two chains of equal steps with different masses. -/
theorem repeat_near {γ : Measure (Ev r)} [IsProbabilityMeasure γ] {m m' ε : ℝ} (h0 : 0 ≤ m) (h0' : 0 ≤ m') (step : ∀ g : Ev r → ℝ, Tame L b g → ∀ x, lm m' γ (fun y => g (x + y)) ≤ lm m γ (fun y => g (x + y)) + ε)
    (hf : Tame L b f) (N : ℕ) (x : Ev r) : chain (List.replicate N (m', γ)) f x ≤ chain (List.replicate N (m, γ)) f x + N * ε := by
  have good (t : ℝ) (ht : 0 ≤ t) (N : ℕ) : Good (List.replicate N (t, γ)) := fun s hs => by rw [List.eq_of_mem_replicate hs]; exact ⟨ht, inferInstance⟩
  induction N generalizing x with
  | zero => simp [chain]
  | succ N ih =>
    rw [List.replicate_succ, List.replicate_succ, chain, chain]
    have a := step _ (chain_tame hf (good m' h0' N)) x
    have c := lm_le (γ := γ) (m := m) (c := N * ε) h0 ((chain_tame hf (good m' h0' N)).bdd_shift x) ((chain_tame hf (good m h0 N)).bdd_shift x) fun y => ih (x + y)
    push_cast
    linarith

/-- **One step with more mass.** -/
theorem lm_more (hf : Tame L b f) {a : Mt r} (ha : a.PosSemidef) {m m' : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ m') (h2 : m' ≤ 1) (x : Ev r) :
    lm m' (gau a) (fun y => f (x + y)) ≤ lm m (gau a) (fun y => f (x + y)) + (m' - m) * (L ^ 2 * a.trace / 2) := by
  let w (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)
  have w0 (i : ℕ) : 0 < w i := by positivity
  have wl : Tendsto (fun i => Real.sqrt (w i)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Real.sqrt_zero] at this
  set M1 : ℝ := ∫ y, ‖y‖ ^ 1 ∂gau a
  set M3 : ℝ := ∫ y, ‖y‖ ^ 3 ∂gau a
  let D (i : ℕ) : ℝ := (L ^ 2 * a.trace + Real.exp (2 * b) * (L ^ 3 * (Real.sqrt (w i) * M3))) / (1 - L * (Real.sqrt (w i) * M1))
  have lim : Tendsto (fun i => lm m (gau a) (fun y => f (x + y)) + (m' - m) * (D i / 2)) atTop (𝓝 (lm m (gau a) (fun y => f (x + y)) + (m' - m) * (L ^ 2 * a.trace / 2))) := by
    have d : Tendsto D atTop (𝓝 ((L ^ 2 * a.trace + Real.exp (2 * b) * (L ^ 3 * (0 * M3))) / (1 - L * (0 * M1)))) :=
      (tendsto_const_nhds.add (((wl.mul_const M3).const_mul _).const_mul _)).div (tendsto_const_nhds.sub ((wl.mul_const M1).const_mul L)) (by simp)
    simp only [zero_mul, mul_zero, add_zero, sub_zero, div_one] at d
    exact tendsto_const_nhds.add ((d.div_const 2).const_mul _)
  refine ge_of_tendsto lim ?_
  have small : ∀ᶠ i in atTop, L * (Real.sqrt (w i) * M1) < 1 := by
    have := (wl.mul_const M1).const_mul L
    rw [zero_mul, mul_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [small] with i hi
  have step (g : Ev r → ℝ) (hg : Tame L b g) (x : Ev r) : lm m' (gau (w i • a)) (fun y => g (x + y)) ≤ lm m (gau (w i • a)) (fun y => g (x + y)) + (m' - m) * (w i * D i / 2) := by
    have bg := hg.bdd_shift x
    let v : Ev r → ℝ := fun y => g (x + y) - g x
    have bv : Bdd v := bg.sub (Bdd.const _)
    have n1 (y : Ev r) : |v y| ≤ L * ‖y‖ := by
      have p := hg.lip (x + y) x
      have q := hg.lip x (x + y)
      rw [show x + y - x = y by abel] at p
      rw [show x - (x + y) = -y by abel, norm_neg] at q
      exact abs_le.mpr ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    have n2 (y : Ev r) : |v y| ≤ 2 * b := by
      have p := abs_le.mp (hg.bdd (x + y)); have q := abs_le.mp (hg.bdd x)
      exact abs_le.mpr ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    have k1 := gau_scale ha (w0 i).le 1
    have k2 := gau_scale ha (w0 i).le 2
    have k3 := gau_scale ha (w0 i).le 3
    rw [Real.sq_sqrt (w0 i).le, gau_trace ha] at k2
    simp only [pow_one] at k1
    have key := lm_rise (γ := gau (w i • a)) bv (K := w i * D i) (fun s hs => ?_) h0 h1 h2
    · rw [lm_shift_const (h0.trans h1) bg, lm_shift_const h0 bg] at key
      linarith
    · have i1 := gau_moment (w i • a) 1
      simp only [pow_one] at i1
      refine (tilt_var bv.1 n1 n2 i1 (gau_moment _ 2) (gau_moment _ 3) (by rw [k1]; simpa only [M1, pow_one] using hi) hs).trans_eq ?_
      rw [k1, k2, k3]
      have r3 : Real.sqrt (w i) ^ 3 = w i * Real.sqrt (w i) := by rw [pow_succ, Real.sq_sqrt (w0 i).le]
      simp only [D, M1, M3, pow_one]
      rw [r3, ← mul_div_assoc]
      congr 1; ring
  have near := repeat_near (γ := gau (w i • a)) h0 (h0.trans h1) step hf (i + 1) x
  have one : (((i + 1 : ℕ) : ℝ) * w i) = 1 := by simp only [w]; push_cast; field_simp
  rw [chain_rep (w0 i).le ha hf, chain_rep (w0 i).le ha hf, one, one_smul] at near
  simp only [chain] at near
  refine near.trans_eq ?_
  have : ((i + 1 : ℕ) : ℝ) * ((m' - m) * (w i * D i / 2)) = (((i + 1 : ℕ) : ℝ) * w i) * ((m' - m) * (D i / 2)) := by ring
  rw [this, one, one_mul]

/-- **A chain with more mass at every step.** -/
theorem chain_more (hf : Tame L b f) : ∀ {n : ℕ} {s s' : Fin n → ℝ} {a : Fin n → Mt r} (_ : ∀ j, (a j).PosSemidef) (_ : ∀ j, 0 ≤ s j) (_ : ∀ j, s j ≤ s' j) (_ : ∀ j, s' j ≤ 1) (x : Ev r),
    chain (List.ofFn fun j => (s' j, gau (a j))) f x ≤ chain (List.ofFn fun j => (s j, gau (a j))) f x + ∑ j, (s' j - s j) * (L ^ 2 * (a j).trace / 2)
  | 0, _, _, _, _, _, _, _, x => by simp
  | n + 1, s, s', a, ha, h0, h1, h2, x => by
    have good (t : Fin n → ℝ) (ht : ∀ j, 0 ≤ t j) : Good (List.ofFn fun j => (t j, gau (a j.succ))) := fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact ⟨ht j, inferInstance⟩
    have g := good (fun j => s j.succ) fun j => h0 _
    have g' := good (fun j => s' j.succ) fun j => (h0 _).trans (h1 _)
    rw [List.ofFn_succ, List.ofFn_succ, chain, chain, Fin.sum_univ_succ]
    have p := lm_le (γ := gau (a 0)) (m := s' 0) (c := ∑ j : Fin n, (s' j.succ - s j.succ) * (L ^ 2 * (a j.succ).trace / 2)) ((h0 0).trans (h1 0)) ((chain_tame hf g').bdd_shift x) ((chain_tame hf g).bdd_shift x)
      fun y => chain_more hf (s := fun j => s j.succ) (s' := fun j => s' j.succ) (fun j => ha j.succ) (fun j => h0 _) (fun j => h1 _) (fun j => h2 _) (x + y)
    have q := lm_more (chain_tame hf g) (ha 0) (h0 0) (h1 0) (h2 0) x
    linarith
end Projection.Law
#print axioms Projection.Law.lm_rise
#print axioms Projection.Law.lm_more
#print axioms Projection.Law.chain_more
