import MarkedFormula
import EqualSteps
/-! **Theorem 1 of the paper**, in one statement: the limit in mean and almost surely, and the
error for steps of equal length. Convergence in mean is convergence in `L¹`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ}

section one
variable {n d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ]

/-- The mean distance of the log normalizer from its mean is of the order of the square root of the
number of rows. -/
theorem logpart_dist (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) :
    Integrable (fun z => logpart (ρ.map fr) F z.1 z.2) ((Measure.pi fun _ : Fin n => ν).prod (Law.gaussMatrix n d)) ∧
    ∫ z, |logpart (ρ.map fr) F z.1 z.2 - meanlog F ν ρ (Finset.univ : Finset (Fin n))| ∂(Measure.pi fun _ : Fin n => ν).prod (Law.gaussMatrix n d) ≤ 3 * ((2 * B + 1) * √n) := by
  have q := pairs_law (ν := ν) (n := n) (d := d)
  have mL := logpart_meas (ρ := ρ) (n := n) mF
  have B0 : 0 ≤ B := by
    obtain ⟨y⟩ := ν.nonempty_of_neZero
    exact (abs_nonneg _).trans (hB y 0)
  have st := logpart_steady (ρ := ρ) (n := n) (d := d) mF hB
  have st' : Steady (2 * B + 1) fun w : Fin n → Y × (Fin d → ℝ) => logpart (ρ.map fr) F (pairs w).1 (pairs w).2 := fun x i y => (st x i y).trans (by linarith)
  have mf : Measurable fun w : Fin n → Y × (Fin d → ℝ) => logpart (ρ.map fr) F (pairs w).1 (pairs w).2 := mL.comp q.measurable
  have mean : ∫ w, logpart (ρ.map fr) F (pairs w).1 (pairs w).2 ∂(Measure.pi fun _ : Fin n => ν.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)) = meanlog F ν ρ (Finset.univ : Finset (Fin n)) := by
    rw [← logpart_mean mF, ← q.map_eq, integral_map q.measurable.aemeasurable (by rw [q.map_eq]; exact mL.aestronglyMeasurable)]
  constructor
  · rw [← q.map_eq, integrable_map_measure (by rw [q.map_eq]; exact mL.aestronglyMeasurable) q.measurable.aemeasurable]
    obtain ⟨w₀⟩ := (Measure.pi fun _ : Fin n => ν.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)).nonempty_of_neZero
    refine Integrable.of_bound mf.aestronglyMeasurable (|logpart (ρ.map fr) F (pairs w₀).1 (pairs w₀).2| + n * (2 * B)) (Eventually.of_forall fun w => ?_)
    have a := st.bdd w w₀
    have b := abs_sub_abs_le_abs_sub (logpart (ρ.map fr) F (pairs w).1 (pairs w).2) (logpart (ρ.map fr) F (pairs w₀).1 (pairs w₀).2)
    change |logpart (ρ.map fr) F (pairs w).1 (pairs w).2| ≤ _
    linarith
  · rw [← q.map_eq, integral_map q.measurable.aemeasurable (by rw [q.map_eq]; exact (mL.sub_const _).abs.aestronglyMeasurable), ← mean]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e (w w' : Fin 0 → Y × (Fin d → ℝ)) : w = w' := Subsingleton.elim _ _
      have c (w : Fin 0 → Y × (Fin d → ℝ)) : logpart (ρ.map fr) F (pairs w).1 (pairs w).2 - ∫ w', logpart (ρ.map fr) F (pairs w').1 (pairs w').2 ∂(Measure.pi fun _ : Fin 0 => ν.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)) = 0 := by
        simp only [fun w' => e w' w, integral_const, probReal_univ, one_smul, sub_self]
      simp only [c, abs_zero, integral_zero]
      positivity
    · exact st'.dist hn (by linarith) mf
end one

variable [Nonempty (Fin r)] {n d : ℕ → ℕ} {α : ℝ} [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

/-- **Convergence in `L¹`.** The dimensions may grow at any rate. -/
theorem pressure_near (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Rotation.Invariant (σ k)) :
    Tendsto (fun k => ∫ z, |logpart (σ k) F z.1 z.2 / d k - infimum F ν α| ∂(Measure.pi fun _ : Fin (n k) => ν).prod (Law.gaussMatrix (n k) (d k))) atTop (𝓝 0) := by
  choose ρ pρ eρ using fun k => exists_state (hσ k)
  have hB (y : Y) (x : Fin r → ℝ) : |F y x| ≤ B := (hF y).bdd (toLp 2 x)
  have inv (k : ℕ) : Rotation.Invariant ((ρ k).map fr) := by rw [eρ k]; exact hσ k
  have lim := lip_limit (ν := ν) mF hF hd hn ρ inv
  have dr : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have a : Tendsto (fun k => 3 * ((2 * B + 1) * (√((n k : ℝ) / d k) * √((d k : ℝ)⁻¹))) + |meanlog F ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k - infimum F ν α|) atTop (𝓝 0) := by
    have p := (((Real.continuous_sqrt.tendsto _).comp hn).mul ((Real.continuous_sqrt.tendsto _).comp dr.inv_tendsto_atTop)).const_mul (2 * B + 1) |>.const_mul 3
    have q := (lim.sub_const (infimum F ν α)).abs
    rw [Real.sqrt_zero, mul_zero, mul_zero, mul_zero] at p
    rw [sub_self, abs_zero] at q
    have := p.add q
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a (fun k => integral_nonneg fun _ => abs_nonneg _) fun k => ?_
  obtain ⟨i, h⟩ := logpart_dist (ν := ν) (ρ := ρ k) (n := n k) mF hB
  rw [eρ k] at i h
  set e := meanlog F ν (ρ k) (Finset.univ : Finset (Fin (n k)))
  have d0 : (0:ℝ) ≤ d k := Nat.cast_nonneg _
  have i3 : Integrable (fun z : (Fin (n k) → Y) × (Fin (n k) → Fin (d k) → ℝ) => |logpart (σ k) F z.1 z.2 - e| / d k) ((Measure.pi fun _ : Fin (n k) => ν).prod (Law.gaussMatrix (n k) (d k))) :=
    (i.sub (integrable_const e)).abs.div_const (d k : ℝ)
  have i2 := i3.add (integrable_const |e / d k - infimum F ν α|)
  refine (integral_mono ((i.div_const _).sub (integrable_const _)).abs i2 fun z => ?_).trans ?_
  · change |logpart (σ k) F z.1 z.2 / d k - infimum F ν α| ≤ |logpart (σ k) F z.1 z.2 - e| / d k + |e / d k - infimum F ν α|
    have : logpart (σ k) F z.1 z.2 / d k - infimum F ν α = (logpart (σ k) F z.1 z.2 - e) / d k + (e / d k - infimum F ν α) := by ring
    rw [this]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div, abs_of_nonneg d0]
  · simp only [Pi.add_apply]
    rw [integral_add i3 (integrable_const _), integral_div, integral_const, probReal_univ, one_smul]
    refine add_le_add ?_ le_rfl
    refine (div_le_div_of_nonneg_right h d0).trans_eq ?_
    rcases d0.eq_or_lt with z | z
    · rw [← z]; simp
    · rw [Real.sqrt_div' _ d0, Real.sqrt_inv]
      have s : √(d k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr z).ne'
      have ss : √(d k : ℝ) * √(d k : ℝ) = d k := Real.mul_self_sqrt d0
      field_simp
      rw [sq, ss]

/-- **Theorem 1.** Let `n k` rows in dimension `d k` have independent marks with law `ν`, with
`n k / d k → α` and `d k` at least linear in `k`. Let the potential be bounded by `B` and
`L`-Lipschitz in the scores. The log normalizer over frames divided by the dimension converges to
`inf (A(q) + α Φ(q))` over step paths, in `L¹` and almost surely. With `J` steps of equal length the
infimum is larger by at most `α r L² / (2 J)`. -/
theorem marked_perceptron (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) {c : ℝ} (hc : 0 < c) (grow : ∀ᶠ k : ℕ in atTop, c * k ≤ d k) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α))
    (hσ : ∀ k, Rotation.Invariant (σ k)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → Y} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
    (hm : ∀ k, AEMeasurable (fun ω => (θ k ω, X k ω)) μ) (hlaw : ∀ k, μ.map (fun ω => (θ k ω, X k ω)) = (Measure.pi fun _ : Fin (n k) => ν).prod (Law.gaussMatrix (n k) (d k))) :
    Tendsto (fun k => ∫ ω, |logpart (σ k) F (θ k ω) (X k ω) / d k - infimum F ν α| ∂μ) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun k => logpart (σ k) F (θ k ω) (X k ω) / d k) atTop (𝓝 (infimum F ν α))) ∧
    ∀ J : ℕ, 0 < J → infimum F ν α ≤ ⨅ p : EqualPath r J, p.1.A + α * rowterm F ν p.1 ∧
      ⨅ p : EqualPath r J, p.1.A + α * rowterm F ν p.1 ≤ infimum F ν α + α * r * L ^ 2 / (2 * J) := by
  have hd : Tendsto d atTop atTop :=
    tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop grow (tendsto_natCast_atTop_atTop.const_mul_atTop hc))
  have α0 : 0 ≤ α := ge_of_tendsto' hn fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(pressure_near (ν := ν) mF hF hd hn hσ).congr fun k => ?_, pressure_sure mF hF hc grow hn hσ hm hlaw, fun J hJ => equal_steps mF hF α0 hJ⟩
  obtain ⟨ρ, _, eρ⟩ := exists_state (hσ k)
  have mL := logpart_meas (ρ := ρ) (n := n k) mF
  rw [eρ] at mL
  rw [← hlaw k, integral_map (hm k) (((mL.div_const _).sub_const _).abs.aestronglyMeasurable)]
end Projection.Gibbs
#print axioms Projection.Gibbs.pressure_near
#print axioms Projection.Gibbs.marked_perceptron
