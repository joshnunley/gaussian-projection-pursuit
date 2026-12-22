import BestRisk
/-! **The score on a fresh observation** depends on the frame only through its overlap, and it is
continuous in the overlap. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs

/-- The scores of a frame at a Gaussian row are standard Gaussian. -/
theorem frame_gauss {m r : ℕ} (h : r ≤ m) {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : MeasurePreserving (fun x : Fin m → ℝ => Qᵀ *ᵥ x) (gauss (Fin m)) (gauss (Fin r)) := by
  obtain ⟨P, _, _, hs⟩ := exists_complement (Nat.add_sub_cancel' h) hQ
  exact measurePreserving_fst.comp (row_split (Nat.add_sub_cancel' h) hs)

/-- Every moment of a standard Gaussian vector is finite. -/
theorem gauss_moment (k p : ℕ) : Integrable (fun g : Fin k → ℝ => ‖(toLp 2 g : EuclideanSpace ℝ (Fin k))‖ ^ p) (gauss (Fin k)) := by
  have m : Measurable (toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) := WithLp.measurable_toLp 2 _
  have cn : Continuous fun x : EuclideanSpace ℝ (Fin k) => ‖x‖ ^ p := continuous_norm.pow p
  have a : Integrable (fun x : EuclideanSpace ℝ (Fin k) => ‖x‖ ^ p) (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin k))) p (ENNReal.natCast_ne_top p)).integrable_norm_pow'
  rw [← map_pi_eq_stdGaussian, integrable_map_measure cn.aestronglyMeasurable m.aemeasurable] at a
  exact a

variable {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Marks with an independent standard Gaussian score. -/
def pairing (p : Mark k Y × (Fin r → ℝ)) : Joint (Mark k Y) r := toLp 2 (p.1, toLp 2 p.2)

theorem pairing_meas : Measurable (pairing : Mark k Y × (Fin r → ℝ) → Joint (Mark k Y) r) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_fst.prodMk ((WithLp.measurable_toLp 2 _).comp measurable_snd))

/-- The law of the marks with an independent standard Gaussian score. -/
def fresh (r : ℕ) (ρ : Measure (Mark k Y)) [IsProbabilityMeasure ρ] : ProbabilityMeasure (Joint (Mark k Y) r) :=
  ⟨(ρ.prod (gauss (Fin r))).map pairing, Measure.isProbabilityMeasure_map pairing_meas.aemeasurable⟩

theorem fresh_square {ρ : Measure (Mark k Y)} [IsProbabilityMeasure ρ] (h2 : Integrable (fun y => ‖y‖ ^ 2) ρ) : Integrable (fun y => ‖y‖ ^ 2) (fresh r ρ : Measure (Joint (Mark k Y) r)) := by
  have cn : Continuous fun y : Joint (Mark k Y) r => ‖y‖ ^ 2 := continuous_norm.pow 2
  change Integrable _ ((ρ.prod (gauss (Fin r))).map pairing)
  rw [integrable_map_measure cn.aestronglyMeasurable pairing_meas.aemeasurable]
  refine ((h2.comp_fst (gauss (Fin r))).add ((gauss_moment r 2).comp_snd ρ)).congr (Eventually.of_forall fun p => ?_)
  exact (WithLp.prod_norm_sq_eq_of_L2 (pairing p)).symm

variable {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → Y}

/-- The label and the scores of a frame at a new row. -/
def newRow {d : ℕ} (φ : (Fin k → ℝ) → E → Y) (W₀ : Matrix (Fin d) (Fin k) ℝ) (W : Matrix (Fin d) (Fin r) ℝ) (z : E × (Fin d → ℝ)) : Joint Y r :=
  toLp 2 (φ (W₀ᵀ *ᵥ z.2) z.1, toLp 2 (Wᵀ *ᵥ z.2))

/-- **The law of the label and the scores at a new row.** -/
theorem newRow_law {d m : ℕ} (hd : k + m = d) (hr : r ≤ m) (hφ : Measurable (Function.uncurry φ)) [IsProbabilityMeasure (markLaw η φ)] {W₀ : Matrix (Fin d) (Fin k) ℝ} (h₀ : W₀ᵀ * W₀ = 1)
    {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) : (η.prod (gauss (Fin d))).map (newRow φ W₀ W) = (merge (W₀ᵀ * W) (fresh r (markLaw η φ)) : Measure (Joint Y r)) := by
  obtain ⟨P, _, _, hs⟩ := exists_complement hd h₀
  obtain ⟨_, Q, hQ, hJ⟩ := exists_join hr hs hW
  have a := row_law (η := η) (φ := φ) hd hs hφ
  have b := (MeasurePreserving.id (markLaw η φ)).prod (frame_gauss hr hQ)
  have c := b.comp a
  have e : newRow φ W₀ W = blend (W₀ᵀ * W) ∘ pairing ∘ ((Prod.map id fun x : Fin m → ℝ => Qᵀ *ᵥ x) ∘ fun z : E × (Fin d → ℝ) => (tag φ (z.1, W₀ᵀ *ᵥ z.2), Pᵀ *ᵥ z.2)) := by
    funext z
    have q := join_score (W₀ := W₀) (P := P) (W₀ᵀ * W) Q z.2
    rw [hJ] at q
    change (toLp 2 (φ (W₀ᵀ *ᵥ z.2) z.1, toLp 2 (Wᵀ *ᵥ z.2)) : Joint Y r) = _
    rw [q]
    rfl
  have mb : Measurable (blend (W₀ᵀ * W) : Joint (Mark k Y) r → Joint Y r) := (blend_cont _).measurable
  rw [e, ← Measure.map_map mb (pairing_meas.comp c.measurable), ← Measure.map_map pairing_meas c.measurable, c.map_eq]
  rfl

/-- **The fresh score at convergent overlaps.** -/
theorem fresh_limit {ρ : Measure (Mark k Y)} [IsProbabilityMeasure ρ] (h2 : Integrable (fun y => ‖y‖ ^ 2) ρ) {h : Joint Y r → ℝ} (ch : Continuous h) {c : ℝ} (hh : ∀ x, |h x| ≤ c * (1 + ‖x‖ ^ 2))
    {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) {R : Matrix (Fin k) (Fin r) ℝ} (lim : Tendsto R' atTop (𝓝 R)) :
    Tendsto (fun j => ∫ x, h x ∂(merge (R' j) (fresh r ρ) : Measure (Joint Y r))) atTop (𝓝 (∫ x, h x ∂(merge R (fresh r ρ) : Measure (Joint Y r)))) := by
  have hR := overlaps_closed.mem_of_tendsto lim (Eventually.of_forall hR')
  have i := fresh_square (r := r) h2
  have w1 := merge_weak hR' hR lim (tendsto_const_nhds (x := fresh r ρ))
  have w2 := merge_square hR' hR lim (tendsto_const_nhds (x := fresh r ρ)) tendsto_const_nhds (fun _ => i) i
  exact quad_average w1 w2 (fun j => merge_integrable _ i) (merge_integrable _ i) ch hh

theorem newRow_meas {d : ℕ} (hφ : Measurable (Function.uncurry φ)) (W₀ : Matrix (Fin d) (Fin k) ℝ) (W : Matrix (Fin d) (Fin r) ℝ) : Measurable (newRow φ W₀ W) := by
  have a : Measurable fun z : E × (Fin d → ℝ) => W₀ᵀ *ᵥ z.2 := ((continuous_const.matrix_mulVec continuous_id).measurable : Measurable fun x : Fin d → ℝ => W₀ᵀ *ᵥ x).comp measurable_snd
  have b : Measurable fun z : E × (Fin d → ℝ) => Wᵀ *ᵥ z.2 := ((continuous_const.matrix_mulVec continuous_id).measurable : Measurable fun x : Fin d → ℝ => Wᵀ *ᵥ x).comp measurable_snd
  exact (WithLp.measurable_toLp 2 _).comp ((hφ.comp (a.prodMk measurable_fst)).prodMk ((WithLp.measurable_toLp 2 _).comp b))

/-- The fresh score of a frame, as an average over its overlap law. -/
theorem newRow_average {d m : ℕ} (hd : k + m = d) (hr : r ≤ m) (hφ : Measurable (Function.uncurry φ)) [IsProbabilityMeasure (markLaw η φ)] {W₀ : Matrix (Fin d) (Fin k) ℝ} (h₀ : W₀ᵀ * W₀ = 1)
    {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) {h : Joint Y r → ℝ} (ch : Continuous h) :
    ∫ x, h x ∂(merge (W₀ᵀ * W) (fresh r (markLaw η φ)) : Measure (Joint Y r)) = ∫ z, h (newRow φ W₀ W z) ∂(η.prod (gauss (Fin d))) := by
  rw [← newRow_law hd hr hφ h₀ hW]
  exact integral_map (newRow_meas hφ W₀ W).aemeasurable ch.aestronglyMeasurable

/-- The limit of the fresh scores: `E h(Y, Rᵀ G + (1 - Rᵀ R)^{1/2} Z₀)` with an independent Gaussian `Z₀`. -/
theorem fresh_average (hφ : Measurable (Function.uncurry φ)) [IsProbabilityMeasure (markLaw η φ)] (R : Matrix (Fin k) (Fin r) ℝ) {h : Joint Y r → ℝ} (ch : Continuous h) :
    ∫ x, h x ∂(merge R (fresh r (markLaw η φ)) : Measure (Joint Y r)) =
      ∫ z : (E × (Fin k → ℝ)) × (Fin r → ℝ), h (toLp 2 (φ z.1.2 z.1.1, toLp 2 (Rᵀ *ᵥ z.1.2 + remnant R *ᵥ z.2))) ∂((η.prod (gauss (Fin k))).prod (gauss (Fin r))) := by
  have t : Measurable (tag φ) := tag_meas hφ
  have m : Measurable (Prod.map (tag φ) id : (E × (Fin k → ℝ)) × (Fin r → ℝ) → Mark k Y × (Fin r → ℝ)) := t.prodMap measurable_id
  have a : (fresh r (markLaw η φ) : Measure (Joint (Mark k Y) r)) = ((η.prod (gauss (Fin k))).prod (gauss (Fin r))).map (pairing ∘ Prod.map (tag φ) id) := by
    rw [← Measure.map_map pairing_meas m, ← Measure.map_prod_map _ _ t measurable_id, Measure.map_id]
    rfl
  have ce : Continuous fun x => h (blend R x) := ch.comp (blend_cont R)
  rw [merge_average R _ ch, a, integral_map (pairing_meas.comp m).aemeasurable ce.aestronglyMeasurable]
  rfl

/-- **The conclusions of Theorem 9, part 2**, for one score `h`, a set `H` of laws, labels `y` and
matrices `X`. -/
structure BestScores {n d : ℕ → ℕ} (η : Measure E) (φ : (Fin k → ℝ) → E → Y) (W₀ : ∀ j, Matrix (Fin (d j)) (Fin k) ℝ) (H : Set (ProbabilityMeasure (Joint (Mark k Y) r)))
    (y : ∀ j, Fin (n j) → Y) (X : ∀ j, Fin (n j) → Fin (d j) → ℝ) (h : Joint Y r → ℝ) : Prop where
  /-- `v_h(R)` is the largest value over `H`, and it is attained. -/
  value_max : ∀ R ∈ overlaps k r, IsGreatest ((fun ξ => ∫ x, h x ∂(merge R ξ : Measure (Joint Y r))) '' H) (value H h R)
  /-- `v_h` is continuous. -/
  value_cont : ContinuousOn (value H h) (overlaps k r)
  /-- The best average score over the frames with overlap `R` is attained. -/
  train_max : ∀ j, ∀ R ∈ overlaps k r, IsGreatest (score h (y j) (X j) '' {W | Wᵀ * W = 1 ∧ (W₀ j)ᵀ * W = R}) (train h (y j) (X j) (W₀ j) R)
  /-- Equation (24): it converges to `v_h(R)` uniformly in `R`. -/
  uniform : TendstoUniformlyOn (fun j => train h (y j) (X j) (W₀ j)) (value H h) atTop (overlaps k r)
  /-- The best average score over all frames converges to the maximum of `v_h`, which is attained. -/
  all : Tendsto (fun j => trainAll h (y j) (X j)) atTop (𝓝 (sSup (value H h '' overlaps k r))) ∧ IsGreatest (value H h '' overlaps k r) (sSup (value H h '' overlaps k r))
  /-- Every limit point `R` of the overlaps of asymptotic maximizers maximizes `v_h`, and along the
  subsequence the score at a new observation tends to `E h(Y, Rᵀ G + (1 - Rᵀ R)^{1/2} Z₀)`. -/
  limits : ∀ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) → Tendsto (fun j => trainAll h (y j) (X j) - score h (y j) (X j) (W j)) atTop (𝓝 0) →
    ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ R, Tendsto (fun j => (W₀ (ψ j))ᵀ * W (ψ j)) atTop (𝓝 R) → R ∈ overlaps k r ∧ IsMaxOn (value H h) (overlaps k r) R ∧
      Tendsto (fun j => ∫ z, h (newRow φ (W₀ (ψ j)) (W (ψ j)) z) ∂(η.prod (gauss (Fin (d (ψ j)))))) atTop
        (𝓝 (∫ z : (E × (Fin k → ℝ)) × (Fin r → ℝ), h (toLp 2 (φ z.1.2 z.1.1, toLp 2 (Rᵀ *ᵥ z.1.2 + remnant R *ᵥ z.2))) ∂((η.prod (gauss (Fin k))).prod (gauss (Fin r)))))

variable {n d m : ℕ → ℕ} [∀ j, NeZero (n j)] (s : Setup n d m k r Y) (hs : ∀ j, k + m j = d j) (hφ : Measurable (Function.uncurry φ)) [IsProbabilityMeasure (markLaw η φ)] [Nonempty (Fin r)]
  {Z : Systems r (markLaw η φ)} {u C : ℝ} (hu : u ≠ 0) {θ : ∀ j, Fin (n j) → Mark k Y} {X : ∀ j, Fin (n j) → Fin (d j) → ℝ} (hθ : ∀ j i, (θ j i).fst = toLp 2 ((s.W₀ j)ᵀ *ᵥ X j i))
  (N : Nice Z u C θ fun j => cross (s.P j) (X j)) {h : Joint Y r → ℝ} (ch : Continuous h) {c : ℝ} (low : ∀ x, -(c * (1 + ‖x‖ ^ 2)) ≤ h x) (top : ∀ x, h x ≤ c)
  (m2 : Integrable (fun y => ‖y‖ ^ 2) (markLaw η φ))
include hs hφ hu hθ N ch low top m2

theorem fresh_along {W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1) {ψ : ℕ → ℕ} {R : Matrix (Fin k) (Fin r) ℝ} (lim : Tendsto (fun j => (s.W₀ (ψ j))ᵀ * W (ψ j)) atTop (𝓝 R)) :
    Tendsto (fun j => ∫ z, h (newRow φ (s.W₀ (ψ j)) (W (ψ j)) z) ∂(η.prod (gauss (Fin (d (ψ j)))))) atTop
        (𝓝 (∫ z : (E × (Fin k → ℝ)) × (Fin r → ℝ), h (toLp 2 (φ z.1.2 z.1.1, toLp 2 (Rᵀ *ᵥ z.1.2 + remnant R *ᵥ z.2))) ∂((η.prod (gauss (Fin k))).prod (gauss (Fin r))))) := by
  have o (j) := (exists_join (s.room (ψ j)) (s.sum (ψ j)) (hW (ψ j))).1
  have g := growth low top
  have t := fresh_limit m2 ch g o lim
  rw [fresh_average hφ R ch] at t
  exact t.congr fun j => newRow_average (hs (ψ j)) (s.room (ψ j)) hφ (s.unit (ψ j)) (hW (ψ j)) ch

theorem best_scores : BestScores η φ s.W₀ (Feasible Z u) (fun j => labels (θ j)) X h where
  value_max R hR := value_attained s hu N ch low top R hR
  value_cont := (risk_uniform s hu hθ N ch low top).1
  train_max j R hR := train_attained ch _ _ (overlap_nonempty s j hR)
  uniform := (risk_uniform s hu hθ N ch low top).2
  all := ⟨risk_all s hu hθ N ch low top, (overlaps_compact.image_of_continuousOn (risk_uniform s hu hθ N ch low top).1).isGreatest_sSup (overlaps_nonempty.image _)⟩
  limits W hW near ψ hψ R lim := by
    have b := risk_argmax s hu hθ N ch low top hW near hψ lim
    exact ⟨b.1, b.2, fresh_along s hs hφ hu hθ N ch low top m2 hW lim⟩
end Projection.Teacher
#print axioms Projection.Teacher.newRow_law
#print axioms Projection.Teacher.newRow_average
#print axioms Projection.Teacher.fresh_average
#print axioms Projection.Teacher.fresh_limit
#print axioms Projection.Teacher.best_scores
