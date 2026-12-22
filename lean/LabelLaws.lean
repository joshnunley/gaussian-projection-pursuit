import OverlapLaw
import AllFit
/-! **The possible laws of labels and scores.** On the almost sure event of `AllFit`, applied to the
residual matrix, the weak limits of labels and scores with overlaps tending to `R` are the laws
`merge R ξ` of the feasible `ξ`. Each is attained in quadratic transport along the full sequence, at
any prescribed overlaps tending to `R`. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {k r : ℕ}

theorem overlaps_iff (R : Matrix (Fin k) (Fin r) ℝ) : R ∈ overlaps k r ↔ (1 - Rᵀ * R).PosSemidef := by
  change Rᵀ * R ≤ 1 ↔ _
  rw [← nonneg_iff_posSemidef, sub_nonneg]

theorem overlaps_closed : IsClosed (overlaps k r) := by
  have e : overlaps k r = ⋂ x : Fin r → ℝ, {R : Matrix (Fin k) (Fin r) ℝ | 0 ≤ x ⬝ᵥ ((1 - Rᵀ * R) *ᵥ x)} := by
    ext R
    rw [overlaps_iff, mem_iInter]
    refine ⟨fun h x => by simpa using h.dotProduct_mulVec_nonneg x, fun h => PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => by simpa using h x⟩
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, transpose_transpose, transpose_one]
  rw [e]
  refine isClosed_iInter fun x => isClosed_le continuous_const ?_
  have c : Continuous fun R : Matrix (Fin k) (Fin r) ℝ => 1 - Rᵀ * R := continuous_const.sub (continuous_id.matrix_transpose.matrix_mul continuous_id)
  exact continuous_const.dotProduct (c.matrix_mulVec continuous_const)

theorem overlaps_compact : IsCompact (overlaps k r) := by
  have K : IsCompact (Set.pi univ fun _ : Fin k => Set.pi univ fun _ : Fin r => Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine K.of_isClosed_subset overlaps_closed fun (R : Matrix (Fin k) (Fin r) ℝ) hR i _ j _ => ?_
  have p := (overlaps_iff R).mp hR
  have a := p.diag_nonneg (i := j)
  rw [Matrix.sub_apply, one_apply_eq, mul_apply] at a
  have b : R i j ^ 2 ≤ ∑ l, Rᵀ j l * R l j := by
    have := Finset.single_le_sum (f := fun l => Rᵀ j l * R l j) (fun l _ => mul_self_nonneg (R l j)) (Finset.mem_univ i)
    rw [sq]
    exact this
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith))

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The labels of the marks. -/
def labels {n : ℕ} (θ : Fin n → Mark k Y) (i : Fin n) : Y := (θ i).snd

/-- The scores of a frame through its overlap and its residual frame. -/
theorem label_sample {n d m : ℕ} {W₀ : Matrix (Fin d) (Fin k) ℝ} {P : Matrix (Fin d) (Fin m) ℝ} {θ : Fin n → Mark k Y} {X : Fin n → Fin d → ℝ}
    (hθ : ∀ i, (θ i).fst = toLp 2 (W₀ᵀ *ᵥ X i)) (R : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin m) (Fin r) ℝ) :
    sample (labels θ) (join W₀ P R Q) X = fun i => blend R (sample θ Q (cross P X) i) := by
  funext i
  have e : (join W₀ P R Q)ᵀ *ᵥ X i = Rᵀ *ᵥ (θ i).fst.ofLp + remnant R *ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ X i)) := by rw [join_score, hθ]
  change (toLp 2 ((θ i).snd, toLp 2 ((join W₀ P R Q)ᵀ *ᵥ X i)) : Joint Y r) = _
  rw [e]
  rfl

/-- The hidden frame, a basis of its complement, and marks that contain the hidden scores. -/
structure Setup (n d m : ℕ → ℕ) (k r : ℕ) (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  W₀ : ∀ j, Matrix (Fin (d j)) (Fin k) ℝ
  P : ∀ j, Matrix (Fin (d j)) (Fin (m j)) ℝ
  unit : ∀ j, (W₀ j)ᵀ * W₀ j = 1
  unit' : ∀ j, (P j)ᵀ * P j = 1
  cross : ∀ j, (W₀ j)ᵀ * P j = 0
  sum : ∀ j, W₀ j * (W₀ j)ᵀ + P j * (P j)ᵀ = 1
  room : ∀ j, r ≤ m j

/-- A law at finite transport distance of an empirical law has a second moment. -/
theorem finite_of_transport {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T] {n : ℕ} [NeZero n] {w : Fin n → T}
    {ν : Measure T} [IsProbabilityMeasure ν] (h : W2 (emp w) ν < ENNReal.ofReal 1) : ∫⁻ y, edist y 0 ^ 2 ∂ν ≠ ⊤ := by
  obtain ⟨π, hπ, hc⟩ := exists_coupling one_pos h
  have m : Measurable fun y : T => edist y 0 ^ 2 := (measurable_id.edist measurable_const).pow_const 2
  have a : ∫⁻ y, edist y 0 ^ 2 ∂(emp w) ≠ ⊤ := square_finite (law_integrable w fun y => ‖y‖ ^ 2)
  rw [← hπ.1, lintegral_map m measurable_fst] at a
  rw [← hπ.2, lintegral_map m measurable_snd]
  have b (p : T × T) : edist p.2 0 ^ 2 ≤ 4 * (edist p.1 p.2 ^ 2 + edist p.1 0 ^ 2) := by
    have t : edist p.2 0 ≤ edist p.1 p.2 + edist p.1 0 := by rw [edist_comm p.1 p.2]; exact edist_triangle _ _ _
    have four : (4:ℝ≥0∞) = 2 ^ 2 := by norm_num
    rcases le_total (edist p.1 p.2) (edist p.1 0) with q | q
    · calc edist p.2 0 ^ 2 ≤ (2 * edist p.1 0) ^ 2 := pow_le_pow_left' (t.trans (by rw [two_mul]; gcongr)) 2
        _ = 4 * edist p.1 0 ^ 2 := by rw [mul_pow, four]
        _ ≤ _ := by gcongr; exact le_add_self
    · calc edist p.2 0 ^ 2 ≤ (2 * edist p.1 p.2) ^ 2 := pow_le_pow_left' (t.trans (by rw [two_mul]; gcongr)) 2
        _ = 4 * edist p.1 p.2 ^ 2 := by rw [mul_pow, four]
        _ ≤ _ := by gcongr; exact le_self_add
  refine ne_top_of_le_ne_top ?_ (lintegral_mono b)
  have m1 : Measurable fun p : T × T => edist p.1 p.2 ^ 2 := (measurable_fst.edist measurable_snd).pow_const 2
  have m2 : Measurable fun p : T × T => edist p.1 p.2 ^ 2 + edist p.1 0 ^ 2 := m1.add (m.comp measurable_fst)
  rw [lintegral_const_mul _ m2, lintegral_add_left m1]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨(hc.trans ENNReal.ofReal_lt_top).ne, a⟩)

variable {n d m : ℕ → ℕ} [∀ j, NeZero (n j)] (s : Setup n d m k r Y) {ρ : Measure (Mark k Y)} {Z : Systems r ρ} {u C : ℝ}
  {θ : ∀ j, Fin (n j) → Mark k Y} {X : ∀ j, Fin (n j) → Fin (d j) → ℝ} (hθ : ∀ j i, (θ j i).fst = toLp 2 ((s.W₀ j)ᵀ *ᵥ X j i))
  (N : Nice Z u C θ fun j => cross (s.P j) (X j))
include hθ N

/-- **Limits of frames whose overlaps converge.** Along a further subsequence the residual laws
converge to a feasible law. -/
theorem laws_upper {φ : ℕ → ℕ} (hφ : StrictMono φ) {W : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ} (hW : ∀ j, (W j)ᵀ * W j = 1) {R : Matrix (Fin k) (Fin r) ℝ}
    (lim : Tendsto (fun j => (s.W₀ (φ j))ᵀ * W j) atTop (𝓝 R)) :
    ∃ ξ ∈ Feasible Z u, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => law (sample (labels (θ (φ (ψ j)))) (W (ψ j)) (X (φ (ψ j))))) atTop (𝓝 (merge R ξ)) := by
  have a (j) := exists_join (s.room (φ j)) (s.sum (φ j)) (hW j)
  choose hR Q hQ hJ using a
  have R0 : R ∈ overlaps k r := overlaps_closed.mem_of_tendsto lim (Eventually.of_forall hR)
  have b : ∀ᶠ j in atTop, law (sample (θ (φ j)) (Q j) (cross (s.P (φ j)) (X (φ j)))) ∈ ball (Joint (Mark k Y) r) C :=
    (hφ.tendsto_atTop.eventually N.bound).mono fun j hj => hj (Q j) (hQ j)
  obtain ⟨ξ, ψ, hψ, hl⟩ := ball_subseq b
  refine ⟨ξ, N.limits ξ (φ ∘ ψ) (hφ.comp hψ) (fun j => Q (ψ j)) (fun j => hQ _) hl, ψ, hψ, ?_⟩
  refine (merge_weak (fun j => hR (ψ j)) R0 (lim.comp hψ.tendsto_atTop) hl).congr fun j => ?_
  change merge ((s.W₀ (φ (ψ j)))ᵀ * W (ψ j)) (law (sample (θ (φ (ψ j))) (Q (ψ j)) (cross (s.P (φ (ψ j))) (X (φ (ψ j)))))) = _
  rw [merge_law, ← label_sample (hθ (φ (ψ j))), hJ]

/-- **Every law is attained in quadratic transport**, at any overlaps that converge. -/
theorem laws_lower {ξ : ProbabilityMeasure (Joint (Mark k Y) r)} (hξ : ξ ∈ Feasible Z u) {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} (hR' : ∀ j, R' j ∈ overlaps k r) {R : Matrix (Fin k) (Fin r) ℝ}
    (lim : Tendsto R' atTop (𝓝 R)) :
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R' j) ∧
      Tendsto (fun j => W2 (emp (sample (labels (θ j)) (W j) (X j))) (merge R ξ : Measure (Joint Y r))) atTop (𝓝 0) := by
  have R0 : R ∈ overlaps k r := overlaps_closed.mem_of_tendsto lim (Eventually.of_forall hR')
  obtain ⟨Q, hQ, hl⟩ := N.fits ξ hξ
  have i := ball_integrable (N.inside hξ)
  obtain ⟨w1, w2⟩ := weak_of_transport (square_finite i) hl
  have w2' : Tendsto (fun j => ∫ y, ‖y‖ ^ 2 ∂(law (sample (θ j) (Q j) (cross (s.P j) (X j))) : Measure (Joint (Mark k Y) r))) atTop (𝓝 (∫ y, ‖y‖ ^ 2 ∂(ξ : Measure (Joint (Mark k Y) r)))) :=
    w2.congr fun j => (law_average _ fun y => ‖y‖ ^ 2).symm
  have e (j : ℕ) : merge (R' j) (law (sample (θ j) (Q j) (cross (s.P j) (X j)))) = law (sample (labels (θ j)) (join (s.W₀ j) (s.P j) (R' j) (Q j)) (X j)) := by
    rw [merge_law, ← label_sample (hθ j)]
  refine ⟨fun j => join (s.W₀ j) (s.P j) (R' j) (Q j), fun j => join_unit (s.unit j) (s.unit' j) (s.cross j) (hR' j) (hQ j), fun j => join_overlap (s.unit j) (s.cross j) _ _, ?_⟩
  refine transport_of_weak (square_finite (merge_integrable R i)) ((merge_weak hR' R0 lim w1).congr e) ?_
  refine (merge_square hR' R0 lim w1 w2' (fun j => law_integrable _ _) i).congr fun j => ?_
  rw [e j]
  exact law_average _ fun y => ‖y‖ ^ 2

/-- **Theorem 9, part 1, with overlaps tending to `R`.** -/
theorem laws_overlap {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) (ν : ProbabilityMeasure (Joint Y r)) : List.TFAE [
    ∃ ξ ∈ Feasible Z u, ν = merge R ξ,
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R) ∧
      Tendsto (fun j => W2 (emp (sample (labels (θ j)) (W j) (X j))) (ν : Measure (Joint Y r))) atTop (𝓝 0),
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R) ∧
      Tendsto (fun j => law (sample (labels (θ j)) (W j) (X j))) atTop (𝓝 ν),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => (s.W₀ (φ j))ᵀ * W j) atTop (𝓝 R) ∧
      Tendsto (fun j => law (sample (labels (θ (φ j))) (W j) (X (φ j)))) atTop (𝓝 ν)] := by
  have first : (∃ ξ ∈ Feasible Z u, ν = merge R ξ) → ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ (∀ j, (s.W₀ j)ᵀ * W j = R) ∧
      Tendsto (fun j => W2 (emp (sample (labels (θ j)) (W j) (X j))) (ν : Measure (Joint Y r))) atTop (𝓝 0) := by
    rintro ⟨ξ, hξ, rfl⟩
    exact laws_lower s hθ N hξ (R' := fun _ => R) (fun _ => hR) tendsto_const_nhds
  have last : (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => (s.W₀ (φ j))ᵀ * W j) atTop (𝓝 R) ∧
      Tendsto (fun j => law (sample (labels (θ (φ j))) (W j) (X (φ j)))) atTop (𝓝 ν)) → ∃ ξ ∈ Feasible Z u, ν = merge R ξ := by
    rintro ⟨φ, hφ, W, hW, lim, h⟩
    obtain ⟨ξ, hξ, ψ, hψ, hl⟩ := laws_upper s hθ N hφ hW lim
    exact ⟨ξ, hξ, tendsto_nhds_unique (h.comp hψ.tendsto_atTop) hl⟩
  tfae_have 1 → 2 := first
  tfae_have 3 → 4 := fun ⟨W, hW, he, h⟩ => ⟨id, strictMono_id, W, hW, tendsto_const_nhds.congr fun j => (he j).symm, h⟩
  tfae_have 4 → 1 := last
  tfae_have 2 → 3 := fun ⟨W, hW, he, h⟩ => by
    refine ⟨W, hW, he, ?_⟩
    have fin : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (Joint Y r)) ≠ ⊤ := by
      obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal 1 by simp))).exists
      exact finite_of_transport hj
    exact (weak_of_transport fin h).1
  tfae_finish

/-- **Theorem 9, part 1, for all frames.** -/
theorem laws_all (ν : ProbabilityMeasure (Joint Y r)) : List.TFAE [
    ∃ R ∈ overlaps k r, ∃ ξ ∈ Feasible Z u, ν = merge R ξ,
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => W2 (emp (sample (labels (θ j)) (W j) (X j))) (ν : Measure (Joint Y r))) atTop (𝓝 0),
    ∃ W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧ Tendsto (fun j => law (sample (labels (θ j)) (W j) (X j))) atTop (𝓝 ν),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (W j)ᵀ * W j = 1) ∧
      Tendsto (fun j => law (sample (labels (θ (φ j))) (W j) (X (φ j)))) atTop (𝓝 ν)] := by
  tfae_have 1 → 2 := fun ⟨R, hR, h⟩ => by
    obtain ⟨W, hW, _, hl⟩ := ((laws_overlap s hθ N hR ν).out 0 1).mp h
    exact ⟨W, hW, hl⟩
  tfae_have 2 → 3 := fun ⟨W, hW, h⟩ => by
    obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal 1 by simp))).exists
    exact ⟨W, hW, (weak_of_transport (finite_of_transport hj) h).1⟩
  tfae_have 3 → 4 := fun ⟨W, hW, h⟩ => ⟨id, strictMono_id, W, hW, h⟩
  tfae_have 4 → 1 := fun ⟨φ, hφ, W, hW, h⟩ => by
    obtain ⟨R, hR, χ, hχ, lim⟩ := (overlaps_compact (k := k) (r := r)).tendsto_subseq (x := fun j => (s.W₀ (φ j))ᵀ * W j) fun j => (exists_join (s.room (φ j)) (s.sum (φ j)) (hW j)).1
    obtain ⟨ξ, hξ, ψ, hψ, hl⟩ := laws_upper s hθ N (hφ.comp hχ) (W := fun j => W (χ j)) (fun j => hW _) lim
    exact ⟨R, hR, ξ, hξ, tendsto_nhds_unique (h.comp (hχ.comp hψ).tendsto_atTop) hl⟩
  tfae_finish

/-- A choice of frames that is nearly best for `ν` at each size converges to `ν`. -/
theorem laws_fit {R : Matrix (Fin k) (Fin r) ℝ} (hR : R ∈ overlaps k r) {ξ : ProbabilityMeasure (Joint (Mark k Y) r)} (hξ : ξ ∈ Feasible Z u) {W : ∀ j, Matrix (Fin (d j)) (Fin r) ℝ}
    (h : ∀ j, W2 (emp (sample (labels (θ j)) (W j) (X j))) (merge R ξ : Measure (Joint Y r)) ≤ best (merge R ξ : Measure (Joint Y r)) (labels (θ j)) (X j) + ((j:ℝ≥0∞) + 1)⁻¹) :
    Tendsto (fun j => W2 (emp (sample (labels (θ j)) (W j) (X j))) (merge R ξ : Measure (Joint Y r))) atTop (𝓝 0) := by
  obtain ⟨V, hV, _, hl⟩ := laws_lower s hθ N hξ (R' := fun _ => R) (fun _ => hR) tendsto_const_nhds
  have inv : Tendsto (fun j : ℕ => ((j:ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have t := hl.add inv
  rw [add_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun j => (h j).trans (add_le_add (best_le _ (hV j)) le_rfl)
end Projection.Teacher
#print axioms Projection.Teacher.overlaps_compact
#print axioms Projection.Teacher.laws_upper
#print axioms Projection.Teacher.laws_lower
#print axioms Projection.Teacher.laws_overlap
#print axioms Projection.Teacher.laws_all
#print axioms Projection.Teacher.laws_fit
