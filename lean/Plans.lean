import Record
/-! Plans and fitted vectors; plans form a convex set. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {N : ℕ}

/-- The final mark and position of a record. -/
def fin (q : ℕ → Mt r) (z : Rec Θ r N) : Joint Θ r :=
  toLp 2 (z.1, ∑ i ∈ Finset.range N, nz i z + ∑ i ∈ Finset.range (N + 1), act (q i) (ct i z))

/-- The size of the controls of a record. -/
def size (z : Rec Θ r N) : ℝ := ∑ i ∈ Finset.range (N + 1), ‖ct i z‖ ^ 2

/-- The energy of a law of records. -/
def energy (π : Measure (Rec Θ r N)) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (size z) ∂π

theorem fin_cont (q : ℕ → Mt r) : Continuous (fin q : Rec Θ r N → Joint Θ r) := by
  have h1 : Continuous fun z : Rec Θ r N => ∑ i ∈ Finset.range N, nz i z := continuous_finsetSum _ fun i _ => nz_cont i
  have h2 : Continuous fun z : Rec Θ r N => ∑ i ∈ Finset.range (N + 1), act (q i) (ct i z) :=
    continuous_finsetSum _ fun i _ => (act (q i)).continuous.comp (ct_cont i)
  exact (WithLp.prod_continuous_toLp 2 Θ (Ev r)).comp (continuous_fst.prodMk (h1.add h2))

theorem size_cont : Continuous (size : Rec Θ r N → ℝ) :=
  continuous_finsetSum _ fun i _ => ((ct_cont i).norm.pow 2)

theorem size_nonneg (z : Rec Θ r N) : 0 ≤ size z := Finset.sum_nonneg fun _ _ => by positivity

section System
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : System S ρ μ)

theorem System.fin_build {n : ℕ} (hn : 0 < n) (q : ℕ → Mt r) (w : ℕ → Ω → Ev r) (ω : Ω) :
    fin q (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w ω) = toLp 2 (Y.mark ω, Y.B S.m ω + mix q (S.m * n) w ω) := by
  have h1 : ∑ i ∈ Finset.range (S.m * n), nz i (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w ω) = Y.B S.m ω := by
    rw [← Y.sum_dB hn ω]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [nz, dif_pos hi']; exact if_pos hi'
  have h2 : ∑ i ∈ Finset.range (S.m * n + 1), act (q i) (ct i (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w ω)) = mix q (S.m * n) w ω := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have : ct i (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w ω) = w i ω := by rw [ct, dif_pos hi']; exact if_pos hi'
    rw [this]
  rw [fin, h1, h2]; rfl

theorem System.size_build {n : ℕ} (w : ℕ → Ω → Ev r) (ω : Ω) :
    size (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w ω) = ∑ i ∈ Finset.range (S.m * n + 1), ‖w i ω‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have : ct i (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w ω) = w i ω := by rw [ct, dif_pos hi']; exact if_pos hi'
  rw [this]

theorem sum_sq_int {M : ℕ} {w : ℕ → Ω → Ev r} (hL : ∀ k ≤ M, MemLp (w k) 2 μ) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range (M + 1), ‖w i ω‖ ^ 2) ∂μ = ENNReal.ofReal (∑ i ∈ Finset.range (M + 1), ∫ ω, ‖w i ω‖ ^ 2 ∂μ) := by
  have hi (i) (hi : i ∈ Finset.range (M + 1)) : Integrable (fun ω => ‖w i ω‖ ^ 2) μ :=
    (hL i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ hi, ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ hi)]
  exact Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => by positivity

/-- **A plan gives a vector with the same final law, which costs at most the energy.** -/
theorem System.realize {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) {π : Measure (Rec Θ r (S.m * n))} (hπ : Plan (S.fb n) ρ π) (he : energy π ≠ ⊤) :
    ∃ D : Ω → Ev r, Y.Fits u (π.map (fin q)) D ∧ ENNReal.ofReal (u ^ 2 * Y.cost D) ≤ energy π := by
  obtain ⟨w, hw, hl⟩ := Y.simulate hn hπ
  have hbm : Measurable (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w) :=
    (Y.build_meas hn le_rfl le_rfl fun j hj => (hw j (Nat.lt_succ_iff.mp hj)).mono (Y.at_mono n (Nat.lt_succ_iff.mp hj)) le_rfl).mono (Y.at_le n _) le_rfl
  have hw' (k) (hk : k ≤ S.m * n) : Measurable (w k) := (hw k hk).mono (Y.at_le n k) le_rfl
  have h1 : energy π = ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range (S.m * n + 1), ‖w i ω‖ ^ 2) ∂μ := by
    have h2 : energy (μ.map (Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w)) = energy π := by rw [hl]
    rw [← h2, energy, lintegral_map (size_cont.measurable.ennreal_ofReal) hbm]
    simp_rw [Y.size_build]
  have hL (k) (hk : k ≤ S.m * n) : MemLp (w k) 2 μ := by
    refine ⟨(hw' k hk).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lt_top_iff_ne_top.mpr (h1 ▸ he))
    have h3 : ‖w k ω‖ₑ ^ (ENNReal.toReal 2) = ENNReal.ofReal (‖w k ω‖ ^ 2) := by
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h3]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i => ‖w i ω‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)))
  obtain ⟨d1, d2, d3⟩ := Y.mix_cost hu hn hq hqq hw hL
  refine ⟨u⁻¹ • mix q (S.m * n) w, ⟨d1, d2, ?_⟩, ?_⟩
  · have e : (fun ω => (toLp 2 (Y.mark ω, Y.B S.m ω + u • (u⁻¹ • mix q (S.m * n) w) ω) : Joint Θ r)) =
        fin q ∘ Y.build (S.m * n) n (S.m * n) (S.m * n + 1) w := by
      funext ω
      rw [Function.comp, Y.fin_build hn, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hu, one_smul]
    rw [e, ← Measure.map_map (fin_cont q).measurable hbm, hl]
  · rw [h1, sum_sq_int hL]; exact ENNReal.ofReal_le_ofReal d3

/-- **A vector gives a plan with the same final law, and its grid cost as energy.** -/
theorem System.record {u : ℝ} {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) {ν : Measure (Joint Θ r)} {D : Ω → Ev r} (hD : Y.Fits u ν D) :
    ∃ π : Measure (Rec Θ r (S.m * n)), Plan (S.fb n) ρ π ∧ π.map (fin q) = ν ∧ energy π = ENNReal.ofReal (u ^ 2 * Y.grid D n) := by
  obtain ⟨hm, hD2, hν⟩ := hD
  set N := S.m * n with hN
  have hX : MemLp (u • D) 2 μ := hD2.const_smul u
  have hXm : AEStronglyMeasurable[Y.at n N] (u • D) μ := by
    have h1 : Measurable[Y.at n N] D := by
      show Measurable[Y.F (((S.m * n : ℕ) : ℝ) / n)] D
      rwa [S.last_date hn]
    exact (h1.const_smul u).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨y, y1, y2, y3, y4⟩ := lift (Y.at_mono n) (Y.at_le n) hX hXm (fun k => (S.wt_psd n k).1) fun k hk => S.tail_unit hn hk
  have hfr : frame μ (fun k => (tail (S.wt n) N k)⁻¹) (Y.at n) N (u • D) = u ^ 2 * Y.grid D n := by
    rw [frame_smul, System.grid]
    congr 1
    exact frame_congr (fun k hk => by rw [S.tail_wt hn hk]; rfl) D
  rw [hfr] at y4
  let w (i : ℕ) (ω : Ω) : Ev r := act (q i) (y i ω)
  have hw (k : ℕ) : Measurable[Y.at n k] (w k) := (act (q k)).continuous.measurable.comp (y1 k).measurable
  have hL (k : ℕ) (_ : k ≤ N) : MemLp (w k) 2 μ := MemLp.act' (y2 k) _
  have hbk {p k : ℕ} (hp : p ≤ k) (hk : k ≤ N) : Measurable[Y.at n k] (Y.build N n p (k + 1) w) :=
    Y.build_meas hn hp hk fun j hj => (hw j).mono (Y.at_mono n (Nat.lt_succ_iff.mp hj)) le_rfl
  have hbm : Measurable (Y.build N n N (N + 1) w) := (hbk le_rfl le_rfl).mono (Y.at_le n _) le_rfl
  have hmark : Measurable Y.mark := Y.mark_meas.mono (Y.F.le 0) le_rfl
  have hcut {k : ℕ} (hk : k ≤ N) (ω : Ω) : cut k (k + 1) (Y.build N n N (N + 1) w ω) = Y.build N n k (k + 1) w ω := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · show (if (i:ℕ) < k then (if (i:ℕ) < N then Y.dB n i ω else 0) else 0) = if (i:ℕ) < k then Y.dB n i ω else 0
      rw [if_pos i.2]
    · show (if (i:ℕ) < k + 1 then (if (i:ℕ) < N + 1 then w i ω else 0) else 0) = if (i:ℕ) < k + 1 then w i ω else 0
      rw [if_pos i.2]
  have hnz {k : ℕ} (hk : k < N) (ω : Ω) : nz k (Y.build N n N (N + 1) w ω) = Y.dB n k ω := by rw [nz, dif_pos hk]; exact if_pos hk
  refine ⟨μ.map (Y.build N n N (N + 1) w), ⟨Measure.isProbabilityMeasure_map hbm.aemeasurable, ?_, fun k hk => ?_⟩, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hbm]; exact Y.mark_law
  · rw [Measure.map_map ((cut_cont k (k + 1)).measurable.prodMk (nz_cont k).measurable) hbm,
      Measure.map_map (cut_cont k (k + 1)).measurable hbm]
    have e1 : (fun z => (cut k (k + 1) z, nz k z)) ∘ Y.build N n N (N + 1) w = fun ω => (Y.build N n k (k + 1) w ω, Y.dB n k ω) := by
      funext ω; exact Prod.ext (hcut hk.le ω) (hnz hk ω)
    have e2 : cut k (k + 1) ∘ Y.build N n N (N + 1) w = Y.build N n k (k + 1) w := funext (hcut hk.le)
    rw [e1, e2, ← Y.dB_law hn hk]
    exact law_prod (Y.at_le n k) (hbk le_rfl hk.le) ((Y.dB_meas hn hk).mono (Y.at_le n _) le_rfl) (Y.dB_indep hn hk)
  · rw [Measure.map_map (fin_cont q).measurable hbm, ← hν]
    refine Measure.map_congr ?_
    filter_upwards [y3] with ω hω
    rw [Function.comp, Y.fin_build hn]
    have : mix q N w ω = u • D ω := by
      rw [← Pi.smul_apply, ← hω]
      refine Finset.sum_congr rfl fun i hi => ?_
      show act (q i) (act (q i) (y i ω)) = _
      rw [← act_mul, hqq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [this]
  · rw [energy, lintegral_map (size_cont.measurable.ennreal_ofReal) hbm]
    have e (ω : Ω) : size (Y.build N n N (N + 1) w ω) = ∑ i ∈ Finset.range (N + 1), ‖w i ω‖ ^ 2 := Y.size_build w ω
    simp_rw [e]
    rw [sum_sq_int hL, ← y4]
    congr 1
    refine Finset.sum_congr rfl fun i hi => integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show ‖act (q i) (y i ω)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, act_symm (hq i), ← act_mul, hqq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
end System

/-- **Plans form a convex set.** -/
theorem Plan.mix {b : ℕ → Mt r} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {π₁ π₂ : Measure (Rec Θ r N)} (h₁ : Plan b ρ π₁) (h₂ : Plan b ρ π₂)
    {s t : ℝ≥0∞} (hst : s + t = 1) : Plan b ρ (s • π₁ + t • π₂) := by
  have := h₁.prob
  have := h₂.prob
  refine ⟨⟨by simp [hst]⟩, ?_, fun k hk => ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, h₁.mark, h₂.mark, ← add_smul, hst, one_smul]
  · have hc := (cut_cont (Θ := Θ) (r := r) (N := N) k (k + 1)).measurable
    have hs : s ≠ ⊤ := fun h => by simp [h] at hst
    have ht : t ≠ ⊤ := fun h => by simp [h] at hst
    have : IsProbabilityMeasure (π₁.map (cut k (k + 1))) := Measure.isProbabilityMeasure_map hc.aemeasurable
    have : IsProbabilityMeasure (π₂.map (cut k (k + 1))) := Measure.isProbabilityMeasure_map hc.aemeasurable
    rw [Measure.map_add _ _ (hc.prodMk (nz_cont k).measurable), Measure.map_add _ _ hc, Measure.map_smul, Measure.map_smul, Measure.map_smul,
      Measure.map_smul, h₁.fresh k hk, h₂.fresh k hk]
    have : IsFiniteMeasure (s • π₁.map (cut k (k + 1))) := Measure.smul_finite _ hs
    have : IsFiniteMeasure (t • π₂.map (cut k (k + 1))) := Measure.smul_finite _ ht
    rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]

theorem energy_mix (π₁ π₂ : Measure (Rec Θ r N)) (s t : ℝ≥0∞) : energy (s • π₁ + t • π₂) = s * energy π₁ + t * energy π₂ := by
  simp [energy, lintegral_add_measure, lintegral_smul_measure]
end Projection.Law
#print axioms Projection.Law.System.realize
#print axioms Projection.Law.System.record
#print axioms Projection.Law.Plan.mix
