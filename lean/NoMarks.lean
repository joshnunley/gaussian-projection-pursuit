import MarkedFormula
/-! **Rows without marks.** All marks are zero. The number of fitted scores may be zero, and the
Gaussian matrices of different sizes may depend on each other in any way. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {n d : ℕ → ℕ} [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]

/-- With no fitted score a path has cost zero. -/
theorem Path.A_zero (p : Path 0) : p.A = 0 := by
  simp [Path.A, Matrix.trace]

theorem formula_zero (α : ℝ) (H : Joint ℝ 0 → ℝ) : formula α (Measure.dirac 0) H = α * H 0 := by
  have v (p : Path 0) : value p.steps (Measure.dirac (0:ℝ)) H = H 0 := by
    have e (l : Steps 0) (hl : Good l) (f : Ev 0 → ℝ) (x : Ev 0) : chain l f x = f 0 := by
      induction l generalizing x with
      | nil => rw [chain, Subsingleton.elim x 0]
      | cons s l ih =>
        have := (hl s List.mem_cons_self).2
        rw [chain]
        simp only [ih fun t ht => hl t (List.mem_cons_of_mem _ ht)]
        exact lm_const _ _
    rw [value, integral_dirac, e _ p.steps_good]
    exact congrArg H (by rfl)
  have : Nonempty (Path 0) := ⟨Path.trivial 0⟩
  rw [formula]
  simp only [Path.A_zero, v, zero_add, ciInf_const]

/-- **The pressure formula for rows without marks**, for any number of fitted scores. -/
theorem formula_plain {α : ℝ} (hα : 0 < α) (hn : ∀ k, k ≤ n k) (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α))
    (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)) [∀ k, IsProbabilityMeasure (σ k)] (hσ : ∀ k, Rotation.Invariant (σ k))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ} (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k))
    {L B : ℝ} {H : Joint ℝ r → ℝ} (hH : BL L B H) :
    ∀ᵐ ω ∂μ, Tendsto (logZ σ H (fun _ _ => (0:ℝ)) fun k => X k ω) atTop (𝓝 (formula α (Measure.dirac 0) H)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine Eventually.of_forall fun ω => ?_
    rw [formula_zero]
    refine (hd.mul_const (H 0)).congr fun k => ?_
    have e (U : Matrix (Fin (d k)) (Fin 0) ℝ) (i : Fin (n k)) : sample (fun _ => (0:ℝ)) U (X k ω) i = (0 : Joint ℝ 0) := by
      rw [sample]
      exact congrArg (toLp 2) (Prod.ext rfl (Subsingleton.elim _ _))
    simp only [logZ, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, one_smul, Real.log_exp]
    ring
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    refine formula_sure (ρ := Measure.dirac (0:ℝ)) (θ := fun k _ _ => 0) one_pos (Eventually.of_forall fun k => by rw [one_mul]; exact_mod_cast hn k) hα hd hσ
      (fun k => aemeasurable_const.prodMk (hX k)) (fun k => ?_) hH
    have a : (Measure.pi fun _ : Fin (n k) => Measure.dirac (0:ℝ)) = Measure.dirac fun _ => 0 := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      simp only [Measure.dirac_apply' _ (hs _)]
      by_cases h : ∀ i, (0:ℝ) ∈ s i
      · rw [indicator_of_mem (mem_univ_pi.mpr h), Finset.prod_congr rfl fun i _ => indicator_of_mem (h i) _]
        simp
      · rw [indicator_of_notMem fun a => h (mem_univ_pi.mp a)]
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    have m : Measurable fun x : Fin (n k) → Fin (d k) → ℝ => ((fun _ => (0:ℝ) : Fin (n k) → ℝ), x) := measurable_const.prodMk measurable_id
    rw [a, Measure.dirac_prod, ← hlaw k]
    exact (AEMeasurable.map_map_of_aemeasurable m.aemeasurable (hX k)).symm
end Projection.Law
#print axioms Projection.Law.formula_zero
#print axioms Projection.Law.formula_plain
