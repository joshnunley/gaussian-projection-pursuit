import BestRisk
import Labels
/-! **Labels of any law, coded by the arc tangent.** The coded label is bounded. A weak limit of coded
laws decodes to a weak limit of the original laws, because the code is an embedding. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs

/-- Weak convergence of the images under an embedding gives weak convergence. -/
theorem weak_reflect {S T : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [HasOuterApproxClosed S] [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [HasOuterApproxClosed T]
    {e : S → T} (he : Topology.IsInducing e) {μ : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (h : Tendsto (fun j => (μ j).map he.continuous.measurable.aemeasurable) atTop (𝓝 (ν.map he.continuous.measurable.aemeasurable))) : Tendsto μ atTop (𝓝 ν) := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hG => ?_
  obtain ⟨V, hV, rfl⟩ := he.isOpen_iff.mp hG
  have a := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV
  have e (μ : ProbabilityMeasure S) : (μ.map he.continuous.measurable.aemeasurable : Measure T) V = (μ : Measure S) (e ⁻¹' V) :=
    Measure.map_apply he.continuous.measurable hV.measurableSet
  simp only [e] at a
  exact a

theorem arctan_inducing : Topology.IsInducing Real.arctan :=
  (Real.arctan_strictMono.isEmbedding_of_ordConnected (by rw [Real.range_arctan]; exact ordConnected_Ioo)).isInducing

variable {k r : ℕ}

/-- The coded label with the score. -/
def code (x : Joint ℝ r) : Joint ℝ r := toLp 2 (Real.arctan x.fst, x.snd)

theorem code_inducing : Topology.IsInducing (code : Joint ℝ r → Joint ℝ r) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ev r)).toHomeomorph
  have a : Topology.IsInducing (Prod.map Real.arctan id : ℝ × Ev r → ℝ × Ev r) := arctan_inducing.prodMap Topology.IsInducing.id
  exact e.symm.isInducing.comp (a.comp e.isInducing)

theorem code_cont : Continuous (code : Joint ℝ r → Joint ℝ r) := code_inducing.continuous

/-- The law of the coded label and the score. -/
def codeLaw (ν : ProbabilityMeasure (Joint ℝ r)) : ProbabilityMeasure (Joint ℝ r) := ν.map code_cont.measurable.aemeasurable

theorem code_reflect {μ : ℕ → ProbabilityMeasure (Joint ℝ r)} {ν : ProbabilityMeasure (Joint ℝ r)} (h : Tendsto (fun j => codeLaw (μ j)) atTop (𝓝 (codeLaw ν))) : Tendsto μ atTop (𝓝 ν) :=
  weak_reflect code_inducing h

theorem code_tendsto {μ : ℕ → ProbabilityMeasure (Joint ℝ r)} {ν : ProbabilityMeasure (Joint ℝ r)} (h : Tendsto μ atTop (𝓝 ν)) : Tendsto (fun j => codeLaw (μ j)) atTop (𝓝 (codeLaw ν)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h code_cont

theorem codeLaw_inj {μ ν : ProbabilityMeasure (Joint ℝ r)} (h : codeLaw μ = codeLaw ν) : μ = ν := by
  have a : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := code_reflect (by rw [h]; exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds a

theorem codeLaw_law {n : ℕ} [NeZero n] (w : Fin n → Joint ℝ r) : codeLaw (law w) = law fun i => code (w i) := by
  refine Subtype.ext ?_
  change (emp w).map code = emp fun i => code (w i)
  have m : Measurable (code : Joint ℝ r → Joint ℝ r) := code_cont.measurable
  rw [emp, emp, Measure.map_smul]
  congr 1
  rw [← Measure.mapₗ_apply_of_measurable m, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Measure.mapₗ_apply_of_measurable m, Measure.map_dirac' m]

/-- The coded mark with the score. -/
def lock (x : Joint (Mark k ℝ) r) : Joint (Mark k ℝ) r := toLp 2 (toLp 2 (x.fst.fst, Real.arctan x.fst.snd), x.snd)

theorem lock_cont : Continuous (lock : Joint (Mark k ℝ) r → Joint (Mark k ℝ) r) := by
  have a : Continuous fun x : Joint (Mark k ℝ) r => x.fst.fst := by fun_prop
  have b : Continuous fun x : Joint (Mark k ℝ) r => x.fst.snd := by fun_prop
  have c : Continuous fun x : Joint (Mark k ℝ) r => x.snd := by fun_prop
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (((WithLp.prod_continuous_toLp 2 _ _).comp (a.prodMk (Real.continuous_arctan.comp b))).prodMk c)

/-- The law of the coded mark and the score. -/
def lockLaw (ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)) : ProbabilityMeasure (Joint (Mark k ℝ) r) := ξ.map lock_cont.measurable.aemeasurable

/-- The original mark. -/
def unlock (y : Mark k ℝ) : Mark k ℝ := toLp 2 (y.fst, Real.tan y.snd)

theorem tan_meas : Measurable Real.tan := by
  have e : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [e]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

theorem unlock_meas : Measurable (unlock : Mark k ℝ → Mark k ℝ) := by
  have a : Continuous fun y : Mark k ℝ => y.fst := by fun_prop
  have b : Continuous fun y : Mark k ℝ => y.snd := by fun_prop
  exact (WithLp.measurable_toLp 2 _).comp (a.measurable.prodMk (tan_meas.comp b.measurable))

theorem fst_meas : Measurable fun x : Joint (Mark k ℝ) r => x.fst := by
  have a : Continuous fun x : Joint (Mark k ℝ) r => x.fst := by fun_prop
  exact a.measurable

/-- At every overlap the code of the label is the code of the mark. -/
theorem merge_lock (R : Matrix (Fin k) (Fin r) ℝ) (ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)) : merge R (lockLaw ξ) = codeLaw (merge R ξ) := by
  refine Subtype.ext ?_
  change ((ξ : Measure (Joint (Mark k ℝ) r)).map lock).map (blend R) = ((ξ : Measure (Joint (Mark k ℝ) r)).map (blend R)).map code
  rw [Measure.map_map (blend_cont R).measurable lock_cont.measurable, Measure.map_map code_cont.measurable (blend_cont R).measurable]
  rfl

variable {ρ : Measure (Mark k ℝ)} [IsProbabilityMeasure ρ]

/-- A feasible law has the right mark. -/
theorem feasible_mark {Z : Systems r ρ} {u : ℝ} {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ ∈ Feasible Z u) : (ξ : Measure (Joint (Mark k ℝ) r)).map (fun x => x.fst) = ρ := by
  let S : Sched r := (Path.trivial r).sched one_pos
  have a := (hξ S).trans_lt ENNReal.ofReal_lt_top
  simp only [System.least, iInf_lt_iff] at a
  obtain ⟨D, ⟨h1, _, h3⟩, _⟩ := a
  have mB : Measurable ((Z.sys S).B S.m) := ((Z.sys S).adapted _ (Nat.cast_nonneg _) le_rfl).mono ((Z.sys S).F.le _) le_rfl
  have mD : Measurable D := h1.mono ((Z.sys S).F.le _) le_rfl
  have mm : Measurable (Z.sys S).mark := (Z.sys S).mark_meas.mono ((Z.sys S).F.le _) le_rfl
  have m : Measurable fun ω => (toLp 2 ((Z.sys S).mark ω, (Z.sys S).B S.m ω + u • D ω) : Joint (Mark k ℝ) r) := (WithLp.measurable_toLp 2 _).comp (mm.prodMk (mB.add (mD.const_smul u)))
  rw [← h3, Measure.map_map fst_meas m]
  exact (Z.sys S).mark_law

/-! Coded laws of a model with labels `φ`. -/
variable {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → ℝ}

/-- The coded labels. -/
def coded (φ : (Fin k → ℝ) → E → ℝ) (g : Fin k → ℝ) (e : E) : ℝ := Real.arctan (φ g e)

theorem coded_meas (hφ : Measurable (Function.uncurry φ)) : Measurable (Function.uncurry (coded φ)) := Real.continuous_arctan.measurable.comp hφ

theorem coded_moment (hφ : Measurable (Function.uncurry φ)) : Integrable (fun p : E × (Fin k → ℝ) => ‖coded φ p.2 p.1‖ ^ 4) (η.prod (gauss (Fin k))) := by
  refine Integrable.of_bound (((coded_meas hφ).comp measurable_swap).norm.pow_const 4).aestronglyMeasurable ((Real.pi / 2) ^ 4) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
  rw [Real.norm_eq_abs, coded]
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

/-- **The laws of hidden scores, label and residual score that pass the tests of Theorem 7** when the
label `Y` is represented by `arctan Y`. No moment of the label is needed. -/
def Coded {η : Measure E} {φ : (Fin k → ℝ) → E → ℝ} (Z : Systems r (markLaw η (coded φ))) (u : ℝ) : Set (ProbabilityMeasure (Joint (Mark k ℝ) r)) := {ξ | lockLaw ξ ∈ Feasible Z u}

variable {Z : Systems r (markLaw η (coded φ))} {u : ℝ}

theorem unlock_tag (p : E × (Fin k → ℝ)) : unlock (tag (coded φ) p) = tag φ p := by
  change (toLp 2 (toLp 2 p.2, Real.tan (Real.arctan (φ p.2 p.1))) : Mark k ℝ) = _
  rw [Real.tan_arctan]
  rfl

/-- The mark has its own law. -/
theorem coded_mark (hφ : Measurable (Function.uncurry φ)) {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ ∈ Coded Z u) : (ξ : Measure (Joint (Mark k ℝ) r)).map (fun x => x.fst) = markLaw η φ := by
  have pρ := markLaw_prob (η := η) (coded_meas hφ)
  have m1 := lock_cont (k := k) (r := r) |>.measurable
  have s1 : ((ξ : Measure (Joint (Mark k ℝ) r)).map lock).map (fun x => x.fst) = markLaw η (coded φ) := feasible_mark (Z := Z) (u := u) hξ
  have s2 : (ξ : Measure (Joint (Mark k ℝ) r)).map (fun x => unlock (lock x).fst) = (markLaw η (coded φ)).map unlock := by
    rw [← s1, Measure.map_map fst_meas m1, Measure.map_map unlock_meas (fst_meas.comp m1)]
    rfl
  have s3 : (markLaw η (coded φ)).map unlock = markLaw η φ := by
    rw [markLaw, markLaw, Measure.map_map unlock_meas (tag_meas (coded_meas hφ))]
    exact congrArg (fun f => (η.prod (gauss (Fin k))).map f) (funext unlock_tag)
  rw [s3] at s2
  rw [← s2]
  refine congrArg (fun f => (ξ : Measure (Joint (Mark k ℝ) r)).map f) (funext fun x => ?_)
  change x.fst = (toLp 2 (x.fst.fst, Real.tan (Real.arctan x.fst.snd)) : Mark k ℝ)
  rw [Real.tan_arctan]
  rfl

/-- Every feasible law of coded marks is the code of a law. -/
theorem exists_lock (hφ : Measurable (Function.uncurry φ)) {ξ' : ProbabilityMeasure (Joint (Mark k ℝ) r)} (hξ : ξ' ∈ Feasible Z u) : ∃ ξ ∈ Coded Z u, lockLaw ξ = ξ' := by
  have pρ := markLaw_prob (η := η) (coded_meas hφ)
  let o (x : Joint (Mark k ℝ) r) : Joint (Mark k ℝ) r := toLp 2 (unlock x.fst, x.snd)
  have mo : Measurable o := by
    have c : Continuous fun x : Joint (Mark k ℝ) r => x.snd := by fun_prop
    exact (WithLp.measurable_toLp 2 _).comp ((unlock_meas.comp fst_meas).prodMk c.measurable)
  have mark := feasible_mark hξ
  let I : Set (Mark k ℝ) := {y | y.snd ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)}
  have mI : MeasurableSet I := by
    have b : Continuous fun y : Mark k ℝ => y.snd := by fun_prop
    exact b.measurable measurableSet_Ioo
  have full : ∀ᵐ x ∂(ξ' : Measure (Joint (Mark k ℝ) r)), x.fst ∈ I := by
    have a : ∀ᵐ y ∂(markLaw η (coded φ)), y ∈ I := by
      refine (ae_map_iff (tag_meas (coded_meas hφ)).aemeasurable mI).mpr ?_
      exact Eventually.of_forall fun p => ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    rw [← mark] at a
    exact ae_of_ae_map fst_meas.aemeasurable a
  let ξ : ProbabilityMeasure (Joint (Mark k ℝ) r) := ξ'.map mo.aemeasurable
  have e : lockLaw ξ = ξ' := by
    refine Subtype.ext ?_
    change ((ξ' : Measure (Joint (Mark k ℝ) r)).map o).map lock = ξ'
    rw [Measure.map_map lock_cont.measurable mo]
    refine (Measure.map_congr (full.mono fun x hx => ?_)).trans Measure.map_id
    change (toLp 2 (toLp 2 (x.fst.fst, Real.arctan (Real.tan x.fst.snd)), x.snd) : Joint (Mark k ℝ) r) = x
    rw [Real.arctan_tan hx.1 hx.2]
    rfl
  refine ⟨ξ, ?_, e⟩
  change lockLaw ξ ∈ Feasible Z u
  rwa [e]

/-- **Coded laws are sequentially compact at convergent overlaps.** -/
theorem coded_reflect {R' : ℕ → Matrix (Fin k) (Fin r) ℝ} {R : Matrix (Fin k) (Fin r) ℝ} {ξ' : ℕ → ProbabilityMeasure (Joint (Mark k ℝ) r)} {ξ : ProbabilityMeasure (Joint (Mark k ℝ) r)}
    (hR' : ∀ j, R' j ∈ overlaps k r) (hR : R ∈ overlaps k r) (lim : Tendsto R' atTop (𝓝 R)) (h : Tendsto (fun j => lockLaw (ξ' j)) atTop (𝓝 (lockLaw ξ))) :
    Tendsto (fun j => merge (R' j) (ξ' j)) atTop (𝓝 (merge R ξ)) := by
  refine code_reflect ?_
  simp_rw [← merge_lock]
  exact merge_weak hR' hR lim h
end Projection.Teacher
#print axioms Projection.Teacher.weak_reflect
#print axioms Projection.Teacher.feasible_mark
#print axioms Projection.Teacher.coded_mark
#print axioms Projection.Teacher.exists_lock
#print axioms Projection.Teacher.coded_reflect
