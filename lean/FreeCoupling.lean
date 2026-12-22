import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
/-! **From the independent coupling to every coupling.** If an event at each size holds eventually
when the sizes are independent, then the failure probabilities are summable, and the event holds
eventually in every coupling of the sizes. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
variable {A B : ℕ → Type*} [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (B k)] (P : ∀ k, Measure (A k)) (Q : ∀ k, Measure (B k))
  [∀ k, IsProbabilityMeasure (P k)] [∀ k, IsProbabilityMeasure (Q k)]

/-- All sizes and both components are independent. -/
abbrev free : Measure ((∀ k, A k) × (∀ k, B k)) := (Measure.infinitePi P).prod (Measure.infinitePi Q)

theorem free_law (k : ℕ) : MeasurePreserving (fun z : (∀ k, A k) × (∀ k, B k) => (z.1 k, z.2 k)) (free P Q) ((P k).prod (Q k)) :=
  (measurePreserving_eval_infinitePi P k).prod (measurePreserving_eval_infinitePi Q k)

theorem free_indep {S : ∀ k, Set (A k × B k)} (mS : ∀ k, MeasurableSet (S k)) :
    iIndepSet (fun k => {z : (∀ k, A k) × (∀ k, B k) | (z.1 k, z.2 k) ∈ S k}) (free P Q) := by
  have mE (k) : MeasurableSet {z : (∀ k, A k) × (∀ k, B k) | (z.1 k, z.2 k) ∈ S k} := (free_law P Q k).measurable (mS k)
  rw [iIndepSet_iff_meas_biInter mE]
  intro s
  let X : ∀ k, A k → ℝ≥0∞ := fun k a => Q k (Prod.mk a ⁻¹' S k)
  have mX (k) : Measurable (X k) := measurable_measure_prodMk_left (mS k)
  have ind : iIndepFun (fun k (a : ∀ k, A k) => X k (a k)) (Measure.infinitePi P) := iIndepFun_infinitePi mX
  have one (k) : free P Q {z | (z.1 k, z.2 k) ∈ S k} = ∫⁻ a, X k (a k) ∂(Measure.infinitePi P) := by
    have a := (free_law P Q k).measure_preimage (mS k).nullMeasurableSet
    have b := (measurePreserving_eval_infinitePi P k).lintegral_comp (mX k)
    exact a.trans ((Measure.prod_apply (mS k)).trans b.symm)
  rw [Measure.prod_apply (Finset.measurableSet_biInter s fun k _ => mE k), Finset.prod_congr rfl fun k _ => one k,
    ← lintegral_prod_eq_prod_lintegral_of_indepFun s _ ind fun k => (mX k).comp (measurable_pi_apply k)]
  refine lintegral_congr fun a => ?_
  have e : Prod.mk a ⁻¹' (⋂ k ∈ s, {z : (∀ k, A k) × (∀ k, B k) | (z.1 k, z.2 k) ∈ S k}) = Set.pi s fun k => Prod.mk (a k) ⁻¹' S k := by
    ext b
    simp only [mem_preimage, mem_iInter, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
  rw [e, Measure.infinitePi_pi _ fun k _ => measurable_prodMk_left (mS k)]

/-- **Transfer to every coupling.** -/
theorem transfer {S : ∀ k, Set (A k × B k)} (mS : ∀ k, MeasurableSet (S k)) (h : ∀ᵐ z ∂free P Q, ∀ᶠ k in atTop, (z.1 k, z.2 k) ∈ S k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ∀ k, Ω → A k × B k} (hm : ∀ k, AEMeasurable (Z k) μ) (hl : ∀ k, μ.map (Z k) = (P k).prod (Q k)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, Z k ω ∈ S k := by
  have fin : ∑' k, ((P k).prod (Q k)) (S k)ᶜ ≠ ⊤ := fun top => by
    have ind := free_indep P Q fun k => (mS k).compl
    have mE (k) : MeasurableSet {z : (∀ k, A k) × (∀ k, B k) | (z.1 k, z.2 k) ∈ (S k)ᶜ} := (free_law P Q k).measurable (mS k).compl
    have e (k) : free P Q {z | (z.1 k, z.2 k) ∈ (S k)ᶜ} = ((P k).prod (Q k)) (S k)ᶜ := (free_law P Q k).measure_preimage (mS k).compl.nullMeasurableSet
    have one := measure_limsup_eq_one mE ind (by simp_rw [e]; exact top)
    have zero : free P Q (limsup (fun k => {z : (∀ k, A k) × (∀ k, B k) | (z.1 k, z.2 k) ∈ (S k)ᶜ}) atTop) = 0 := by
      refine measure_mono_null (fun z hz => ?_) h
      rw [mem_limsup_iff_frequently_mem] at hz
      exact fun hc => hz (hc.mono fun k hk hn => hn hk)
    rw [zero] at one
    exact zero_ne_one one
  have g : ∑' k, μ {ω | Z k ω ∈ (S k)ᶜ} ≠ ⊤ := by
    have e (k) : μ {ω | Z k ω ∈ (S k)ᶜ} = ((P k).prod (Q k)) (S k)ᶜ := by
      rw [← hl k, Measure.map_apply_of_aemeasurable (hm k) (mS k).compl]; rfl
    simp_rw [e]; exact fin
  filter_upwards [ae_eventually_notMem g] with ω hω
  exact hω.mono fun k hk => not_not.mp hk

omit P [∀ k, IsProbabilityMeasure (P k)] in
/-- Events that hold eventually for independent sizes have probabilities tending to one. -/
theorem hit_prob {G : ∀ k, Set (B k)} (h : ∀ᵐ b ∂Measure.infinitePi Q, ∀ᶠ k in atTop, b k ∈ G k) : Tendsto (fun k => Q k (G k)) atTop (𝓝 1) := by
  let E (J : ℕ) : Set (∀ k, B k) := {b | ∀ k ≥ J, b k ∈ G k}
  have mono : Monotone E := fun i j hij b hb k hk => hb k (hij.trans hk)
  have full : Measure.infinitePi Q (⋃ J, E J) = 1 := by
    refine le_antisymm prob_le_one ?_
    have z : Measure.infinitePi Q (⋃ J, E J)ᶜ = 0 := by
      refine measure_mono_null (t := {b | ¬ ∀ᶠ k in atTop, b k ∈ G k}) (fun b hb hc => hb ?_) h
      obtain ⟨J, hJ⟩ := eventually_atTop.mp hc
      exact mem_iUnion.mpr ⟨J, hJ⟩
    calc (1:ℝ≥0∞) = Measure.infinitePi Q univ := measure_univ.symm
      _ = Measure.infinitePi Q ((⋃ J, E J) ∪ (⋃ J, E J)ᶜ) := by rw [union_compl_self]
      _ ≤ _ := (measure_union_le _ _).trans (by rw [z, add_zero])
  have t := tendsto_measure_iUnion_atTop (μ := Measure.infinitePi Q) mono
  rw [full] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun k => ?_) fun k => prob_le_one
  calc Measure.infinitePi Q (E k) ≤ Measure.infinitePi Q (Function.eval k ⁻¹' toMeasurable (Q k) (G k)) := measure_mono fun b hb => subset_toMeasurable _ _ (hb k le_rfl)
    _ = Q k (toMeasurable (Q k) (G k)) := (measurePreserving_eval_infinitePi Q k).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = _ := measure_toMeasurable _
end Projection.Teacher
#print axioms Projection.Teacher.free_indep
#print axioms Projection.Teacher.transfer
#print axioms Projection.Teacher.hit_prob
