import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith

/-! Encoding and clipping for arbitrary real labels. There is no moment hypothesis.
The same comparison applies to empirical and limiting laws. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Projection.Labels

def decode (k : ℕ) (a : ℝ) := tan (max (arctan (-(k:ℝ))) (min (arctan k) a))

theorem decode_continuous (k : ℕ) : Continuous (decode k) := by
  apply continuousOn_tan_Ioo.comp_continuous
  · exact continuous_const.max (continuous_const.min continuous_id)
  · intro x
    exact ⟨(neg_pi_div_two_lt_arctan _).trans_le (le_max_left _ _),
      max_lt (arctan_lt_pi_div_two _) ((min_le_left _ _).trans_lt (arctan_lt_pi_div_two _))⟩

theorem decode_correct {k : ℕ} {y : ℝ} (h : |y| ≤ k) : decode k (arctan y) = y := by
  rw [decode, min_eq_right (arctan_mono (abs_le.mp h).2),
      max_eq_right (arctan_mono (abs_le.mp h).1), tan_arctan]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  {Y : Ω → ℝ}

def tail (Y : Ω → ℝ) (k : ℕ) := μ.real {w | (k:ℝ) < |Y w|}

theorem tail_zero (h : Measurable Y) : Tendsto (tail μ Y) atTop (𝓝 0) := by
  let s (k : ℕ) := {w | (k:ℝ) < |Y w|}
  have hm (k) : MeasurableSet (s k) := measurableSet_lt measurable_const (continuous_abs.measurable.comp h)
  have ha : Antitone s := by
    intro j k hj w hw
    exact lt_of_le_of_lt (show (j:ℝ) ≤ k from Nat.cast_le.mpr hj) hw
  have hv : (⋂ k, s k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨k,hk⟩ := exists_nat_gt |Y w|
    exact (lt_asymm hk (mem_iInter.mp hw k))
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hm k).nullMeasurableSet) ha
     ⟨0,measure_ne_top _ _⟩
  rw [hv,measure_empty] at ht
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hh
  exact hh

theorem integral_cost (h : Measurable Y) {k : ℕ} {f g : Ω → ℝ} {H : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (ef : ∀ w, |f w| ≤ H)
    (eg : ∀ w, |g w| ≤ H) (e : ∀ w, |Y w| ≤ k → f w = g w) :
    |(∫ w, f w ∂μ) - ∫ w, g w ∂μ| ≤ 2 * H * tail μ Y k := by
  let s := {w | (k:ℝ) < |Y w|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (continuous_abs.measurable.comp h)
  have hi : Integrable (s.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hs
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ w, (2*H)*s.indicator (fun _ => (1:ℝ)) w ∂μ := by
      apply integral_mono (hf.sub hg).norm (hi.const_mul _)
      intro w
      simp only [Pi.sub_apply,Real.norm_eq_abs]
      by_cases hw : w ∈ s
      · rw [indicator_of_mem hw, mul_one]
        exact (abs_sub _ _).trans (by linarith [ef w,eg w])
      · rw [indicator_of_notMem hw,e w (le_of_not_gt hw),sub_self,abs_zero,mul_zero]
    _ = _ := by rw [integral_const_mul]; exact congrArg ((2 * H) * ·) (integral_indicator_one (μ := μ) hs)

end Projection.Labels
#print axioms Projection.Labels.decode_continuous
#print axioms Projection.Labels.decode_correct
#print axioms Projection.Labels.tail_zero
#print axioms Projection.Labels.integral_cost
