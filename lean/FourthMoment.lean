import TrimFrames
/-! **Complete convergence of averages.** Averages of independent copies of a variable with finite
second moment converge so fast that the failure probabilities are summable along any row counts of
at least linear growth. The proof cuts the variable at the number of rows and uses the fourth
moment of the centered sum. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]

/-- Moments of a centered sum of bounded variables. -/
theorem sum_moments {f : Z → ℝ} (mf : Measurable f) {K : ℝ} (hK : ∀ z, |f z| ≤ K) (h0 : ∫ z, f z ∂ρ = 0) (n : ℕ) :
    ∫ x, (∑ i, f (x i)) ∂(Measure.pi fun _ : Fin n => ρ) = 0 ∧ ∫ x, (∑ i, f (x i)) ^ 2 ∂(Measure.pi fun _ : Fin n => ρ) = n * ∫ z, f z ^ 2 ∂ρ ∧
      ∫ x, (∑ i, f (x i)) ^ 4 ∂(Measure.pi fun _ : Fin n => ρ) ≤ n * ∫ z, f z ^ 4 ∂ρ + 3 * n ^ 2 * (∫ z, f z ^ 2 ∂ρ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    set P : Measure (Fin n → Z) := Measure.pi fun _ : Fin n => ρ with hP
    let S : (Fin n → Z) → ℝ := fun x => ∑ i, f (x i)
    have mS : Measurable S := Finset.measurable_sum _ fun i _ => mf.comp (measurable_pi_apply i)
    have bS (x) : |S x| ≤ n * K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hK (x i)).trans ?_)
      simp
    have iS (j : ℕ) : Integrable (fun x => S x ^ j) P := Integrable.of_bound (mS.pow_const j).aestronglyMeasurable ((n * K) ^ j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS x) j)
    have jf (j : ℕ) : Integrable (fun z => f z ^ j) ρ := Integrable.of_bound (mf.pow_const j).aestronglyMeasurable (K ^ j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) j)
    have q := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) 0)
    have t (j : ℕ) : ∫ x, (∑ i, f (x i)) ^ j ∂(Measure.pi fun _ : Fin (n + 1) => ρ) = ∫ p, (f p.1 + S p.2) ^ j ∂(ρ.prod P) := by
      rw [← q.integral_comp' (g := fun p : Z × (Fin n → Z) => (f p.1 + S p.2) ^ j)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Fin.sum_univ_succ]
      rfl
    have im (a b : ℕ) : Integrable (fun p : Z × (Fin n → Z) => f p.1 ^ a * S p.2 ^ b) (ρ.prod P) := (jf a).mul_prod (iS b)
    have em (a b : ℕ) : ∫ p, f p.1 ^ a * S p.2 ^ b ∂(ρ.prod P) = (∫ z, f z ^ a ∂ρ) * ∫ x, S x ^ b ∂P := integral_prod_mul (fun z => f z ^ a) fun x => S x ^ b
    obtain ⟨h1, h2, h4⟩ := ih
    have e1 : ∫ x, S x ^ 1 ∂P = 0 := by simpa using h1
    have f1 : ∫ z, f z ^ 1 ∂ρ = 0 := by simpa using h0
    refine ⟨?_, ?_, ?_⟩
    · have := t 1
      simp only [pow_one] at this
      rw [this]
      have r : (fun p : Z × (Fin n → Z) => f p.1 + S p.2) = fun p => f p.1 ^ 1 * S p.2 ^ 0 + f p.1 ^ 0 * S p.2 ^ 1 := by funext p; ring
      rw [r, integral_add (im 1 0) (im 0 1), em, em, f1, e1]
      ring
    · rw [t 2]
      have r : (fun p : Z × (Fin n → Z) => (f p.1 + S p.2) ^ 2) = fun p => f p.1 ^ 2 * S p.2 ^ 0 + 2 * (f p.1 ^ 1 * S p.2 ^ 1) + f p.1 ^ 0 * S p.2 ^ 2 := by funext p; ring
      have i1 : Integrable (fun p : Z × (Fin n → Z) => f p.1 ^ 2 * S p.2 ^ 0 + 2 * (f p.1 ^ 1 * S p.2 ^ 1)) (ρ.prod P) := (im 2 0).add ((im 1 1).const_mul 2)
      rw [r, integral_add i1 (im 0 2), integral_add (im 2 0) ((im 1 1).const_mul 2), integral_const_mul, em, em, em, f1]
      have h2' : ∫ x, S x ^ 2 ∂P = n * ∫ z, f z ^ 2 ∂ρ := h2
      rw [h2']
      simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
      push_cast
      ring
    · rw [t 4]
      have r : (fun p : Z × (Fin n → Z) => (f p.1 + S p.2) ^ 4) = fun p => f p.1 ^ 4 * S p.2 ^ 0 + 4 * (f p.1 ^ 3 * S p.2 ^ 1) + 6 * (f p.1 ^ 2 * S p.2 ^ 2) + 4 * (f p.1 ^ 1 * S p.2 ^ 3) + f p.1 ^ 0 * S p.2 ^ 4 := by funext p; ring
      have i1 : Integrable (fun p : Z × (Fin n → Z) => f p.1 ^ 4 * S p.2 ^ 0 + 4 * (f p.1 ^ 3 * S p.2 ^ 1)) (ρ.prod P) := (im 4 0).add ((im 3 1).const_mul 4)
      have i2 : Integrable (fun p : Z × (Fin n → Z) => f p.1 ^ 4 * S p.2 ^ 0 + 4 * (f p.1 ^ 3 * S p.2 ^ 1) + 6 * (f p.1 ^ 2 * S p.2 ^ 2)) (ρ.prod P) := i1.add ((im 2 2).const_mul 6)
      have i3 : Integrable (fun p : Z × (Fin n → Z) => f p.1 ^ 4 * S p.2 ^ 0 + 4 * (f p.1 ^ 3 * S p.2 ^ 1) + 6 * (f p.1 ^ 2 * S p.2 ^ 2) + 4 * (f p.1 ^ 1 * S p.2 ^ 3)) (ρ.prod P) := i2.add ((im 1 3).const_mul 4)
      rw [r, integral_add i3 (im 0 4), integral_add i2 ((im 1 3).const_mul 4), integral_add i1 ((im 2 2).const_mul 6), integral_add (im 4 0) ((im 3 1).const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul, em, em, em, em, em, f1, e1]
      have h2' : ∫ x, S x ^ 2 ∂P = n * ∫ z, f z ^ 2 ∂ρ := h2
      have h4' : ∫ x, S x ^ 4 ∂P ≤ n * ∫ z, f z ^ 4 ∂ρ + 3 * n ^ 2 * (∫ z, f z ^ 2 ∂ρ) ^ 2 := h4
      rw [h2']
      simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
      push_cast
      nlinarith [sq_nonneg (∫ z, f z ^ 2 ∂ρ)]

/-- The fourth moment bound for the tail of an average. -/
theorem average_tail {f : Z → ℝ} (mf : Measurable f) {K : ℝ} (hK : ∀ z, |f z| ≤ K) (h0 : ∫ z, f z ∂ρ = 0) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => ρ).real {x | δ ≤ |(n:ℝ)⁻¹ * ∑ i, f (x i)|} ≤ ((∫ z, f z ^ 4 ∂ρ) / n ^ 3 + 3 * (∫ z, f z ^ 2 ∂ρ) ^ 2 / n ^ 2) / δ ^ 4 := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  set P : Measure (Fin n → Z) := Measure.pi fun _ : Fin n => ρ with hP
  let S : (Fin n → Z) → ℝ := fun x => ∑ i, f (x i)
  have mS : Measurable S := Finset.measurable_sum _ fun i _ => mf.comp (measurable_pi_apply i)
  have bS (x) : |S x| ≤ n * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hK (x i)).trans ?_)
    simp
  have iS : Integrable (fun x => S x ^ 4) P := Integrable.of_bound (mS.pow_const 4).aestronglyMeasurable ((n * K) ^ 4) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS x) 4)
  have e : {x : Fin n → Z | δ ≤ |(n:ℝ)⁻¹ * ∑ i, f (x i)|} ⊆ {x | (n * δ) ^ 4 ≤ S x ^ 4} := fun x hx => by
    have h : δ ≤ |(n:ℝ)⁻¹ * S x| := hx
    rw [abs_mul, abs_of_pos (inv_pos.mpr n0), ← div_eq_inv_mul, le_div_iff₀ n0] at h
    change (n * δ) ^ 4 ≤ S x ^ 4
    rw [← Even.pow_abs (by decide : Even 4) (S x)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  have a := mul_meas_ge_le_integral_of_nonneg (μ := P) (Eventually.of_forall fun x => by positivity) iS ((n * δ) ^ 4)
  have b := (sum_moments mf hK h0 n).2.2
  have c := measureReal_mono (μ := P) e
  have p : (0:ℝ) < (n * δ) ^ 4 := by positivity
  have a' : P.real {x | (n * δ) ^ 4 ≤ S x ^ 4} ≤ (n * ∫ z, f z ^ 4 ∂ρ + 3 * n ^ 2 * (∫ z, f z ^ 2 ∂ρ) ^ 2) / (n * δ) ^ 4 := (le_div_iff₀' p).mpr (a.trans b)
  refine c.trans (a'.trans (le_of_eq ?_))
  field_simp
end Projection.Teacher
#print axioms Projection.Teacher.sum_moments
#print axioms Projection.Teacher.average_tail
