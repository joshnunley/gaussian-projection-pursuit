import Exchange
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology
noncomputable section
namespace Projection.Replica.Batch
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {d : ℕ → Batch X} {C r : ℝ}

theorem avg_pair (b : Batch X) :
    (∫ w, b.avg w * b.avg w ∂b.μ) =
      (1 - b.M⁻¹) * b.two 1 b.a b.b + b.M⁻¹ * b.two 1 b.a b.a := by
  simpa using b.avg_second 1

theorem avg_mean (b : Batch X) :
    (∫ w, b.avg w ∂b.μ) = b.one 1 b.a := by
  simpa using b.avg_first 1

omit [BorelSpace X] in
theorem diagonal {b : Batch X} (h : ∀ᵐ w ∂b.μ, ‖b.g b.a w‖ ≤ C) :
    ‖b.two 1 b.a b.a‖ ≤ C * C := by
  unfold two
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun w => b.g b.a w * b.g b.a w) b.μ :=
    (b.moment _).integrable_mul (b.moment _)
  change (∫ w, ‖b.g b.a w * b.g b.a w * 1‖ ∂b.μ) ≤ _
  simp only [mul_one]
  have he : ∀ᵐ w ∂b.μ, ‖b.g b.a w * b.g b.a w‖ ≤ C * C := by
    filter_upwards [h] with w hw
    rw [norm_mul]
    exact mul_self_le_mul_self (norm_nonneg _) hw
  simpa using integral_mono_ae hi.norm (integrable_const _) he

theorem second_limit (hM : Tendsto (fun n => (d n).M) atTop atTop)
    (hdiag : ∀ n, ‖(d n).two 1 (d n).a (d n).a‖ ≤ C)
    (h2 : Tendsto (fun n => (d n).two 1 (d n).a (d n).b) atTop (𝓝 r)) :
    Tendsto (fun n => ∫ w, (d n).avg w * (d n).avg w ∂(d n).μ) atTop (𝓝 r) := by
  have hm := tendsto_inv_atTop_zero.comp hM
  have hd : Tendsto (fun n => (d n).M⁻¹ * (d n).two 1 (d n).a (d n).a) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun n => (d n).M⁻¹ * C) (fun n => ?_) ?_
    · rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (d n).M_pos.le)]
      exact mul_le_mul_of_nonneg_left (hdiag n) (inv_nonneg.mpr (d n).M_pos.le)
    · simpa only [Function.comp_def,zero_mul] using hm.mul_const C
  simp_rw [avg_pair]
  simpa only [Function.comp_def,sub_zero,one_mul,add_zero] using
    (((tendsto_const_nhds (x:=(1:ℝ))).sub hm).mul h2).add hd

omit [TopologicalSpace X] [BorelSpace X] in
theorem avg_sq_int (b : Batch X) :
    Integrable (fun w => b.avg w * b.avg w) b.μ := by
  have h : MemLp b.avg 2 b.μ :=
    (memLp_finsetSum _ (fun i _ => b.moment i)).const_mul _
  exact h.integrable_mul h

theorem mean_square (hM : Tendsto (fun n => (d n).M) atTop atTop)
    (hdiag : ∀ n, ‖(d n).two 1 (d n).a (d n).a‖ ≤ C)
    (h1 : Tendsto (fun n => (d n).one 1 (d n).a) atTop (𝓝 r))
    (h2 : Tendsto (fun n => (d n).two 1 (d n).a (d n).b) atTop (𝓝 (r*r))) :
    Tendsto (fun n => ∫ w, ((d n).avg w - r)^2 ∂(d n).μ) atTop (𝓝 0) := by
  have e (b : Batch X) : (∫ w, (b.avg w - r)^2 ∂b.μ) =
      (∫ w, b.avg w * b.avg w ∂b.μ) - 2*r * b.one 1 b.a + r*r := by
    have e' (w) : (b.avg w - r)^2 = b.avg w * b.avg w - 2*r*b.avg w + r*r := by ring
    simp only [e']
    erw [integral_add (b.avg_sq_int.sub (b.avg_int.const_mul (2*r))) (integrable_const (r*r))]
    simp only [Pi.sub_apply]
    rw [integral_sub b.avg_sq_int (b.avg_int.const_mul _),integral_const_mul,b.avg_mean]
    simp
  simp_rw [e]
  have h := ((second_limit hM hdiag h2).sub (h1.const_mul (2*r))).add_const (r*r)
  rwa [show r*r-2*r*r+r*r = 0 by ring] at h

omit [TopologicalSpace X] [BorelSpace X] in
theorem avg_bound (b : Batch X) (h : ∀ᵐ w ∂b.μ, ∀ i, ‖b.g i w‖ ≤ C) :
    ∀ᵐ w ∂b.μ, ‖b.avg w‖ ≤ C := by
  filter_upwards [h] with w hw
  rw [avg,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr b.M_pos.le)]
  have hs : ‖∑ i, b.g i w‖ ≤ b.M * C := by
    refine (norm_sum_le _ _).trans ?_
    simpa [M] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hw i)
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr b.M_pos.le)).trans
    (inv_mul_cancel_left₀ b.M_pos.ne' C).le
end Projection.Replica.Batch
#print axioms Projection.Replica.Batch.diagonal
#print axioms Projection.Replica.Batch.second_limit
#print axioms Projection.Replica.Batch.mean_square
#print axioms Projection.Replica.Batch.avg_bound
