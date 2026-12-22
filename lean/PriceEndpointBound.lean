import PriceCompact
/-! The compact search restriction for a smooth grid minimizer. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a q : Curves ι} {L x y : Mat ι} {K : ℝ}

theorem Pair.compact (p : Pair a q L)
    (ha : Tendsto a (𝓝[<] 1) (𝓝 x)) (hq : Tendsto q (𝓝[<] 1) (𝓝 y))
    (hm : MonotoneOn q (Ico 0 1))
    (hb : ∀ s ∈ Ico (0:ℝ) 1, q s ≤ 1)
    (hc : ∀ s ∈ Ico (0:ℝ) 1, ‖a s‖ ≤ K) :
    (1+2*K)⁻¹ • (1:Mat ι) ≤ 1-y := by
  obtain ⟨h,e⟩ := p.terminal ha hq hb
  have hx : ‖x‖ ≤ K := le_of_tendsto ha.norm (eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) hc)
  have hk : 0 ≤ K := (norm_nonneg _).trans hx
  have he : ∀ᵐ t ∂uniform, ‖(a*q) t‖ ≤ K := by
    filter_upwards [inside] with t ht
    have hp := p.base.trans (hm ⟨le_rfl,zero_lt_one⟩ ht ht.1)
    rw [Pi.mul_apply]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hc t ht) (contraction hp (hb t ht))
      (norm_nonneg _) hk).trans_eq (mul_one _))
  have hi : ‖head (a*q) 1‖ ≤ K := by
    have hi' := norm_integral_le_of_norm_le_const he
    rwa [uniform,measureReal_restrict_apply_univ,Real.volume_real_Ioc,sub_zero,
      max_eq_left zero_le_one,mul_one] at hi'
  apply inv_bound (by positivity) h
  rw [←e]
  have hh := norm_add_le (1:Mat ι) x
  rw [norm_one] at hh
  exact (norm_sub_le _ _).trans (by linarith)

end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.Pair.compact
