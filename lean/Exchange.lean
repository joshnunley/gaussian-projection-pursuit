import Response
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fintype.Perm
/-! Finite exchangeability for a scalar coordinate of the row observable.
The overlap statistic x must be invariant under row permutations. -/
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology
namespace Projection.Replica

structure Batch (X : Type) [MeasurableSpace X] where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  a : I
  b : I
  diff : a ≠ b
  x : Ω → X
  meas : Measurable x
  g : I → Ω → ℝ
  moment : ∀ i, MemLp (g i) 2 μ
  swap : ∀ i j, ∃ e : Ω ≃ᵐ Ω, MeasurePreserving e μ μ ∧
    (∀ w, x (e w) = x w) ∧ (∀ r w, g r (e w) = g (Equiv.swap i j r) w)

attribute [instance] Batch.ms Batch.prob Batch.fin Batch.dec
namespace Batch
variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
variable (d : Batch X)

def M := (Fintype.card d.I : ℝ)
omit [TopologicalSpace X] [BorelSpace X] in
theorem M_pos : 0 < d.M := by
  have : Nonempty d.I := ⟨d.a⟩
  unfold M
  exact_mod_cast Fintype.card_pos (α:=d.I)

def avg (w : d.Ω) := d.M⁻¹ * ∑ i, d.g i w

def one (f : X →ᵇ ℝ) (i : d.I) := ∫ w, d.g i w * f (d.x w) ∂d.μ
def two (f : X →ᵇ ℝ) (i j : d.I) := ∫ w, d.g i w * d.g j w * f (d.x w) ∂d.μ

omit [BorelSpace X] in
theorem one_eq (f : X →ᵇ ℝ) (i : d.I) : d.one f i = d.one f d.a := by
  obtain ⟨e,h,hx,hg⟩ := d.swap i d.a
  unfold one
  rw [← h.integral_comp' (fun w => d.g i w * f (d.x w))]
  simp only [hx,hg,Equiv.swap_apply_left]

omit [BorelSpace X] in
theorem two_swap (f : X →ᵇ ℝ) (i j r s : d.I) :
    d.two f r s = d.two f (Equiv.swap i j r) (Equiv.swap i j s) := by
  obtain ⟨e,h,hx,hg⟩ := d.swap i j
  unfold two
  rw [← h.integral_comp' (fun w => d.g r w * d.g s w * f (d.x w))]
  simp only [hx,hg]

omit [BorelSpace X] in
theorem two_eq (f : X →ᵇ ℝ) (i j : d.I) : d.two f i j =
    d.two f d.a d.b + if i = j then d.two f d.a d.a - d.two f d.a d.b else 0 := by
  rw [d.two_swap f i d.a i j,Equiv.swap_apply_left]
  by_cases h : i = j
  · subst j
    simp
  · have ha : d.a ≠ Equiv.swap i d.a j := by
      simpa using ((Equiv.swap i d.a).injective.ne h)
    rw [if_neg h,add_zero,d.two_swap f (Equiv.swap i d.a j) d.b d.a _,
      Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ha d.diff]

omit [TopologicalSpace X] [BorelSpace X] in
theorem avg_int : Integrable d.avg d.μ :=
  (integrable_finsetSum _ (fun i _ => (d.moment i).integrable (by norm_num))).const_mul _

theorem int_weight (f : X →ᵇ ℝ) {g : d.Ω → ℝ} (hi : Integrable g d.μ) :
    Integrable (fun w => g w * f (d.x w)) d.μ :=
  hi.mul_bdd (f.continuous.measurable.comp d.meas).aestronglyMeasurable
    (Eventually.of_forall (fun _ => f.norm_coe_le_norm _))

theorem avg_first (f : X →ᵇ ℝ) :
    (∫ w, d.avg w * f (d.x w) ∂d.μ) = d.one f d.a := by
  have hi (i : d.I) := d.int_weight f ((d.moment i).integrable (by norm_num))
  simp only [avg,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  change d.M⁻¹ * ∑ i, d.one f i = _
  simp only [d.one_eq f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ d.M_pos.ne' _

theorem avg_second (f : X →ᵇ ℝ) :
    (∫ w, d.avg w * d.avg w * f (d.x w) ∂d.μ) =
      (1 - d.M⁻¹) * d.two f d.a d.b + d.M⁻¹ * d.two f d.a d.a := by
  have hi (i j : d.I) : Integrable (fun w => d.g i w * d.g j w * f (d.x w)) d.μ :=
    d.int_weight f ((d.moment i).integrable_mul (d.moment j))
  have he (w : d.Ω) : d.avg w * d.avg w * f (d.x w) =
      d.M⁻¹ * (d.M⁻¹ * ∑ i, ∑ j, d.g i w * d.g j w * f (d.x w)) := by
    simp only [avg,← Finset.sum_mul,← Finset.mul_sum]
    ring
  simp only [he]
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  change d.M⁻¹ * (d.M⁻¹ * ∑ i, ∑ j, d.two f i j) = _
  have h (i : d.I) : (∑ j, d.two f i j) =
      d.M * d.two f d.a d.b + (d.two f d.a d.a - d.two f d.a d.b) := by
    rw [Finset.sum_congr rfl (fun j _ => d.two_eq f i j),Finset.sum_add_distrib]
    simp [M]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change d.M⁻¹ * (d.M⁻¹ * (d.M * _)) = _
  rw [inv_mul_cancel_left₀ d.M_pos.ne',mul_add,inv_mul_cancel_left₀ d.M_pos.ne']
  ring

end Batch
end Projection.Replica
#print axioms Projection.Replica.Batch.two_eq
#print axioms Projection.Replica.Batch.avg_first
#print axioms Projection.Replica.Batch.avg_second
