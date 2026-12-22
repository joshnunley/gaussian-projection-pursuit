import Grid
open MeasureTheory Filter Set Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : Curves ι} {J : ℕ} {α L : ℝ}
  {A S Φ : Curves ι → ℝ}

theorem grid_pair (hJ : 0 < J) (ha : Path a) (hq : Path q)
    (hp : ∀ s ∈ Ico (0:ℝ) 1, 0 ≤ a s) (hm : MonotoneOn q (Icc 0 1)) :
    bil a (grid J q) ≤ bil a q := by
  apply integral_mono_ae (bil_int ha (grid_path hJ hq)) (bil_int ha hq)
  filter_upwards [inside] with t ht
  obtain ⟨h₁,h₂⟩ := left_bounds hJ t ht.1
  have e : 0 ≤ q t - grid J q t :=
    sub_nonneg.mpr (hm ⟨h₁,h₂.trans ht.2.le⟩ (Ico_subset_Icc_self ht) h₂)
  have h := trace_positive (hp _ ht) e
  rwa [Matrix.mul_sub,trace_sub,sub_nonneg] at h

/-- The finite-value part of dualA needed for order preservation.
Approximating prices suffice, including near singular endpoints. -/
def ApproxDual (A S : Curves ι → ℝ) (v q : Curves ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Curves ι, Path a ∧
    (∀ s ∈ Ico (0:ℝ) 1, 0 ≤ a s) ∧
    A v ≤ S a + bil a v / 2 + ε ∧ Dual A S a q

theorem grid_cost (hJ : 0 < J) (hq : Path q) (hm : MonotoneOn q (Icc 0 1))
    (hd : ApproxDual A S (grid J q) q) : A (grid J q) ≤ A q := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a,ha,hp,h₁,h₂⟩ := hd ε he
  unfold Dual at h₂
  linarith [grid_pair hJ ha hq hp hm]

def objective (A Φ : Curves ι → ℝ) (α : ℝ) (q : Curves ι) := A q + α * Φ q

theorem grid_objective (hJ : 0 < J) (hq : Path q) (hm : MonotoneOn q (Icc 0 1))
    (h0 : 0 ≤ q 0) (h1 : q 1 ≤ 1) (hα : 0 ≤ α)
    (hd : ApproxDual A S (grid J q) q)
    (hc : |Φ (grid J q) - Φ q| ≤ L^2 / 2 * ∫ t, ‖q t - grid J q t‖ ∂uniform) :
    objective A Φ α (grid J q) ≤ objective A Φ α q + (α * Fintype.card ι * L^2 / 2) / J := by
  have h := (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_left
    (grid_error hJ hq hm h0 h1) (by positivity)))
  have h' := mul_le_mul_of_nonneg_left h hα
  unfold objective
  simp only [div_eq_mul_inv] at h' ⊢
  linarith [grid_cost hJ hq hm hd]

end Projection.Pressure
#print axioms Projection.Pressure.grid_pair
#print axioms Projection.Pressure.grid_cost
#print axioms Projection.Pressure.grid_objective
