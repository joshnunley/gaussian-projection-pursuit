import GridCost
import DimensionStep
/-! Final mean comparison on the real-valued (finite-cost) domain.
The grid minimizer need not be unique and limiting paths may vary across
different common refinements of the amplitudes. -/
open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A S Φ : Curves ι → ℝ} {α L b : ℝ} {J : ℕ} {x y : ℕ → ℝ}

/-- Q contains admissible paths of finite cost, b is their exact infimum
and L bounds the observation Lipschitz constants. -/
structure Domain (Q : Set (Curves ι)) (A S Φ : Curves ι → ℝ) (α L b : ℝ) : Prop where
  alpha : 0 ≤ α
  inf : ∀ q ∈ Q, b ≤ objective A Φ α q
  approx : ∀ ε : ℝ, 0 < ε → ∃ q ∈ Q, objective A Φ α q ≤ b+ε
  regular : ∀ q ∈ Q, Path q
  inc : ∀ q ∈ Q, MonotoneOn q (Icc 0 1)
  bottom : ∀ q ∈ Q, 0 ≤ q 0
  top : ∀ q ∈ Q, q 1 ≤ 1
  dual : ∀ J : ℕ, 2 ≤ J → ∀ q ∈ Q, ApproxDual A S (grid J q) q
  lip : ∀ J : ℕ, 2 ≤ J → ∀ q ∈ Q,
    |Φ (grid J q) - Φ q| ≤ L^2 / 2 * ∫ t, ‖q t - grid J q t‖ ∂uniform

variable {Q : Set (Curves ι)}

theorem Domain.gap (h : Domain Q A S Φ α L b) (hJ : 2 ≤ J) {u : Curves ι}
    (hu : u ∈ Q) (hmin : ∀ q ∈ Q, objective A Φ α u ≤ objective A Φ α (grid J q)) :
    0 ≤ objective A Φ α u - b ∧
    objective A Φ α u - b ≤ (α * Fintype.card ι * L^2 / 2) / J := by
  refine ⟨sub_nonneg.mpr (h.inf _ hu),le_of_forall_pos_le_add fun ε he => ?_⟩
  obtain ⟨q,hq,hb⟩ := h.approx ε he
  have e := grid_objective (show 0 < J by omega) (h.regular q hq) (h.inc q hq) (h.bottom q hq)
    (h.top q hq) h.alpha (h.dual _ hJ _ hq) (h.lip _ hJ _ hq)
  linarith [hmin _ hq]

theorem Domain.all_grids (h : Domain Q A S Φ α L b)
    (hupper : ∀ J : ℕ, 2 ≤ J → ∃ u ∈ Q,
      (∀ q ∈ Q, objective A Φ α u ≤ objective A Φ α (grid J q)) ∧
      Upper x (objective A Φ α u)) :
    Upper x b := by
  intro ε he
  have ht : Tendsto (fun J : ℕ => (α * Fintype.card ι * L^2 / 2) / J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨J,hJ,hJ'⟩ := ((eventually_ge_atTop 2).and (ht.eventually (gt_mem_nhds (half_pos he)))).exists
  obtain ⟨u,hu,hg,hx⟩ := hupper J hJ
  have e := (h.gap hJ hu hg).2
  filter_upwards [hx _ (half_pos he)] with n hn
  linarith

theorem sandwich (hlo : Lower y b) (hhi : Upper x b)
    (he : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 b) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have e := half_pos (sub_pos.mpr hc)
    filter_upwards [hlo _ e,he.eventually (lt_mem_nhds (neg_lt_zero.mpr e))] with n hn hn'
    linarith
  · intro c hc
    filter_upwards [hhi _ (half_pos (sub_pos.mpr hc))] with n hn
    linarith

theorem mean_pressure (h : Domain Q A S Φ α L b)
    (hdim : Lower y b) (he : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (hupper : ∀ J : ℕ, 2 ≤ J → ∃ u ∈ Q,
      (∀ q ∈ Q, objective A Φ α u ≤ objective A Φ α (grid J q)) ∧
      Upper x (objective A Φ α u)) :
    Tendsto x atTop (𝓝 b) :=
  sandwich hdim (h.all_grids hupper) he
end Projection.Pressure
#print axioms Projection.Pressure.Domain.gap
#print axioms Projection.Pressure.Domain.all_grids
#print axioms Projection.Pressure.mean_pressure
