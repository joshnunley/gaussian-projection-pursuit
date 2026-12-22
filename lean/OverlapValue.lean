import AllFit
import BestRisk
import FrameExist
/-! **The largest average over the feasible laws** is attained and equals the value at zero temperature.
The statement has no model in it. The proof builds one. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace Matrix WithLp
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {r : ℕ} {Θ : Type} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Sizes with a given limit of the ratio. -/
theorem exists_sizes {α : ℝ} (hα : 0 < α) (r : ℕ) : ∃ n d : ℕ → ℕ, (∀ j, NeZero (n j)) ∧ (∀ j : ℕ, α * j ≤ n j) ∧ (∀ j, r ≤ d j) ∧ Tendsto (fun j => (n j : ℝ) / d j) atTop (𝓝 α) := by
  refine ⟨fun j => ⌈α * ((j + (1 + r) : ℕ) : ℝ)⌉₊, fun j => j + (1 + r), fun j => ⟨?_⟩, fun j => ?_, fun j => (Nat.le_add_left r 1).trans (Nat.le_add_left (1 + r) j), ?_⟩
  · exact (Nat.ceil_pos.mpr (by positivity)).ne'
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hα.le) (Nat.le_ceil _)
    push_cast
    linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  · have a := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) hα.le).comp tendsto_natCast_atTop_atTop
    exact a.comp (tendsto_add_atTop_nat (1 + r))

variable [Nonempty (Fin r)] {ρ : Measure Θ} [IsProbabilityMeasure ρ] {α u : ℝ}

/-- **The feasible laws are sequentially compact, and the largest average of a bounded Lipschitz
function over them is attained and equals the value at zero temperature.** -/
theorem feasible_value (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (h4 : Integrable (fun y => ‖y‖ ^ 4) ρ) (Z : Systems r ρ) :
    Regular (perRow (r := r) α ρ) ∧
    (∀ ξ' : ℕ → ProbabilityMeasure (Joint Θ r), (∀ j, ξ' j ∈ Feasible Z u) → ∃ ξ ∈ Feasible Z u, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => ξ' (ψ j)) atTop (𝓝 ξ)) ∧
    ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H → IsGreatest ((fun ξ : ProbabilityMeasure (Joint Θ r) => ∫ x, H x ∂(ξ : Measure (Joint Θ r))) '' Feasible Z u) (zeroT (perRow α ρ) H) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hα.ne hu
  obtain ⟨n, d, hn0, hn, hr, hd⟩ := exists_sizes hα r
  have hn' : ∀ᶠ k : ℕ in atTop, α * k ≤ n k := Eventually.of_forall hn
  let _ : ∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ) := fun _ => borel _
  have _ : ∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ) := fun _ => ⟨rfl⟩
  choose σ pσ hσ using fun j => Rotation.exists_invariant (hr j)
  have m1 (k) := (world_law (ρ := ρ) (n := n) (d := d) k).measurable.aemeasurable (μ := world ρ n d)
  have m2 (k) := (world_law (ρ := ρ) (n := n) (d := d) k).map_eq
  have rows (k) := rows_only hα hn' hα hd hσ (μ := world ρ n d) (θ := fun k z => z.1 k) (X := fun k z => z.2 k) m1 m2 k
  have form (L B : ℝ) (H : Joint Θ r → ℝ) (hH : BL L B H) := formula_sure hα hn' hα hd hσ (μ := world ρ n d) (θ := fun k z => z.1 k) (X := fun k z => z.2 k) m1 m2 hH
  have reg : Regular (perRow (r := r) α ρ) := row_regular hα hd form
  have nice := nice_sure hα hn' hα hd hσ hu (μ := world ρ n d) (θ := fun k z => z.1 k) (X := fun k z => z.2 k) m1 m2 h4 Z
  have inside : Feasible Z u ⊆ ball (Joint Θ r) (radius ρ α r) := feasible_ball hα hn' hα hd hσ hu h4 Z
  refine ⟨reg, fun ξ' h => ?_, fun L B H hH => ⟨?_, ?_⟩⟩
  · obtain ⟨ξ, ψ, hψ, hl⟩ := ball_subseq (Eventually.of_forall fun j => inside (h j))
    refine ⟨ξ, fun S => ?_, ψ, hψ, hl⟩
    have pos : 0 < S.m := Nat.pos_of_ne_zero fun h0 => by
      have a := S.sum
      rw [h0, Finset.sum_range_zero] at a
      exact zero_ne_one a
    refine (System.least_lsc (Y := Z.sys S) pos hu0 hl).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun a ha => by
      obtain ⟨j, hj⟩ := ha.exists
      exact hj.trans (h _ S)
  · have t := maximum_formula hα hn' hα hd hu hσ (μ := world ρ n d) (θ := fun k z => z.1 k) (X := fun k z => z.2 k) (fun k => (rows k).1) (fun k => (rows k).2) form Z hH
    rw [← zero_temperature Z hα hu reg hH] at t
    obtain ⟨z, N, ht⟩ := (nice.and t).exists
    have near (k : ℕ) : ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ Law.top H (fun k => z.1 k) (fun k => z.2 k) k - ((k:ℝ) + 1)⁻¹ ≤ avg H (z.1 k) (z.2 k) U := by
      have ne : Nonempty {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1} := by
        obtain ⟨U, hU⟩ := (hσ k).frame.exists; exact ⟨⟨U, hU⟩⟩
      obtain ⟨U, hU⟩ := exists_lt_of_lt_ciSup (show Law.top H (fun k => z.1 k) (fun k => z.2 k) k - ((k:ℝ) + 1)⁻¹ < ⨆ U : {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1}, avg H (z.1 k) (z.2 k) U.1 from
        sub_lt_self _ (by positivity))
      exact ⟨U.1, U.2, hU.le⟩
    choose U hU hle using near
    obtain ⟨ξ, ψ, hψ, hl⟩ := ball_subseq (N.bound.mono fun j hj => hj (U j) (hU j))
    have hξ := N.limits ξ ψ hψ (fun j => U _) (fun j => hU _) hl
    refine ⟨ξ, hξ, le_antisymm ((passes_iff_cost hα hu reg Z ξ).mpr hξ L B H hH) ?_⟩
    have cH : Continuous H := hH.lipschitz.continuous
    have w := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl) (BoundedContinuousFunction.ofNormedAddCommGroup H cH B fun x => by rw [Real.norm_eq_abs]; exact hH.bdd x)
    have inv : Tendsto (fun k : ℕ => ((k:ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have s := (ht.sub inv).comp hψ.tendsto_atTop
    rw [sub_zero] at s
    refine le_of_tendsto_of_tendsto' s w fun j => ?_
    refine (hle (ψ j)).trans (le_of_eq ?_)
    exact (law_average _ H).symm
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact (passes_iff_cost hα hu reg Z ξ).mpr hξ L B H hH
end Projection.Teacher
#print axioms Projection.Teacher.exists_sizes
#print axioms Projection.Teacher.feasible_value
