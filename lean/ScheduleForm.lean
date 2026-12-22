import MarkedFormula
/-! The largest average in the form with a recursion: the cost of a schedule plus the recursion with the
best terminal push. This is the form of equation (22) in which no process appears. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {α u L B : ℝ} {H : Joint Θ r → ℝ}

/-- The cost of a schedule plus its recursion. -/
def primal (u : ℝ) (ρ : Measure Θ) (H : Joint Θ r → ℝ) (S : Sched r) : ℝ := u ^ 2 / 2 * S.budget + Law.value (coarse S.lam S.a S.m) ρ (push S.final H)

theorem primal_le (Y : Systems r ρ) (hu : u ≠ 0) (hH : BL L B H) (S : Sched r) : primal u ρ H S ≤ Y.reward u H S := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h1, h2, h3⟩ := (Y.sys S).reach hu hH hε
  have h5 := le_ciSup (Y.gain_bdd (u := u) hH S) ⟨D, h1, h2⟩
  simp only [System.mean] at h5
  rw [Systems.reward, primal]
  simp only [System.mean]
  linarith

/-- **The value at zero temperature over schedules, without a process.** -/
theorem zero_primal (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) (hH : BL L B H) :
    BddBelow (range fun S : Sched r => primal u ρ H S) ∧ zeroT (perRow α ρ) H = ⨅ S : Sched r, primal u ρ H S := by
  obtain ⟨Y⟩ := systems_exist r ρ
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hα.ne hu
  have ne : Nonempty (Sched r) := ⟨(Path.trivial r).sched one_pos⟩
  have low (S : Sched r) : zeroT (perRow α ρ) H ≤ primal u ρ H S := S.cooled hα hu hreg hH
  have b : BddBelow (range fun S : Sched r => primal u ρ H S) := ⟨zeroT (perRow α ρ) H, by rintro _ ⟨S, rfl⟩; exact low S⟩
  refine ⟨b, le_antisymm (le_ciInf low) ?_⟩
  rw [zero_temperature Y hα hu hreg hH]
  exact ciInf_mono b fun S => primal_le Y hu0 hH S
end Projection.Teacher
#print axioms Projection.Teacher.zero_primal
