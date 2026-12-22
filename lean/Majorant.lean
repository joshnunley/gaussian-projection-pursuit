import Cones
/-! Lipschitz functions that decrease to a bounded continuous function. -/
open Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {T : Type*} [PseudoMetricSpace T] {h : T → ℝ} {B : ℝ}

/-- The least `n`-Lipschitz function above `h`. -/
def majorant (h : T → ℝ) (n : ℕ) (x : T) : ℝ := ⨆ w, (h w - n * dist x w)

variable (hB : ∀ x, |h x| ≤ B)
include hB

theorem majorant_bdd (n : ℕ) (x : T) : BddAbove (range fun w => h w - n * dist x w) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨w, rfl⟩
  have a := (abs_le.mp (hB w)).2
  have b : 0 ≤ (n:ℝ) * dist x w := by positivity
  simp only
  linarith

theorem le_majorant (n : ℕ) (x : T) : h x ≤ majorant h n x := by
  have a := le_ciSup (majorant_bdd hB n x) x
  have e : h x - n * dist x x = h x := by rw [dist_self, mul_zero, sub_zero]
  exact e.symm.trans_le a

theorem majorant_BL (n : ℕ) : BL n B (majorant h n) where
  lip x y := by
    have : Nonempty T := ⟨x⟩
    refine ciSup_le fun w => ?_
    have a := le_ciSup (majorant_bdd hB n y) w
    have b := mul_le_mul_of_nonneg_left (dist_triangle_left y w x) (Nat.cast_nonneg (α := ℝ) n)
    change h w - n * dist y w ≤ _ at a
    change h w - n * dist x w ≤ (⨆ w, (h w - n * dist y w)) + n * dist x y
    linarith
  bdd x := by
    have : Nonempty T := ⟨x⟩
    refine abs_le.mpr ⟨(abs_le.mp (hB x)).1.trans (le_majorant hB n x), ciSup_le fun w => ?_⟩
    have a := (abs_le.mp (hB w)).2
    have b : 0 ≤ (n:ℝ) * dist x w := by positivity
    linarith

theorem majorant_anti {m n : ℕ} (hmn : m ≤ n) (x : T) : majorant h n x ≤ majorant h m x :=
  ciSup_mono (majorant_bdd hB m x) fun _ => sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) dist_nonneg) _

theorem majorant_tendsto (ch : Continuous h) (x : T) : Tendsto (fun n => majorant h n x) atTop (𝓝 (h x)) := by
  have : Nonempty T := ⟨x⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.mp ch x (ε / 2) (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * B / δ))] with n hn
  have up : majorant h n x ≤ h x + ε / 2 := by
    refine ciSup_le fun w => ?_
    rcases lt_or_ge (dist w x) δ with q | q
    · have a := (abs_lt.mp (hd w q)).2
      have b : 0 ≤ (n:ℝ) * dist x w := by positivity
      linarith
    · have a := (abs_le.mp (hB w)).2
      have b := (abs_le.mp (hB x)).1
      have c : 2 * B ≤ n * dist x w := by
        rw [div_le_iff₀ hδ] at hn
        rw [dist_comm]
        exact hn.trans (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n))
      linarith
  have low := le_majorant hB n x
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end Projection.Teacher
#print axioms Projection.Teacher.majorant_BL
#print axioms Projection.Teacher.majorant_tendsto
