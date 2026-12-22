import PressureLimits
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Projection.Pressure

/-- Integrability and mean of the actual rounded row count, including
the two extra observations that permit both deletions. -/
def rows (α : ℝ) (n : ℕ) (v : ℝ) := 2 + ⌊α * n + v⌋₊
abbrev offset := volume.restrict (Ico (0:ℝ) 1)

theorem round_mean {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun v => ((2 + ⌊x+v⌋₊ : ℕ) : ℝ)) offset ∧
    (∫ v, ((2 + ⌊x+v⌋₊ : ℕ) : ℝ) ∂offset) = 2 + x := by
  let k := ⌊x⌋₊
  let t : ℝ := k + 1 - x
  have h₁ : (k:ℝ) ≤ x := Nat.floor_le hx
  have h₂ : x < (k:ℝ) + 1 := Nat.lt_floor_add_one x
  have ht : 0 ≤ t := sub_nonneg.mpr h₂.le
  have ht' : t ≤ 1 := by unfold t; linarith
  let F (v : ℝ) := ((2 + ⌊x+v⌋₊ : ℕ) : ℝ)
  have e₁ (v : ℝ) (hv : v ∈ Ico (0:ℝ) t) : F v = (2:ℝ)+k := by
    have e : ⌊x+v⌋₊ = k := (Nat.floor_eq_iff (add_nonneg hx hv.1)).mpr
      ⟨h₁.trans (le_add_of_nonneg_right hv.1),by unfold t at hv; linarith [hv.2]⟩
    simp [F,e]
  have e₂ (v : ℝ) (hv : v ∈ Ico t 1) : F v = (2:ℝ)+k+1 := by
    have e : ⌊x+v⌋₊ = k + 1 := (Nat.floor_eq_iff (add_nonneg hx (ht.trans hv.1))).mpr
      ⟨by push_cast; unfold t at hv; linarith [hv.1],by push_cast; linarith [hv.2]⟩
    simp [F,e,add_assoc]
  have a : IntegrableOn F (Ico 0 t) := (integrable_const _).congr
    ((ae_restrict_mem measurableSet_Ico).mono fun v hv => (e₁ v hv).symm)
  have b : IntegrableOn F (Ico t 1) := (integrable_const _).congr
    ((ae_restrict_mem measurableSet_Ico).mono fun v hv => (e₂ v hv).symm)
  have dis : Disjoint (Ico 0 t) (Ico t 1) := disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1
  change IntegrableOn F (Ico 0 1) ∧ (∫ v in Ico 0 1, F v) = 2 + x
  rw [← Ico_union_Ico_eq_Ico ht ht',setIntegral_union dis measurableSet_Ico a b,
    setIntegral_congr_fun measurableSet_Ico e₁,setIntegral_congr_fun measurableSet_Ico e₂,
    setIntegral_const,setIntegral_const,Real.volume_real_Ico,Real.volume_real_Ico,sub_zero,
    max_eq_left ht,max_eq_left (sub_nonneg.mpr ht'),smul_eq_mul,smul_eq_mul]
  refine ⟨a.union b,?_⟩
  unfold t
  ring

variable {α : ℝ}

theorem row_step (hα : 0 ≤ α) (n : ℕ) (v : ℝ) : rows α n v ≤ rows α (n+1) v := by
  apply Nat.add_le_add_left
  apply Nat.floor_mono
  push_cast
  linarith

def added (α : ℝ) (n : ℕ) (v : ℝ) := rows α (n+1) v - rows α n v

theorem exact_multiplicity (hα : 0 ≤ α) (n : ℕ) :
    Integrable (fun v => (added α n v : ℝ)) offset ∧
      (∫ v, (added α n v : ℝ) ∂offset) = α := by
  have e (v) : (added α n v : ℝ) = (rows α (n+1) v : ℝ) - rows α n v :=
    Nat.cast_sub (row_step hα n v)
  obtain ⟨a,ha⟩ := round_mean (mul_nonneg hα (Nat.cast_nonneg (α:=ℝ) (n+1)))
  obtain ⟨b,hb⟩ := round_mean (mul_nonneg hα (Nat.cast_nonneg (α:=ℝ) n))
  simp_rw [e,rows]
  refine ⟨a.sub b,?_⟩
  rw [integral_sub a b,ha,hb]
  push_cast
  ring

end Projection.Pressure
#print axioms Projection.Pressure.round_mean
#print axioms Projection.Pressure.row_step
#print axioms Projection.Pressure.exact_multiplicity
