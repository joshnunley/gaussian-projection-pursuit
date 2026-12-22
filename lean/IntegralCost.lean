import PathSched
/-! **Equation (23).** The cost of a step path in integral form, along straight segments between its
values. -/
open MeasureTheory Set Matrix
open scoped MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
namespace Path
variable {r : ℕ} (p : Path r)

/-- `R_j(x) = I - q_* + ∑_{i > j} s_i A_i + (1 - x) s_j A_j`, where `A_j = q_j - q_{j-1}`. -/
def room (j : Fin (p.l + 1)) (x : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  1 - p.q (Fin.last p.l) + ∑ i ∈ Finset.univ.filter (j < ·), p.s i • p.inc i + ((1 - x) * p.s j) • p.inc j

theorem room_eq (j : Fin (p.l + 1)) (x : ℝ) : p.room j x = 1 - p.E j + (1 - x) • (p.tm j • p.jump j) := by
  have h (i : Fin (p.l + 1)) : p.tm i = p.s i ∧ p.jump i = p.inc i := by
    rw [tm, jump, dif_pos i.2, dif_pos i.2]; exact ⟨rfl, rfl⟩
  rw [room, p.one_sub_E, Finset.sum_range, (h j).1, (h j).2, smul_smul, Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).1, (h i).2]
  by_cases q : j < i
  · rw [if_pos q, if_neg (by have := Fin.lt_def.mp q; omega)]
  · rw [if_neg q, if_pos (by have := Fin.not_lt.mp q; exact Fin.le_def.mp this)]

/-- The integral over one segment. -/
theorem segment_integral {X Y : Matrix (Fin r) (Fin r) ℝ} {s : ℝ} (hs : 0 < s) (hX : X.PosDef) (hY : Y.PosSemidef) :
    ∫ x in (0:ℝ)..1, ((X + (1 - x) • (s • Y))⁻¹ * Y).trace = (Real.log (X + s • Y).det - Real.log X.det) / s := by
  have h1 := Scale.price_line (X := X) (Y := s • Y) fun t ht => hX.add_posSemidef ((hY.smul hs.le).smul ht.1)
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x : ℝ => ((X + x • (s • Y))⁻¹ * Y).trace) 1
  rw [sub_self, sub_zero] at h2
  rw [h2, ← h1, eq_div_iff hs.ne', mul_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Equation (23)**: `2 A(q) = log det (I - q_*) + ∑_j ∫₀¹ tr [R_j(x)⁻¹ A_j] dx`. -/
theorem integral_cost : 2 * p.A = Real.log (1 - p.q (Fin.last p.l)).det + ∑ j, ∫ x in (0:ℝ)..1, ((p.room j x)⁻¹ * p.inc j).trace := by
  have hR := p.resolvent
  have g (j) (hj : j ≤ p.l) : (1 - p.E j).PosDef := by
    have := hR.gap (p.l - j) (by omega)
    rwa [show p.l - (p.l - j) = j by omega] at this
  have e : ∑ j, ∫ x in (0:ℝ)..1, ((p.room j x)⁻¹ * p.inc j).trace = ∑ j ∈ Finset.range (p.l + 1), ∫ x in (0:ℝ)..1, ((1 - p.E j + (1 - x) • (p.tm j • p.jump j))⁻¹ * p.jump j).trace := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : p.jump j = p.inc j := by rw [jump, dif_pos j.2]
    simp_rw [p.room_eq, h]
  rw [e, Finset.sum_range_succ', p.A_eq, Scale.cost2, p.tm_zero]
  have z : ∫ x in (0:ℝ)..1, ((1 - p.E 0 + (1 - x) • ((0:ℝ) • p.jump 0))⁻¹ * p.jump 0).trace = ((1 - p.E 0)⁻¹ * p.jump 0).trace := by simp
  have s : ∑ j ∈ Finset.range p.l, ∫ x in (0:ℝ)..1, ((1 - p.E (j + 1) + (1 - x) • (p.tm (j + 1) • p.jump (j + 1)))⁻¹ * p.jump (j + 1)).trace =
      ∑ j ∈ Finset.range p.l, (Real.log (1 - p.E j).det - Real.log (1 - p.E (j + 1)).det) / p.tm (j + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have b : 1 - p.E (j + 1) + p.tm (j + 1) • p.jump (j + 1) = 1 - p.E j := by rw [← hR.step j hj']; abel
    rw [segment_integral (hR.pos j hj') (g (j + 1) hj') (p.jump_psd _), b]
  have last : p.E p.l = p.q (Fin.last p.l) := by rw [p.E_last, p.sum_jump]
  rw [z, s]
  simp only [one_smul, one_mul, last]
  ring
end Path
end Projection.Law
#print axioms Projection.Law.Path.integral_cost
