import Congruence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
/-! **Step coefficients on `[0, 1]`** for formula (25): a matrix function `M`, a nondecreasing function
`λ` and a terminal matrix `C`, with the cost integral of the paper and its value on steps. -/
open MeasureTheory Set Filter Matrix
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {r : ℕ}

/-- Step functions `M` and `λ` on `[0,1]` with a common partition `time 0 = 0 < ⋯ < time m = 1`, and a
terminal matrix `C`. The integral of `M` is `Q`. -/
structure Coefficients (Q : Mt r) where
  m : ℕ
  time : ℕ → ℝ
  start : time 0 = 0
  finish : time m = 1
  strict : StrictMono time
  M : ℕ → Mt r
  lam : ℕ → ℝ
  psd : ∀ j, (M j).PosSemidef
  nonneg : ∀ j, 0 ≤ lam j
  mono : Monotone lam
  C : Mt r
  pos : C.PosDef
  total : ∑ j ∈ Finset.range m, (time (j + 1) - time j) • M j = Q

/-- The cost integral `∫₀¹ tr [M(t) (C + ∫ₜ¹ λ(s) M(s) ds)⁻¹] dt`. -/
def costIntegral (M : ℝ → Mt r) (lam : ℝ → ℝ) (C : Mt r) : ℝ := ∫ t in (0:ℝ)..1, (M t * (C + ∫ s in t..1, lam s • M s)⁻¹).trace

section constant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b : ℝ} {c : E}

theorem const_interval (h : a ≤ b) (e : ∀ t ∈ Ioc a b, f t = c) : IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = (b - a) • c := by
  have i : IntegrableOn f (Ioc a b) volume := (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun (fun t ht => (e t ht).symm) measurableSet_Ioc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr i, ?_⟩
  rw [intervalIntegral.integral_of_le h, setIntegral_congr_fun measurableSet_Ioc e, setIntegral_const, Real.volume_real_Ioc_of_le h]
end constant

namespace Coefficients
variable {Q : Mt r} (P : Coefficients Q)

/-- The step function with value `f j` on the interval `j`. -/
def step {E : Type*} [AddCommMonoid E] (f : ℕ → E) (t : ℝ) : E := ∑ j ∈ Finset.range P.m, (Ioc (P.time j) (P.time (j + 1))).indicator (fun _ => f j) t

/-- The length of an interval. -/
def len (j : ℕ) : ℝ := P.time (j + 1) - P.time j

theorem len_pos (j : ℕ) : 0 < P.len j := sub_pos.mpr (P.strict (Nat.lt_succ_self j))

/-- The covariance of an interval. -/
def jump (j : ℕ) : Mt r := P.len j • P.M j

theorem jump_psd (j : ℕ) : (P.jump j).PosSemidef := (P.psd j).smul (P.len_pos j).le

theorem step_eq {E : Type*} [AddCommMonoid E] (f : ℕ → E) {j : ℕ} (hj : j < P.m) {t : ℝ} (ht : t ∈ Ioc (P.time j) (P.time (j + 1))) : P.step f t = f j := by
  rw [step, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), indicator_of_mem ht]
  intro i _ hi
  refine indicator_of_notMem (fun h => ?_) _
  rcases lt_or_gt_of_ne hi with a | a
  · exact absurd (h.2.trans (P.strict.monotone (Nat.succ_le_of_lt a))) (not_le.mpr ht.1)
  · exact absurd (ht.2.trans (P.strict.monotone (Nat.succ_le_of_lt a))) (not_le.mpr h.1)

/-- The matrix function. -/
def matrix : ℝ → Mt r := P.step P.M
/-- The coefficient function. -/
def rate : ℝ → ℝ := P.step P.lam

/-- The cost of the coefficients. -/
def cost : ℝ := costIntegral P.matrix P.rate P.C

/-- The inverse price at the end of interval `j`. -/
def after (j : ℕ) : Mt r := P.C + ∑ i ∈ Finset.range P.m, if i < j + 1 then 0 else P.lam i • P.jump i

theorem after_pos (j : ℕ) : (P.after j).PosDef := P.pos.add_posSemidef (posSemidef_sum _ fun i _ => by
  split_ifs
  · exact PosSemidef.zero
  · exact (P.jump_psd i).smul (P.nonneg i))

theorem matrix_integral : ∫ t in (0:ℝ)..1, P.matrix t = Q := by
  have h (j) (hj : j < P.m) := const_interval (P.strict (Nat.lt_succ_self j)).le fun t ht => P.step_eq P.M hj ht
  have a := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := P.matrix) (a := P.time) (n := P.m) fun j hj => (h j hj).1
  rw [P.start, P.finish] at a
  refine a.symm.trans (Eq.trans ?_ P.total)
  exact Finset.sum_congr rfl fun j hj => (h j (Finset.mem_range.mp hj)).2

/-- The remaining integral inside interval `j`. -/
theorem tail {j : ℕ} (hj : j < P.m) {t : ℝ} (h1 : P.time j < t) (h2 : t ≤ P.time (j + 1)) :
    P.C + ∫ s in t..1, P.rate s • P.matrix s = P.after j + (P.time (j + 1) - t) • (P.lam j • P.M j) := by
  have val (i) (hi : i < P.m) (s) (hs : s ∈ Ioc (P.time i) (P.time (i + 1))) : P.rate s • P.matrix s = P.lam i • P.M i := by
    rw [rate, matrix, P.step_eq _ hi hs, P.step_eq _ hi hs]
  have h (i) (hi : i < P.m) := const_interval (P.strict (Nat.lt_succ_self i)).le (val i hi)
  have g := const_interval h2 fun s hs => val j hj s ⟨h1.trans hs.1, hs.2⟩
  have hm : j + 1 ≤ P.m := hj
  have i2 : IntervalIntegrable (fun s => P.rate s • P.matrix s) volume (P.time (j + 1)) (P.time P.m) :=
    IntervalIntegrable.trans_iterate_Ico hm fun i hi => (h i hi.2).1
  have a := intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) (f := fun s => P.rate s • P.matrix s) (a := P.time) hm fun i hi => (h i hi.2).1
  rw [← P.finish, ← intervalIntegral.integral_add_adjacent_intervals g.1 i2, g.2, ← a, after, add_assoc, add_comm (∑ i ∈ Finset.range P.m, _)]
  congr 2
  have e : ∑ i ∈ Finset.range P.m, (if i < j + 1 then 0 else P.lam i • P.jump i) = ∑ i ∈ Finset.Ico (j + 1) P.m, P.lam i • P.jump i := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (j + 1)) hm, Finset.sum_eq_zero, zero_add]
    · exact Finset.sum_congr rfl fun i hi => if_neg (not_lt.mpr (Finset.mem_Ico.mp hi).1)
    · exact fun i hi => if_pos (Finset.mem_Ico.mp hi).2
  rw [e]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(h i (Finset.mem_Ico.mp hi).2).2, jump, len, smul_comm]

/-- **The cost integral is a sum over the intervals.** -/
theorem cost_eq : P.cost = ∑ j ∈ Finset.range P.m, segment (P.after j) (P.lam j) (P.jump j) := by
  let g (j : ℕ) (x : ℝ) : ℝ := ((P.after j + part (x / P.len j) • (P.lam j • P.jump j))⁻¹ * P.jump j).trace / P.len j
  have cg (j) : Continuous (g j) := ((segment_cont (P.after_pos j) (P.jump_psd j) (P.nonneg j)).comp (continuous_id.div_const _)).div_const _
  let F (t : ℝ) : ℝ := (P.matrix t * (P.C + ∫ s in t..1, P.rate s • P.matrix s)⁻¹).trace
  have val (j) (hj : j < P.m) (t) (ht : t ∈ Ioc (P.time j) (P.time (j + 1))) : F t = g j (P.time (j + 1) - t) := by
    have l0 := P.len_pos j
    have m : P.matrix t = P.M j := P.step_eq P.M hj ht
    have x : part ((P.time (j + 1) - t) / P.len j) = (P.time (j + 1) - t) / P.len j := by
      refine part_of_mem (div_nonneg (sub_nonneg.mpr ht.2) l0.le) ((div_le_one l0).mpr ?_)
      have := ht.1
      unfold len; linarith
    simp only [F, g]
    have q : ((P.time (j + 1) - t) / P.len j) • (P.lam j • P.jump j) = (P.time (j + 1) - t) • (P.lam j • P.M j) := by
      rw [jump, smul_comm (P.lam j) (P.len j), smul_smul, div_mul_cancel₀ _ l0.ne']
    rw [P.tail hj ht.1 ht.2, m, x, q, jump, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_cancel_left₀ _ l0.ne', trace_mul_comm]
  have seg (j) (hj : j < P.m) : IntervalIntegrable F volume (P.time j) (P.time (j + 1)) ∧ ∫ t in P.time j..P.time (j + 1), F t = segment (P.after j) (P.lam j) (P.jump j) := by
    have hle := (P.strict (Nat.lt_succ_self j)).le
    have l0 := P.len_pos j
    have cs : Continuous fun t => g j (P.time (j + 1) - t) := (cg j).comp (continuous_const.sub continuous_id)
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (cs.intervalIntegrable _ _)).congr_fun (fun t ht => (val j hj t ht).symm) measurableSet_Ioc), ?_⟩
    have a : ∫ t in P.time j..P.time (j + 1), F t = ∫ t in P.time j..P.time (j + 1), g j (P.time (j + 1) - t) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      exact setIntegral_congr_fun measurableSet_Ioc (val j hj)
    have b : ∫ t in P.time j..P.time (j + 1), g j (P.time (j + 1) - t) = ∫ x in (0:ℝ)..P.len j, g j x := by
      rw [intervalIntegral.integral_comp_sub_left (g j), sub_self]
      rfl
    have c := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (g j) (P.len j)
    rw [mul_zero, mul_one] at c
    rw [a, b, ← c, segment_part, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [g]
    rw [mul_div_cancel_left₀ _ l0.ne', mul_div_cancel₀ _ l0.ne']
  have a := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F) (a := P.time) (n := P.m) fun j hj => (seg j hj).1
  rw [P.start, P.finish] at a
  change ∫ t in (0:ℝ)..1, F t = _
  rw [← a]
  exact Finset.sum_congr rfl fun j hj => (seg j (Finset.mem_range.mp hj)).2

theorem count_pos : 0 < P.m := Nat.pos_of_ne_zero fun h => by
  have a := P.finish
  rw [h, P.start] at a
  exact zero_ne_one a

/-- Coefficients from increments, on a partition into equal intervals. -/
def ofJumps {m : ℕ} (hm : 0 < m) (a : ℕ → Mt r) (lam : ℕ → ℝ) (C : Mt r) (ha : ∀ j, (a j).PosSemidef) (h0 : ∀ j, 0 ≤ lam j) (hl : Monotone lam) (hC : C.PosDef)
    (sum : ∑ j ∈ Finset.range m, a j = Q) : Coefficients Q where
  m := m
  time j := j / m
  start := by simp
  finish := div_self (by exact_mod_cast hm.ne')
  strict i j hij := div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hm)
  M j := (m:ℝ) • a j
  lam := lam
  psd j := (ha j).smul (Nat.cast_nonneg m)
  nonneg := h0
  mono := hl
  C := C
  pos := hC
  total := by
    rw [← sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [smul_smul]
    have : (((j + 1 : ℕ) : ℝ) / m - (j:ℝ) / m) * m = 1 := by push_cast; field_simp; ring
    rw [this, one_smul]

theorem ofJumps_jump {m : ℕ} (hm : 0 < m) (a : ℕ → Mt r) (lam : ℕ → ℝ) (C : Mt r) (ha : ∀ j, (a j).PosSemidef) (h0 : ∀ j, 0 ≤ lam j) (hl : Monotone lam) (hC : C.PosDef)
    (sum : ∑ j ∈ Finset.range m, a j = Q) : (ofJumps hm a lam C ha h0 hl hC sum).jump = a := by
  funext j
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change (((j + 1 : ℕ) : ℝ) / m - (j:ℝ) / m) • ((m:ℝ) • a j) = a j
  rw [smul_smul]
  have : (((j + 1 : ℕ) : ℝ) / m - (j:ℝ) / m) * m = 1 := by push_cast; field_simp; ring
  rw [this, one_smul]
end Coefficients
end Projection.Teacher
#print axioms Projection.Teacher.Coefficients.matrix_integral
#print axioms Projection.Teacher.Coefficients.cost_eq
