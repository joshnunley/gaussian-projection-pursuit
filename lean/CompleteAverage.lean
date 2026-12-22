import FourthMoment
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
/-! **Complete convergence of averages**, for variables with a finite second moment. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law
variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]

/-- The price of cutting `v` at `n`. -/
def cutCost (n v : ℝ) : ℝ := if n < v then n else v ^ 4 / n ^ 3

theorem cutCost_nonneg {n v : ℝ} (hn : 0 ≤ n) : 0 ≤ cutCost n v := by
  unfold cutCost; split_ifs <;> positivity

theorem cutCost_le {n v b : ℝ} (hv : 0 ≤ v) (hb : 0 < b) (h : b ≤ n) : cutCost n v ≤ 4 * v ^ 3 * (1 / (v + b) ^ 2) := by
  have hn : 0 < n := hb.trans_le h
  have hs : 0 < (v + b) ^ 2 := by positivity
  unfold cutCost
  rw [mul_one_div, le_div_iff₀ hs]
  split_ifs with a
  · have : (v + b) ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_le_mul a.le this (by positivity) hv]
  · have hvn : v ≤ n := not_lt.mp a
    have : (v + b) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have t : v ^ 4 / n ^ 3 * (v + b) ^ 2 ≤ v ^ 4 / n ^ 3 * (2 * n) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    have e : v ^ 4 / n ^ 3 * (2 * n) ^ 2 = 4 * v ^ 3 * (v / n) := by field_simp; ring
    have q : v / n ≤ 1 := (div_le_one hn).mpr hvn
    calc _ ≤ 4 * v ^ 3 * (v / n) := t.trans e.le
      _ ≤ 4 * v ^ 3 * 1 := mul_le_mul_of_nonneg_left q (by positivity)
      _ = _ := mul_one _

/-- A telescoping bound. -/
theorem squares_le {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (N : ℕ) : ∑ k ∈ Finset.range N, 1 / (v + c * (k + 1)) ^ 2 ≤ (1 / v - 1 / (v + c * N)) / c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < v + c * N := by positivity
    have h2 : 0 < v + c * (N + 1) := by positivity
    have s : 1 / (v + c * (N + 1)) ^ 2 ≤ (1 / (v + c * N) - 1 / (v + c * (N + 1))) / c := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hc (mul_pos hc h2)]
    push_cast
    calc _ ≤ (1 / v - 1 / (v + c * N)) / c + (1 / (v + c * N) - 1 / (v + c * (N + 1))) / c := add_le_add ih s
      _ = _ := by ring

theorem cutCost_sum {v c : ℝ} (hv : 0 ≤ v) (hc : 0 < c) {n : ℕ → ℝ} (hn : ∀ k : ℕ, c * (k + 1) ≤ n k) (N : ℕ) : ∑ k ∈ Finset.range N, cutCost (n k) v ≤ 4 * v ^ 2 / c := by
  have a : ∑ k ∈ Finset.range N, cutCost (n k) v ≤ ∑ k ∈ Finset.range N, 4 * v ^ 3 * (1 / (v + c * (k + 1)) ^ 2) :=
    Finset.sum_le_sum fun k _ => cutCost_le hv (by positivity) (hn k)
  refine a.trans ?_
  rw [← Finset.mul_sum]
  rcases hv.eq_or_lt with rfl | hv'
  · simp
  have b := squares_le hv' hc N
  have b' : (1 / v - 1 / (v + c * N)) / c ≤ 1 / v / c := by
    refine div_le_div_of_nonneg_right ?_ hc.le
    have : 0 ≤ 1 / (v + c * N) := by positivity
    linarith
  calc _ ≤ 4 * v ^ 3 * (1 / v / c) := mul_le_mul_of_nonneg_left (b.trans b') (by positivity)
    _ = _ := by field_simp

variable {V : Z → ℝ}

theorem cutCost_meas (mV : Measurable V) (n : ℝ) : Measurable fun z => cutCost n |V z| := by
  unfold cutCost
  exact Measurable.ite (measurableSet_lt measurable_const mV.abs) measurable_const ((mV.abs.pow_const 4).div_const _)

theorem cutCost_int (mV : Measurable V) {n : ℝ} (hn : 0 < n) : Integrable (fun z => cutCost n |V z|) ρ := by
  refine Integrable.of_bound (cutCost_meas mV n).aestronglyMeasurable n (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cutCost_nonneg hn.le)]
  unfold cutCost
  split_ifs with a
  · exact le_rfl
  · rw [div_le_iff₀ (by positivity)]
    calc |V z| ^ 4 ≤ n ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp a) 4
      _ = n * n ^ 3 := by ring

/-- **One average.** -/
theorem average_bad (mV : Measurable V) (hV : Integrable (fun z => V z ^ 2) ρ) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) (hs : 2 * ∫ z, V z ^ 2 ∂ρ ≤ δ * n) :
    (Measure.pi fun _ : Fin n => ρ).real {x | δ ≤ |(n:ℝ)⁻¹ * ∑ i, V (x i) - ∫ z, V z ∂ρ|} ≤
      (1 + 128 / δ ^ 4) * ∫ z, cutCost n |V z| ∂ρ + 176 * (∫ z, V z ^ 2 ∂ρ) ^ 2 / δ ^ 4 * (1 / (n:ℝ) ^ 2) := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set s := ∫ z, V z ^ 2 ∂ρ with hsd
  have s0 : 0 ≤ s := integral_nonneg fun z => sq_nonneg _
  set P : Measure (Fin n → Z) := Measure.pi fun _ : Fin n => ρ with hP
  let U : Z → ℝ := fun z => if (n:ℝ) < |V z| then 0 else V z
  have mU : Measurable U := Measurable.ite (measurableSet_lt measurable_const mV.abs) measurable_const mV
  have bU (z) : |U z| ≤ n := by
    simp only [U]; split_ifs with a
    · simp
    · exact not_lt.mp a
  have U2 (z) : U z ^ 2 ≤ V z ^ 2 := by
    simp only [U]; split_ifs
    · simpa using sq_nonneg (V z)
    · exact le_rfl
  have U4 (z) : U z ^ 4 / n ^ 3 ≤ cutCost n |V z| := by
    simp only [U, cutCost]; split_ifs
    · simp
    · rw [Even.pow_abs (by decide : Even 4)]
  have iV : Integrable V ρ := by
    refine (hV.add (integrable_const (1:ℝ))).mono' mV.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    change |V z| ≤ V z ^ 2 + 1
    nlinarith [sq_nonneg (|V z| - 1), sq_abs (V z), abs_nonneg (V z)]
  have iU : Integrable U ρ := Integrable.of_bound mU.aestronglyMeasurable n (Eventually.of_forall bU)
  have jU (j : ℕ) : Integrable (fun z => U z ^ j) ρ := Integrable.of_bound (mU.pow_const j).aestronglyMeasurable ((n:ℝ) ^ j) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bU z) j)
  set a := ∫ z, U z ∂ρ with ha
  have sU : ∫ z, U z ^ 2 ∂ρ ≤ s := integral_mono (jU 2) hV U2
  have a2 : a ^ 2 ≤ s := by
    have h : 0 ≤ ∫ z, (U z - a) ^ 2 ∂ρ := integral_nonneg fun z => sq_nonneg _
    have e : ∫ z, (U z - a) ^ 2 ∂ρ = ∫ z, U z ^ 2 ∂ρ - a ^ 2 := by
      have i1 : Integrable (fun z => U z ^ 2 - 2 * a * U z) ρ := (jU 2).sub (iU.const_mul _)
      calc _ = ∫ z, (U z ^ 2 - 2 * a * U z + a ^ 2) ∂ρ := integral_congr_ae (Eventually.of_forall fun z => by ring)
        _ = _ := by
          rw [integral_add i1 (integrable_const _), integral_sub (jU 2) (iU.const_mul _), integral_const_mul, integral_const, probReal_univ, ← ha]
          simp only [smul_eq_mul]; ring
    linarith
  let f : Z → ℝ := fun z => U z - a
  have mf : Measurable f := mU.sub_const a
  have bf (z) : |f z| ≤ n + |a| := (abs_sub _ _).trans (add_le_add (bU z) le_rfl)
  have f0 : ∫ z, f z ∂ρ = 0 := by
    rw [integral_sub iU (integrable_const _), integral_const, probReal_univ, one_smul, ← ha, sub_self]
  have f2 : ∫ z, f z ^ 2 ∂ρ ≤ s := by
    have e : ∫ z, f z ^ 2 ∂ρ = ∫ z, U z ^ 2 ∂ρ - a ^ 2 := by
      have i1 : Integrable (fun z => U z ^ 2 - 2 * a * U z) ρ := (jU 2).sub (iU.const_mul _)
      calc _ = ∫ z, (U z ^ 2 - 2 * a * U z + a ^ 2) ∂ρ := integral_congr_ae (Eventually.of_forall fun z => by simp only [f]; ring)
        _ = _ := by
          rw [integral_add i1 (integrable_const _), integral_sub (jU 2) (iU.const_mul _), integral_const_mul, integral_const, probReal_univ, ← ha]
          simp only [smul_eq_mul]; ring
    linarith [sq_nonneg a]
  have f20 : 0 ≤ ∫ z, f z ^ 2 ∂ρ := integral_nonneg fun z => sq_nonneg _
  have f4 : (∫ z, f z ^ 4 ∂ρ) / n ^ 3 ≤ 8 * ∫ z, cutCost n |V z| ∂ρ + 8 * s ^ 2 * (1 / (n:ℝ) ^ 2) := by
    have p (z) : f z ^ 4 / n ^ 3 ≤ 8 * cutCost n |V z| + 8 * s ^ 2 * (1 / (n:ℝ) ^ 2) := by
      have q : f z ^ 4 ≤ 8 * U z ^ 4 + 8 * a ^ 4 := by
        simp only [f]
        nlinarith [sq_nonneg (U z + a), sq_nonneg (U z ^ 2 - a ^ 2), sq_nonneg ((U z - a) ^ 2 - (U z + a) ^ 2), sq_nonneg (U z * a), sq_nonneg (U z - a), sq_nonneg (U z ^ 2 + a ^ 2 - (U z - a) ^ 2)]
      have a4 : a ^ 4 ≤ s ^ 2 := by
        calc a ^ 4 = (a ^ 2) ^ 2 := by ring
          _ ≤ s ^ 2 := pow_le_pow_left₀ (sq_nonneg a) a2 2
      have n3 : (0:ℝ) < (n:ℝ) ^ 3 := by positivity
      have t : f z ^ 4 / n ^ 3 ≤ (8 * U z ^ 4 + 8 * s ^ 2) / n ^ 3 := div_le_div_of_nonneg_right (by linarith) n3.le
      have t2 : 8 * s ^ 2 / (n:ℝ) ^ 3 ≤ 8 * s ^ 2 * (1 / (n:ℝ) ^ 2) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ n1 (by norm_num))
      have t3 := U4 z
      calc f z ^ 4 / n ^ 3 ≤ (8 * U z ^ 4 + 8 * s ^ 2) / n ^ 3 := t
        _ = 8 * (U z ^ 4 / n ^ 3) + 8 * s ^ 2 / (n:ℝ) ^ 3 := by ring
        _ ≤ _ := by linarith
    have i4 : Integrable (fun z => f z ^ 4 / (n:ℝ) ^ 3) ρ := (Integrable.of_bound (mf.pow_const 4).aestronglyMeasurable ((n + |a|) ^ 4) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bf z) 4)).div_const _
    have ic := (cutCost_int (ρ := ρ) mV n0).const_mul 8
    calc _ = ∫ z, f z ^ 4 / (n:ℝ) ^ 3 ∂ρ := (integral_div _ _).symm
      _ ≤ ∫ z, (8 * cutCost n |V z| + 8 * s ^ 2 * (1 / (n:ℝ) ^ 2)) ∂ρ := integral_mono i4 (ic.add (integrable_const _)) p
      _ = _ := by rw [integral_add ic (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have am : |a - ∫ z, V z ∂ρ| ≤ δ / 2 := by
    have e : a - ∫ z, V z ∂ρ = ∫ z, (U z - V z) ∂ρ := (integral_sub iU iV).symm
    rw [e]
    have b : |∫ z, (U z - V z) ∂ρ| ≤ ∫ z, V z ^ 2 / n ∂ρ := by
      refine (abs_integral_le_integral_abs).trans (integral_mono (iU.sub iV).abs (hV.div_const _) fun z => ?_)
      simp only [U]
      rw [le_div_iff₀ n0]
      split_ifs with h
      · rw [zero_sub, abs_neg, ← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
      · simpa using sq_nonneg (V z)
    rw [integral_div] at b
    refine b.trans ?_
    rw [div_le_iff₀ n0]
    linarith
  let A : Set (Fin n → Z) := ⋃ i, {x | (n:ℝ) < |V (x i)|}
  let B : Set (Fin n → Z) := {x | δ / 2 ≤ |(n:ℝ)⁻¹ * ∑ i, f (x i)|}
  have sub : {x : Fin n → Z | δ ≤ |(n:ℝ)⁻¹ * ∑ i, V (x i) - ∫ z, V z ∂ρ|} ⊆ A ∪ B := fun x hx => by
    by_cases h : x ∈ A
    · exact .inl h
    · right
      have e (i) : V (x i) = f (x i) + a := by
        have : ¬ (n:ℝ) < |V (x i)| := fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)
        simp only [f, U, if_neg this]; ring
      have hx' : δ ≤ |(n:ℝ)⁻¹ * ∑ i, V (x i) - ∫ z, V z ∂ρ| := hx
      simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ n0.ne'] at hx'
      have t := abs_add_le ((n:ℝ)⁻¹ * ∑ i, f (x i)) (a - ∫ z, V z ∂ρ)
      rw [← add_sub_assoc] at t
      change δ / 2 ≤ |(n:ℝ)⁻¹ * ∑ i, f (x i)|
      linarith
  have pA : P.real A ≤ ∫ z, cutCost n |V z| ∂ρ := by
    have m : MeasurableSet {z | (n:ℝ) < |V z|} := measurableSet_lt measurable_const mV.abs
    have one (i : Fin n) : P.real {x | (n:ℝ) < |V (x i)|} = ρ.real {z | (n:ℝ) < |V z|} :=
      (measurePreserving_eval (fun _ : Fin n => ρ) i).measureReal_preimage m.nullMeasurableSet
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have q : ∫ z, {z | (n:ℝ) < |V z|}.indicator (fun _ => (n:ℝ)) z ∂ρ ≤ ∫ z, cutCost n |V z| ∂ρ := by
      refine integral_mono ((integrable_const _).indicator m) (cutCost_int mV n0) fun z => ?_
      by_cases h : (n:ℝ) < |V z|
      · rw [indicator_of_mem (by exact h), cutCost, if_pos h]
      · rw [indicator_of_notMem (by exact h)]; exact cutCost_nonneg n0.le
    rw [integral_indicator_const _ m, smul_eq_mul, mul_comm] at q
    exact q
  have pB : P.real B ≤ 128 / δ ^ 4 * ∫ z, cutCost n |V z| ∂ρ + 176 * s ^ 2 / δ ^ 4 * (1 / (n:ℝ) ^ 2) := by
    have b := average_tail mf bf f0 hn (half_pos hδ)
    have b2 : 3 * (∫ z, f z ^ 2 ∂ρ) ^ 2 / (n:ℝ) ^ 2 ≤ 3 * s ^ 2 * (1 / (n:ℝ) ^ 2) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f20 f2 2) (by norm_num)) (by positivity)
    have d4 : (0:ℝ) < (δ / 2) ^ 4 := by positivity
    refine b.trans ((div_le_div_of_nonneg_right (add_le_add f4 b2) d4.le).trans (le_of_eq ?_))
    field_simp
    ring
  calc _ ≤ P.real (A ∪ B) := measureReal_mono sub
    _ ≤ P.real A + P.real B := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Complete convergence.** -/
theorem average_complete (mV : Measurable V) (hV : Integrable (fun z => V z ^ 2) ρ) {n : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∑' k, (Measure.pi fun _ : Fin (n (k + K₀)) => ρ) {x | δ ≤ |(n (k + K₀):ℝ)⁻¹ * ∑ i, V (x i) - ∫ z, V z ∂ρ|} ≠ ⊤ := by
  set s := ∫ z, V z ^ 2 ∂ρ with hsd
  have s0 : 0 ≤ s := integral_nonneg fun z => sq_nonneg _
  obtain ⟨K₁, h₁⟩ := eventually_atTop.mp hn
  obtain ⟨K₂, h₂⟩ := exists_nat_ge (2 * s / (δ * c))
  let K₀ := K₁ + K₂ + 1
  have low (k : ℕ) : c * ((k:ℝ) + 1) ≤ n (k + K₀) := by
    have := h₁ (k + K₀) (by simp only [K₀]; omega)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) this
    simp only [K₀]; push_cast
    have : (0:ℝ) ≤ K₁ + K₂ := by positivity
    linarith
  have low2 (k : ℕ) : 2 * s ≤ δ * n (k + K₀) := by
    have := h₁ (k + K₀) (by simp only [K₀]; omega)
    have t : c * (K₂:ℝ) ≤ n (k + K₀) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) this
      simp only [K₀]; push_cast
      have : (0:ℝ) ≤ k + K₁ := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at h₂
    calc 2 * s ≤ δ * (c * K₂) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left t hδ.le
  have pos (k : ℕ) : 0 < n (k + K₀) := by
    have : (0:ℝ) < n (k + K₀) := lt_of_lt_of_le (by positivity) (low k)
    exact_mod_cast this
  let q (k : ℕ) : ℝ := (1 + 128 / δ ^ 4) * ∫ z, cutCost (n (k + K₀)) |V z| ∂ρ + 176 * s ^ 2 / δ ^ 4 * (1 / (n (k + K₀):ℝ) ^ 2)
  have b (k) : (Measure.pi fun _ : Fin (n (k + K₀)) => ρ).real {x | δ ≤ |(n (k + K₀):ℝ)⁻¹ * ∑ i, V (x i) - ∫ z, V z ∂ρ|} ≤ q k := average_bad mV hV hδ (pos k) (low2 k)
  have s1 : Summable fun k => ∫ z, cutCost (n (k + K₀)) |V z| ∂ρ := by
    refine summable_of_sum_range_le (c := 4 * s / c) (fun k => integral_nonneg fun z => cutCost_nonneg (Nat.cast_nonneg _)) fun N => ?_
    rw [← integral_finsetSum _ fun k _ => cutCost_int mV (Nat.cast_pos.mpr (pos k))]
    have e : ∫ z, 4 * V z ^ 2 / c ∂ρ = 4 * s / c := by rw [integral_div, integral_const_mul]
    rw [← e]
    refine integral_mono (integrable_finsetSum _ fun k _ => cutCost_int mV (Nat.cast_pos.mpr (pos k))) ((hV.const_mul 4).div_const c) fun z => ?_
    have := cutCost_sum (abs_nonneg (V z)) hc (n := fun k => (n (k + K₀):ℝ)) low N
    rw [sq_abs] at this
    exact this
  have s2 : Summable fun k => 1 / (n (k + K₀):ℝ) ^ 2 := by
    have t : Summable fun k : ℕ => 1 / c ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
    refine t.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    rw [one_div_mul_one_div, ← mul_pow]
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    push_cast
    exact low k
  have sq : Summable q := (s1.mul_left _).add (s2.mul_left _)
  refine ⟨K₀, ne_top_of_le_ne_top sq.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k => ?_)⟩
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (b k)
end Projection.Teacher
#print axioms Projection.Teacher.average_bad
#print axioms Projection.Teacher.average_complete
