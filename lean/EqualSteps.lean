import Regroup
import CostPass
import StepMatch
/-! **Theorem 1, steps of equal length.** A step path is moved to the grid `j / J` by raising each
jump time to the next grid point. The increments stay the same. The cost does not go up, and the row
term goes up by at most `r L² / (2 J)`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
section matrix
variable {r : ℕ}

/-- The price of an increment goes down when the matrix or the mass goes up. -/
theorem price_down {R R' a : Mt r} (hR : R.PosDef) (h : R ≤ R') (ha : a.PosSemidef) {s s' : ℝ} (s0 : 0 < s) (hs : s ≤ s') :
    (Real.log (R' + s' • a).det - Real.log R'.det) / s' ≤ (Real.log (R + s • a).det - Real.log R.det) / s := by
  have hR' : R'.PosDef := by
    have := hR.add_posSemidef (Matrix.le_iff.mp h); rwa [add_sub_cancel] at this
  have main {Q : Mt r} (hQ : Q.PosDef) {t : ℝ} (t0 : 0 < t) : (∀ x ∈ Icc (0:ℝ) 1, (Q + x • (t • a)).PosDef) ∧ (Real.log (Q + t • a).det - Real.log Q.det) / t = ∫ x in (0:ℝ)..1, ((Q + x • (t • a))⁻¹ * a).trace := by
    have p (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (Q + x • (t • a)).PosDef := hQ.add_posSemidef ((ha.smul t0.le).smul hx.1)
    refine ⟨p, ?_⟩
    rw [← Scale.price_line p, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [mul_smul_comm, trace_smul, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ t0.ne']
  have s0' := s0.trans_le hs
  obtain ⟨p, e⟩ := main hR s0
  obtain ⟨p', e'⟩ := main hR' s0'
  have cont : Continuous fun Z : Mt r => (Z * a).trace := by fun_prop
  have i {Q : Mt r} {t : ℝ} (p : ∀ x ∈ Icc (0:ℝ) 1, (Q + x • (t • a)).PosDef) : IntervalIntegrable (fun x => ((Q + x • (t • a))⁻¹ * a).trace) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cont.comp_continuousOn (Scale.inv_line_continuous p))
  rw [e, e']
  refine intervalIntegral.integral_mono_on zero_le_one (i p') (i p) fun x hx => ?_
  have le : R + x • (s • a) ≤ R' + x • (s' • a) := by
    refine add_le_add h ?_
    rw [Matrix.le_iff, ← smul_sub, ← sub_smul]
    exact (ha.smul (sub_nonneg.mpr hs)).smul hx.1
  have t := trace_mul_nonneg (Matrix.le_iff.mp (Scale.inv_mono (p x hx) le)) ha
  rw [Matrix.sub_mul, trace_sub] at t
  linarith

/-- **The cost goes down when the masses go up.** -/
theorem folded_pay : ∀ {n : ℕ} {s s' : Fin n → ℝ} {a : Fin n → Mt r} (_ : ∀ j, (a j).PosSemidef) (_ : ∀ j, 0 ≤ s j) (_ : ∀ j, s j ≤ s' j) (_ : ∀ j, s j = 0 → s' j = 0) {T : Mt r} (_ : T.PosDef) (c : ℝ),
    (folded pay s a (T, c)).1.PosDef ∧ (folded pay s a (T, c)).1 ≤ (folded pay s' a (T, c)).1 ∧ (folded pay s' a (T, c)).2 ≤ (folded pay s a (T, c)).2
  | 0, _, _, _, _, _, _, _, _, hT, _ => ⟨hT, le_rfl, le_rfl⟩
  | n + 1, s, s', a, ha, h0, h1, hz, T, hT, c => by
    obtain ⟨p, q, w⟩ := folded_pay (s := fun j => s j.succ) (s' := fun j => s' j.succ) (a := fun j => a j.succ) (fun j => ha _) (fun j => h0 _) (fun j => h1 _) (fun j => hz _) hT c
    rw [folded, folded]
    generalize folded pay (fun j => s j.succ) (fun j => a j.succ) (T, c) = z at p q w
    generalize folded pay (fun j => s' j.succ) (fun j => a j.succ) (T, c) = z' at q w
    rcases (h0 0).eq_or_lt with h | h
    · rw [hz 0 h.symm, ← h, pay_zero, pay_zero]; exact ⟨p, q, w⟩
    · refine ⟨p.add_posSemidef ((ha 0).smul h.le), add_le_add q ?_, add_le_add w (price_down p q (ha 0) h (h1 0))⟩
      rw [Matrix.le_iff, ← sub_smul]
      exact (ha 0).smul (sub_nonneg.mpr (h1 0))
end matrix

namespace Path
variable {r : ℕ} (p : Path r)

/-- The state after all jumps: the resolvent matrix at zero, and the log determinants. -/
def paid : Mt r × ℝ := folded pay p.s p.inc (1 - p.q (Fin.last p.l), Real.log (1 - p.q (Fin.last p.l)).det)

theorem folded_tail {s : ℕ → ℝ} {a C : ℕ → Mt r} (v : ℝ) : ∀ (k m : ℕ) (_ : ∀ j < k, C (m + j) - C (m + j + 1) = s (m + j + 1) • a (m + j + 1)),
    folded pay (fun i : Fin k => s (m + i + 1)) (fun i => a (m + i + 1)) (C (m + k), v) =
      (C m, v + ∑ j ∈ Finset.range k, (Real.log (C (m + j)).det - Real.log (C (m + j + 1)).det) / s (m + j + 1))
  | 0, m, _ => by simp [folded]
  | k + 1, m, h => by
    have ih := folded_tail v k (m + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show m + (j + 1) = m + 1 + j by omega] at this
    rw [folded]
    have e1 : (fun j : Fin k => s (m + ((j.succ : Fin (k + 1)) : ℕ) + 1)) = fun i : Fin k => s (m + 1 + i + 1) := by
      funext j; rw [Fin.val_succ]; congr 1; omega
    have e2 : (fun j : Fin k => a (m + ((j.succ : Fin (k + 1)) : ℕ) + 1)) = fun i : Fin k => a (m + 1 + i + 1) := by
      funext j; rw [Fin.val_succ]; congr 1; omega
    rw [e1, e2, show m + (k + 1) = m + 1 + k by omega, ih]
    have h0 : C (m + 1) + s (m + 1) • a (m + 1) = C m := by
      have := h 0 (Nat.succ_pos k)
      rw [add_zero] at this
      rw [← this]; abel
    simp only [pay, Fin.val_zero, add_zero, h0]
    refine Prod.ext rfl ?_
    simp only
    rw [Finset.sum_range_succ', add_zero, add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [show m + (j + 1) = m + 1 + j by omega]

/-- The cost of a path from the fold. -/
theorem A_paid : 2 * p.A = (p.paid.1⁻¹ * p.q 0).trace + p.paid.2 := by
  have hR := p.resolvent
  have last : 1 - p.q (Fin.last p.l) = 1 - p.E p.l := by rw [E_last, sum_jump]
  have h := folded_tail (s := p.tm) (a := p.jump) (C := fun j => 1 - p.E j) (Real.log (1 - p.E p.l).det) p.l 0 fun j hj => by
    have := hR.step j hj
    rw [Nat.zero_add, sub_sub_sub_cancel_left]
    exact this
  simp only [Nat.zero_add] at h
  have e : p.paid = folded pay (fun i : Fin p.l => p.tm (i + 1)) (fun i => p.jump (i + 1)) (1 - p.E p.l, Real.log (1 - p.E p.l).det) := by
    rw [paid, folded, p.start, pay_zero, last]
    congr 1
    · funext j; rw [tm, dif_pos (Nat.succ_lt_succ j.2)]; rfl
    · funext j; rw [jump, dif_pos (Nat.succ_lt_succ j.2)]; rfl
  have hq : p.q 0 = p.jump 0 := by rw [jump, dif_pos (Nat.succ_pos _)]; rfl
  rw [e, h, A_eq, Scale.cost2, hq]
  simp only [one_smul, one_mul]
  ring

/-! ### The path on the grid -/
variable (J : ℕ)

/-- A grid point. -/
def node (i : Fin (J + 2)) : ℝ := (i : ℕ) / ((J + 1 : ℕ) : ℝ)

/-- The cell of a jump: the next grid point. -/
def cell (j : Fin (p.l + 1)) : Fin (J + 2) := ⟨⌈p.s j * ((J + 1 : ℕ) : ℝ)⌉₊, by
  have : p.s j * ((J + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) (p.below j).le
  exact Nat.lt_succ_of_le (Nat.ceil_le.mpr this)⟩

theorem cell_le (j : Fin (p.l + 1)) (i : Fin (J + 2)) : p.cell J j ≤ i ↔ p.s j ≤ node J i := by
  have c : (0:ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
  rw [Fin.le_def, cell, node, le_div_iff₀ c]
  exact Nat.ceil_le

theorem cell_mono : Monotone (p.cell J) := fun i j h => (p.cell_le J i _).mpr ((p.increasing.monotone h).trans ((p.cell_le J j _).mp le_rfl))

theorem s_nonneg (j : Fin (p.l + 1)) : 0 ≤ p.s j := p.start ▸ p.increasing.monotone (Fin.zero_le j)

theorem le_node (j : Fin (p.l + 1)) : p.s j ≤ node J (p.cell J j) := (p.cell_le J j _).mp le_rfl

theorem node_le (i : Fin (J + 2)) : node J i ≤ 1 := by
  have c : (0:ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
  rw [node, div_le_one c]; exact_mod_cast Nat.lt_succ_iff.mp i.2

theorem node_nonneg (i : Fin (J + 2)) : 0 ≤ node J i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem node_near (j : Fin (p.l + 1)) : node J (p.cell J j) - p.s j ≤ 1 / ((J + 1 : ℕ) : ℝ) := by
  have c : (0:ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
  have a := Nat.ceil_lt_add_one (mul_nonneg (p.s_nonneg j) c.le)
  rw [node, sub_le_iff_le_add, div_le_iff₀ c, add_mul, one_div_mul_cancel c.ne', add_comm (1:ℝ)]
  exact a.le

/-- The increment in a cell. -/
def part (i : Fin (J + 2)) : Mt r := ∑ j, if p.cell J j = i then p.inc j else 0

theorem part_psd (i : Fin (J + 2)) : (p.part J i).PosSemidef := posSemidef_sum _ fun j _ => by
  split_ifs
  · exact p.inc_psd j
  · exact PosSemidef.zero

theorem at_node (i : Fin (J + 2)) : p.at' (node J i) = ∑ j, if p.cell J j ≤ i then p.inc j else 0 :=
  Finset.sum_congr rfl fun j _ => by simp only [p.cell_le J j i]

theorem part_step (i : Fin (J + 1)) : p.at' (node J i.succ) - p.at' (node J i.castSucc) = p.part J i.succ := by
  rw [at_node, at_node, part, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : p.cell J j ≤ i.castSucc
  · rw [if_pos a, if_pos (a.trans (Fin.castSucc_lt_succ).le), sub_self, if_neg fun h => ?_]
    rw [h] at a; exact absurd a (not_le.mpr Fin.castSucc_lt_succ)
  · rw [if_neg a, sub_zero]
    have b : i.succ ≤ p.cell J j := by rw [← Fin.castSucc_lt_iff_succ_le]; exact not_le.mp a
    by_cases c : p.cell J j ≤ i.succ
    · rw [if_pos c, if_pos (le_antisymm c b)]
    · rw [if_neg c, if_neg fun h => c h.le]

theorem node_zero : node J 0 = 0 := by simp [node]
theorem node_last : node J (Fin.last (J + 1)) = 1 := by
  rw [node, Fin.val_last]; exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J))

theorem at_one : p.at' 1 = p.q (Fin.last p.l) := Gibbs.at_last p fun j => (p.below j).le

theorem node_lt {i k : Fin (J + 2)} (h : i < k) : node J i < node J k := by
  have c : (0:ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) c

/-- **The path with `J + 1` steps of equal length** and the values at their left ends. -/
def grid : Path r where
  l := J
  s i := node J i.castSucc
  q i := p.at' (node J i.castSucc)
  start := node_zero J
  increasing i k h := node_lt J (Fin.castSucc_lt_castSucc_iff.mpr h)
  below i := (node_lt J (Fin.castSucc_lt_last i)).trans_eq (node_last J)
  psd := by rw [Fin.castSucc_zero, node_zero, Gibbs.at_zero]; exact p.psd
  mono i := by
    have := p.part_step J i.castSucc
    rw [Fin.succ_castSucc] at this
    rw [this]; exact p.part_psd J _
  last := by
    have := p.part_step J (Fin.last J)
    rw [Fin.succ_last, node_last, at_one] at this
    have e : 1 - p.at' (node J (Fin.last J).castSucc) = (1 - p.q (Fin.last p.l)) + p.part J (Fin.last (J + 1)) := by rw [← this]; abel
    rw [e]; exact p.last.add_posSemidef (p.part_psd J _)

theorem grid_last : 1 - (p.grid J).q (Fin.last J) = p.part J (Fin.last (J + 1)) + (1 - p.q (Fin.last p.l)) := by
  have := p.part_step J (Fin.last J)
  rw [Fin.succ_last, node_last, at_one] at this
  rw [← this]; change 1 - p.at' _ = _; abel

theorem grid_inc (i : Fin (J + 1)) : (p.grid J).inc i = p.part J i.castSucc := by
  refine Fin.cases ?_ (fun i => ?_) i
  · change p.at' (node J (Fin.castSucc 0)) = _
    rw [at_node, part]
    exact Finset.sum_congr rfl fun j _ => if_congr Fin.le_zero_iff rfl rfl
  · have := p.part_step J i.castSucc
    rw [Fin.succ_castSucc] at this
    exact this

theorem cell_zero {j : Fin (p.l + 1)} (h : p.s j = 0) : node J (p.cell J j) = 0 := by
  have : p.cell J j ≤ 0 := (p.cell_le J j 0).mpr (by rw [h, node_zero])
  rw [Fin.le_zero_iff.mp this, node_zero]

/-- **The cost does not go up on the grid.** -/
theorem grid_A : (p.grid J).A ≤ p.A := by
  have e : (p.grid J).paid = folded pay (fun j => node J (p.cell J j)) p.inc (1 - p.q (Fin.last p.l), Real.log (1 - p.q (Fin.last p.l)).det) := by
    rw [folded_group (G := fun _ => True) (fun _ _ _ _ _ => True.intro) (fun s a b z _ _ _ => pay_add s a b z) (fun s z _ => pay_none s z) (node J) (node_nonneg J) (p.cell J) (p.cell_mono J) p.inc p.inc_psd True.intro,
      folded_last, node_last]
    have t : pay 1 (p.part J (Fin.last (J + 1))) (1 - p.q (Fin.last p.l), Real.log (1 - p.q (Fin.last p.l)).det) = (1 - (p.grid J).q (Fin.last J), Real.log (1 - (p.grid J).q (Fin.last J)).det) := by
      rw [grid_last, pay]
      refine Prod.ext ?_ ?_
      · simp only [one_smul]; abel
      · simp only [one_smul, div_one]; rw [add_comm (p.part J _)]; ring
    change _ = folded pay (fun i : Fin (J + 1) => node J i.castSucc) (fun i => p.part J i.castSucc) (pay 1 (p.part J (Fin.last (J + 1))) _)
    rw [t, paid]
    congr 1
    funext i; exact p.grid_inc J i
  obtain ⟨a, b, c⟩ := folded_pay p.inc_psd p.s_nonneg (p.le_node J) (fun j h => p.cell_zero J h) p.last (Real.log (1 - p.q (Fin.last p.l)).det)
  rw [← e] at b c
  change p.paid.1.PosDef at a
  have q0 : (p.grid J).q 0 = p.q 0 := by
    change p.at' (node J (Fin.castSucc 0)) = _
    rw [Fin.castSucc_zero, node_zero, Gibbs.at_zero]
  have t := trace_mul_nonneg (Matrix.le_iff.mp (Scale.inv_mono a b)) p.psd
  rw [Matrix.sub_mul, trace_sub] at t
  have x := p.A_paid
  have y := (p.grid J).A_paid
  rw [q0] at y
  change (p.grid J).paid.2 ≤ p.paid.2 at c
  linarith

/-- **The row term goes up by at most `r L² / (2 J)` on the grid.** -/
theorem grid_chain {L b : ℝ} {f : Ev r → ℝ} (hf : Tame L b f) (x : Ev r) : chain (p.grid J).steps f x ≤ chain p.steps f x + r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) := by
  have c : (0:ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
  have g1 (a : Mt r) : Good [((1:ℝ), gau a)] := fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact ⟨zero_le_one, inferInstance⟩
  set h : Ev r → ℝ := climb 1 (1 - p.q (Fin.last p.l)) f with hh
  have th : Tame L b h := lm_tame hf zero_le_one _
  have e0 : chain p.steps f = chain (List.ofFn fun j => (p.s j, gau (p.inc j))) h := chain_append _ _ f
  have e1 : chain (p.grid J).steps f = folded climb (fun j => node J (p.cell J j)) p.inc h := by
    have grp := folded_group (op := climb) (G := Tame L b) (fun s a z hs hz => lm_tame hz hs _) (fun s a b z ha hb hz => climb_add hz s ha hb) (fun s z hz => climb_none hz s) (node J) (node_nonneg J) (p.cell J) (p.cell_mono J) p.inc p.inc_psd th
    rw [grp, folded_last, node_last]
    have t : climb 1 (p.part J (Fin.last (J + 1))) h = climb 1 (1 - (p.grid J).q (Fin.last J)) f := by
      rw [grid_last, climb_add hf 1 (p.part_psd J _) p.last.posSemidef]
    change _ = folded climb (fun i : Fin (J + 1) => node J i.castSucc) (fun i => p.part J i.castSucc) (climb 1 (p.part J (Fin.last (J + 1))) h)
    rw [t, ← chain_folded]
    refine (chain_append _ _ f).trans ?_
    exact congrArg (fun q : Fin (J + 1) → Mt r => chain (List.ofFn fun i : Fin (J + 1) => (node J i.castSucc, gau (q i))) (climb 1 (1 - (p.grid J).q (Fin.last J)) f)) (funext fun i => p.grid_inc J i)
  rw [e1, ← chain_folded, e0]
  refine (chain_more th p.inc_psd p.s_nonneg (p.le_node J) (fun j => node_le J _) x).trans (add_le_add le_rfl ?_)
  calc ∑ j, (node J (p.cell J j) - p.s j) * (L ^ 2 * (p.inc j).trace / 2) ≤ ∑ j, 1 / ((J + 1 : ℕ) : ℝ) * (L ^ 2 * (p.inc j).trace / 2) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (p.node_near J j) (by have := (p.inc_psd j).trace_nonneg; positivity)
    _ = L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) * (p.q (Fin.last p.l)).trace := by
        rw [← Finset.mul_sum, ← p.sum_inc, trace_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp
    _ ≤ L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) * r := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := p.last.posSemidef.trace_nonneg
        rw [trace_sub, trace_one, Fintype.card_fin] at this
        linarith
    _ = _ := by ring
end Path
end Projection.Law

namespace Projection.Gibbs
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B α : ℝ}

/-- The step paths with `J` steps of length `1 / J`. -/
abbrev EqualPath (r J : ℕ) := {p : Law.Path r // p.l + 1 = J ∧ ∀ j, p.s j = (j : ℕ) / (J : ℝ)}

/-- **Theorem 1, steps of equal length.** With `J` steps of length `1 / J` the infimum goes up by at
most `α r L² / (2 J)`. -/
theorem equal_steps (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) (α0 : 0 ≤ α) {J : ℕ} (hJ : 0 < J) :
    infimum F ν α ≤ ⨅ p : EqualPath r J, p.1.A + α * rowterm F ν p.1 ∧
      ⨅ p : EqualPath r J, p.1.A + α * rowterm F ν p.1 ≤ infimum F ν α + α * r * L ^ 2 / (2 * J) := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
  let g (p : Law.Path r) : EqualPath r (J + 1) := ⟨p.grid J, rfl, fun _ => rfl⟩
  have : Nonempty (Law.Path r) := ⟨Law.Path.trivial r⟩
  have : Nonempty (EqualPath r (J + 1)) := ⟨g (Law.Path.trivial r)⟩
  have bd := infimum_bdd (ν := ν) hF α0
  have bd' : BddBelow (range fun p : EqualPath r (J + 1) => p.1.A + α * rowterm F ν p.1) := bd.mono (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  refine ⟨le_ciInf fun p => ciInf_le bd p.1, ?_⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun p => ?_
  rw [sub_le_iff_le_add]
  refine (ciInf_le bd' (g p)).trans ?_
  have a := p.grid_A J
  have b : rowterm F ν (p.grid J) ≤ rowterm F ν p + r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) := by
    have i := (rowterm_int (ν := ν) mF hF p).add (integrable_const (r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ))))
    refine (integral_mono (rowterm_int mF hF (p.grid J)) i fun y => p.grid_chain J (hF y) 0).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (rowterm_int mF hF p) (integrable_const _)]
    simp [rowterm]
  have c := mul_le_mul_of_nonneg_left b α0
  change (p.grid J).A + α * rowterm F ν (p.grid J) ≤ _
  have e : α * (r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ))) = α * r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) := by ring
  rw [mul_add, e] at c
  linarith
end Projection.Gibbs
#print axioms Projection.Law.price_down
#print axioms Projection.Law.Path.grid_A
#print axioms Projection.Gibbs.equal_steps
