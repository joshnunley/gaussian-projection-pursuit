import MassShift
import PathCost
/-! **Steps grouped into cells.** A step path has the same row term and the same cost when steps of
equal mass are put together. Both are folds over the list of steps, and the two folds have the same
two properties. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
section fold
variable {r : ℕ} {S : Type*} (op : ℝ → Mt r → S → S)

/-- The fold over a list of masses and increments, from the last one to the first one. -/
def folded : {n : ℕ} → (Fin n → ℝ) → (Fin n → Mt r) → S → S
  | 0, _, _, z => z
  | _ + 1, s, a, z => op (s 0) (a 0) (folded (fun j => s j.succ) (fun j => a j.succ) z)

variable {op} {G : S → Prop} (keep : ∀ s a z, 0 ≤ s → G z → G (op s a z)) (add : ∀ s a b z, a.PosSemidef → b.PosSemidef → G z → op s (a + b) z = op s a (op s b z)) (none : ∀ s z, G z → op s 0 z = z)
include keep

theorem folded_keep : ∀ {n : ℕ} (s : Fin n → ℝ) (_ : ∀ j, 0 ≤ s j) (a : Fin n → Mt r) {z : S}, G z → G (folded op s a z)
  | 0, _, _, _, _, h => h
  | _ + 1, _, hs, _, _, h => keep _ _ _ (hs 0) (folded_keep _ (fun j => hs j.succ) _ h)

include add none

/-- One more increment in a cell, when the cells before it are empty. -/
theorem folded_bump : ∀ {J : ℕ} (t : Fin J → ℝ) (_ : ∀ i, 0 ≤ t i) (b : Fin J → Mt r) (_ : ∀ i, (b i).PosSemidef) (c : Fin J) (_ : ∀ i < c, b i = 0) {a : Mt r} (_ : a.PosSemidef) {z : S} (_ : G z),
    folded op t (fun i => (if c = i then a else 0) + b i) z = op (t c) a (folded op t b z)
  | 0, _, _, _, _, c, _, _, _, _, _ => c.elim0
  | J + 1, t, ht, b, hb, c, hc, a, ha, z, hz => by
    have g := folded_keep keep (fun j : Fin J => t j.succ) (fun j => ht j.succ) (fun j => b j.succ) hz
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩
    · have e : (fun j : Fin J => (if (0 : Fin (J + 1)) = j.succ then a else 0) + b j.succ) = fun j => b j.succ := by
        funext j; rw [if_neg (Fin.succ_ne_zero j).symm, zero_add]
      rw [folded, folded, e, if_pos rfl, add _ _ _ _ ha (hb 0) g]
    · have e : (fun j : Fin J => (if c.succ = j.succ then a else 0) + b j.succ) = fun j => (if c = j then a else 0) + b j.succ := by
        funext j; simp only [Fin.succ_inj]
      have z0 : b 0 = 0 := hc 0 (Fin.succ_pos c)
      rw [folded, folded, e, folded_bump (fun j => t j.succ) (fun j => ht j.succ) (fun j => b j.succ) (fun j => hb _) c (fun i hi => hc _ (Fin.succ_lt_succ_iff.mpr hi)) ha hz, if_neg (Fin.succ_ne_zero c), z0, zero_add,
        none _ _ g, none _ _ (keep _ _ _ (ht _) g)]

theorem folded_none : ∀ {J : ℕ} (t : Fin J → ℝ) {z : S} (_ : G z), folded op t (fun _ => 0) z = z
  | 0, _, _, _ => rfl
  | J + 1, t, z, hz => by rw [folded, folded_none (fun j => t j.succ) hz, none _ _ hz]

/-- **Steps may be grouped.** -/
theorem folded_group {J : ℕ} (t : Fin J → ℝ) (ht : ∀ i, 0 ≤ t i) : ∀ {n : ℕ} (φ : Fin n → Fin J) (_ : Monotone φ) (a : Fin n → Mt r) (_ : ∀ j, (a j).PosSemidef) {z : S} (_ : G z),
    folded op (fun j => t (φ j)) a z = folded op t (fun i => ∑ j, if φ j = i then a j else 0) z
  | 0, φ, _, a, _, z, hz => by
    have e : (fun i => ∑ j : Fin 0, if φ j = i then a j else 0) = fun _ : Fin J => (0 : Mt r) := by funext i; simp
    rw [e, folded_none keep add none t hz]; rfl
  | n + 1, φ, hφ, a, ha, z, hz => by
    have psd (i : Fin J) : (∑ j : Fin n, if φ j.succ = i then a j.succ else 0).PosSemidef := posSemidef_sum _ fun j _ => by
      split_ifs
      · exact ha _
      · exact PosSemidef.zero
    rw [folded, folded_group t ht (fun j => φ j.succ) (fun i j h => hφ (Fin.succ_le_succ_iff.mpr h)) (fun j => a j.succ) (fun j => ha _) hz,
      ← folded_bump keep add none t ht _ psd (φ 0) (fun i hi => Finset.sum_eq_zero fun j _ => if_neg fun h => absurd (hφ (Fin.zero_le j.succ)) (by rw [h]; exact not_le.mpr hi)) (ha 0) hz]
    congr 1
    funext i
    rw [Fin.sum_univ_succ]

omit keep add none in
theorem folded_last : ∀ {J : ℕ} (t : Fin (J + 1) → ℝ) (b : Fin (J + 1) → Mt r) (z : S), folded op t b z = folded op (fun i : Fin J => t i.castSucc) (fun i => b i.castSucc) (op (t (Fin.last J)) (b (Fin.last J)) z)
  | 0, _, _, _ => rfl
  | J + 1, t, b, z => by
    rw [folded, folded_last (fun j => t j.succ) (fun j => b j.succ) z]; rfl
end fold

/-! ### The row term -/
section row
variable {r : ℕ} {L b : ℝ} {f : Ev r → ℝ}

/-- One step of the recursion. -/
def climb (s : ℝ) (a : Mt r) (f : Ev r → ℝ) : Ev r → ℝ := fun x => lm s (gau a) fun g => f (x + g)

theorem climb_add {f : Ev r → ℝ} (hf : Tame L b f) (s : ℝ) {a c : Mt r} (ha : a.PosSemidef) (hc : c.PosSemidef) : climb s (a + c) f = climb s a (climb s c f) := by
  funext x
  have h := lm_conv (m := s) (γ₁ := gau a) (γ₂ := gau c) (hf.bdd_shift x)
  simp only [← add_assoc] at h
  rw [climb, climb, ← gau_conv ha hc, ← h]; rfl

theorem climb_none {f : Ev r → ℝ} (hf : Tame L b f) (s : ℝ) : climb s 0 f = f := by
  funext x
  rw [climb, gau_zero, lm_dirac s (hf.bdd_shift x).1, add_zero]

theorem chain_folded : ∀ {n : ℕ} (s : Fin n → ℝ) (a : Fin n → Mt r) (f : Ev r → ℝ), chain (List.ofFn fun j => (s j, gau (a j))) f = folded climb s a f
  | 0, _, _, _ => rfl
  | n + 1, s, a, f => by rw [List.ofFn_succ, chain, folded, chain_folded]; rfl
end row

/-! ### The cost -/
section cost
variable {r : ℕ}

/-- One step of the cost. The state is a matrix and a number. -/
def pay (s : ℝ) (a : Mt r) (z : Mt r × ℝ) : Mt r × ℝ := (z.1 + s • a, z.2 + (Real.log (z.1 + s • a).det - Real.log z.1.det) / s)

theorem pay_add (s : ℝ) (a c : Mt r) (z : Mt r × ℝ) : pay s (a + c) z = pay s a (pay s c z) := by
  have e : z.1 + s • (a + c) = z.1 + s • c + s • a := by rw [smul_add]; abel
  rw [pay, pay, pay, e]
  refine Prod.ext rfl ?_
  simp only; ring

theorem pay_none (s : ℝ) (z : Mt r × ℝ) : pay s 0 z = z := by simp [pay]

theorem pay_zero (a : Mt r) (z : Mt r × ℝ) : pay 0 a z = z := by simp [pay]
end cost
end Projection.Law
#print axioms Projection.Law.folded_group
#print axioms Projection.Law.climb_add
