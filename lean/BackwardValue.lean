import ScheduleForm
import StepCoefficients
import OverlapLaw
/-! **The backward calculation of formula (25)** for step coefficients, and the formula for bounded
Lipschitz scores, for every overlap, singular or not. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {k r : ℕ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The terminal function `f_y(1, x) = sup_z {h(y, x + z) - zᵀ C⁻¹ z / 2}`. -/
def terminal (C : Mt r) (h : Joint Y r → ℝ) (y : Y) (x : Ev r) : ℝ := ⨆ z : Ev r, (h (toLp 2 (y, x + z)) - ⟪z, act C⁻¹ z⟫ / 2)

theorem act_inv {C : Mt r} (hC : C.PosDef) (v : Ev r) : act C⁻¹ (act C v) = v ∧ act C (act C⁻¹ v) = v := by
  have d : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  constructor
  · rw [← act_mul, nonsing_inv_mul _ d, act, map_one]; rfl
  · rw [← act_mul, mul_nonsing_inv _ d, act, map_one]; rfl

theorem terminal_eq {C : Mt r} (hC : C.PosDef) (h : Joint Y r → ℝ) (y : Y) (x : Ev r) : terminal C h y x = push C h (toLp 2 (y, x)) := by
  have s : Function.Surjective fun v : Ev r => act C v := fun z => ⟨act C⁻¹ z, (act_inv hC z).2⟩
  rw [terminal, push, ← s.iSup_comp]
  refine iSup_congr fun v => ?_
  rw [gain, shift_eq, (act_inv hC v).1, real_inner_comm]

/-! Bounded measurable functions along a chain. -/
section bounded
variable {A : Type*} [MeasurableSpace A]

theorem lm_joint {F : Type*} [MeasurableSpace F] {m : ℝ} {γ : Measure F} [IsProbabilityMeasure γ] {f : A × F → ℝ} (hf : Measurable f) : Measurable fun a => lm m γ fun g => f (a, g) := by
  unfold lm
  split_ifs
  · exact hf.stronglyMeasurable.integral_prod_right'.measurable
  · exact ((((hf.const_mul m).exp).stronglyMeasurable.integral_prod_right').measurable.log).const_mul _

theorem chain_joint {l : List (ℝ × Measure (Ev r))} (hl : Good l) {f : A → Ev r → ℝ} (hf : Measurable (Function.uncurry f)) {B : ℝ} (hB : ∀ a x, |f a x| ≤ B) :
    Measurable (Function.uncurry fun a => chain l (f a)) ∧ ∀ a x, |chain l (f a) x| ≤ B := by
  induction l with
  | nil => exact ⟨hf, hB⟩
  | cons s l ih =>
    have p := (hl s List.mem_cons_self).2
    obtain ⟨m, b⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    constructor
    · have c : Measurable fun q : (A × Ev r) × Ev r => chain l (f q.1.1) (q.1.2 + q.2) :=
        m.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd))
      exact lm_joint c
    · intro a x
      exact lm_bound (hl s List.mem_cons_self).1 ⟨m.comp (measurable_const.prodMk (measurable_const.add measurable_id)), B, fun g => b _ _⟩ fun g => b _ _

theorem chain_mono {l : List (ℝ × Measure (Ev r))} (hl : Good l) {f g : Ev r → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) (x : Ev r) : chain l f x ≤ chain l g x := by
  induction l generalizing x with
  | nil => exact h x
  | cons s l ih =>
    have p := (hl s List.mem_cons_self).2
    have hl' : Good l := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have b {f : Ev r → ℝ} (hf : Bdd f) : Bdd fun g => chain l f (x + g) := by
      obtain ⟨m, B, hB⟩ := hf
      obtain ⟨m', b'⟩ := chain_joint (A := Unit) hl' (f := fun _ => f) (m.comp measurable_snd) fun _ => hB
      exact ⟨m'.comp (measurable_const.prodMk (measurable_const.add measurable_id) : Measurable fun g : Ev r => ((), x + g)), B, fun g => b' () _⟩
    have a := lm_le (c := 0) (γ := s.2) (hl s List.mem_cons_self).1 (b hf) (b hg) fun g => by rw [add_zero]; exact ih hl' _
    rwa [add_zero] at a
end bounded

/-- Bounded and continuous, with a real bound. -/
structure Mild (B : ℝ) (h : Joint Y r → ℝ) : Prop where
  cont : Continuous h
  bdd : ∀ x, |h x| ≤ B

theorem _root_.Projection.Law.BL.mild {L B : ℝ} {h : Joint Y r → ℝ} (hh : BL L B h) : Mild B h := ⟨hh.lipschitz.continuous, hh.bdd⟩

section terminal
variable {C : Mt r} {B B' : ℝ} {h h' : Joint Y r → ℝ}

theorem terminal_bdd (hC : C.PosDef) (hh : Mild B h) (y : Y) (x : Ev r) : BddAbove (range fun z : Ev r => h (toLp 2 (y, x + z)) - ⟪z, act C⁻¹ z⟫ / 2) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨z, rfl⟩
  have a := (abs_le.mp (hh.bdd (toLp 2 (y, x + z)))).2
  have b := act_nonneg hC.inv.posSemidef z
  simp only
  linarith

theorem terminal_abs (hC : C.PosDef) (hh : Mild B h) (y : Y) (x : Ev r) : |terminal C h y x| ≤ B := by
  refine abs_le.mpr ⟨?_, ciSup_le fun z => ?_⟩
  · have a := le_ciSup (terminal_bdd hC hh y x) 0
    have b := (abs_le.mp (hh.bdd (toLp 2 (y, x)))).1
    simp only [add_zero, inner_zero_left, zero_div, sub_zero] at a
    exact b.trans a
  · have a := (abs_le.mp (hh.bdd (toLp 2 (y, x + z)))).2
    have b := act_nonneg hC.inv.posSemidef z
    linarith

theorem terminal_meas (hC : C.PosDef) (hh : Mild B h) : Measurable (Function.uncurry (terminal C h)) := by
  have l : LowerSemicontinuous fun q : Y × Ev r => ⨆ z : Ev r, (h (toLp 2 (q.1, q.2 + z)) - ⟪z, act C⁻¹ z⟫ / 2) := by
    refine lowerSemicontinuous_ciSup (fun q => terminal_bdd hC hh q.1 q.2) fun z => Continuous.lowerSemicontinuous ?_
    refine (hh.cont.comp ?_).sub continuous_const
    exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  exact l.measurable

theorem terminal_mono (hC : C.PosDef) (hh' : Mild B' h') (le : ∀ x, h x ≤ h' x) (y : Y) (x : Ev r) : terminal C h y x ≤ terminal C h' y x :=
  ciSup_mono (terminal_bdd hC hh' y x) fun _ => sub_le_sub_right (le _) _
end terminal

namespace Coefficients
variable {Q : Mt r} (P : Coefficients Q)

/-- The backward calculation `f_y(0, x)`: the logarithmic mean of mass `λ` with the covariance of each
interval in turn, from the last interval to the first. -/
def back (h : Joint Y r → ℝ) (y : Y) : Ev r → ℝ := chain (coarse P.lam P.jump P.m) (terminal P.C h y)

theorem good : Good (coarse P.lam P.jump P.m) := coarse_good P.nonneg _ _

variable {E : Type*} [MeasurableSpace E] (η : Measure E) [IsProbabilityMeasure η] (φ : (Fin k → ℝ) → E → Y) (α : ℝ)

/-- The expression in formula (25), `E f_Y(0, Rᵀ G) + (2 α)⁻¹ ∫₀¹ tr [M (C + ∫ₜ¹ λ M)⁻¹] dt`. -/
def reward (h : Joint Y r → ℝ) (R : Matrix (Fin k) (Fin r) ℝ) : ℝ :=
  ∫ p : E × (Fin k → ℝ), P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) ∂(η.prod (gauss (Fin k))) + (2 * α)⁻¹ * P.cost

variable {η φ} {B B' : ℝ} {h h' : Joint Y r → ℝ}

theorem back_meas (hφ : Measurable (Function.uncurry φ)) (hh : Mild B h) (R : Matrix (Fin k) (Fin r) ℝ) :
    Measurable (fun p : E × (Fin k → ℝ) => P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2))) ∧ ∀ p : E × (Fin k → ℝ), |P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2))| ≤ B := by
  obtain ⟨m, b⟩ := chain_joint P.good (terminal_meas P.pos hh) (terminal_abs P.pos hh)
  have s : Measurable fun p : E × (Fin k → ℝ) => (toLp 2 (Rᵀ *ᵥ p.2) : Ev r) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp measurable_snd
  exact ⟨m.comp ((hφ.comp measurable_swap).prodMk s), fun p => b _ _⟩

theorem back_int (hφ : Measurable (Function.uncurry φ)) (hh : Mild B h) (R : Matrix (Fin k) (Fin r) ℝ) :
    Integrable (fun p : E × (Fin k → ℝ) => P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2))) (η.prod (gauss (Fin k))) :=
  Integrable.of_bound (P.back_meas hφ hh R).1.aestronglyMeasurable B (Eventually.of_forall (P.back_meas hφ hh R).2)

/-- A larger score gives a larger expression. -/
theorem reward_mono (hφ : Measurable (Function.uncurry φ)) (hh : Mild B h) (hh' : Mild B' h') (le : ∀ x, h x ≤ h' x) (R : Matrix (Fin k) (Fin r) ℝ) : P.reward η φ α h R ≤ P.reward η φ α h' R := by
  refine add_le_add (integral_mono (P.back_int hφ hh R) (P.back_int hφ hh' R) fun p => ?_) le_rfl
  have b {B : ℝ} {h : Joint Y r → ℝ} (hh : Mild B h) : Bdd (terminal P.C h (φ p.2 p.1)) :=
    ⟨(terminal_meas P.pos hh).comp (measurable_const.prodMk measurable_id), B, terminal_abs P.pos hh _⟩
  exact chain_mono P.good (b hh) (b hh') (terminal_mono P.pos hh' le _) _
end Coefficients

/-! The change of variables. -/
section change
variable {T : Mt r}

theorem lm_map {F G : Type*} [MeasurableSpace F] [MeasurableSpace G] (m : ℝ) (γ : Measure F) {a : F → G} (ha : Measurable a) {u : G → ℝ} (hu : Measurable u) : lm m (γ.map a) u = lm m γ fun g => u (a g) := by
  unfold lm
  rw [integral_map ha.aemeasurable hu.aestronglyMeasurable, integral_map ha.aemeasurable (hu.const_mul m).exp.aestronglyMeasurable]

theorem chain_image (hT : T.IsHermitian) {a : ℕ → Mt r} (ha : ∀ j, (a j).PosSemidef) {lam : ℕ → ℝ} (hl : ∀ j, 0 ≤ lam j) {f : Ev r → ℝ} {L B : ℝ} (hf : Tame L B f) (x₀ : Ev r) (js : List ℕ) (y : Ev r) :
    chain (js.map fun j => (lam j, gau (T * a j * T))) f (x₀ + act T y) = chain (js.map fun j => (lam j, gau (a j))) (fun z => f (x₀ + act T z)) y := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have g : Good (js.map fun j => (lam j, gau (T * a j * T))) := fun s hs => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      exact ⟨hl i, inferInstance⟩
    simp only [List.map_cons, chain]
    rw [← gau_map (ha j) hT, lm_map _ _ (act T).continuous.measurable ((chain_tame hf g).bdd_shift _).1]
    congr 1
    funext z
    rw [add_assoc, ← map_add]
    exact ih _
end change

section overlap
variable {R : Matrix (Fin k) (Fin r) ℝ} {L B : ℝ} {h : Joint Y r → ℝ}

theorem blend_apply (R : Matrix (Fin k) (Fin r) ℝ) (θ : Mark k Y) (z : Ev r) : blend R (toLp 2 (θ, z)) = toLp 2 (θ.snd, toLp 2 (Rᵀ *ᵥ θ.fst.ofLp) + act (remnant R) z) := rfl

theorem blend_sub (R : Matrix (Fin k) (Fin r) ℝ) (x y : Joint (Mark k Y) r) : blend R x - blend R y = blend R (x - y) := by
  have a (x : Joint (Mark k Y) r) : blend R x = toLp 2 (x.fst.snd, toLp 2 (Rᵀ *ᵥ x.fst.fst.ofLp) + act (remnant R) x.snd) := rfl
  rw [a, a, a, ← WithLp.toLp_sub, Prod.mk_sub_mk]
  congr 2
  rw [WithLp.sub_snd, map_sub, WithLp.sub_fst, WithLp.sub_fst, WithLp.ofLp_sub, mulVec_sub, WithLp.toLp_sub]
  abel

theorem blend_BL (R : Matrix (Fin k) (Fin r) ℝ) (hL : 0 ≤ L) (hh : BL L B h) : BL (L * (1 + ‖Rᵀ‖ + ‖remnant R‖)) B fun x => h (blend R x) where
  lip x y := by
    refine (hh.lip _ _).trans (add_le_add le_rfl ?_)
    rw [dist_eq_norm, dist_eq_norm, blend_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (blend_norm R _) hL
  bdd x := hh.bdd _

theorem remnant_herm (R : Matrix (Fin k) (Fin r) ℝ) : (remnant R).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem act_room (T C : Mt r) (δ : ℝ) (v : Ev r) : act (T * C * T + δ • 1) v = act T (act C (act T v)) + δ • v := by
  have a : act (T * C * T + δ • 1) = act (T * C * T) + δ • act 1 := by rw [act, map_add, map_smul]
  rw [a, _root_.add_apply, act_mul, act_mul, _root_.smul_apply, act, act, act, map_one]
  rfl

theorem room_bound {a b c n L δ q : ℝ} (hδ : 0 ≤ δ) (h1 : a ≤ b + L * (δ * n)) (h2 : b - q / 2 ≤ c) : a - (q + δ * n ^ 2) / 2 ≤ c + δ * L ^ 2 / 2 := by
  nlinarith [mul_nonneg hδ (sq_nonneg (n - L))]

/-- One terminal shift after the congruence, against a shift before it. -/
theorem shift_compress (hh : BL L B h) {T : Mt r} (hT : T.IsHermitian) (C : Mt r) {δ : ℝ} (hδ : 0 < δ) (y : Y) (x v : Ev r) {c : ℝ}
    (a : h (toLp 2 (y, x + act T (act C (act T v)))) - ⟪act T v, act C (act T v)⟫ / 2 ≤ c) : gain (T * C * T + δ • 1) h (toLp 2 (y, x)) v ≤ c + δ * L ^ 2 / 2 := by
  have i : ⟪v, act T (act C (act T v)) + δ • v⟫ = ⟪act T v, act C (act T v)⟫ + δ * ‖v‖ ^ 2 := by
    rw [inner_add_right, ← act_symm hT, inner_smul_right, real_inner_self_eq_norm_sq]
  have b := hh.lip (toLp 2 (y, x + (act T (act C (act T v)) + δ • v))) (toLp 2 (y, x + act T (act C (act T v))))
  have n : x + (act T (act C (act T v)) + δ • v) - (x + act T (act C (act T v))) = δ • v := by abel
  rw [dist_score, n, norm_smul, Real.norm_of_nonneg hδ.le] at b
  rw [gain, shift_eq, act_room, i]
  exact room_bound hδ.le b a

/-- The terminal function after the congruence, with extra room, against the one before it. -/
theorem terminal_compress (hL : 0 ≤ L) (hh : BL L B h) {C : Mt r} (hC : C.PosDef) {δ : ℝ} (hδ : 0 < δ) (hC' : (remnant R * C * remnant R + δ • 1).PosDef) (θ : Mark k Y) (z : Ev r) :
    terminal (remnant R * C * remnant R + δ • 1) h θ.snd (toLp 2 (Rᵀ *ᵥ θ.fst.ofLp) + act (remnant R) z) ≤ push C (fun x => h (blend R x)) (toLp 2 (θ, z)) + δ * L ^ 2 / 2 := by
  have g := blend_BL R hL hh
  have a (w : Ev r) : gain C (fun x => h (blend R x)) (toLp 2 (θ, z)) w ≤ push C (fun x => h (blend R x)) (toLp 2 (θ, z)) := le_push hC.posSemidef g _ w
  have e (w : Ev r) : gain C (fun x => h (blend R x)) (toLp 2 (θ, z)) w = h (toLp 2 (θ.snd, toLp 2 (Rᵀ *ᵥ θ.fst.ofLp) + act (remnant R) z + act (remnant R) (act C w))) - ⟪w, act C w⟫ / 2 := by
    rw [gain, shift_eq, blend_apply, map_add, add_assoc]
  rw [terminal_eq hC', push]
  refine ciSup_le fun v => ?_
  refine shift_compress hh (remnant_herm R).1 C hδ θ.snd _ v ?_
  exact (e _).symm.trans_le (a _)

/-- The terminal function before the congruence against the one after it. -/
theorem terminal_lift (hh : BL L B h) {C : Mt r} (hC : C.PosDef) {κ : ℝ} (hκ : 0 < κ) (θ : Mark k Y) (z : Ev r) :
    push (lifted (remnant R) C κ) (fun x => h (blend R x)) (toLp 2 (θ, z)) ≤ terminal C h θ.snd (toLp 2 (Rᵀ *ᵥ θ.fst.ofLp) + act (remnant R) z) := by
  set T := remnant R
  have hT : T.IsHermitian := (remnant_herm R).1
  have hW := lifted_pos hC hT hκ
  refine ciSup_le fun v => ?_
  rw [gain, shift_eq, blend_apply, map_add]
  set w := act (lifted T C κ) v with hw
  have a := le_ciSup (terminal_bdd hC hh.mild θ.snd (toLp 2 (Rᵀ *ᵥ θ.fst.ofLp) + act T z)) (act T w)
  have e : v = act (T * C⁻¹ * T) w + κ • w := by
    have := (act_inv hW v).2
    rw [act, map_add, map_smul, map_one] at this
    exact this.symm
  have i : ⟪v, w⟫ = ⟪act T w, act C⁻¹ (act T w)⟫ + κ * ‖w‖ ^ 2 := by
    conv_lhs => rw [e]
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, act_mul, act_mul, act_symm hT, real_inner_comm]
    rfl
  have p : 0 ≤ κ * ‖w‖ ^ 2 := by positivity
  rw [add_assoc] at a
  rw [i]
  refine le_trans ?_ a
  simp only
  linarith

variable {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η] {φ : (Fin k → ℝ) → E → Y} {α u : ℝ}

theorem value_mark (hφ : Measurable (Function.uncurry φ)) {H : Joint (Mark k Y) r → ℝ} (hH : BL L B H) {l : Steps r} (hl : Good l) :
    Law.value l (markLaw η φ) H = ∫ p, chain l (fun z => H (toLp 2 (tag φ p, z))) 0 ∂(η.prod (gauss (Fin k))) := by
  rw [Law.value, markLaw]
  exact integral_map (tag_meas hφ).aemeasurable (hH.recursion hl).lipschitz.continuous.aestronglyMeasurable

/-- **Every schedule gives coefficients** with nearly the same expression. -/
theorem coefficients_of_schedule (hr : 0 < r) (hφ : Measurable (Function.uncurry φ)) (hu : u ^ 2 = α⁻¹) (hR : R ∈ overlaps k r) (hL : 0 ≤ L) (hh : BL L B h) (S : Sched r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Coefficients (1 - Rᵀ * R), P.reward η φ α h R ≤ primal u (markLaw η φ) (fun x => h (blend R x)) S + δ * L ^ 2 / 2 := by
  set T := remnant R with hTd
  have hT : T.IsHermitian := (remnant_herm R).1
  have hm : 0 < S.m := Nat.pos_of_ne_zero fun h0 => by
    have a := S.sum
    rw [h0, Finset.sum_range_zero] at a
    have := congrFun (congrFun a ⟨0, hr⟩) ⟨0, hr⟩
    simp at this
  have hC' : (T * S.final * T + δ • 1).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul hδ).add_posSemidef (congr_psd S.pos.posSemidef hT)
  have sum : ∑ j ∈ Finset.range S.m, T * S.a j * T = 1 - Rᵀ * R := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, S.sum, Matrix.mul_one, remnant_sq hR]
  let P := Coefficients.ofJumps hm (fun j => T * S.a j * T) S.lam (T * S.final * T + δ • 1) (fun j => congr_psd (S.psd j) hT) S.nonneg S.mono hC' sum
  have hj : P.jump = fun j => T * S.a j * T := Coefficients.ofJumps_jump ..
  refine ⟨P, ?_⟩
  have c1 : P.cost ≤ S.budget := by
    rw [P.cost_eq]
    refine Finset.sum_le_sum fun j hj' => ?_
    have hjm : j < S.m := Finset.mem_range.mp hj'
    have pe : (∑ i ∈ Finset.range S.m, if i < j + 1 then 0 else S.lam i • S.a i).PosSemidef := posSemidef_sum _ fun i _ => by
      split_ifs
      · exact PosSemidef.zero
      · exact (S.psd i).smul (S.nonneg i)
    have a := segment_compress S.pos pe (S.psd j) hT (S.nonneg j) hδ
    have e1 : segment (S.final + ∑ i ∈ Finset.range S.m, if i < j + 1 then 0 else S.lam i • S.a i) (S.lam j) (S.a j) = ∫ t in (j:ℝ)..(j + 1), (S.price t * S.a j).trace := by
      rw [← S.inv_nat]
      exact (S.spend_eq hjm).symm
    have e2 : P.after j = T * S.final * T + δ • 1 + T * (∑ i ∈ Finset.range S.m, if i < j + 1 then 0 else S.lam i • S.a i) * T := by
      rw [Coefficients.after, hj, Finset.mul_sum, Finset.sum_mul]
      change T * S.final * T + δ • 1 + _ = _
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [Matrix.mul_zero, Matrix.zero_mul]
      · rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
    rw [e2, hj, ← e1]
    exact a
  have hH := blend_BL R hL hh
  have hp := push_BL S.pos.posSemidef hH
  have g := coarse_good S.nonneg S.a S.m
  have c2 : ∫ p : E × (Fin k → ℝ), P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) ∂(η.prod (gauss (Fin k))) ≤ Law.value (coarse S.lam S.a S.m) (markLaw η φ) (push S.final fun x => h (blend R x)) + δ * L ^ 2 / 2 := by
    rw [value_mark hφ hp g]
    have i1 := P.back_int (η := η) hφ hh.mild R
    have i2 : Integrable (fun p => chain (coarse S.lam S.a S.m) (fun z => push S.final (fun x => h (blend R x)) (toLp 2 (tag φ p, z))) 0) (η.prod (gauss (Fin k))) :=
      Integrable.of_bound ((hp.recursion g).lipschitz.continuous.measurable.comp (tag_meas hφ)).aestronglyMeasurable B (Eventually.of_forall fun p => (hp.recursion g).bdd _)
    have key (p : E × (Fin k → ℝ)) : P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) ≤ chain (coarse S.lam S.a S.m) (fun z => push S.final (fun x => h (blend R x)) (toLp 2 (tag φ p, z))) 0 + δ * L ^ 2 / 2 := by
      have t : Tame L B (terminal P.C h (φ p.2 p.1)) := by
        have := (push_BL P.pos.posSemidef hh).section (φ p.2 p.1)
        exact (funext fun x => terminal_eq P.pos h (φ p.2 p.1) x : terminal P.C h (φ p.2 p.1) = _) ▸ this
      have a := chain_image hT S.psd S.nonneg t (toLp 2 (Rᵀ *ᵥ p.2)) (List.range S.m) 0
      rw [map_zero, add_zero] at a
      have b : P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) = chain (coarse S.lam S.a S.m) (fun z => terminal P.C h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2) + act T z)) 0 := by
        rw [Coefficients.back, hj]
        exact a
      rw [b]
      have t' : Tame (L * ‖act T‖) B fun z => terminal P.C h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2) + act T z) := by
        refine ⟨fun x y => (t.lip _ _).trans (add_le_add le_rfl ?_), fun x => t.bdd _⟩
        rw [add_sub_add_left_eq_sub, ← map_sub, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((act T).le_opNorm _) hL
      exact Law.chain_le t' (hp.section (tag φ p)) g fun z => terminal_compress hL hh S.pos hδ hC' (tag φ p) (0 + z)
    calc _ ≤ ∫ p, (chain (coarse S.lam S.a S.m) (fun z => push S.final (fun x => h (blend R x)) (toLp 2 (tag φ p, z))) 0 + δ * L ^ 2 / 2) ∂(η.prod (gauss (Fin k))) := integral_mono i1 (i2.add (integrable_const _)) key
      _ = _ := by rw [integral_add i2 (integrable_const _)]; simp
  have c3 : (2 * α)⁻¹ * P.cost ≤ u ^ 2 / 2 * S.budget := by
    have e : (2 * α)⁻¹ = u ^ 2 / 2 := by rw [hu, mul_inv]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left c1 (by positivity)
  rw [Coefficients.reward, primal]
  linarith

/-- **Coefficients do no better than schedules.** -/
theorem schedule_of_coefficients (hφ : Measurable (Function.uncurry φ)) (hu : u ^ 2 = α⁻¹) (hR : R ∈ overlaps k r) (hL : 0 ≤ L) (hh : BL L B h) (P : Coefficients (1 - Rᵀ * R)) {v : ℝ}
    (hv : ∀ S : Sched r, v ≤ primal u (markLaw η φ) (fun x => h (blend R x)) S) : v ≤ P.reward η φ α h R := by
  set T := remnant R with hTd
  have hT : T.IsHermitian := (remnant_herm R).1
  obtain ⟨a, ha, hab, hs⟩ := root_split (remnant_herm R) P.count_pos P.jump_psd (P.total.trans (remnant_sq hR).symm)
  have hab' (j) (hj : j ∈ Finset.range P.m) : T * a j * T = P.jump j := hab j hj
  let S (κ : ℝ) (hκ : 0 < κ) : Sched r := ⟨P.m, a, P.lam, lifted T P.C κ, ha, hs, P.nonneg, P.mono, (lifted_pos P.pos hT hκ).inv⟩
  have hH := blend_BL R hL hh
  let G (κ : ℝ) : ℝ := ∑ j ∈ Finset.range P.m, segment (lifted T P.C κ + ∑ i ∈ Finset.range P.m, if i < j + 1 then 0 else P.lam i • a i) (P.lam j) (a j)
  have b1 (κ) (hκ : 0 < κ) : (S κ hκ).budget = G κ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (S κ hκ).spend_eq (Finset.mem_range.mp hj)
    rw [Sched.inv_nat] at this
    exact this
  have lim : Tendsto G (𝓝[>] 0) (𝓝 P.cost) := by
    rw [P.cost_eq]
    refine tendsto_finsetSum _ fun j hj => ?_
    have pe : (∑ i ∈ Finset.range P.m, if i < j + 1 then 0 else P.lam i • a i).PosSemidef := posSemidef_sum _ fun i _ => by
      split_ifs
      · exact PosSemidef.zero
      · exact (ha i).smul (P.nonneg i)
    have t := segment_lift P.pos pe (ha j) hT (P.nonneg j)
    have e : P.C + T * (∑ i ∈ Finset.range P.m, if i < j + 1 then 0 else P.lam i • a i) * T = P.after j := by
      rw [Coefficients.after, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs
      · rw [Matrix.mul_zero, Matrix.zero_mul]
      · rw [Matrix.mul_smul, Matrix.smul_mul, hab' i hi]
    rw [e, hab' j hj] at t
    exact t
  have g := coarse_good P.nonneg a P.m
  have b2 (κ) (hκ : 0 < κ) : Law.value (coarse P.lam a P.m) (markLaw η φ) (push (lifted T P.C κ) fun x => h (blend R x)) ≤ ∫ p : E × (Fin k → ℝ), P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) ∂(η.prod (gauss (Fin k))) := by
    have hq : (lifted T P.C κ).PosDef := (lifted_pos P.pos hT hκ).inv
    have hp := push_BL hq.posSemidef hH
    rw [value_mark hφ hp g]
    have i1 := P.back_int (η := η) hφ hh.mild R
    have i2 : Integrable (fun p => chain (coarse P.lam a P.m) (fun z => push (lifted T P.C κ) (fun x => h (blend R x)) (toLp 2 (tag φ p, z))) 0) (η.prod (gauss (Fin k))) :=
      Integrable.of_bound ((hp.recursion g).lipschitz.continuous.measurable.comp (tag_meas hφ)).aestronglyMeasurable B (Eventually.of_forall fun p => (hp.recursion g).bdd _)
    refine integral_mono i2 i1 fun p => ?_
    have t : Tame L B (terminal P.C h (φ p.2 p.1)) := by
      have := (push_BL P.pos.posSemidef hh).section (φ p.2 p.1)
      exact (funext fun x => terminal_eq P.pos h (φ p.2 p.1) x : terminal P.C h (φ p.2 p.1) = _) ▸ this
    have q := chain_image hT ha P.nonneg t (toLp 2 (Rᵀ *ᵥ p.2)) (List.range P.m) 0
    rw [map_zero, add_zero] at q
    have b : P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) = chain (coarse P.lam a P.m) (fun z => terminal P.C h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2) + act T z)) 0 := by
      rw [Coefficients.back]
      refine Eq.trans ?_ q
      congr 1
      exact List.map_congr_left fun j hj => by rw [hab' j (Finset.mem_range.mpr (List.mem_range.mp hj))]
    have t' : Tame (L * ‖act T‖) B fun z => terminal P.C h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2) + act T z) := by
      refine ⟨fun x y => (t.lip _ _).trans (add_le_add le_rfl ?_), fun x => t.bdd _⟩
      rw [add_sub_add_left_eq_sub, ← map_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((act T).le_opNorm _) hL
    simp only
    rw [b]
    have q2 := Law.chain_le (c := 0) (hp.section (tag φ p)) t' g (x := 0) (y := 0) fun z => by
      rw [add_zero]
      exact terminal_lift hh P.pos hκ (tag φ p) (0 + z)
    rwa [add_zero] at q2
  have e : (2 * α)⁻¹ = u ^ 2 / 2 := by rw [hu, mul_inv]; ring
  have l2 := (lim.const_mul (u ^ 2 / 2)).const_add (∫ p : E × (Fin k → ℝ), P.back h (φ p.2 p.1) (toLp 2 (Rᵀ *ᵥ p.2)) ∂(η.prod (gauss (Fin k))))
  rw [Coefficients.reward, e]
  refine ge_of_tendsto l2 ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  have hκ' : 0 < κ := hκ
  have a1 := hv (S κ hκ')
  rw [primal, b1 κ hκ'] at a1
  have a2 := b2 κ hκ'
  change v ≤ _ + Law.value (coarse P.lam a P.m) (markLaw η φ) (push (lifted T P.C κ) fun x => h (blend R x)) at a1
  linarith

/-- **Formula (25) for bounded Lipschitz scores**, with the value at zero temperature on the left. -/
theorem zero_coefficients [Nonempty (Fin r)] (hφ : Measurable (Function.uncurry φ)) (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α (markLaw η φ))) (hR : R ∈ overlaps k r) (hL : 0 ≤ L) (hh : BL L B h) :
    IsGLB (range fun P : Coefficients (1 - Rᵀ * R) => P.reward η φ α h R) (zeroT (perRow α (markLaw η φ)) fun x => h (blend R x)) := by
  have pρ := markLaw_prob (η := η) hφ
  have hr : 0 < r := Fin.pos_iff_nonempty.mpr inferInstance
  obtain ⟨bdd, e⟩ := zero_primal hα hu hreg (blend_BL R hL hh)
  constructor
  · rintro _ ⟨P, rfl⟩
    exact schedule_of_coefficients hφ hu hR hL hh P fun S => e ▸ ciInf_le bdd S
  · intro b hb
    have ne : Nonempty (Sched r) := ⟨(Path.trivial r).sched one_pos⟩
    rw [e]
    refine le_ciInf fun S => le_of_forall_pos_le_add fun ε hε => ?_
    have d : 0 < 2 * ε / (L ^ 2 + 1) := by positivity
    obtain ⟨P, hP⟩ := coefficients_of_schedule (η := η) (α := α) hr hφ hu hR hL hh S d
    have q : 2 * ε / (L ^ 2 + 1) * L ^ 2 / 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg L]
    exact (hb ⟨P, rfl⟩).trans (hP.trans (add_le_add le_rfl q))
end overlap
end Projection.Teacher
#print axioms Projection.Teacher.terminal_eq
#print axioms Projection.Teacher.Coefficients.reward_mono
#print axioms Projection.Teacher.zero_coefficients
