import SwayMean
/-! **One tree for all mark spaces.** The marks of a tree can be mapped to a factor of the mark space.
The masses do not change, so bounds on them do not depend on the mark space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X X' X'' : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace X''] {κ : Measure X} {κ' : Measure X'} {κ'' : Measure X''}

theorem Light.comp {b : X' → ℝ} (h : Light κ' b) {π : X → X'} (hπ : MeasurePreserving π κ κ') : Light κ fun x => b (π x) :=
  ⟨h.meas.comp hπ.measurable, fun _ => h.nonneg _, fun s => hπ.integrable_comp_of_integrable (h.fin s)⟩

theorem Tame.comp {P : Type} [MeasurableSpace P] {k : ℕ} {b : X' → ℝ} {a : P → ℝ} {f : P × (Fin k → X') → ℝ} (h : Tame b a f) {π : X → X'} (hπ : Measurable π) :
    Tame (fun x => b (π x)) a fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i)) where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i => hπ.comp ((measurable_pi_apply i).comp measurable_snd)))
  grow p _ := h.grow p _

/-- The recursion with changed common data. -/
theorem value_par (κ' : Measure X') (k : ℕ) (r : Fin k → ℝ) {Q Q' : Type} (g : Q' × (Fin k → X') → ℝ) (u : Q → Q') :
    value κ' k r (fun z : Q × (Fin k → X') => g (u z.1, z.2)) = fun q => value κ' k r g (u q) := by
  induction k generalizing Q Q' with
  | zero => rfl
  | succ k ih =>
    funext q
    have := ih (Fin.tail r) (Q := Q × X') (Q' := Q' × X') (shift g) fun q => (u q.1, q.2)
    simp only [value]
    congr 1
    funext x
    exact congrFun this (q, x)

/-- The recursion depends only on the law of the marks used. -/
theorem value_comp {b : X' → ℝ} (hb : Light κ' b) {π : X → X'} (hπ : MeasurePreserving π κ κ') [IsProbabilityMeasure κ'] (k : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i)
    {P : Type} [MeasurableSpace P] {a : P → ℝ} {f : P × (Fin k → X') → ℝ} (hf : Tame b a f) :
    value κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) = value κ' k s f := by
  induction k generalizing P with
  | zero => funext p; exact congrArg f (Prod.ext rfl (Subsingleton.elim _ _))
  | succ k ih =>
    funext p
    have e : value κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) = fun q : P × X => value κ' k (Fin.tail s) (shift f) (q.1, π q.2) := by
      have t := ih (Fin.tail s) (fun i => hs _) (P := P × X) (a := fun z => a z.1 + b (π z.2)) (f := fun z : (P × X) × (Fin k → X') => shift f ((z.1.1, π z.1.2), z.2))
        ⟨hf.shift.meas.comp ((measurable_fst.fst.prodMk (hπ.measurable.comp measurable_fst.snd)).prodMk measurable_snd), fun q x => hf.shift.grow (q.1, π q.2) x⟩
      refine Eq.trans ?_ (t.trans ?_)
      · congr 1
        funext z
        refine congrArg f (Prod.ext rfl (funext fun i => ?_))
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      · exact value_par κ' k (Fin.tail s) (shift f) fun q : P × X => (q.1, π q.2)
    simp only [value, e]
    obtain ⟨C, hC⟩ := value_ok hb k (Fin.tail s) fun i => hs _
    have m := (hC hf.shift).1
    have mm : Measurable fun x => Real.exp (s 0 * value κ' k (Fin.tail s) (shift f) (p, x)) := ((m.comp measurable_prodMk_left).const_mul _).exp
    have q := integral_map (μ := κ) hπ.measurable.aemeasurable mm.aestronglyMeasurable
    rw [hπ.map_eq] at q
    unfold up Z
    rw [q]

/-- **The tree with the marks mapped to a factor.** -/
def Bush.push [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ''] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (c : Bush κ k s) (e : X ≃ᵐ X' × X'')
    (he : MeasurePreserving e κ (κ'.prod κ'')) : Bush κ' k s where
  A := c.A
  B := c.B
  J := c.J
  t := c.t
  cap := c.cap
  top := c.top
  μ := c.μ
  ν := c.ν
  forget := c.forget
  proj := c.proj
  w := c.w
  wm := c.wm
  w0 := c.w0
  mass := c.mass
  moments := c.moments
  total := c.total
  dist := c.dist
  br j a i := (e (c.br j a i)).1
  brm j := measurable_pi_lambda _ fun i => (e.measurable.comp ((measurable_pi_apply i).comp (c.brm j))).fst
  share i j a l h := by rw [c.share i j a l h]
  shape := c.shape
  run {b} hb {P} _ a f hf := by
    have hπ : MeasurePreserving (fun x => (e x).1) κ κ' := measurePreserving_fst.comp he
    obtain ⟨d, h1, h2, h3, h4, h5, h6, ⟨E, h7, h8, h9⟩, h10⟩ := c.run (hb.comp hπ) (hf.comp hπ.measurable)
    refine ⟨d, h1, h2, h3, h4, h5.trans (value_comp hb hπ k s hs hf), h6, ⟨E, h7, h8, fun z hz => ?_⟩, fun h => h10 fun z => h _⟩
    obtain ⟨π, q⟩ := h9 z hz
    exact ⟨π, q.level, fun i v => by
      have := q.read i v
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨this.1, funext fun l => by rw [this.2]⟩, q.score, q.weight⟩
  grow {T} _ φ hφ := by
    let Φ : Field X T := ((φ.prod (Field.zero κ'' Unit)).carry e.symm).pull (τ := fun t : T => (t, ())) (measurable_id.prodMk measurable_const)
    have hP : Φ.P = κ := by
      change (φ.P.prod κ'').map e.symm = κ
      rw [hφ]; exact (he.symm e).map_eq
    obtain ⟨ψ, h⟩ := c.grow Φ hP
    refine ⟨ψ, h.law, fun a u => ?_, fun u => ?_, h.fix, fun ε u a j i => ?_⟩
    · rw [h.g]
      exact Finset.sum_congr rfl fun i _ => add_zero _
    · rw [h.size]
      exact Finset.sum_congr rfl fun i _ => add_zero _
    · have := h.move ε u a j i
      rw [this]
      split_ifs
      · change (e (e.symm (φ.move ε (u.2 i) (e.symm.symm (c.br j a i)).1, _))).1 = _
        rw [e.apply_symm_apply]; rfl
      · rfl

theorem Bush.push_noise [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ''] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (c : Bush κ k s) (e : X ≃ᵐ X' × X'')
    (he : MeasurePreserving e κ (κ'.prod κ'')) : (c.push hs e he).noise = c.noise := rfl

theorem Bush.push_lift [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ''] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (c : Bush κ k s) (e : X ≃ᵐ X' × X'')
    (he : MeasurePreserving e κ (κ'.prod κ'')) : (c.push hs e he).lift = c.lift := rfl
end Projection.Gibbs
#print axioms Projection.Gibbs.value_comp
#print axioms Projection.Gibbs.Bush.push
