import Sandwich
/-! If the extended cost on the finite domain is the stated supremum
over step prices, the two price bounds needed for a grid restriction
follow even when the supremum is not attained. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A S Φ : Curves ι → ℝ} {Q P : Set (Curves ι)} {q v : Curves ι}
    {L α b : ℝ} {J : ℕ}

def SupPrice (P : Set (Curves ι)) (A S : Curves ι → ℝ) (q : Curves ι) :=
  IsLUB ((fun a => S a + bil a q / 2) '' P) (A q)

theorem ApproxDual.of_sup
    (hp : ∀ a ∈ P, Path a ∧ ∀ s ∈ Ico (0:ℝ) 1, 0 ≤ a s)
    (h : SupPrice P A S v) (k : SupPrice P A S q) :
    ApproxDual A S v q := by
  intro ε he
  have ha : ¬ (∀ a ∈ P, S a + bil a v / 2 ≤ A v - ε) := by
    intro ht
    have e : A v ≤ A v - ε := h.2 (by rintro _ ⟨a,ha,rfl⟩;exact ht a ha)
    linarith
  push Not at ha
  obtain ⟨a,hm,hh⟩ := ha
  exact ⟨a,(hp a hm).1,(hp a hm).2,by linarith,k.1 ⟨a,hm,rfl⟩⟩

/-- The grid infimum estimate also covers J=1 and uses no minimizer.
Q may be all finite-cost paths or the finite-cost step paths. -/
theorem grid_infimum (hJ : 0 < J) (hα : 0 ≤ α)
    (hp : ∀ a ∈ P, Path a ∧ ∀ s ∈ Ico (0:ℝ) 1, 0 ≤ a s)
    (hq : ∀ q ∈ Q, Path q ∧ MonotoneOn q (Icc 0 1) ∧ 0 ≤ q 0 ∧ q 1 ≤ 1)
    (ht : ∀ q ∈ Q, grid J q ∈ Q) (hs : ∀ q ∈ Q, SupPrice P A S q)
    (h : IsGLB (objective A Φ α '' Q) b)
    (hc : ∀ q ∈ Q, |Φ (grid J q) - Φ q| ≤ L^2 / 2 * ∫ t, ‖q t - grid J q t‖ ∂uniform)
    {d : ℝ} (hd : IsGLB ((fun q => objective A Φ α (grid J q)) '' Q) d) :
    0 ≤ d-b ∧ d-b ≤ (α * Fintype.card ι * L^2 / 2) / J := by
  constructor
  · apply sub_nonneg.mpr
    apply hd.2
    rintro _ ⟨q,hq,rfl⟩
    exact h.1 ⟨_,ht q hq,rfl⟩
  rw [sub_le_comm]
  apply h.2
  rintro _ ⟨q,hq',rfl⟩
  obtain ⟨p,m,e,f⟩ := hq q hq'
  exact sub_le_iff_le_add.mpr ((hd.1 ⟨q,hq',rfl⟩).trans (grid_objective hJ p m e f hα
    (ApproxDual.of_sup hp (hs _ (ht q hq')) (hs _ hq')) (hc _ hq')))

end Projection.Pressure
#print axioms Projection.Pressure.ApproxDual.of_sup
#print axioms Projection.Pressure.grid_infimum
