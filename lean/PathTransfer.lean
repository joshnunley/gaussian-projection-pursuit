import PathRecipe
/-! From selected old blocks to the paired row recursion. This consumes
neither a bare sampling law nor a conditional split-law hypothesis. -/
open MeasureTheory Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Clock.Sign.Refinement
open Projection.Replica Projection.Cascade Projection.Cascade.Path Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o : Old ι} {c B : ℝ} {M : ℕ → Model c}
    {a : ℕ → System (Real.exp (-c)) (Real.exp c)} {F : ∀ n, (a n).Test 2}
    {R : ∀ n, (M n).J → ((M n).P × (M n).A) × (M n).V → Values}
    {y : ∀ n, Projection.Cascade.Path.One (M n).P} {q : ∀ n, Pair (M n).P}

theorem paired (d : Refinement M) (g : ℕ → ℕ → ℝ≥0∞)
    (r : ∀ n, Recipe (M n).ν c (M n).d (M n).w (M n).f (d.step n).depth (R n) (y n) (q n))
    (fin : ∀ n, ∀ᵐ z ∂(M n).system.posterior 2, observable (M n) (d.step n).depth (R n) (g n) z < ⊤)
    (bp : 0 < B) (hf : ∀ n, (a n).Control (F n) B)
    (hg : ∀ n, (M n).system.Control (test (M n) (d.step n).depth (R n) (g n)) B)
    (z : ∀ j, d.BlockData o (a:=a) F (fun n => test (M n) (d.step n).depth (R n) (g n)) j) :
    Tendsto (fun n => Gibbs (a n) (F n) -
      (∫⁻ p, answer (M n) (fun i j => g n ((d.step n).depth i j)) (d.step n).depth (q n) p ∂(M n).initial).toReal)
      atTop (𝓝 0) := by
  have e := (d.moments hf hg z).restore
    (mul_pos bp (pow_pos (a 0).top_pos 2)) (a 0).pos 2
  have k : Tendsto (fun n => Gibbs (a n) (F n) -
        Gibbs (M n).system (test (M n) (d.step n).depth (R n) (g n))) atTop (𝓝 0) := by
    simpa only [System.shared_restoration,Gibbs] using e
  exact k.congr' (Eventually.of_forall fun n => congrArg (Gibbs (a n) (F n) - ·)
    ((r n).readable.gibbs _ _ (fin n) (hg n)))

end Projection.Clock.Sign.Refinement
#print axioms Projection.Clock.Sign.Refinement.paired
