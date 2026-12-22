import ClockMatrix
/-! The upper bound required prior to synchronization is only a
quadratic form inequality. Cross overlaps need not yet be symmetric. -/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Projection.Clock
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n]

theorem frame (U V : Matrix n ι ℝ) (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (x : Vec ι) : quad x (Uᵀ * V) ≤ quad x 1 := by
  have e : 0 ≤ (U *ᵥ x - V *ᵥ x) ⬝ᵥ (U *ᵥ x - V *ᵥ x) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm (V *ᵥ x) (U *ᵥ x)] at e
  have k (A B : Matrix n ι ℝ) : quad x (Aᵀ * B) = A *ᵥ x ⬝ᵥ B *ᵥ x := by
    rw [quad,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rw [← k U U,← k V V,← k U V,hu,hv] at e
  linarith

end Projection.Clock
#print axioms Projection.Clock.frame
