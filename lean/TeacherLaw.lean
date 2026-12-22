import Overlap
import GaussTilt
import TrimFrames
import Avg
/-! **The rows along and across the hidden directions.** For Gaussian rows the hidden scores
`W₀ᵀ x` and the coordinates `Pᵀ x` in the complement are independent and standard Gaussian. So the
hidden scores and labels are marks, independent of a Gaussian matrix with fewer columns. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Teacher
open Projection.Law Projection.Gibbs
variable {d m k n : ℕ} {W₀ : Matrix (Fin d) (Fin k) ℝ} {P : Matrix (Fin d) (Fin m) ℝ}

/-- One row splits into two independent standard Gaussian vectors. -/
theorem row_split (h : k + m = d) (hs : W₀ * W₀ᵀ + P * Pᵀ = 1) :
    MeasurePreserving (fun x : Fin d → ℝ => (W₀ᵀ *ᵥ x, Pᵀ *ᵥ x)) (gauss (Fin d)) ((gauss (Fin k)).prod (gauss (Fin m))) := by
  subst h
  let e : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
  let N : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ := (fromCols W₀ P).submatrix e id
  have hN : Nᵀᵀ * Nᵀ = 1 := by
    rw [transpose_transpose]
    simp only [N, transpose_submatrix, transpose_fromCols]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromCols_mul_fromRows, hs]
    simp
  have a := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin m => ℝ) (fun _ => gaussianReal 0 1) e.symm
  have b := gauss_turn hN
  have c := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin k ⊕ Fin m => ℝ) fun _ => gaussianReal 0 1).symm
  have q := c.comp (b.comp a)
  have f : (fun x : Fin (k + m) → ℝ => (W₀ᵀ *ᵥ x, Pᵀ *ᵥ x)) = (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin m => ℝ) ∘ (fun x => Nᵀ *ᵥ x) ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin m => ℝ) e.symm := by
    funext x
    have hx (j : Fin k ⊕ Fin m) : MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin m => ℝ) e.symm x j = x (e j) := by
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k ⊕ Fin m => ℝ) e.symm x (e j)
      rw [e.symm_apply_apply] at this
      exact this
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change ∑ j, W₀ᵀ i j * x j = ∑ j, Nᵀ (.inl i) j * _
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [hx]; rfl
    · change ∑ j, Pᵀ i j * x j = ∑ j, Nᵀ (.inr i) j * _
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [hx]; rfl
  rw [f]
  exact q

variable {E : Type*} [MeasurableSpace E] {η : Measure E} [IsProbabilityMeasure η]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {φ : (Fin k → ℝ) → E → Y}

/-- A hidden score with its label. -/
abbrev Mark (k : ℕ) (Y : Type) := WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)

/-- The mark of a hidden score and a noise variable. -/
def tag (φ : (Fin k → ℝ) → E → Y) (p : E × (Fin k → ℝ)) : Mark k Y := toLp 2 (toLp 2 p.2, φ p.2 p.1)

theorem tag_meas (hφ : Measurable (Function.uncurry φ)) : Measurable (tag φ) :=
  (WithLp.measurable_toLp 2 _).comp (((WithLp.measurable_toLp 2 _).comp measurable_snd).prodMk (hφ.comp measurable_swap))

/-- The law of the marks. -/
def markLaw (η : Measure E) (φ : (Fin k → ℝ) → E → Y) : Measure (Mark k Y) := (η.prod (gauss (Fin k))).map (tag φ)

theorem markLaw_prob (hφ : Measurable (Function.uncurry φ)) : IsProbabilityMeasure (markLaw η φ) :=
  Measure.isProbabilityMeasure_map (tag_meas hφ).aemeasurable

/-- The marks of the rows. -/
def tags (W₀ : Matrix (Fin d) (Fin k) ℝ) (φ : (Fin k → ℝ) → E → Y) (e : Fin n → E) (X : Fin n → Fin d → ℝ) (i : Fin n) : Mark k Y :=
  tag φ (e i, W₀ᵀ *ᵥ X i)

/-- The coordinates of the rows in the complement. -/
def cross (P : Matrix (Fin d) (Fin m) ℝ) (X : Fin n → Fin d → ℝ) (i : Fin n) : Fin m → ℝ := Pᵀ *ᵥ X i

/-- One row with its noise. -/
theorem row_law (h : k + m = d) (hs : W₀ * W₀ᵀ + P * Pᵀ = 1) (hφ : Measurable (Function.uncurry φ)) :
    MeasurePreserving (fun z : E × (Fin d → ℝ) => (tag φ (z.1, W₀ᵀ *ᵥ z.2), Pᵀ *ᵥ z.2)) (η.prod (gauss (Fin d))) ((markLaw η φ).prod (gauss (Fin m))) := by
  have a := (MeasurePreserving.id η).prod (row_split h hs)
  have b := (measurePreserving_prodAssoc η (gauss (Fin k)) (gauss (Fin m))).symm
  have c : MeasurePreserving (tag φ) (η.prod (gauss (Fin k))) (markLaw η φ) := ⟨tag_meas hφ, rfl⟩
  have _ := markLaw_prob (η := η) hφ
  exact (c.prod (MeasurePreserving.id (gauss (Fin m)))).comp (b.comp a)

/-- **All rows.** -/
theorem teacher_law (h : k + m = d) (hs : W₀ * W₀ᵀ + P * Pᵀ = 1) (hφ : Measurable (Function.uncurry φ)) :
    MeasurePreserving (fun z : (Fin n → E) × (Fin n → Fin d → ℝ) => (tags W₀ φ z.1 z.2, cross P z.2))
      ((Measure.pi fun _ : Fin n => η).prod (gaussMatrix n d)) ((Measure.pi fun _ : Fin n => markLaw η φ).prod (gaussMatrix n m)) := by
  have _ := markLaw_prob (η := η) hφ
  have a := (measurePreserving_arrowProdEquivProdArrow E (Fin d → ℝ) (Fin n) (fun _ => η) fun _ => gauss (Fin d)).symm
  have b := measurePreserving_pi (fun _ : Fin n => η.prod (gauss (Fin d))) (fun _ : Fin n => (markLaw η φ).prod (gauss (Fin m))) fun _ => row_law h hs hφ
  have c := measurePreserving_arrowProdEquivProdArrow (Mark k Y) (Fin m → ℝ) (Fin n) (fun _ => markLaw η φ) fun _ => gauss (Fin m)
  exact c.comp (b.comp a)
end Projection.Teacher
#print axioms Projection.Teacher.row_split
#print axioms Projection.Teacher.teacher_law
