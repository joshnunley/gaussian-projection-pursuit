import RowCount
/-! Lower bound along a common-path refinement. D n m is the unnormalized
expected log integral at fixed amplitudes. No averaging of A and Φ over
different limiting paths is permitted in the local comparison. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Pressure
variable {α : ℝ}

theorem offset_prob : IsProbabilityMeasure offset := by
  rw [isProbabilityMeasure_iff,offset,Measure.restrict_apply_univ,Real.volume_Ico]
  simp

theorem row_telescope (D : ℕ → ℝ) (m k : ℕ) (b : ℝ)
    (h : ∀ j < k, b ≤ D (m+j+1) - D (m+j)) :
    k * b ≤ D (m+k) - D m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have e' := h k (Nat.lt_succ_self _)
    rw [← Nat.add_assoc m k 1]
    push_cast
    linarith

def countMean (α : ℝ) (D : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∫ v, D n (rows α n v) ∂offset

def Coordinate (α : ℝ) (D : ℕ → ℕ → ℝ) (n : ℕ) (a φ : ℝ) : Prop :=
  ∀ v ∈ Ico (0:ℝ) 1,
    a ≤ D (n+1) (rows α (n+1) v) - D n (rows α (n+1) v) ∧
    ∀ j < added α n v,
      φ ≤ D n (rows α n v + j + 1) - D n (rows α n v + j)

theorem local_lower (hα : 0 ≤ α) (D : ℕ → ℕ → ℝ) (n : ℕ) (a φ : ℝ)
    (hi : ∀ m, Integrable (fun v => D m (rows α m v)) offset)
    (h : Coordinate α D n a φ) :
    a + α * φ ≤ countMean α D (n+1) - countMean α D n := by
  have := offset_prob
  have hlocal (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) :
      a + (added α n v : ℝ) * φ ≤ D (n+1) (rows α (n+1) v) - D n (rows α n v) := by
    obtain ⟨c,r⟩ := h v hv
    have e := row_telescope (D n) (rows α n v) _ _ r
    have hh : rows α n v + added α n v = rows α (n+1) v :=
      Nat.add_sub_of_le (row_step hα n v)
    rw [hh] at e
    linarith
  obtain ⟨h₁,h₂⟩ := exact_multiplicity hα n
  have e : (∫ v, a + (added α n v : ℝ) * φ ∂offset) = a + α * φ := by
    rw [integral_add (integrable_const a) (h₁.mul_const _),integral_mul_const,h₂]
    simp
  rw [← e,countMean,countMean,← integral_sub (hi (n+1)) (hi n)]
  exact integral_mono_ae ((integrable_const a).add (h₁.mul_const _))
    ((hi (n+1)).sub (hi n)) ((ae_restrict_mem measurableSet_Ico).mono hlocal)

theorem path_lower (hα : 0 ≤ α) {D : ℕ → ℕ → ℝ} {a φ b : ℝ} {σ : ℕ → ℕ}
    (hi : ∀ m, Integrable (fun v => D m (rows α m v)) offset)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, Coordinate α D (σ k) (a-ε) (φ-ε))
    (hb : b ≤ a + α * φ) :
    Lower (fun k => countMean α D (σ k+1) - countMean α D (σ k)) b := by
  intro ε he
  have hp : 0 < 1+α := by linarith
  filter_upwards [h _ (div_pos he hp)] with k hk
  refine le_trans ?_ (local_lower hα D _ _ _ hi hk)
  have e : (1+α) * (ε/(1+α)) = ε := mul_div_cancel₀ _ hp.ne'
  linarith

theorem dimension_lower {Ω Q : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hα : 0 ≤ α)
    (D : Ω → ℕ → ℕ → ℝ) (A Φ : Q → ℝ) (b c : ℝ)
    (hi : ∀ w m, Integrable (fun v => D w m (rows α m v)) offset)
    (hj : ∀ n, Integrable (fun w => countMean α (D w) n) μ)
    (hc : ∀ n, ∀ᵐ w ∂μ, c ≤ countMean α (D w) (n+1) - countMean α (D w) n)
    (h : ∀ f : ℕ → ℕ, StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ᵐ w ∂μ, ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
        ∃ q : Q, b ≤ A q + α * Φ q ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          Coordinate α (D w) (f (g (i (j k)))) (A q - ε) (Φ q - ε)) :
    Lower (fun n => (∫ w, countMean α (D w) n ∂μ) / n) b := by
  apply lower_telescope
  simp_rw [← integral_sub (hj (_+1)) (hj _)]
  apply refined_average (fun n => (hj (n+1)).sub (hj n)) hc
  intro f hf
  obtain ⟨g,hg,hw⟩ := h f hf
  refine ⟨g,hg,?_⟩
  filter_upwards [hw] with w h'
  intro i hmi
  obtain ⟨j,hj',q,hq,hp⟩ := h' i hmi
  exact ⟨j,hj',path_lower hα (hi w) hp hq⟩
end Projection.Pressure
#print axioms Projection.Pressure.row_telescope
#print axioms Projection.Pressure.local_lower
#print axioms Projection.Pressure.path_lower
#print axioms Projection.Pressure.dimension_lower
