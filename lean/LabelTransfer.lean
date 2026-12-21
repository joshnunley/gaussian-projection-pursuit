import Labels
/-! The cost of cutting off labels is uniform in every feasible choice. 
The optimizer can depend on the full sample. -/
noncomputable section
namespace Projection.Labels
open Set Filter MeasureTheory
open scoped Topology

variable {A : Type*} {u v : A → ℝ} {b x y : ℝ}

theorem compare_sup (hu : IsLUB (range u) x) (hv : IsLUB (range v) y)
    (h : ∀ a, u a - v a ≤ b) : x - y ≤ b := by
  rw [sub_le_iff_le_add]
  apply hu.2
  rintro _ ⟨a,rfl⟩
  have hx : v a ≤ y := hv.1 (mem_range_self a)
  linarith [h a]

theorem abs_sup (hu : IsLUB (range u) x) (hv : IsLUB (range v) y)
    (h : ∀ a, |u a - v a| ≤ b) : |x - y| ≤ b := by
  have h₁ := compare_sup hu hv (fun a => (abs_le.mp (h a)).2)
  have h₂ := compare_sup hv hu (b:=b) (fun a => by linarith [(abs_le.mp (h a)).1])
  exact abs_le.mpr ⟨by linarith,h₁⟩

theorem compare_inf (hu : IsGLB (range u) x) (hv : IsGLB (range v) y)
    (h : ∀ a, u a - v a ≤ b) : x - y ≤ b := by
  suffices x - b ≤ y by linarith
  apply hv.2
  rintro _ ⟨a,rfl⟩
  have hx : x ≤ u a := hu.1 (mem_range_self a)
  linarith [h a]

theorem abs_inf (hu : IsGLB (range u) x) (hv : IsGLB (range v) y)
    (h : ∀ a, |u a - v a| ≤ b) : |x - y| ≤ b := by
  have h₁ := compare_inf hu hv (fun a => (abs_le.mp (h a)).2)
  have h₂ := compare_inf hv hu (b:=b) (fun a => by linarith [(abs_le.mp (h a)).1])
  exact abs_le.mpr ⟨by linarith,h₁⟩

variable {Ω Z : Type*} [MeasurableSpace Ω] {H : ℝ}

theorem score_cost (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (k : ℕ) (z : Ω → Z)
    (g : ℝ → Z → ℝ) (hg : ∀ l s, |g l s| ≤ H)
    (h₁ : Integrable (fun w => g (Y w) (z w)) μ)
    (h₂ : Integrable (fun w => g (decode k (Real.arctan (Y w))) (z w)) μ) :
    |(∫ w, g (Y w) (z w) ∂μ) -
      ∫ w, g (decode k (Real.arctan (Y w))) (z w) ∂μ| ≤ 2*H * tail μ Y k :=
  integral_cost μ hY h₁ h₂ (fun _ => hg _ _) (fun _ => hg _ _)
    (fun _ hw => by rw [decode_correct hw])

/-- V is the sample optimum and v its candidate limit. W and w are the
corresponding clipped values. Only fixed-integer empirical tail convergence
and the bounded-label result are required in addition to the two comparisons. -/
theorem uniform {R : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y)
    (V : ℕ → R → ℝ) (v : R → ℝ)
    (W : ℕ → ℕ → R → ℝ) (w : ℕ → R → ℝ) (p : ℕ → ℕ → ℝ)
    (freq : ∀ k, Tendsto (p k) atTop (𝓝 (tail μ Y k)))
    (emp : ∀ k n R, |V n R - W k n R| ≤ 2 * H * p k n)
    (lim : ∀ k R, |v R - w k R| ≤ 2 * H * tail μ Y k)
    (bounded : ∀ k, TendstoUniformly (W k) (w k) atTop) :
    TendstoUniformly V v atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have ht := (tail_zero μ hY).const_mul (2*H)
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by linarith))).exists
  have hs := ((freq k).const_mul (2*H)).eventually (gt_mem_nhds hk)
  have hw := Metric.tendstoUniformly_iff.mp (bounded k) (ε/3) (by linarith)
  filter_upwards [hs,hw] with n hn hg r
  have h₁ := lim k r
  have h₂ := emp k n r
  have h₃ := hg r
  rw [Real.dist_eq] at h₃ ⊢
  change 2 * H * tail μ Y k < ε / 3 at hk
  change 2 * H * p k n < ε / 3 at hn
  rcases abs_le.mp h₁ with ⟨_,_⟩
  rcases abs_le.mp h₂ with ⟨_,_⟩
  rcases abs_lt.mp h₃ with ⟨_,_⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Projection.Labels
#print axioms Projection.Labels.abs_sup
#print axioms Projection.Labels.abs_inf
#print axioms Projection.Labels.score_cost
#print axioms Projection.Labels.uniform
