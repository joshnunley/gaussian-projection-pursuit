import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Normed
/-! **Uniform convergence from sequences.** If `f j (x j) → g a` whenever `x j → a` in a compact set,
then `g` is continuous there and the convergence is uniform. -/
open Set Filter
open scoped Topology
namespace Projection.Teacher
variable {M : Type*} [PseudoMetricSpace M] {K : Set M} {f : ℕ → M → ℝ} {g : M → ℝ}
  (H : ∀ x : ℕ → M, (∀ j, x j ∈ K) → ∀ a ∈ K, Tendsto x atTop (𝓝 a) → Tendsto (fun j => f j (x j)) atTop (𝓝 (g a)))
include H

theorem along {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : ℕ → M} (hx : ∀ j, x j ∈ K) {a : M} (ha : a ∈ K) (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun j => f (φ j) (x j)) atTop (𝓝 (g a)) := by
  classical
  let y : ℕ → M := Function.extend φ x fun _ => a
  have hy (j) : y (φ j) = x j := hφ.injective.extend_apply x (fun _ => a) j
  have hn (i) (h : ¬∃ j, φ j = i) : y i = a := Function.extend_apply' x (fun _ => a) i h
  have mem (i) : y i ∈ K := by
    by_cases hi : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hy]; exact hx j
    · rw [hn i hi]; exact ha
  have lim : Tendsto y atTop (𝓝 a) := by
    rw [tendsto_nhds]
    intro U hU haU
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (h.eventually (hU.mem_nhds haU))
    filter_upwards [eventually_ge_atTop (φ J)] with i hi
    by_cases he : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := he
      change y (φ j) ∈ U
      rw [hy]
      exact hJ j (hφ.le_iff_le.mp hi)
    · change y i ∈ U
      rw [hn i he]; exact haU
  refine ((H y mem a ha lim).comp hφ.tendsto_atTop).congr fun j => ?_
  rw [Function.comp_apply, hy]

theorem limit_continuous : ContinuousOn g K := by
  classical
  intro a ha
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.mp hx
  let y (j : ℕ) : M := if x j ∈ K then x j else a
  have hy (j) : y j ∈ K := by
    by_cases h : x j ∈ K
    · simp only [y, if_pos h, h]
    · simp only [y, if_neg h, ha]
  have e : x =ᶠ[atTop] y := h2.mono fun j hj => (if_pos hj).symm
  have ly : Tendsto y atTop (𝓝 a) := h1.congr' e
  have each (j : ℕ) : ∀ᶠ i in atTop, |f i (y j) - g (y j)| < 1 / ((j:ℝ) + 1) := by
    have t := H (fun _ => y j) (fun _ => hy j) (y j) (hy j) tendsto_const_nhds
    exact (Metric.tendsto_nhds.mp t (1 / ((j:ℝ) + 1)) (by positivity)).mono fun i hi => by rwa [Real.dist_eq] at hi
  obtain ⟨φ, hφ, hd⟩ := extraction_forall_of_eventually each
  have t := along H hφ hy ha ly
  have z : Tendsto (fun j => f (φ j) (y j) - g (y j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact (hd j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have w : Tendsto (fun j => g (y j)) atTop (𝓝 (g a)) := by simpa using t.sub z
  exact w.congr' (e.mono fun j hj => by rw [Function.comp_apply, hj])

theorem limit_uniform (hK : IsCompact K) : TendstoUniformlyOn f g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨φ, hφ, hx⟩ := extraction_of_frequently_atTop hc
  push Not at hx
  choose x xK hd using hx
  obtain ⟨a, ha, ψ, hψ, lim⟩ := hK.tendsto_subseq xK
  have t1 := along H (hφ.comp hψ) (fun j => xK (ψ j)) ha lim
  have t2 : Tendsto (fun j => g (x (ψ j))) atTop (𝓝 (g a)) :=
    (limit_continuous H a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall fun j => xK _⟩)
  have z := t2.dist t1
  rw [dist_self] at z
  obtain ⟨j, hj⟩ := (z.eventually (gt_mem_nhds hε)).exists
  exact absurd hj (not_lt.mpr (hd (ψ j)))
end Projection.Teacher
#print axioms Projection.Teacher.limit_continuous
#print axioms Projection.Teacher.limit_uniform
