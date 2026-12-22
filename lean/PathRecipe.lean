import PathValue
/-! A structural description of the original inputs. Only raw level
processes, terminal functions and their recursively computed readouts
occur in the constructors. In particular there is no Law field. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Path

inductive Recipe {V : Type} [MeasurableSpace V] (ν : Measure V) [IsProbabilityMeasure ν] (c : ℝ) :
    {P A B J : Type} → [MeasurableSpace P] → [MeasurableSpace A] → [MeasurableSpace B] →
    {t : ℝ} → Family P A B t → (J → B → ℝ) → (J → (P × A) × V → ℝ) →
    (J → J → ℕ) → (J → (P × A) × V → Values) → One P → Pair P → Prop
  | tip {P : Type} [MeasurableSpace P] (r : RowScore P V c) {F : P × V → Values}
      (m : Measurable F) :
      Recipe ν c (r.root ν) (fun (_ : Unit) _ => 1) (fun _ z => r.h (z.1.1,z.2))
        (fun _ _ => 0) (fun _ z => F (z.1.1,z.2)) (terminal ν r F)
        (fun p _ => (terminal ν r F p).1 * (terminal ν r F p).2)
  | node {P A B X J : Type} [MeasurableSpace P] [MeasurableSpace A] [MeasurableSpace B]
      [MeasurableSpace X] [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
      [Nonempty A] [Nonempty B] [Nonempty X] [Countable J] {s t : ℝ}
      {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}
      {ℓ : J → J → ℕ} {R : J → ((P × X) × A) × V → Values}
      {y : One (P × X)} {q : Pair (P × X)}
      (child : Recipe ν c d w f ℓ R y q) (h : Level d s) (D : Sorter (X × A))
      (src : Rank.Source s) :
      Recipe ν c (build h D) (paths w) (scores f) (depth ℓ) (branchRead R)
        (advance (transition h true) y) (couple (transition h true) y q)

variable {P X A B J V : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V] {s t c : ℝ}
  {ν : Measure V} [IsProbabilityMeasure ν]

theorem Recipe.readable {d : Family P A B t} {w : J → B → ℝ}
    {f : J → (P × A) × V → ℝ} {ℓ : J → J → ℕ} {R : J → (P × A) × V → Values}
    {y : One P} {q : Pair P} (r : Recipe ν c d w f ℓ R y q) :
    Read ν c d w f ℓ R y q := by
  induction r with
  | tip a h => exact Read.tip a h
  | node _ h D src ih => exact ih.node h D src

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X] [Countable J]
  {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}
  {ℓ : J → J → ℕ} {R : J → ((P × X) × A) × V → Values}
  {y : One (P × X)} {q : Pair (P × X)}

theorem Recipe.prepend (r : Recipe ν c d w f ℓ R y q) (hs : 0 < s) (ht : s < t)
    (K : Kernel P X) [IsMarkovKernel K] (src : Rank.Source s) :
    ∃ h : RawLevel d s, h.mark = K ∧
    Recipe ν c (build (h.level r.readable.grown) (Classical.choice sorter_exists))
      (paths w) (scores f) (depth ℓ) (branchRead R)
      (advance (transition (h.level r.readable.grown) true) y)
      (couple (transition (h.level r.readable.grown) true) y q) := by
  obtain ⟨h,e⟩ := Rank.raw r.readable.grown hs K src ht
  exact ⟨h,e,r.node _ _ src⟩

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.Recipe.readable
#print axioms Projection.Cascade.Path.Recipe.prepend
