import PathNode
/-! Initialize the pair recursion at a terminal variable of mass one.
A repeated leaf shares its history but still uses two terminal draws. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Path
variable {P X A B J V : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V] {s t c : ℝ}
  {ν : Measure V} [IsProbabilityMeasure ν]

def means (ν : Measure V) (f : J → (P × A) × V → ℝ) (R : J → (P × A) × V → Values)
    (z : P × A) : Labels J := fun i =>
  (∫⁻ v, ENNReal.ofReal (Real.exp (f i (z,v)) / leafValue ν f i z) * (R i (z,v)).1 ∂ν,
    ∫⁻ v, ENNReal.ofReal (Real.exp (f i (z,v)) / leafValue ν f i z) * (R i (z,v)).2 ∂ν)

theorem meas_means {f : J → (P × A) × V → ℝ} {R : J → (P × A) × V → Values}
    (mf : ∀ i, Measurable (f i)) (mr : ∀ i, Measurable (R i)) :
    Measurable (means ν f R) := by
  apply measurable_pi_lambda
  intro i
  have a := ((mf i).exp.div ((leafValue_meas (ν:=ν) (mf i)).comp measurable_fst)).ennreal_ofReal
  exact (a.mul (mr i).fst).lintegral_prod_right'.prodMk
    (a.mul (mr i).snd).lintegral_prod_right'

structure Read (ν : Measure V) [IsProbabilityMeasure ν] (c : ℝ) (d : Family P A B t)
    (w : J → B → ℝ) (f : J → (P × A) × V → ℝ) (ℓ : J → J → ℕ)
    (R : J → (P × A) × V → Values) (y : One P) (q : Pair P) : Prop where
  grown : Grown ν c d w f
  agrees : Agrees ν d w f ℓ R
  meas : ∀ i, Measurable (R i)
  paired : Law d true ℓ (means ν f R) y q

def terminal (ν : Measure V) (r : RowScore P V c) (F : P × V → Values) : One P :=
  fun p => means ν (fun (_ : Unit) z => r.h (z.1.1,z.2))
    (fun _ z => F (z.1.1,z.2)) (p,()) ()

theorem Read.tip (r : RowScore P V c) {F : P × V → Values} (m : Measurable F) :
    Read ν c (r.root ν) (fun (_ : Unit) _ => 1) (fun _ z => r.h (z.1.1,z.2))
      (fun _ _ => 0) (fun _ z => F (z.1.1,z.2)) (terminal ν r F)
      (fun p _ => (terminal ν r F p).1 * (terminal ν r F p).2) := by
  have g : Grown ν c (r.root ν) (fun (_ : Unit) _ => 1) (fun _ z => r.h (z.1.1,z.2)) :=
    .tip r
  have a : Measurable (fun z : (P × Unit) × V => F (z.1.1,z.2)) :=
    m.comp (measurable_fst.fst.prodMk measurable_snd)
  have b := meas_means (ν:=ν) g.valid.mf (fun _ => a)
  refine ⟨g,agrees_tip ν r F,fun _ => a,b,?_,?_,?_,?_⟩
  · intro p
    refine ⟨measurable_id.prodMk (b.comp measurable_prodMk_left),?_⟩
    simp [tree,RowScore.root,leaf,Measure.map_dirac,Measure.dirac_prod_dirac]
  all_goals intros; simp [tree,RowScore.root,leaf,terminal]

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X] [Countable J]
  {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}
  {ℓ : J → J → ℕ} {R : J → ((P × X) × A) × V → Values}
  {y : One (P × X)} {q : Pair (P × X)}

theorem Read.node (r : Read ν c d w f ℓ R y q)
    (h : Level d s) (D : Sorter (X × A)) (src : Rank.Source s) :
    Read ν c (build h D) (paths w) (scores f) (depth ℓ) (branchRead R)
      (advance (transition h true) y) (couple (transition h true) y q) := by
  refine ⟨r.grown.node h D,r.agrees.node h D,?_,r.paired.node h D src⟩
  intro i
  exact (r.meas i.2).comp (((descend_meas i.1).comp measurable_fst).prodMk measurable_snd)

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.Read.tip
#print axioms Projection.Cascade.Path.Read.node
