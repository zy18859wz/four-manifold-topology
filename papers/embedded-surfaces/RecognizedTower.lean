import ProductRecognition

/-! Reverse induction for a sequence of actual rim pushouts. A label absent
from the seed cannot occur until a stage carrying that label. The induction
therefore needs no separate uniqueness or absence axiom at each stage. -/
namespace EmbeddedSurfaces.RecognizedTower
open Alexander MarkedRecognition ProductRecognition
universe u v w
variable {P : Type v} [Group P]

/-- A knot label or exterior group together with its positive marking. -/
structure MarkedGroup where
  carrier : Type u
  [group : Group carrier]
  mark : Marking carrier
attribute [instance] MarkedGroup.group

/-- The marked exterior and a based push-off from the fixed surface group. -/
structure State (P : Type v) [Group P] extends MarkedGroup.{u} where
  pushOff : P →* carrier

def State.toStage (s : State P) : ReverseInduction.Stage P :=
  ⟨s.carrier,s.mark.meridian,s.pushOff⟩

/-- The geometric creation and conjugacy inputs for one surgery, in their
actual group pushout. Neither recognition nor old-stage label absence is
part of this record. -/
structure Surgery (s : State.{u} P) (k : MarkedGroup.{u}) (d : P) where
  commute : Commute s.mark.meridian (s.pushOff d)
  conditions : Conditions (K := k.carrier) s.mark (s.pushOff d) commute
  abelianization : Group.Abelianization k.carrier ≃* RimSurgery.Cyclic
  positive : abelianization (Group.Abelianization.of k.mark.meridian) = Multiplicative.ofAdd 1
  pushOff : P →* Rim.Pushout s.mark k.mark (s.pushOff d) commute
  basing : Rim.Pushout s.mark k.mark (s.pushOff d) commute
  compatible : ∀ x, RimSurgery.collapse (Rim.oldEdge s.mark (s.pushOff d) commute)
    k.mark.meridian abelianization positive (pushOff x) = s.pushOff x
  creation : Subgroup.zpowers (pushOff d) = Subgroup.zpowers (MulAut.conj basing
    (productVertex s.mark k.mark (s.pushOff d) commute (1,Multiplicative.ofAdd 1)))
  oldConjugacy : CurveRecovery.reflectsCyclicConjugates s.pushOff d

variable {s : State.{u} P} {k : MarkedGroup.{u}} {d : P}

def Surgery.result (t : Surgery s k d) : State P where
  carrier := Rim.Pushout s.mark k.mark (s.pushOff d) t.commute
  mark :=
    { character := (Rim.marking s.mark k.mark (s.pushOff d) t.commute).character
      meridian := coreMeridian s.mark k.mark (s.pushOff d) t.commute
      positive := by
        exact (congrArg (Rim.marking s.mark k.mark (s.pushOff d) t.commute).character
          (ConcreteRimStep.meridian_identification s.mark k.mark s.pushOff d t.commute)).trans
          (Rim.marking s.mark k.mark (s.pushOff d) t.commute).positive }
  pushOff := t.pushOff

/-- A label is absent if no simultaneous meridian-marked centralizer pair
realizes it in the specified marked group. -/
def Absent (A K : MarkedGroup.{u}) : Prop :=
  ∀ (C : Subgroup A.carrier) (u : C), ¬Realizes A.mark.meridian K.mark.meridian C u

/-- A new label can only enter at its own surgery. -/
theorem Surgery.absent_after (t : Surgery s k d) (target : MarkedGroup.{u})
    (nonmeta : ∃ x y : commutator target.carrier, ¬Commute x y)
    (different : ¬∃ e : k.carrier ≃* target.carrier, e k.mark.meridian = target.mark.meridian)
    (old : Absent s.toMarkedGroup target) : Absent t.result.toMarkedGroup target := by
  intro C u hr
  obtain ⟨_,_,hp⟩ := inherit_distinct t.conditions nonmeta different hr
  exact old _ _ hp

/-- The label of the terminal surgery is realized at that stage. -/
theorem Surgery.present_after (t : Surgery s k d) :
    ¬Absent t.result.toMarkedGroup k := fun h => h _ _ (canonical_realizes t.conditions)

variable {I : Type w}

/-- A history appends labels and actual surgery curves in chronological
order. Freshness of a label is a condition on indices only. -/
inductive History (seed : State.{u} P) (labels : I → MarkedGroup.{u}) :
    State.{u} P → List (I × P) → Type (max (u+1) v w) where
  | start : History seed labels seed []
  | add {old : State P} {records : List (I × P)} (history : History seed labels old records)
      (i : I) (d : P) (fresh : i ∉ records.map Prod.fst) (t : Surgery old (labels i) d) :
      History seed labels t.result (records ++ [(i,d)])

/-- Distinct labels represent pairwise nonisomorphic positively marked
groups. -/
def DistinctLabels (labels : I → MarkedGroup.{u}) : Prop :=
  ∀ i j, i ≠ j → ¬∃ e : (labels i).carrier ≃* (labels j).carrier,
    e (labels i).mark.meridian = (labels j).mark.meridian

variable {seed last : State.{u} P} {labels : I → MarkedGroup.{u}} {records : List (I × P)}

/-- Inductive exclusion using only seed absence and the chronological
list of actual surgery labels. -/
theorem History.absent (H : History seed labels last records) (target : I)
    (hn : ∃ x y : commutator (labels target).carrier, ¬Commute x y)
    (pairwise : DistinctLabels labels) (initial : Absent seed.toMarkedGroup (labels target))
    (unused : target ∉ records.map Prod.fst) : Absent last.toMarkedGroup (labels target) := by
  induction H with
  | start => exact initial
  | add history i d fresh t ih =>
    apply t.absent_after (labels target) hn
    · exact pairwise i target (fun he => unused (by simp [he]))
    · apply ih (fun hm => unused (by simp [hm]))

/-- Each uniqueness and recognition statement needed by the reverse
induction now follows from seed absence. -/
noncomputable def History.toReverse (H : History seed labels last records)
    (pairwise : DistinctLabels labels) (initial : ∀ i, Absent seed.toMarkedGroup (labels i)) :
    ReverseInduction.Tower seed.toStage last.toStage (records.map Prod.snd) := by
  induction H with
  | start => exact .start
  | @add old rec history i d fresh t ih =>
    have absent := history.absent i t.conditions.nonmetabelian pairwise (initial i) fresh
    let step := recognized_step old.pushOff d t.commute t.conditions t.abelianization t.positive
      absent t.pushOff t.basing t.compatible t.creation t.oldConjugacy
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      (ReverseInduction.Tower.add ih step : ReverseInduction.Tower seed.toStage t.result.toStage
        (rec.map Prod.snd ++ [d]))

/-- For one and the same surface-group automorphism, every label's curve
is recovered up to conjugation and inverse. -/
theorem History.recover (H : History seed labels last records)
    (pairwise : DistinctLabels labels) (initial : ∀ i, Absent seed.toMarkedGroup (labels i))
    (injective : Function.Injective seed.pushOff) (f : P ≃* P) (g : last.carrier ≃* last.carrier)
    (hg : g last.mark.meridian = last.mark.meridian) (hfg : ∀ x, g (last.pushOff x) = last.pushOff (f x))
    {i : I} {d : P} (hrec : (i,d) ∈ records) :
    ∃ z : P, f d = MulAut.conj z d ∨ f d = MulAut.conj z d⁻¹ :=
  (H.toReverse pairwise initial).recover_all injective f g hg hfg d (List.mem_map.mpr ⟨_,hrec,rfl⟩)

/-- A positive meridian needs to be respected only up to conjugacy in
order for disjoint realized labels to distinguish the groups. -/
theorem no_marked_isomorphism_of_present_absent (A B k : MarkedGroup.{u})
    (present : ¬Absent A k) (absent : Absent B k) :
    ¬∃ f : A.carrier ≃* B.carrier, ∃ q, f A.mark.meridian = MulAut.conj q B.mark.meridian := by
  rintro ⟨f,q,hq⟩
  apply present
  intro C u hr
  exact absent _ _ ((hr.map f).changeMeridian q hq)

/-- A terminal surgery knot whose label is unused by a comparison tower
distinguishes the two ambient marked groups, including meridians up to
conjugacy. This applies to every pair of towers with separate terminal
labels, irrespective of their lengths. -/
theorem distinguish_terminal {s₁ : State.{u} P} {i : I} {d : P} (t : Surgery s₁ (labels i) d)
    (comparison : History seed labels last records) (pairwise : DistinctLabels labels)
    (initial : Absent seed.toMarkedGroup (labels i)) (unused : i ∉ records.map Prod.fst) :
    ¬∃ f : t.result.carrier ≃* last.carrier,
      ∃ q, f t.result.mark.meridian = MulAut.conj q last.mark.meridian :=
  no_marked_isomorphism_of_present_absent _ _ _ t.present_after
    (comparison.absent i t.conditions.nonmetabelian pairwise initial unused)

end EmbeddedSurfaces.RecognizedTower

#print axioms EmbeddedSurfaces.RecognizedTower.Surgery.absent_after
#print axioms EmbeddedSurfaces.RecognizedTower.Surgery.present_after
#print axioms EmbeddedSurfaces.RecognizedTower.History.absent
#print axioms EmbeddedSurfaces.RecognizedTower.History.toReverse
#print axioms EmbeddedSurfaces.RecognizedTower.History.recover
#print axioms EmbeddedSurfaces.RecognizedTower.no_marked_isomorphism_of_present_absent
#print axioms EmbeddedSurfaces.RecognizedTower.distinguish_terminal
