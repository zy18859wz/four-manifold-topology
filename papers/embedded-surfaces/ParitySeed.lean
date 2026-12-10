import SeedConjugacy
import SeedPrimitive
import EvenSeam
import FiniteDiskTorsion

/-! Initialization of the recognized surgery sequence at the two actual
parity seeds. The expected based first curve is an explicit double word
or HNN letter. -/
namespace EmbeddedSurfaces.ParitySeed
open Alexander Amalgam DoubleEmbedding SurgerySpan RecognizedTower ProductRecognition TauCeti
open VerticalSeed
universe u v w
local notation "Z" => Multiplicative ℤ

def state {U : Type v} [Group U] {A : MarkedGroup.{u}} (f : Horizontal U A) : State.{u} U :=
  { A with pushOff := f.ι }

theorem normalized {U : Type v} [Group U] {A : MarkedGroup.{u}} (f : Horizontal U A) (tf : IsMulTorsionFree A.carrier) :
    Normalized (state f) := ⟨f.faithful,f.derived,f.central,tf⟩

/-- All first-curve conditions needed for a subsequent arbitrary list of
distinct knot records. The seed constructions below produce this theorem's
input object. -/
structure Initial {P : Type v} [Group P] (A : State.{u} P) (d : P) : Prop where
  normal : Normalized A
  carrier : ∀ (K : MarkedGroup.{u}), KnotDatum K →
    Conditions (K := K.carrier) A.mark (A.pushOff d) (normal.central d)
  reflects : CurveRecovery.reflectsCyclicConjugates A.pushOff d

theorem Initial.ready {P : Type v} [Group P] {A : State.{u} P} {d : P} (init : Initial A d)
    {I : Type w} (labels : I → MarkedGroup.{u}) (knots : ∀ i, KnotDatum (labels i)) (e : Entry I P)
    (he : e.cut.curve = d) : Ready labels init.normal e := by
  subst d
  exact ⟨init.carrier _ (knots e.label),init.reflects⟩

theorem Initial.history {P : Type v} [Group P] {A : State.{u} P} {d : P} (init : Initial A d)
    {I : Type w} (labels : I → MarkedGroup.{u}) (knots : ∀ i, KnotDatum (labels i)) (l : List (Entry I P))
    (first : ∀ e ∈ l.head?, e.cut.curve = d) (chain : l.IsChain (fun e f => Follows e.cut f.cut))
    (distinct : (l.map Entry.label).Nodup) :
    ∃ z : State P, Nonempty (History A labels z (l.map Entry.record)) ∧ Normalized z :=
  assemble labels init.normal knots l (fun e he => init.ready labels knots e (first e he)) chain distinct

theorem Initial.recover {P : Type v} [Group P] {A : State.{u} P} {d : P} (init : Initial A d)
    {I : Type w} (labels : I → MarkedGroup.{u}) (knots : ∀ i, KnotDatum (labels i)) (l : List (Entry I P))
    (first : ∀ e ∈ l.head?, e.cut.curve = d) (chain : l.IsChain (fun e f => Follows e.cut f.cut))
    (distinct : (l.map Entry.label).Nodup) (pairwise : DistinctLabels labels)
    (absent : ∀ i, Absent A.toMarkedGroup (labels i)) :
    ∃ z : State P, Nonempty (History A labels z (l.map Entry.record)) ∧
      ∀ (f : P ≃* P) (g : z.carrier ≃* z.carrier), g z.mark.meridian = z.mark.meridian →
        (∀ p, g (z.pushOff p) = z.pushOff (f p)) → ∀ e ∈ l,
        ∃ q : P, f e.cut.curve = MulAut.conj q e.cut.curve ∨ f e.cut.curve = MulAut.conj q e.cut.curve⁻¹ :=
  assemble_and_recover labels init.normal knots l (fun e he => init.ready labels knots e (first e he))
    chain distinct pairwise absent

private theorem initial_of_axis {P : Type v} [Group P] {A : MarkedGroup.{u}} (f : Horizontal P A)
    (tf : IsMulTorsionFree A.carrier) (d : P) (T : GTree A.carrier)
    (hyp : T.IsHyperbolic (f.ι d)) (primitive : FreeBoundary.RootFree (f.ι d))
    (ker : fixingSubgroup A.carrier (T.axis (f.ι d)) = Subgroup.zpowers A.mark.meridian)
    (nonab : ∃ g l : A.carrier, Commute g A.mark.meridian ∧ Commute l A.mark.meridian ∧ ¬Commute g l)
    (reflects : CurveRecovery.reflectsCyclicConjugates f.ι d) : Initial (state f) d := by
  refine ⟨normalized f tf,?_,reflects⟩
  intro K kn
  have hz := Group.Abelianization.commutator_le_ker A.mark.character (f.derived d)
  obtain ⟨_,hi,_,ht⟩ := AxisRigidity.axis_criterion T hyp _ A.mark.positive ker (TowerTorsion.no_involutions tf)
    (Or.inr ⟨hz,primitive⟩)
  exact conditions_of_knot_facts A.mark _ (f.central d) hi (fun m n hn g hg => (ht m n hn).1.le hg)
    (f.derived d) nonab kn.centralizers kn.nonsolvable

private theorem letters_noncommute {I : Type*} {a b : I} (hne : b ≠ a) :
    ¬Commute (FreeGroup.of a) (FreeGroup.of b) := by
  classical
  intro he
  exact hne (FreeGroup.mem_zpowers_of_iff.mp (FreeGroup.commute_of_iff.mp he) (b,true) (by simp))

private theorem horizontal_nonab {U : Type v} [Group U] {A : MarkedGroup.{u}} (f : Horizontal U A)
    {x y : U} (h : ¬Commute x y) :
    ∃ g l : A.carrier, Commute g A.mark.meridian ∧ Commute l A.mark.meridian ∧ ¬Commute g l :=
  ⟨_,_,(f.central x).symm,(f.central y).symm,fun hc => h ((commute_map_iff f.faithful).mp hc)⟩

variable (r : ℕ)
abbrev EvenIndex := Fin (r+1) × Bool
abbrev evenC := Subgroup.zpowers (EvenSeam.seam (r+1))
noncomputable abbrev evenCoord := EvenSeam.coordinate (EvenSeam.seam (r+1)) (EvenSeam.seam_ne r)
abbrev x := EvenSeam.a (0 : Fin (r+1))
abbrev y := EvenSeam.b (0 : Fin (r+1))
abbrev evenWord := left (evenC r).subtype (evenC r).subtype (x r) * right (evenC r).subtype (evenC r).subtype (y r)

variable {D : EvenIndex r → Type u} [∀ i, Group (D i)] (marks : ∀ i, Marking (D i))
    (per : ∀ i, SeedDiskCentralizer.Peripheral (marks i))
    (zero : ∀ i, (per i).longitude ∈ commutator (D i))
variable {k k₂ : MarkedGroup.{u}} (kn : KnotDatum k) (kn₂ : KnotDatum k₂)

noncomputable abbrev evenSurface :=
  even (diskHorizontal marks per zero) (evenC r) (evenCoord r) kn

set_option maxHeartbeats 800000 in
theorem even_initial [∀ i, IsMulTorsionFree (D i)] :
    Initial (state (evenSurface r marks per zero kn)) (evenWord r) := by
  let f := diskHorizontal marks per zero
  let a : MarkedGroup := ⟨SeedDiskCentralizer.Ambient marks,SeedDiskCentralizer.marking marks⟩
  let C := evenC r
  let γ := evenCoord r
  let X := x r
  let Y := y r
  have hX : X ∉ C := EvenSeam.letter_out (0,true)
  have hY : Y ∉ C := EvenSeam.letter_out (0,false)
  have ho := EvenSeam.separated r X hX
  have wa := even_axis f C γ kn X Y hX hY
  have hp := even_root f C γ kn X Y hX hY ho
    (disk_primitive marks per X Y (EvenSeam.count (0,true)) (EvenSeam.first_count 0))
  have hk := even_axis_kernel f C γ kn X Y hX hY ho
  have hm : ProductRecognition.coreMeridian a.mark k.mark (h f C γ) (f.central _) = μ (k := k) f C γ :=
    ConcreteRimStep.meridian_identification a.mark k.mark f.ι (w C γ) (f.central _)
  have tk := kn.torsionFree
  let := tk
  let : IsMulTorsionFree a.carrier := FiniteDiskTorsion.ambient marks
  have tf := TowerTorsion.rim a.mark k.mark (h f C γ) (f.central _) (edge_injective f C γ)
  have hxyn : ¬Commute X Y := letters_noncommute (show (0,false) ≠ ((0,true):EvenIndex r) by simp)
  let f' := extend f C γ kn
  have inj : Function.Injective (incl C) := by
    apply Monoid.PushoutI.of_injective (i := false)
    intro i; cases i
    · exact Subtype.val_injective
    · exact fun _ _ he => congrArg Prod.fst he
  apply initial_of_axis (evenSurface r marks per zero kn) tf _ (tree f C γ) wa.2.1 hp
    (hk.trans (congrArg Subgroup.zpowers hm).symm) _ (even_reflection f C γ kn X Y hX hY)
  exact horizontal_nonab f' (fun hc => hxyn ((commute_map_iff inj).mp hc))

variable {D : FreeBoundary.Letter (r+1) → Type u} [∀ i, Group (D i)]
variable (marks' : ∀ i, Marking (D i)) (per' : ∀ i, SeedDiskCentralizer.Peripheral (marks' i))
    (zero' : ∀ i, (per' i).longitude ∈ commutator (D i))
abbrev oddC := Subgroup.zpowers (FreeBoundary.firstBoundary (r+1))
abbrev oddW := Subgroup.zpowers (FreeBoundary.secondBoundary (r+1))
noncomputable abbrev oddCoord := EvenSeam.coordinate _ (FreeBoundary.boundary_nontrivial (r+1)).1
noncomputable abbrev oddCoord₂ := EvenSeam.coordinate _ (FreeBoundary.boundary_nontrivial (r+1)).2
noncomputable abbrev oddSurface := odd (diskHorizontal marks' per' zero') (oddC r) (oddCoord r) kn (oddW r) (oddCoord₂ r) kn₂

set_option maxHeartbeats 1000000 in
private theorem odd_initial_pair [∀ i, IsMulTorsionFree (D i)]
    (C W : Subgroup (FreeBoundary.SurfaceFree (r+1))) (γ : Z ≃* C) (η : Z ≃* W)
    (disj : W ⊓ C = ⊥) :
    Initial (state (odd (diskHorizontal marks' per' zero') C γ kn W η kn₂)) HNNExtension.t := by
  let : Finite (FreeBoundary.Letter (r+1)) := by
    let e : Fin (r+1) ⊕ (Fin (r+1) ⊕ Unit) → FreeBoundary.Letter (r+1)
      | .inl i => .a i
      | .inr (.inl i) => .b i
      | .inr (.inr _) => .c
    apply Finite.of_surjective e
    intro t
    cases t with
    | a i => exact ⟨.inl i,rfl⟩
    | b i => exact ⟨.inr (.inl i),rfl⟩
    | c => exact ⟨.inr (.inr ()),rfl⟩
  let f := diskHorizontal marks' per' zero' 
  let a : MarkedGroup := ⟨SeedDiskCentralizer.Ambient marks',SeedDiskCentralizer.marking marks'⟩
  let f' := afterFirst f C γ kn
  let V := W.map (incl C)
  let γ' := secondCoordinate C W η
  let b := PreliminarySpectrum.rim a k (h f C γ) (f.central _)
  have hm : ProductRecognition.coreMeridian b.mark k₂.mark (h f' V γ') (f'.central _) = μ (k := k₂) f' V γ' :=
    ConcreteRimStep.meridian_identification b.mark k₂.mark f'.ι (w V γ') (f'.central _)
  have wa := odd_axis f C γ kn W η kn₂
  have hp := odd_root f C γ kn W η kn₂
  have hk := odd_axis_kernel f C γ kn W η kn₂ disj
  let : IsMulTorsionFree a.carrier := FiniteDiskTorsion.ambient marks'
  let := kn.torsionFree
  let := kn₂.torsionFree
  let : IsMulTorsionFree b.carrier := TowerTorsion.rim a.mark k.mark _ _ (edge_injective f C γ)
  have tf := TowerTorsion.rim b.mark k₂.mark _ _ (edge_injective f' V γ')
  let u := FreeGroup.of (FreeBoundary.Letter.a (0 : Fin (r+1)))
  let v := FreeGroup.of (FreeBoundary.Letter.b (0 : Fin (r+1)))
  have hv : ¬Commute u v := letters_noncommute (by intro h; cases h)
  have inj (E : Type) [Group E] (H : Subgroup E) : Function.Injective (incl H) := by
    apply Monoid.PushoutI.of_injective (i := false)
    intro i; cases i
    · exact Subtype.val_injective
    · exact fun _ _ he => congrArg Prod.fst he
  have non : ¬Commute (incl V (incl C u)) (incl V (incl C v)) :=
    fun hc => hv ((commute_map_iff (inj _ C)).mp ((commute_map_iff (inj _ V)).mp hc))
  apply initial_of_axis (odd f C γ kn W η kn₂) tf _ (tree f' V γ') wa.2.1 hp
    (hk.trans (congrArg Subgroup.zpowers hm).symm) _ (odd_reflection f C γ kn W η kn₂)
  exact horizontal_nonab (afterSecond f C γ kn W η kn₂) non


private theorem odd_disjoint : oddW r ⊓ oddC r = ⊥ := by
  simpa [oddW,oddC] using FreeBoundary.boundary_cyclic_disjoint (r := r+1) (by omega) 1

theorem odd_initial [∀ i, IsMulTorsionFree (D i)] :
    Initial (state (oddSurface r kn kn₂ marks' per' zero')) HNNExtension.t :=
  odd_initial_pair r kn kn₂ marks' per' zero' _ _ _ _ (odd_disjoint r)

/-- In the order of v2, B₁ carries the inverse of the product of the handle
commutators followed by the boundary letter, and B₂ carries the single boundary letter. -/
noncomputable abbrev oddSurfaceV2 :=
  odd (diskHorizontal marks' per' zero') (oddW r) (oddCoord₂ r) kn (oddC r) (oddCoord r) kn₂

theorem odd_initial_v2 [∀ i, IsMulTorsionFree (D i)] :
    Initial (state (oddSurfaceV2 r kn kn₂ marks' per' zero')) HNNExtension.t :=
  odd_initial_pair r kn kn₂ marks' per' zero' _ _ _ _ ((inf_comm ..).trans (odd_disjoint r))

end EmbeddedSurfaces.ParitySeed
