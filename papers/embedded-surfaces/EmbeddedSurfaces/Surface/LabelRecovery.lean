import EmbeddedSurfaces.Surface.LabelFreeLoops
import EmbeddedSurfaces.Surface.LabelCompletion
import EmbeddedSurfaces.Topology.BasedNaturality

/-! From the conjugacy classes recovered by the group tower to the ordinary
surface mapping class action. The remaining surface isotopy lemma is explicit. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Labels
open OAI.AlgebraicTopology.VanKampen LabelFreeLoops Topology
open scoped OAI.AlgebraicTopology.VanKampen
variable {X : Type*} [TopologicalSpace X]

/-- The component of a loop in the compact-open space of free loops. -/
def freeClass {x : X} (a : Arrow x x) : ZerothHomotopy (FreeLoop X) :=
  Quotient.liftOn a (fun p => ZerothHomotopy.mk (forget p))
    (fun _ _ h => Quotient.sound (of_based h))

theorem freeClass_whisker {x y : X} (a : Arrow x y) (q : Arrow y y) :
    freeClass (a ▷ q ▷ a.symm) = freeClass q := by
  rw [← Path.Homotopic.Quotient.trans_assoc]
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
      exact Quotient.sound (whisker a q)

theorem freeClass_conj {x : X} (g q : Loops X x) :
    freeClass (toPathClass (MulAut.conj g q)) = freeClass (toPathClass q) := by
  change freeClass (((toPathClass g) ▷ toPathClass q) ▷ (toPathClass g).symm) = _
  rw [Path.Homotopic.Quotient.trans_assoc,freeClass_whisker]

structure ParamCurve (S : ClosedOriented 2) where
  curve : C(Circle,S.carrier)
  embedded : IsEmbedding curve

variable {S : ClosedOriented 2}

def ParamCurve.image (a : ParamCurve S) : CircleImage S :=
  ⟨Set.range a.curve,a.curve,a.embedded,rfl⟩

def ParamCurve.cls (a : ParamCurve S) := curveClass S a.image

def ParamCurve.map (a : ParamCurve S) (g : positive S) : ParamCurve S where
  curve := ⟨g.val ∘ a.curve,g.val.continuous.comp a.curve.continuous⟩
  embedded := g.val.isEmbedding.comp a.embedded

theorem ParamCurve.cls_map (a : ParamCurve S) (g : positive S) :
    (a.map g).cls = (QuotientGroup.mk g : MappingClass S) • a.cls := by
  apply congrArg (curveClass S)
  exact Subtype.ext (Set.range_comp g.val a.curve)

/-- One counterclockwise circuit of the parametrized embedded circle. -/
def ParamCurve.turn (a : ParamCurve S) : Arrow (a.curve 1) (a.curve 1) :=
  (toPathClass ((RimIncidence.winding 1).symm (.ofAdd 1))).map a.curve

/-- The usual surface theorem that freely homotopic essential simple curves are
ambient isotopic, here needed only when one is nonseparating. Both choices of
orientation of its parametrization are allowed. -/
def SimpleIsotopy (S : ClosedOriented 2) : Prop :=
  ∀ a b : ParamCurve S, Nonseparating S b.cls →
    (freeClass a.turn = freeClass b.turn ∨ freeClass a.turn = freeClass b.turn.symm) → a.cls = b.cls

/-- A based representative of an unoriented curve also chooses an orientation
and a path from the basepoint to its parametrized starting point. -/
structure BasedCurve (S : ClosedOriented 2) (x : S.carrier) extends ParamCurve S where
  connector : Arrow x (curve 1)

variable {x : S.carrier}
def BasedCurve.element (a : BasedCurve S x) : Loops S.carrier x :=
  toLoop (a.connector ▷ a.turn ▷ a.connector.symm)

/-- Recovery of a signed conjugacy class by the genuine based automorphism
induced by an unbased homeomorphism implies that its surface mapping class
fixes the underlying unoriented curve. -/
theorem fixed_of_recovered (simple : SimpleIsotopy S) (a : BasedCurve S x)
    (ns : Nonseparating S a.cls) (f : positive S) (δ : Arrow x (f.val x))
    (recov : ∃ g, Based.equivalence f.val δ a.element = MulAut.conj g a.element ∨
      Based.equivalence f.val δ a.element = MulAut.conj g a.element⁻¹) :
    (QuotientGroup.mk f : MappingClass S) • a.cls = a.cls := by
  rw [← ParamCurve.cls_map]
  apply simple _ _ ns
  have mapped : freeClass (toPathClass (Based.equivalence f.val δ a.element)) =
      freeClass ((a.toParamCurve.map f).turn) := by
    rw [Based.equivalence_apply,toPathClass_mapBasedLoops,freeClass_whisker]
    change freeClass ((a.connector ▷ a.turn ▷ a.connector.symm).map _) = _
    rw [map_trans,map_trans,map_rev,freeClass_whisker]
    exact congrArg freeClass (Path.Homotopic.Quotient.map_comp (p := toPathClass ((RimIncidence.winding 1).symm (.ofAdd 1))) (f := a.curve) (g := (f.val : C(S.carrier, S.carrier)))).symm
  have old : freeClass (toPathClass a.element) = freeClass a.turn := freeClass_whisker ..
  have rev : freeClass (toPathClass a.element⁻¹) = freeClass a.turn.symm := by
    change freeClass (a.connector ▷ a.turn ▷ a.connector.symm).symm = _
    rw [rev_trans,rev_trans,rev_rev,Path.Homotopic.Quotient.trans_assoc,freeClass_whisker]
  obtain ⟨g,h|h⟩ := recov
  · exact Or.inl (mapped.symm.trans ((congrArg (fun z => freeClass (toPathClass z)) h).trans ((freeClass_conj ..).trans old)))
  · exact Or.inr (mapped.symm.trans ((congrArg (fun z => freeClass (toPathClass z)) h).trans ((freeClass_conj ..).trans rev)))

/-- For a finite sequence of actual embedded curves, one basing for the
surface homeomorphism and signed conjugacy recovery on those generators suffice. -/
theorem rigidity_of_recovered {Y : ClosedOriented 4} (F : SurfaceIn Y) (p : F.surface.carrier)
    (D : List (BasedCurve F.surface p)) (simple : SimpleIsotopy F.surface)
    (nonsep : ∀ d ∈ D, Nonseparating F.surface d.cls)
    (trivial : stabilizer F.surface (D.map fun d => d.cls) = ⊥)
    (recovered : ∀ h ∈ compatible F, ∃ δ : Arrow p (h.2.val p), ∀ d ∈ D, ∃ g,
      Based.equivalence h.2.val δ d.element = MulAut.conj g d.element ∨
      Based.equivalence h.2.val δ d.element = MulAut.conj g d.element⁻¹) :
    topExtendable F = ⊥ ∧ smoothExtendable F = ⊥ := by
  apply extendable_eq_bot F _ trivial
  rintro h hh v hv
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hv
  subst v
  obtain ⟨δ,hδ⟩ := recovered h hh
  exact fixed_of_recovered simple d (nonsep _ hd) h.2 δ (hδ _ hd)

/-- Every geometric label has an oriented, based representative at any basepoint. -/
theorem cls_surjective (p : S.carrier) :
    Function.Surjective (fun d : BasedCurve S p => d.cls) := by
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  letI : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  intro d
  induction d using Quotient.inductionOn with | _ a =>
    obtain ⟨c,hc,he⟩ := a.property
    let m : BasedCurve S p := ⟨⟨c,hc⟩,.mk (PathConnectedSpace.somePath p (c 1))⟩
    exact ⟨m, congrArg (curveClass S) (Subtype.ext he)⟩

/-- Given a nonempty finite-stabilizer chain and the two classical surface
lemmas, produce a finite ordered extension of actual based curves detecting
triviality of both extendable images by group recovery on just those loops. -/
theorem finite_rigidity_tests {Y : ClosedOriented 4} (F : SurfaceIn Y) (p : F.surface.carrier)
    (start : List (CurveClass F.surface)) (c : CurveClass F.surface)
    (distinct : (start ++ [c]).Nodup) (successive : (start ++ [c]).IsChain (MeetOnce F.surface))
    (nonsep : ∀ d ∈ start ++ [c], Nonseparating F.surface d)
    (finite : (stabilizer F.surface (start ++ [c]) : Set (MappingClass F.surface)).Finite)
    (detect : DualDetection F.surface) (simple : SimpleIsotopy F.surface) :
    ∃ (D : List (BasedCurve F.surface p)) (tail : List (CurveClass F.surface)),
      let classes := D.map fun d => d.cls
      classes = start ++ [c] ++ tail ∧ classes.Nodup ∧ classes.IsChain (MeetOnce F.surface) ∧
      (∀ d ∈ classes, Nonseparating F.surface d) ∧ stabilizer F.surface classes = ⊥ ∧
      ((∀ h ∈ compatible F, ∃ δ : Arrow p (h.2.val p), ∀ d ∈ D, ∃ g,
        Based.equivalence h.2.val δ d.element = MulAut.conj g d.element ∨
        Based.equivalence h.2.val δ d.element = MulAut.conj g d.element⁻¹) →
      topExtendable F = ⊥ ∧ smoothExtendable F = ⊥) := by
  classical
  obtain ⟨tail,h1,h2,h3,h4⟩ := complete F.surface detect start c distinct successive nonsep finite
  let L := start ++ [c] ++ tail
  let choose (d : CurveClass F.surface) := (cls_surjective p d).choose
  let D := L.map choose
  have he : D.map (fun d => d.cls) = L := by
    simp only [D,List.map_map]
    convert List.map_id L using 1
    exact congrArg (fun f => L.map f) (funext fun d => (cls_surjective p d).choose_spec)
  refine ⟨D,tail,he,he ▸ h1, he ▸ h2, he ▸ h3, he ▸ h4,?_⟩
  exact rigidity_of_recovered F p D simple
    (fun d hd => h3 _ (by change d.cls ∈ L; rw [← he]; exact List.mem_map_of_mem hd))
    (he ▸ h4)

end EmbeddedSurfaces.Geometry.Labels
