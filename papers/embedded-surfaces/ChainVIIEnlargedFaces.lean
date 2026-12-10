import EmbeddedSurfaces.Surface.LabelRigidBands
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! Complementary components of an enlarged chain on the actual surface.
The classical plane-domain and simultaneous-position inputs are kept explicit. -/
noncomputable section
open Set Function Topology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.EnlargedFaces
open Labels FillTransport

/-- The classical theorem on complementary domains of a plane continuum,
in coordinates on any space homeomorphic to the plane. -/
def PlaneDomains : Prop :=
  ∀ (D : Type) [TopologicalSpace D], Nonempty (D ≃ₜ Plane) →
    ∀ W : Set D, IsOpen W → IsConnected ((OnePoint.some '' W)ᶜ : Set (OnePoint D)) →
    ∀ x : W, Nonempty (↥(connectedComponent x) ≃ₜ Plane)

variable {X : Type} [TopologicalSpace X] [T2Space X]

private noncomputable def collapse (P : Set X) (x : X) : OnePoint (↥Pᶜ) := by
  classical
  exact if h : x ∈ P then OnePoint.infty else OnePoint.some ⟨x,h⟩

omit [TopologicalSpace X] [T2Space X] in
private theorem collapse_pre (P : Set X) (W : Set (OnePoint (↥Pᶜ))) (hw : OnePoint.infty ∉ W) :
    collapse P ⁻¹' W = Subtype.val '' (OnePoint.some ⁻¹' W : Set (↥Pᶜ)) := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hp : x∈P
    · exact False.elim (hw (by simpa [collapse,hp] using hx))
    · exact ⟨⟨x,hp⟩,by simpa [collapse,hp] using hx,rfl⟩
  · rintro ⟨⟨y,hy⟩,hz,rfl⟩
    simpa [collapse,show y∉P from hy] using hz

private theorem collapse_cont (P : Set X) (hP : IsClosed P) : Continuous (collapse P) := by
  apply continuous_def.mpr
  intro W hW
  by_cases hi : OnePoint.infty ∈ W
  · rw [←isClosed_compl_iff,←preimage_compl,collapse_pre P Wᶜ (not_not_intro hi)]
    exact (((OnePoint.isOpen_iff_of_mem' hi).mp hW).1.image continuous_subtype_val).isClosed
  · rw [collapse_pre P W hi]
    exact hP.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem hi).mp hW)

private def componentTransport {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (e : U ≃ₜ V) (x : U) : ↥(connectedComponent x) ≃ₜ ↥(connectedComponent (e x)) :=
  e.subtype fun y => ⟨fun h => e.continuous.mapsTo_connectedComponent x h,fun h => by
    simpa using e.symm.continuous.mapsTo_connectedComponent (e x) h⟩

/-- Any connected closed enlargement of a graph with a single plane face
has plane faces, conditional only on the planar complementary-domain theorem. -/
theorem enlarge (planar : PlaneDomains) {P G : Set X} (closedP : IsClosed P)
    (point : P.Nonempty) (face : Nonempty (↥Pᶜ ≃ₜ Plane)) (hPG : P ⊆ G)
    (closedG : IsClosed G) (connectedG : IsConnected G) (x : ↥Gᶜ) :
    Nonempty (↥(connectedComponent x) ≃ₜ Plane) := by
  classical
  let W : Set (↥Pᶜ) := Subtype.val ⁻¹' Gᶜ
  have img : (collapse P '' G) = (OnePoint.some '' W)ᶜ := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      constructor
      · intro _; exact OnePoint.infty_notMem_image_coe
      · intro _
        obtain ⟨a,ha⟩:=point
        exact ⟨a,hPG ha,by simp [collapse,ha]⟩
    | coe y =>
      have hc : collapse P y.val=OnePoint.some y := by simp [collapse,show y.val∉P from y.property]
      have eqn : OnePoint.some y∈OnePoint.some '' W ↔ y∈W := OnePoint.coe_injective.mem_set_image
      rw [mem_compl_iff,eqn]
      constructor
      · rintro ⟨a,ha,he⟩ hW
        by_cases h : a∈P
        · simp [collapse,h] at he
        · have hey : (⟨a,h⟩ : ↥Pᶜ)=y := OnePoint.coe_injective (by simpa [collapse,h] using he)
          exact hW ((congrArg Subtype.val hey : a=y.val) ▸ ha)
      · intro hy
        exact ⟨y.val,not_not.mp hy,hc⟩
  have target : (Subtype.val '' W : Set X)=Gᶜ := by
    ext y
    exact ⟨fun ⟨z,hz,e⟩=>e ▸ hz,fun hy=>⟨⟨y,fun hp=>hy (hPG hp)⟩,hy,rfl⟩⟩
  let e : W ≃ₜ ↥Gᶜ := (IsEmbedding.subtypeVal.homeomorphImage W).trans (Homeomorph.setCongr target)
  have result := planar _ face W (closedG.isOpen_compl.preimage continuous_subtype_val)
    (img ▸ connectedG.image _ (collapse_cont P closedP).continuousOn) (e.symm x)
  exact result.map fun h=>(componentTransport e.symm x).trans h

variable {S : ClosedOriented 2}

def trace (R : List (CircleImage S)) : Set S.carrier := ⋃ a ∈ R, a.val

private theorem trace_cons (a : CircleImage S) (r : List (CircleImage S)) :
    trace (a::r)=a.val ∪ trace r := by ext x; simp [trace]

private theorem trace_closed (r : List (CircleImage S)) : IsClosed (trace r) := by
  induction r with
  | nil => simp [trace]
  | cons a t ih =>
    obtain ⟨f,_,hf⟩:=a.property
    rw [trace_cons,←hf]
    exact (isCompact_range f.continuous).isClosed.union ih

private theorem connected_image (a : CircleImage S) : IsConnected a.val := by
  obtain ⟨f,_,hf⟩:=a.property
  exact hf ▸ isConnected_range f.continuous

private theorem touching {a b : CircleImage S}
    (h : MeetOnce S (curveClass S a) (curveClass S b)) : (a.val∩b.val).Nonempty := by
  by_contra! hempty
  have he : a.val ∩ b.val = ∅ := hempty
  exact h.2 ⟨a,b,rfl,rfl,he ▸ finite_empty,by rw [he]; simp⟩

theorem connected_trace (a : CircleImage S) (r : List (CircleImage S))
    (ch : ((a::r).map (curveClass S)).IsChain (MeetOnce S)) : IsConnected (trace (a::r)) := by
  induction r generalizing a with
  | nil => simpa [trace] using connected_image a
  | cons b t ih =>
    obtain ⟨meet,next⟩:=List.isChain_cons_cons.mp ch
    rw [trace_cons]
    apply (connected_image a).union _ (ih b next)
    obtain ⟨x,h₁,h₂⟩:=touching meet
    exact ⟨x,h₁,by rw [trace_cons]; exact Or.inl h₂⟩

/-- Topological transversality at each intersection. A chart on the surface
takes the two local curve germs to the two coordinate axes. -/
def CrossingCharts (a b : CircleImage S) : Prop :=
  ∀ x∈a.val∩b.val, ∃ e : OpenPartialHomeomorph S.carrier Plane, x∈e.source ∧ e x=0 ∧
    ∀ y∈e.source, (y∈a.val ↔ (e y).1=0) ∧ (y∈b.val ↔ (e y).2=0)

private theorem moved_crossing (f : positive S) {a b : CircleImage S} (h : CrossingCharts a b) :
    CrossingCharts (move S f a) (move S f b) := by
  have pull (z : S.carrier) (t : CircleImage S) : z∈(move S f t).val ↔ f.val.symm z∈t.val := by
    change z∈f.val '' t.val ↔ _
    exact ⟨fun ⟨w,hw,e⟩=>e ▸ (f.val.symm_apply_apply w).symm ▸ hw,fun hw=>⟨_,hw,f.val.apply_symm_apply z⟩⟩
  intro x hx
  obtain ⟨e,src,zero,localAxes⟩:=h (f.val.symm x) ⟨(pull x a).mp hx.1,(pull x b).mp hx.2⟩
  refine ⟨f.val.symm.toOpenPartialHomeomorph.trans e,⟨mem_univ _,src⟩,zero,?_⟩
  intro y hy
  obtain ⟨left,right⟩:=localAxes _ hy.2
  exact ⟨(pull y a).trans left,(pull y b).trans right⟩

/-- A literal pair of circle images attains the geometric minimum. -/
def Minimal (a b : CircleImage S) : Prop :=
  (a.val∩b.val).Finite ∧ (∀ n : ℕ, MeetIn S (curveClass S a) (curveClass S b) n →
    (a.val∩b.val).ncard ≤ n) ∧ CrossingCharts a b

/-- Simultaneous minimal position relative to a chain. The old circles have
the chain incidence pattern; this hypothesis concerns only intersections,
with no assertion about faces, other complementary regions or stabilizers. -/
def RelativePosition (S : ClosedOriented 2) : Prop :=
  ∀ (n : ℕ) (c : Fin n→CircleImage S),
    (∀ i j : Fin n, j.val=i.val+1 → ∃ x, (c i).val∩(c j).val={x}) →
    (∀ i j : Fin n, i.val+1<j.val → Disjoint (c i).val (c j).val) →
    ∀ t : List (CurveClass S), let d:=(List.ofFn c).map (curveClass S)++t
    d.Nodup → d.IsChain (MeetOnce S) → (∀ a∈d,Nonseparating S a) →
    ∃ r : List (CircleImage S), r.map (curveClass S)=t ∧ (List.ofFn c++r).Pairwise Minimal

/-- Ordinary simultaneous minimal-position existence on a collection of
distinct nonseparating classes, with no fixed prefix. -/
def SimultaneousPosition (S : ClosedOriented 2) : Prop :=
  ∀ d : List (CurveClass S), d.Nodup → (∀ a∈d,Nonseparating S a) →
    ∃ r : List (CircleImage S), r.map (curveClass S)=d ∧ r.Pairwise Minimal

/-- The simultaneous ambient isotopy part of the Alexander method for
a chain. It compares only two copies of the chain. -/
def ChainAlignment (S : ClosedOriented 2) : Prop :=
  ∀ (n : ℕ) (c : Fin n→CircleImage S),
    (∀ i j : Fin n, j.val=i.val+1 → ∃ x, (c i).val∩(c j).val={x}) →
    (∀ i j : Fin n, i.val+1<j.val → Disjoint (c i).val (c j).val) →
    let d:=(List.ofFn c).map (curveClass S)
    d.Nodup → d.IsChain (MeetOnce S) → (∀ a∈d, Nonseparating S a) →
    ∀ r : List (CircleImage S), r.map (curveClass S)=d → r.Pairwise Minimal →
    ∃ f∈isotopicToOne (positive S),r.map (move S f)=List.ofFn c

theorem relative_of_alignment (ordinary : SimultaneousPosition S) (align : ChainAlignment S) :
    RelativePosition S := by
  intro n c adjacent separated t d nd ch ns
  let P:=(List.ofFn c).map (curveClass S)
  have len : P.length=n := by simp [P]
  obtain ⟨r,hr,minimal⟩:=ordinary _ nd ns
  change r.map (curveClass S)=P++t at hr
  have oldMarks : (r.take n).map (curveClass S)=P := by
    rw [List.map_take,hr,←len]; simp
  have tail : (r.drop n).map (curveClass S)=t := by
    rw [List.map_drop,hr,←len]; simp
  obtain ⟨f,hf,restore⟩:=align n c adjacent separated nd.of_append_left ch.left_of_append
    (fun a ha => ns a (List.mem_append_left _ ha)) (r.take n) oldMarks minimal.take
  have same (a : CircleImage S) : curveClass S (move S f a)=curveClass S a :=
    (Quotient.sound (s:=circleSetoid S) (a:=a) (b:=move S f a) ⟨f,hf,rfl⟩).symm
  have preserve (a b : CircleImage S) (m : Minimal a b) : Minimal (move S f a) (move S f b) := by
    unfold Minimal
    change (f.val '' a.val∩f.val '' b.val).Finite ∧ _
    rw [same,same]
    change (f.val '' a.val∩f.val '' b.val).Finite ∧ (∀ n,MeetIn S (curveClass S a) (curveClass S b) n →
      (f.val '' a.val∩f.val '' b.val).ncard≤n) ∧ _
    rw [←image_inter f.val.injective,Set.ncard_image_of_injective _ f.val.injective]
    exact ⟨m.1.image _,m.2.1,moved_crossing f m.2.2⟩
  refine ⟨(r.drop n).map (move S f),?_,?_⟩
  · rw [List.map_map,←tail]; exact List.map_congr_left fun a _=>same a
  · rw [←restore,←List.map_append,List.take_append_drop]
    exact minimal.map (move S f) preserve

def Fills (S : ClosedOriented 2) (d : List (CurveClass S)) : Prop :=
  ∃ r : List (CircleImage S), r.map (curveClass S)=d ∧ r.Pairwise Minimal ∧
    ∀ x : ↥(trace r)ᶜ, Nonempty (↥(connectedComponent x) ≃ₜ Plane)

variable {g : ℕ} (o : Orientation 2 (surface g)) {hg : 0<g} {head : Band g}
local notation "Σ₀" => orientedSurface g o
variable (F : FillTransport.Family hg head)

/-- The enlarged ordered classes in the actual surface have simultaneous
minimal representatives with disk complementary components. -/
theorem family (planar : PlaneDomains) (position : RelativePosition Σ₀)
    (tail : List (CurveClass Σ₀)) (nd : (F.prefix o++tail).Nodup)
    (ch : (F.prefix o++tail).IsChain (MeetOnce Σ₀))
    (ns : ∀ c∈F.prefix o++tail,Nonseparating Σ₀ c) : Fills Σ₀ (F.prefix o++tail) := by
  let c (i : Fin (2*g)) := ((F.band i).param o).image
  let p:=List.ofFn c
  have labs : p.map (curveClass Σ₀)=F.prefix o := List.map_ofFn ..
  obtain ⟨r,marks,minimal⟩:=position _ c F.adjacent F.separated tail
    ((congrArg (·++tail) labs).symm ▸ nd) ((congrArg (·++tail) labs).symm ▸ ch)
    ((congrArg (·++tail) labs).symm ▸ ns)
  have allMarks : (p++r).map (curveClass Σ₀)=F.prefix o++tail := by rw [List.map_append,labs,marks]
  have hp : trace p=⋃ i,range (F.band i).core := by ext x; simp [trace,p,c,ParamCurve.image,Band.param]; constructor <;> rintro ⟨i,y,e⟩ <;> exact ⟨i,y,e⟩
  have prefixPoint : (trace p).Nonempty := by
    rw [hp]
    exact ⟨_,mem_iUnion.mpr ⟨first hg,mem_range_self (1:Circle)⟩⟩
  have incl : trace p ⊆ trace (p++r) := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := (show ∃ a∈p,x∈a.val by simpa [trace] using hx)
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨List.mem_append_left _ ha,hx⟩⟩
  have con : IsConnected (trace (p++r)) := by
    have chain := allMarks.symm ▸ ch
    cases h : p++r with
    | nil => have emp := prefixPoint.mono incl; simp [h,trace] at emp
    | cons a rest => exact connected_trace a rest (h ▸ chain)
  refine ⟨p++r,allMarks,minimal,?_⟩
  exact enlarge planar (trace_closed p) prefixPoint ⟨(Homeomorph.setCongr (congrArg compl hp)).trans F.face⟩
    incl (trace_closed (p++r)) con

/-- The prescribed smooth nonseparating head extends to the same enlarged
tuple satisfying minimal disk filling, ordered intersection and trivial stabilizer. -/
theorem anchored (hg₂ : 2≤g) (B : Band g) (conn : IsPathConnected (range B.core)ᶜ)
    (trans : PositiveTransitive o) (smooth : SmoothRepresentatives o)
    (T : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : T.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (planar : PlaneDomains) (position : RelativePosition Σ₀) :
    ∃ (F : FillTransport.Family (lt_of_lt_of_le (by decide : 0<2) hg₂) B) (tail : List (Band g)),
      let d:=(List.ofFn F.band++tail).map (Band.label o)
      d.Nodup ∧ d.IsChain (MeetOnce Σ₀) ∧ (∀ c∈d,Nonseparating Σ₀ c) ∧
      stabilizer Σ₀ d=⊥ ∧ Fills Σ₀ d := by
  obtain ⟨F,t,nd,ch,ns,rig⟩:=FillTransport.anchored o hg₂ B conn trans smooth T connected C gen centerless
  refine ⟨F,t,nd,ch,ns,rig,?_⟩
  have lists : (List.ofFn F.band++t).map (Band.label o)=F.prefix o++t.map (Band.label o) := by
    rw [List.map_append,List.map_ofFn]; rfl
  rw [lists] at nd ch ns ⊢
  exact family o F planar position _ nd ch ns

/-- Essentiality is independent of the parametrization of an embedded
circle representing the given unoriented class. -/
def Essential (S : ClosedOriented 2) (c : CurveClass S) : Prop :=
  ∀ a : ParamCurve S, a.cls=c → ¬ a.curve.Nullhomotopic

private theorem transfer_essential {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Circle,X)) (h : C(Circle,Y)) (hf : IsEmbedding f) (hh : IsEmbedding h)
    (e : X ≃ₜ Y) (same : e '' range f = range h) (essential : ¬ f.Nullhomotopic) :
    ¬ h.Nullhomotopic := by
  let b : C(Circle,Y) := (e : C(X,Y)).comp f
  have hb : IsEmbedding b := e.isEmbedding.comp hf
  have im : range b=range h := (range_comp e f).trans same
  let j := (hb.toHomeomorph.trans (Homeomorph.setCongr im)).trans hh.toHomeomorph.symm
  have reaches (z : Circle) : h (j z)=b z :=
    congrArg Subtype.val (hh.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr im) (hb.toHomeomorph z)))
  intro null
  apply essential
  have eqn : (e.symm : C(Y,X)).comp (h.comp (j : C(Circle,Circle)))=f := by
    ext z
    change e.symm (h (j z))=f z
    rw [reaches]; exact e.symm_apply_apply _
  rw [←eqn]; exact (null.comp_left (j : C(Circle,Circle))).comp_right _

include F in
theorem essential_of_transitive (trans : PositiveTransitive o) (smooth : SmoothRepresentatives o)
    (c : CurveClass Σ₀) (ns : Nonseparating Σ₀ c) : Essential Σ₀ c := by
  intro a ha
  obtain ⟨b,hb⟩:=smooth c ns
  obtain ⟨v,hv,vc⟩:=ns
  obtain ⟨I,_,ai⟩:=(curveClass_eq_iff Σ₀ v (b.param o).image).mp (hv.trans hb.symm)
  have im : (I.atTime 1).val '' v.val = range b.core := congrArg Subtype.val ai
  have conn : IsConnected (range b.core)ᶜ := by
    rw [←im,←(I.atTime 1).val.image_compl]
    exact vc.image _ (I.atTime 1).val.continuous.continuousOn
  let :=ChartedSpace.locallyPathConnectedSpace (Euclid 2) (surface g)
  have pc := (isCompact_range b.core.continuous).isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp conn
  let i:=first hg
  obtain ⟨d,_,bd⟩:=trans (F.band i) b (F.nonseparating i) pc
  obtain ⟨J,_,ma⟩:=(curveClass_eq_iff Σ₀ (b.param o).image a.image).mp (hb.trans ha.symm)
  have ma' : (J.atTime 1).val '' range b.core=range a.curve := congrArg Subtype.val ma
  have firstEssential:=transfer_essential (FillChain.curve i) (F.band i).core (FillChain.embedded i).isEmbedding
    (F.band i).smoothEmbedding.isEmbedding F.placement.toHomeomorph (F.images i).symm (FillChain.essential i)
  have second:=transfer_essential (F.band i).core b.core (F.band i).smoothEmbedding.isEmbedding
    b.smoothEmbedding.isEmbedding d.toHomeomorph bd firstEssential
  exact transfer_essential b.core a.curve b.smoothEmbedding.isEmbedding a.embedded
    (J.atTime 1).val ma' second

/-- Section 12's ordered filling system, conditional on classical inputs
about the surface and the plane. The representatives for minimal position
and for the disk-face conclusion form one and the same family. -/
theorem ordered_system (hg₂ : 2≤g) (B : Band g) (conn : IsPathConnected (range B.core)ᶜ)
    (trans : PositiveTransitive o) (smooth : SmoothRepresentatives o)
    (T : TwistAction Σ₀) (connected : DualGraphConnected Σ₀) (C : List (NonsepVertex Σ₀))
    (gen : T.Generates C) (centerless : Subgroup.center (MappingClass Σ₀)=⊥)
    (planar : PlaneDomains) (ordinary : SimultaneousPosition Σ₀) (align : ChainAlignment Σ₀) :
    ∃ (F : FillTransport.Family (lt_of_lt_of_le (by decide : 0<2) hg₂) B) (tail : List (Band g)),
      let d:=(List.ofFn F.band++tail).map (Band.label o)
      d.Nodup ∧ d.IsChain (MeetOnce Σ₀) ∧ (∀ c∈d, Nonseparating Σ₀ c ∧ Essential Σ₀ c) ∧
      stabilizer Σ₀ d=⊥ ∧ Fills Σ₀ d := by
  obtain ⟨F,t,nd,ch,ns,rg,fs⟩:=anchored o hg₂ B conn trans smooth T connected C gen centerless planar
    (relative_of_alignment ordinary align)
  exact ⟨F,t,nd,ch,fun c h=>⟨ns c h,essential_of_transitive o F trans smooth c (ns c h)⟩,rg,fs⟩

end EmbeddedSurfaces.Geometry.Seed.EnlargedFaces
#print axioms EmbeddedSurfaces.Geometry.Seed.EnlargedFaces.enlarge
#print axioms EmbeddedSurfaces.Geometry.Seed.EnlargedFaces.family
#print axioms EmbeddedSurfaces.Geometry.Seed.EnlargedFaces.anchored
#print axioms EmbeddedSurfaces.Geometry.Seed.EnlargedFaces.relative_of_alignment
#print axioms EmbeddedSurfaces.Geometry.Seed.EnlargedFaces.essential_of_transitive
#print axioms EmbeddedSurfaces.Geometry.Seed.EnlargedFaces.ordered_system
