import ClassicalSphereTheorem

/-! A connected diagram of smooth twist generators and the change of
coordinates principle for one circle give two global surface inputs. -/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceGenerators
open Labels Seed Seed.FillChain Seed.FillTransport

variable {S : ClosedOriented 2}

private theorem meetIn_swap {a b : CurveClass S} {n} (h : MeetIn S a b n) : MeetIn S b a n := by
  obtain ⟨u,v,hu,hv,fin,count⟩:=h
  exact ⟨v,u,hv,hu,inter_comm u.val v.val ▸ fin,inter_comm u.val v.val ▸ count⟩

theorem meetOnce_swap {a b : CurveClass S} (h : MeetOnce S a b) : MeetOnce S b a :=
  ⟨meetIn_swap h.1,fun disjoint=>h.2 (meetIn_swap disjoint)⟩

/-- The image change-of-coordinates theorem for a single topological
nonseparating circle. Orientations on the circles themselves are unrestricted. -/
def ImageTransitive (S : ClosedOriented 2) : Prop :=
  ∀ a b : CircleImage S, IsConnected a.valᶜ → IsConnected b.valᶜ →
    ∃ h : positive S,h.val '' a.val = b.val

private def act (f : MappingClass S) (a : NonsepVertex S) : NonsepVertex S :=
  ⟨f • a.val,nonseparating_action f a.property⟩

private theorem class_transitive (all : ImageTransitive S) (a b : NonsepVertex S) :
    ∃ f : MappingClass S,act f a=b := by
  obtain ⟨c,hc,cn⟩:=a.property
  obtain ⟨d,hd,dn⟩:=b.property
  obtain ⟨h,img⟩:=all c d cn dn
  refine ⟨QuotientGroup.mk h,Subtype.ext ?_⟩
  change (QuotientGroup.mk h : MappingClass S) • a.val=b.val
  rw [←hc,←hd,class_smul]
  exact congrArg (curveClass S) (Subtype.ext img)

private abbrev Edge (a b : NonsepVertex S) := MeetOnce S a.val b.val
private abbrev Reach (a b : NonsepVertex S) := Relation.ReflTransGen Edge a b

private theorem backwards {a b : NonsepVertex S} (h : Reach a b) : Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (meetOnce_swap step)

private theorem carry (f : MappingClass S) {a b : NonsepVertex S} (h : Reach a b) :
    Reach (act f a) (act f b) := h.lift (act f) (fun _ _=>meetOnce_action f)

/-- The vertices and all witnesses for connectivity lie in the finite
generating list. Each twist in this finite list has a positive smooth
representative. -/
structure Diagram (S : ClosedOriented 2) (T : TwistAction S) where
  vertices : List (NonsepVertex S)
  base : {v // v∈vertices}
  joined (j : {v // v∈vertices}) : Relation.ReflTransGen
    (fun a b : {v // v∈vertices}=>MeetOnce S a.val.val b.val.val) base j
  generates : T.Generates vertices
  smooth (v : NonsepVertex S) (hv : v∈vertices) :
    T.twist v.val ∈ (smoothPositive S).map (QuotientGroup.mk' (isotopicToOne (positive S)))

variable {T : TwistAction S} (D : Diagram S T)

include D in
/-- The connected component of the finite generating diagram is preserved
by each generator, since its twist fixes a vertex in that component. -/
theorem connected (all : ImageTransitive S) : DualGraphConnected S := by
  let a := D.base.val
  have inside (v : NonsepVertex S) (hv : v∈D.vertices) : Reach a v :=
    Relation.ReflTransGen.lift (p:=Edge) (Subtype.val : {v // v∈D.vertices} → NonsepVertex S) (fun _ _ h=>h) _ _ (D.joined ⟨v,hv⟩)
  have acts (f : MappingClass S) : Reach a (act f a) := by
    have hf : f∈Subgroup.closure (T.twist '' {c | ∃ v∈D.vertices,(v : CurveClass S)=c}) :=
      D.generates.symm ▸ Subgroup.mem_top f
    induction hf using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩:=hw
      have ffix : act (T.twist v.val) v=v := Subtype.ext (T.fixes _)
      have back := carry (T.twist v.val) (backwards (inside v hv))
      rw [ffix] at back
      exact (inside v hv).trans back
    | one => simpa [act] using (Relation.ReflTransGen.refl (r:=Edge) (a:=a))
    | mul f k _ _ fa ka =>
      have endp : act f (act k a)=act (f*k) a := Subtype.ext (mul_smul f k a.val).symm
      exact endp ▸ fa.trans (carry f ka)
    | inv f _ fa =>
      have endp : act f⁻¹ (act f a)=a := Subtype.ext (inv_smul_smul f a.val)
      have invPath := carry f⁻¹ fa
      rw [endp] at invPath
      exact backwards invPath
  have allIn (v : NonsepVertex S) : Reach a v := by
    obtain ⟨f,eqn⟩:=class_transitive all a v
    exact eqn ▸ acts f
  exact fun v w=>(backwards (allIn v)).trans (allIn w)

include D in
/-- Generators represented by smooth positive maps suffice to represent
every mapping class by one such map. -/
theorem smooth_classes : (smoothPositive S).map (QuotientGroup.mk' (isotopicToOne (positive S)))=⊤ := by
  apply top_unique
  rw [←D.generates]
  rw [Subgroup.closure_le]
  rintro w ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact D.smooth v hv

variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

/-- Moving one explicit smooth collar realizes every nonseparating
unoriented topological curve class by a smooth collar. -/
theorem smooth_representatives (hg : 0<g) {T₀ : TwistAction Σ₀}
    (D₀ : Diagram Σ₀ T₀) (all : ImageTransitive Σ₀) : SmoothRepresentatives o := by
  let k := FillTransport.first hg
  obtain ⟨B,full,_,_,im⟩:=FillChain.smooth_annulus k univ isOpen_univ (subset_univ _)
  let M : Band g:=⟨B,full⟩
  have imageM : range M.core=range (FillChain.curve k) := im
  have ns : Nonseparating Σ₀ (M.label o) := ⟨(M.param o).image,rfl,
    show IsConnected (range M.core)ᶜ by rw [imageM]; exact FillChain.nonseparating k⟩
  intro c hc
  obtain ⟨f,eqn⟩:=class_transitive all ⟨M.label o,ns⟩ ⟨c,hc⟩
  have mem : f∈(smoothPositive Σ₀).map (QuotientGroup.mk' (isotopicToOne (positive Σ₀))) :=
    (smooth_classes D₀).symm ▸ Subgroup.mem_top f
  obtain ⟨h,hh,rfl⟩:=mem
  let e : Diff g:=⟨h.val.toEquiv,hh.1,hh.2⟩
  refine ⟨FillTransport.move e M,?_⟩
  have actEq : (QuotientGroup.mk h : MappingClass Σ₀) • M.label o=c := congrArg Subtype.val eqn
  rw [←actEq]
  change curveClass Σ₀ _ = (QuotientGroup.mk h : MappingClass Σ₀) • curveClass Σ₀ _
  rw [class_smul]
  exact congrArg (curveClass Σ₀) (Subtype.ext (FillTransport.move_image e M))

end EmbeddedSurfaces.Geometry.SurfaceGenerators
#print axioms EmbeddedSurfaces.Geometry.SurfaceGenerators.connected
#print axioms EmbeddedSurfaces.Geometry.SurfaceGenerators.smooth_classes
#print axioms EmbeddedSurfaces.Geometry.SurfaceGenerators.smooth_representatives
