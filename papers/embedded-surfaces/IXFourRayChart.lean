import VIIISingleVertex

/-! The four incident half-edges at the vertex of an embedded bouquet
of two circles. The star has no specified cyclic ordering of the labelled
half-edges. Opposite and adjacent pairings give the usual two chart types. -/
noncomputable section
open Set Function Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.SurfaceIntersection.FourRay
open Labels Seed Seed.EnlargedFaces
abbrev Color := Fin 4 → Bool

/-- Rays in the order north, east, south, west. -/
def onRays (c : Color) (b : Bool) (z : Plane) : Prop :=
  (c 0=b ∧ z.1=0 ∧ 0≤z.2) ∨ (c 1=b ∧ z.2=0 ∧ 0≤z.1) ∨
  (c 2=b ∧ z.1=0 ∧ z.2≤0) ∨ (c 3=b ∧ z.2=0 ∧ z.1≤0)

def paired (c : Color) : Prop := (Finset.univ.filter (fun i=>c i=false)).card=2

/-- The ordinary local star of a tame embedding of a bouquet of two
circles in a surface. The two petals are given as embedded circles making
up the graph. Each of their two half-edges occupies a ray, in any order. -/
def BouquetStar (S : ClosedOriented 2) : Prop :=
  ∀ (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
    (p : Bool→C(Circle,G)) (x : G), (∀ b,IsEmbedding (p b)) →
      range (p false) ∪ range (p true)=univ → range (p false)∩range (p true)={x} →
    ∀ (e : C(G,S.carrier)), IsEmbedding e →
      ∃ (j : C(Plane,S.carrier)), IsOpenEmbedding j ∧ j 0=e x ∧
        ∃ c : Color,paired c ∧ ∀ b z,j z∈range (e.comp (p b)) ↔ onRays c b z

private def layout : Fin 6 → Color := ![
  ![false,true,false,true], ![true,false,true,false],
  ![false,false,true,true], ![false,true,true,false],
  ![true,false,false,true], ![true,true,false,false]]

private theorem cases_color (c:Color) (h:paired c) : ∃ i, c=layout i := by
  let (a : Color) : Decidable (paired a) := by unfold paired; infer_instance
  exact (by decide : ∀ a:Color,paired a→∃ i,a=layout i) c h

/-- Undo the bend between the north and east rays. The full new
vertical axis runs along both positive coordinate rays. -/
private def bend : Plane≃ₜPlane where
  toFun z:=(-z.1+max z.2 0,-z.1+max (-z.2) 0)
  invFun z:=(-min z.1 z.2,z.1-z.2)
  left_inv z:=by
    rcases le_total 0 z.2 with h|h
    · simp only [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      rw [min_eq_right (by linarith)]; ext <;> dsimp <;> ring
    · simp only [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      rw [min_eq_left (by linarith)]; ext <;> dsimp <;> ring
  right_inv z:=by
    rcases le_total z.1 z.2 with h|h
    · simp only [min_eq_left h,max_eq_right (sub_nonpos.mpr h),max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
      ext <;> dsimp <;> ring
    · simp only [min_eq_right h,max_eq_left (sub_nonneg.mpr h),max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h))]
      ext <;> dsimp <;> ring
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

private def frame (i : Fin 6) : Plane≃ₜPlane := ![
  Homeomorph.refl Plane,Homeomorph.prodComm ℝ ℝ,bend,bend.trans ((Homeomorph.neg ℝ).prodCongr (.refl ℝ)),
  bend.trans ((Homeomorph.refl ℝ).prodCongr (.neg ℝ)),bend.trans ((Homeomorph.neg ℝ).prodCongr (.neg ℝ))] i

private theorem center (i : Fin 6) : frame i 0=0 := by
  fin_cases i <;> ext <;> simp [frame,bend]

private theorem first (i : Fin 6) (z : Plane) : onRays (layout i) false (frame i z) ↔ z.1=0 := by
  rcases z with ⟨x,y⟩
  fin_cases i <;> simp [frame,bend,onRays,layout] <;> grind

private theorem second (i : Fin 6) (z : Plane) : (if i.val<2 then
  (onRays (layout i) true (frame i z) ↔ z.2=0) else (onRays (layout i) true (frame i z) → 0≤z.1)) := by
  rcases z with ⟨x,y⟩
  fin_cases i <;> simp [frame,bend,onRays,layout] <;> grind

private theorem decomposition {S : ClosedOriented 2} (tame : BouquetStar S)
    (a b : CircleImage S) (x : S.carrier) (one : a.val∩b.val={x}) :
    ∃ j : C(Plane,S.carrier), IsOpenEmbedding j ∧ j 0=x ∧ ∃ c : Color, paired c ∧
      (∀ z,j z∈a.val ↔ onRays c false z) ∧ (∀ z,j z∈b.val ↔ onRays c true z) := by
  let G:=a.val∪b.val
  obtain ⟨f,ef,rf⟩:=a.property
  obtain ⟨h,eh,rh⟩:=b.property
  have crossing : x∈a.val∩b.val := one ▸ mem_singleton _
  let v : G:=⟨x,Or.inl crossing.1⟩
  have ca : IsCompact a.val:=rf ▸ isCompact_range ef.continuous
  have cb : IsCompact b.val:=rh ▸ isCompact_range eh.continuous
  let _ : CompactSpace G:=isCompact_iff_compactSpace.mp (ca.union cb)
  let F:C(Circle,G):=⟨fun t=>⟨f t,Or.inl (rf ▸ mem_range_self t)⟩,f.continuous.subtype_mk _⟩
  let H:C(Circle,G):=⟨fun t=>⟨h t,Or.inr (rh ▸ mem_range_self t)⟩,h.continuous.subtype_mk _⟩
  have inF (z : G) : z∈range F ↔ z.val∈a.val := by
    rw [←rf]; exact ⟨fun ⟨t,e⟩=>⟨t,congrArg Subtype.val e⟩,fun ⟨t,e⟩=>⟨t,Subtype.ext e⟩⟩
  have inH (z : G) : z∈range H ↔ z.val∈b.val := by
    rw [←rh]; exact ⟨fun ⟨t,e⟩=>⟨t,congrArg Subtype.val e⟩,fun ⟨t,e⟩=>⟨t,Subtype.ext e⟩⟩
  let p (c : Bool):=if c then H else F
  let e : C(G,S.carrier):=⟨Subtype.val,continuous_subtype_val⟩
  have op (c : Bool) : IsEmbedding (p c) := by
    cases c
    · exact IsEmbedding.subtypeVal.of_comp_iff.mp ef
    · exact IsEmbedding.subtypeVal.of_comp_iff.mp eh
  have union : range (p false) ∪ range (p true)=univ := by
    apply eq_univ_of_forall; intro z
    exact z.property.imp ((inF z).mpr) ((inH z).mpr)
  have joint : range (p false)∩range (p true)={v} := by
    ext z
    change (z∈range F ∧ z∈range H) ↔ z=v
    rw [inF,inH,←mem_inter_iff,one,mem_singleton_iff]
    exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  obtain ⟨j,ej,org,c,pair,rays⟩:=tame G p v op union joint e IsEmbedding.subtypeVal
  refine ⟨j,ej,org,c,pair,?_,?_⟩
  · intro z; rw [←rf]; exact rays false z
  · intro z; rw [←rh]; exact rays true z

/-- The four-valent vertex theorem implies the precise crossing-or-removable-
contact statement for actual embedded circles, without fixing the cyclic
order of their incident half-edges. -/
theorem vertex_charts {S : ClosedOriented 2} (tame : BouquetStar S) : VertexCharts S := by
  intro a b x one
  obtain ⟨j,ej,org,c,pair,A,B⟩:=decomposition tame a b x one
  obtain ⟨i,rfl⟩:=cases_color c pair
  let u:=j.comp (frame i : C(Plane,Plane))
  have io : IsOpenEmbedding u:=ej.comp (frame i).isOpenEmbedding
  have orig : u 0=x := (congrArg j (center i)).trans org
  have line (z : Plane) : u z∈a.val ↔ z.1=0 := (A _).trans (first i z)
  by_cases cross : i.val<2
  · left; intro y hy
    rw [one,mem_singleton_iff] at hy
    subst y
    let e:=io.toOpenPartialHomeomorph u
    have o : 0∈e.source:=mem_univ _
    refine ⟨e.symm,orig ▸ e.map_source o,orig ▸ e.left_inv o,?_⟩
    intro y hy
    have val : u (e.symm y)=y:=e.right_inv hy
    have other (z : Plane) : u z∈b.val ↔ z.2=0 := (B _).trans (by simpa [cross] using second i z)
    have lineAt:=line (e.symm y); have otherAt:=other (e.symm y)
    rw [val] at lineAt otherAt; exact ⟨lineAt,otherAt⟩
  · right
    refine ⟨u,io,orig,line,?_⟩
    intro z h
    exact (show onRays (layout i) true (frame i z)→0≤z.1 from by simpa [cross] using second i z) ((B _).mp h)

end EmbeddedSurfaces.Geometry.SurfaceIntersection.FourRay
#print axioms EmbeddedSurfaces.Geometry.SurfaceIntersection.FourRay.vertex_charts
