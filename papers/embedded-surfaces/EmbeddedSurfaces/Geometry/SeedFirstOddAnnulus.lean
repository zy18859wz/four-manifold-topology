import EmbeddedSurfaces.Geometry.SeedFirstOddStrip

/-! A compact annular neighborhood of the actual based odd product-disk
circle, constructed by translating the polygon arc horizontally and
taking the boundary of each translated product rectangle. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace EmbeddedSurfaces.Geometry.Seed.FirstOddStrip
open ProductMarking PageBoundary HeightBall PolygonTransport FirstOddCut
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable (r : ℕ)
local notation "g" => (2*r+1)

private theorem x_bound (u s : unitInterval) : |(translated r u s).val.1| < 1 := by
  calc
    _ ≤ |u.val*(OddAccess.tip r).val.1| + |shift r s| := abs_add_le _ _
    _ ≤ |(OddAccess.tip r).val.1| + width r := by
      rw [abs_mul,abs_of_nonneg u.property.1]
      exact add_le_add (by simpa using (mul_le_mul_of_nonneg_right u.property.2 (abs_nonneg _))) (shift_bound r s)
    _ < 1 := by linarith [(width_props r).2.1]

theorem no_pair (u s : unitInterval) (w : Square) (h : quotient g (translated r u s)=quotient g w) :
    translated r u s=w := by
  rcases Quotient.exact h with h|⟨i,b,v,h,_⟩
  · exact h
  · exact (translated_off r _ _ _ _ _ h).elim

def squareEdge (p : unitInterval×unitInterval) := (p.1=0 ∨ p.1=1) ∨ p.2=0 ∨ p.2=1

private theorem wall_mem (u s v : unitInterval) :
    (quotient g (translated r u s),v)∈wall g ↔ squareEdge (u,v) := by
  have norm (h : ‖(translated r u s).val‖=1) : u=0 ∨ u=1 := by
    change max |(translated r u s).val.1| |2*u.val-1|=1 at h
    have abs_eq : |2*u.val-1|=1 := by
      rcases max_choice |(translated r u s).val.1| |2*u.val-1| with k|k
      · exact ((x_bound r u s).ne (k.symm.trans h)).elim
      · exact k.symm.trans h
    rcases abs_cases (2*u.val-1) with k|k
    · exact Or.inr (Subtype.ext (by change u.val=1; linarith [k.1]))
    · exact Or.inl (Subtype.ext (by change u.val=0; linarith [k.1]))
  constructor
  · rintro (h|⟨w,he,hw,_⟩)
    · exact Or.inr h
    · exact Or.inl (norm ((no_pair r u s w he.symm) ▸ hw))
  · rintro ((h|h)|h)
    all_goals try exact Or.inl h
    all_goals
      dsimp only at h
      subst u
      refine Or.inr ⟨_,rfl,?_,fun i b v e => (translated_off r _ _ i b v e).elim⟩
      change max |(translated r _ s).val.1| |2*(_ : unitInterval).val-1|=1
      norm_num [max_eq_right (x_bound r _ s).le]

private def wallPoint (u s v : unitInterval) (h : squareEdge (u,v)) : wall g :=
  ⟨(quotient g (translated r u s),v),(wall_mem r u s v).mpr h⟩

def coords : C(surface g,Page g × unitInterval) :=
  (ContinuousMap.subtypeVal _).comp (surfaceEquiv g : C(surface g,wall g))
private def axial (z : Circle) : range (OddAccess.beta r) :=
  ⟨(coords r (OddDiskTurn.boundary r z)).1,(on_surface r _).mp (mem_range_self z)⟩
private def betaEquiv : unitInterval ≃ₜ range (OddAccess.beta r) := by
  letI := PerimeterArcs.page_t2 g
  exact ((OddAccess.beta r).continuous.isClosedEmbedding (OddAccess.injective r)).isEmbedding.toHomeomorph

def parameter : C(Circle,unitInterval×unitInterval) where
  toFun z := ((betaEquiv r).symm (axial r z),(coords r (OddDiskTurn.boundary r z)).2)
  continuous_toFun := ((betaEquiv r).symm.continuous.comp
    ((continuous_fst.comp ((coords r).continuous.comp (OddDiskTurn.boundary r).continuous)).subtype_mk _)).prodMk
    (continuous_snd.comp ((coords r).continuous.comp (OddDiskTurn.boundary r).continuous))

theorem parameter_spec (z : Circle) :
    (OddAccess.beta r (parameter r z).1,(parameter r z).2)=coords r (OddDiskTurn.boundary r z) := by
  exact Prod.ext (congrArg Subtype.val ((betaEquiv r).apply_symm_apply (axial r z))) rfl

private theorem coords_injective : Injective (coords r) := Subtype.val_injective.comp (surfaceEquiv g).injective

theorem parameter_edge (z : Circle) : squareEdge (parameter r z) := by
  let w:=parameter r z
  apply (wall_mem r w.1 FirstChords.half w.2).mp
  rw [translated_center]
  change (OddAccess.beta r w.1,w.2)∈wall g
  rw [parameter_spec]
  exact (surfaceEquiv g _).property

theorem parameter_surj (u v : unitInterval) (h : squareEdge (u,v)) : ∃z, parameter r z=(u,v) := by
  let a := wallPoint r u FirstChords.half v h
  let y := (surfaceEquiv g).symm a
  have co : coords r y=(OddAccess.beta r u,v) := by
    change (surfaceEquiv g ((surfaceEquiv g).symm a)).val=_
    rw [Homeomorph.apply_symm_apply]
    change (quotient g (translated r u FirstChords.half),v)=_; rw [translated_center]; rfl
  have mem : y ∈ range (OddDiskTurn.boundary r) := (on_surface r y).mpr ⟨u,(congrArg Prod.fst co).symm⟩
  obtain ⟨z,hz⟩:=mem
  have e:=(parameter_spec r z).trans ((congrArg (coords r) hz).trans co)
  exact ⟨z,Prod.ext (OddAccess.injective r (congrArg Prod.fst e)) (congrArg (fun p : Page g × unitInterval => p.2) e)⟩

def annulus : C(Circle×unitInterval,surface g) :=
  ((surfaceEquiv g).symm : C(wall g,surface g)).comp
    ⟨fun z => wallPoint r (parameter r z.1).1 z.2 (parameter r z.1).2 (parameter_edge r z.1), by
      apply Continuous.subtype_mk
      exact ((quotient g).continuous.comp ((translated_cont r).comp
        ((continuous_fst.comp ((parameter r).continuous.comp continuous_fst)).prodMk continuous_snd))).prodMk
          (continuous_snd.comp ((parameter r).continuous.comp continuous_fst))⟩

theorem annulus_coords (z : Circle) (s : unitInterval) :
    coords r (annulus r (z,s))=(quotient g (translated r (parameter r z).1 s),(parameter r z).2) :=
  congrArg Subtype.val ((surfaceEquiv g).apply_symm_apply _)

theorem center (z : Circle) : annulus r (z,FirstChords.half)=OddDiskTurn.boundary r z := by
  apply coords_injective r
  rw [annulus_coords,translated_center]
  exact parameter_spec r z

theorem embedding : IsEmbedding (annulus r) := by
  apply IsClosedEmbedding.isEmbedding
  apply (annulus r).continuous.isClosedEmbedding
  rintro ⟨z,s⟩ ⟨w,t⟩ eqn
  have e:=congrArg (coords r) eqn
  rw [annulus_coords,annulus_coords] at e
  have tr:=no_pair r _ _ _ (congrArg Prod.fst e)
  have us : (parameter r z).1=(parameter r w).1 := by
    have h:=congrArg (fun x : Square => x.val.2) tr
    change 2*((parameter r z).1).val-1=2*((parameter r w).1).val-1 at h
    exact Subtype.ext (by linarith)
  have st : s=t := by
    have h:=congrArg (fun x : Square => FirstOddCut.offset r x.val) tr
    rw [translated_offset,translated_offset] at h
    have de := mul_left_cancel₀ (width_props r).1.ne' h
    exact Subtype.ext (by change s.val=t.val; linarith)
  apply Prod.ext _ st
  apply (OddDiskTurn.exact_boundary r).1.injective
  apply coords_injective r
  rw [←parameter_spec,←parameter_spec,us]
  have ev := congrArg (fun p : Page g × unitInterval => p.2) e
  exact Prod.ext rfl ev

def stripSet : Set Square := {z | |FirstOddCut.offset r z.val| < width r}
def pageStrip : Set (Page g) := quotient g '' stripSet r

private theorem page_strip_open : IsOpen (pageStrip r) := by
  apply (isQuotientMap_quotient_mk' (s:=pairing g)).isCoinducing.isOpen_preimage.mp
  have hpre : (quotient g) ⁻¹' pageStrip r=stripSet r := by
    ext z
    constructor
    · rintro ⟨w,hw,ew⟩
      rcases Quotient.exact ew with h|⟨i,b,v,ev,_⟩
      · exact h ▸ hw
      · have bnd:=(width_props r).2.2 w (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,v,ev.symm⟩⟩)
        exact (bnd.not_gt hw).elim
    · intro h; exact ⟨z,h,rfl⟩
  change IsOpen ((quotient g) ⁻¹' pageStrip r)
  rw [hpre]
  apply isOpen_lt _ continuous_const
  unfold FirstOddCut.offset; fun_prop

private theorem unshift (q : Square) (hq : q∈stripSet r) :
    ∃ s : unitInterval, (0<s ∧ s<1) ∧ translated r (yParameter q) s=q := by
  let x:=FirstOddCut.offset r q.val
  change |FirstOddCut.offset r q.val| < width r at hq
  have low:= (abs_lt.mp hq).1
  have hi:= (abs_lt.mp hq).2
  have hl : -1<x/width r := (lt_div_iff₀ (width_props r).1).mpr (by dsimp [x]; linarith)
  have hh : x/width r<1 := (div_lt_iff₀ (width_props r).1).mpr (by dsimp [x]; linarith)
  let s : unitInterval := ⟨(x/width r+1)/2,by constructor <;> linarith⟩
  refine ⟨s,⟨show 0<(x/width r+1)/2 by linarith,show (x/width r+1)/2<1 by linarith⟩,?_⟩
  have sh : shift r s=x := by
    change width r*(2*((x/width r+1)/2)-1)=x
    field_simp [(width_props r).1.ne']; ring
  apply Subtype.ext; apply Prod.ext
  · change ((q.val.2+1)/2)*(OddAccess.tip r).val.1+shift r s=q.val.1
    rw [sh]; dsimp [x,FirstOddCut.offset]; ring
  · change 2*((q.val.2+1)/2)-1=q.val.2; ring

theorem middle_image : annulus r '' {p : Circle×unitInterval | 0<p.2 ∧ p.2<1} = (fun y => (coords r y).1) ⁻¹' pageStrip r := by
  ext y
  constructor
  · rintro ⟨⟨z,s⟩,⟨hs,ht⟩,rfl⟩
    refine ⟨translated r (parameter r z).1 s,?_,(congrArg Prod.fst (annulus_coords r z s)).symm⟩
    change |FirstOddCut.offset r (translated r (parameter r z).1 s).val|<width r
    rw [translated_offset,shift,abs_mul,abs_of_pos (width_props r).1]
    have hss : |2*s.val-1|<1 := abs_lt.mpr ⟨by linarith [show 0<s.val from hs],by linarith [show s.val<1 from ht]⟩
    simpa using mul_lt_mul_of_pos_left hss (width_props r).1
  · rintro ⟨q,hq,he⟩
    obtain ⟨s,hs,htrans⟩:=unshift r q hq
    let v:=(coords r y).2
    have co : (quotient g (translated r (yParameter q) s),v)=coords r y := by
      rw [htrans]; exact Prod.ext he rfl
    have edge := (wall_mem r (yParameter q) s v).mp (co ▸ (surfaceEquiv g y).property)
    obtain ⟨z,hz⟩:=parameter_surj r _ _ edge
    refine ⟨(z,s),hs,coords_injective r ?_⟩
    rw [annulus_coords,hz]; exact co

/-- The translated compact annulus has open middle in the entire closed surface. -/
theorem open_middle : IsOpen (annulus r '' {p : Circle×unitInterval | 0<p.2 ∧ p.2<1}) := by
  let proj : C(surface g,Page g) := ContinuousMap.fst.comp (coords r)
  rw [middle_image]; exact (page_strip_open r).preimage proj.continuous

end EmbeddedSurfaces.Geometry.Seed.FirstOddStrip
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddStrip.center
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddStrip.embedding

#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddStrip.open_middle
