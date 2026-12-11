import SurfaceConcordance.EightJSJDisk

/-! On the orbit space of one half the widened annular block adds a
rectangle to the disk along one boundary subarc. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev HalfBase := longitudinalSpin.Base
def rectangle : C(I × I,HalfBase) :=
  longitudinalSpin.π.comp (port.comp ⟨fun z => ((z.1,0),z.2),by fun_prop⟩)
def bay : C(vSpin.Base,HalfBase) := vSpin.induced longitudinalSpin inner acts_inner

theorem rectangle_rep (t u : I) (x : Cycle) :
    rectangle (t,u) = longitudinalSpin.π (port ((t,x),u)) := by
  refine (longitudinalSpin.orbits (port ((t,0),u)) _).mpr ⟨x,?_⟩
  rw [acts_port]
  change port ((t,0+x),u) = _
  rw [zero_add]

theorem rectangle_emb : IsClosedEmbedding rectangle := by
  apply rectangle.continuous.isClosedEmbedding
  rintro ⟨s,u⟩ ⟨t,v⟩ e
  obtain ⟨a,h⟩ := (longitudinalSpin.orbits (port ((s,0),u)) (port ((t,0),v))).mp e
  rw [acts_port] at h
  exact Prod.ext (congrArg (fun p : Ann × I => p.1.1) (port_inj h))
    (congrArg (fun q : Ann × I => q.2) (port_inj h))

theorem bay_emb : IsClosedEmbedding bay :=
  bay.continuous.isClosedEmbedding (vSpin.induced_inj longitudinalSpin inner acts_inner inner_inj)

theorem bay_rep (x u : Cycle) :
    bay (vBase (0,x)) = longitudinalSpin.π (inner (torus (x,u))) :=
  congrArg bay (vBase_rep (0,x) u)

theorem meridian_inj : Function.Injective (fun x : Cycle => vBase (0,x)) := by
  intro x y e
  rcases (vBase_eq _ _).mp e with h|h
  · exact (congrArg Prod.snd h).symm
  · have no : (0:I) = unitInterval.symm 0 := congrArg Prod.fst h
    simp at no

theorem half_cover (z : HalfBase) : z ∈ range rectangle ∨ z ∈ range bay := by
  obtain ⟨x,rfl⟩ := longitudinalSpin.onto z
  rcases wedge_exhaust x with ⟨⟨⟨t,x⟩,u⟩,rfl⟩|⟨v,rfl⟩
  · exact .inl ⟨(t,u),rectangle_rep t u x⟩
  · exact .inr ⟨vSpin.π v,rfl⟩

theorem adjust_inj : Function.Injective adjust := by
  intro s t e
  have k : 1/6+2*s.val/3 = 1/6+2*t.val/3 := congrArg Subtype.val e
  exact Subtype.ext (by linarith)

def attachPoint (r : I) : I × I := (adjust r,1)
def attaching : C(I,HalfBase) :=
  rectangle.comp ⟨attachPoint,by unfold attachPoint adjust; fun_prop⟩

theorem attaching_emb : IsClosedEmbedding attaching :=
  attaching.continuous.isClosedEmbedding fun _ _ h =>
    adjust_inj (congrArg Prod.fst (rectangle_emb.injective h))

theorem join_position (r : I) : attaching r = bay (vBase (0,longitude r)) :=
  (congrArg longitudinalSpin.π (port_seam (r,0))).trans (bay_rep (longitude r) 0).symm

theorem half_cross (p : I × I) (v : vSpin.Base) :
    rectangle p = bay v ↔ ∃ r,attachPoint r = p ∧ vBase (0,longitude r) = v := by
  constructor
  · obtain ⟨x,rfl⟩ := vSpin.onto v
    intro e
    obtain ⟨a,h⟩ := (longitudinalSpin.orbits (port ((p.1,0),p.2)) (inner x)).mp e
    rw [acts_port] at h
    let z := annSpin.act (a,((p.1,0),p.2))
    obtain ⟨b,_,hb⟩ := (attach.cross (big z.1,z.2) x).mp (congrArg Subtype.val h)
    change sideAnn b = x at hb
    subst x
    have k := port_inj (h.trans (port_seam b).symm)
    exact ⟨b.1,Prod.ext (congrArg (fun q : Ann × I => q.1.1) k.symm)
      (congrArg (fun q : Ann × I => q.2) k.symm),vBase_rep _ b.2⟩
  · rintro ⟨r,rfl,rfl⟩
    exact join_position r

theorem glued_arc : range rectangle ∩ range bay = range attaching := by
  ext z
  constructor
  · rintro ⟨⟨p,rfl⟩,⟨v,h⟩⟩
    obtain ⟨r,rfl,_⟩ := (half_cross p v).mp h.symm
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨attachPoint r,rfl⟩,⟨_,(join_position r).symm⟩⟩

theorem rear_no (s : I) (hs : s ∉ ({0,1} : Set I)) :
    bay (vBase (0,backArc s)) ∉ range rectangle := by
  rintro ⟨p,h⟩
  obtain ⟨r,_,k⟩ := (half_cross p _).mp h
  obtain ⟨rfl,a⟩ := arcs_meet (meridian_inj k)
  exact hs a

theorem floor_no (u : I) : rectangle (u,0) ∉ range bay := by
  rintro ⟨v,h⟩
  obtain ⟨r,m,_⟩ := (half_cross _ _).mp h.symm
  exact one_ne_zero (congrArg Prod.snd m)

theorem half_disk : ∃ B : Set HalfBase,DiskPair HalfBase B ∧ IsClosed B ∧
    (rectangle '' fourSides \ range bay) ⊆ B ∧ ∀ t,bay (vBase (0,backArc t)) ∈ B := by
  obtain ⟨S,ds,side⟩ := v_disk
  have left : range rectangle ∩ range bay ⊂ rectangle '' fourSides := by
    refine ⟨?_,fun h => floor_no 0 (h ⟨(0,0),.inr (.inr (.inl rfl)),rfl⟩).2⟩
    rw [glued_arc]
    rintro _ ⟨r,rfl⟩
    exact ⟨attachPoint r,.inr (.inr (.inr rfl)),rfl⟩
  have right : range rectangle ∩ range bay ⊂ bay '' S := by
    have mid : Concat.mid ∉ ({0,1} : Set I) := by
      change ¬ (Concat.mid = 0 ∨ Concat.mid = 1)
      rw [Subtype.ext_iff,Subtype.ext_iff]
      change ¬ ((1:ℝ)/2 = 0 ∨ (1:ℝ)/2 = 1)
      norm_num
    refine ⟨?_,fun h => rear_no _ mid (h ⟨_,side _,rfl⟩).1⟩
    rw [glued_arc]
    rintro _ ⟨r,rfl⟩
    exact ⟨_,side _,(join_position r).symm⟩
  have con : IsConnected (range rectangle ∩ range bay) := by
    rw [glued_arc]
    exact isConnected_range attaching.continuous
  have size : (range rectangle ∩ range bay).Nontrivial := by
    rw [glued_arc]
    exact ⟨_,mem_range_self 0,_,mem_range_self 1,fun h => zero_ne_one (attaching_emb.injective h)⟩
  obtain ⟨B,db,cl,l,r⟩ := External.join_disks_on_arc square_pair ds rectangle bay
    rectangle_emb bay_emb half_cover con size left right
  let p := bay.comp (vBase.comp ((ContinuousMap.const I (0:I)).prodMk backArc))
  have inc : range p ⊆ B :=
    extend_arc cl p {0,1} (by simp) fun s h => r ⟨⟨_,side _,rfl⟩,rear_no s h⟩
  exact ⟨B,db,cl,l,fun s => inc (mem_range_self s)⟩

end SurfaceConcordance.GraphBuild.Cut
