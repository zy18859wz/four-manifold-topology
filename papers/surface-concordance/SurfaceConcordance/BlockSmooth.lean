import SurfaceConcordance.BlockSurface

/-! Smooth and oriented manifold structures on the specified topological
block, its double, and the actual boundary sets used by the gluing. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Klein (piV)

theorem slab_faces :
    piV '' {z | z.1.1 = 0 ∨ z.1.1 = 1} = range torus := by
  ext v
  constructor
  · rintro ⟨⟨⟨r,x⟩,y⟩,h,rfl⟩
    rcases (show r = 0 ∨ r = 1 from h) with rfl|rfl
    · exact ⟨((x:Cycle),((y/2:ℝ):Cycle)),rfl⟩
    · refine ⟨(-(x:Cycle),((y/2:ℝ):Cycle)+Band.half),?_⟩
      have p := joint.q_turn ((1,(x:Cycle)),((y/2:ℝ):Cycle))
      change joint.q ((unitInterval.symm 1,-(x:Cycle)),((y/2:ℝ):Cycle)+Band.half) =
        joint.q ((1,(x:Cycle)),((y/2:ℝ):Cycle)) at p
      rw [unitInterval.symm_one] at p
      exact p
  · rintro ⟨⟨x,y⟩,rfl⟩
    let a := AddCircle.equivIco (1:ℝ) 0 x
    let b := AddCircle.equivIco (1:ℝ) 0 y
    have ax : (a.val:Cycle) = x := AddCircle.coe_equivIco
    have by' : (b.val:Cycle) = y := AddCircle.coe_equivIco
    refine ⟨((0,a.val),2*b.val),Or.inl rfl,?_⟩
    change joint.q ((0,(a.val:Cycle)),(((2*b.val)/2:ℝ):Cycle)) = joint.q ((0,x),y)
    rw [ax,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),by']

theorem twisted_oriented : OrientedBody V (range torus) := by
  rw [← slab_faces]
  apply External.oriented_slab piV Klein.quotient_cover.isCoveringMap Klein.open_piV.surjective
  intro x y e
  obtain ⟨g,rfl⟩ := (Klein.orbit_iff y x).mp e.symm
  refine ⟨g.i,g.j,if g.j % 2 = 0 then 1 else -1,by split <;> norm_num,
    fun z => g • z,rfl,Klein.deck_invariant g,?_⟩
  intro z
  change (((Klein.act g z).1.1:ℝ) = _ ∧ (Klein.act g z).1.2 = _ ∧ (Klein.act g z).2 = _)
  by_cases h : g.j % 2 = 0
  · simp [Klein.act,h]
  · simp [Klein.act,h]
    <;> ring

def upper : C(Surface,Q) := (ContinuousMap.id _).prodMk (.const _ 1)
def lower : C(Surface,Q) := (ContinuousMap.id _).prodMk (.const _ 0)

theorem lower_range : range lower = univ ×ˢ ({0} : Set I) := by
  ext ⟨s,t⟩
  constructor
  · rintro ⟨z,eq⟩
    exact ⟨trivial,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨_,(h : t = 0)⟩
    exact ⟨s,Prod.ext rfl h.symm⟩

theorem q_oriented : OrientedBody Q (range lower ∪ range upper) := by
  have h : range lower ∪ range upper = univ ×ˢ ({0,1} : Set I) := by
    ext ⟨s,t⟩
    constructor
    · rintro (⟨z,e⟩|⟨z,e⟩)
      · exact ⟨trivial,Or.inl (congrArg Prod.snd e).symm⟩
      · exact ⟨trivial,Or.inr (congrArg Prod.snd e).symm⟩
    · rintro ⟨_,(h : t = 0 ∨ t = 1)⟩
      exact h.imp (fun p => ⟨s,Prod.ext rfl p.symm⟩) (fun p => ⟨s,Prod.ext rfl p.symm⟩)
  rw [h]
  exact External.oriented_cylinder surface_closed

theorem ends_disjoint : Disjoint (range lower) (range upper) := by
  rw [disjoint_left]
  rintro _ ⟨s,rfl⟩ ⟨y,e⟩
  exact one_ne_zero (show (1:I) = 0 from congrArg Prod.snd e)

theorem block_oriented : OrientedBody M edge := by
  letI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have h := External.attach_surfaces surface_closed External.torus_surface.1
    External.annulus_chart upper torus (fun _ _ e => congrArg Prod.fst e)
    Klein.torus_closed.injective (range lower) ∅ (isCompact_range lower.continuous).isClosed
    isClosed_empty ends_disjoint (empty_disjoint _) q_oriented (by rw [empty_union]; exact twisted_oriented)
    annular parallels annular_closed.injective parallels_inj
  have e (D : Set Surface) : upper '' D = D ×ˢ ({1} : Set I) := by
    ext ⟨s,t⟩
    constructor
    · rintro ⟨x,hx,eq⟩
      exact ⟨(show x = s from congrArg Prod.fst eq) ▸ hx,(congrArg Prod.snd eq).symm⟩
    · rintro ⟨hs,(h : t = 1)⟩
      exact ⟨s,hs,Prod.ext rfl h.symm⟩
  change OrientedBody M
    ((attach.L '' range lower ∪ attach.L '' (upper '' (interior (range annular))ᶜ)) ∪
     (attach.R '' ∅ ∪ attach.R '' (torus '' (interior (range parallels))ᶜ))) at h
  rw [image_empty,empty_union,union_assoc,lower_range,e] at h
  exact h

theorem double_oriented : ClosedOriented 3 N := by
  exact External.smooth_double (X:=M) (A:=↥edge) ⟨Subtype.val,continuous_subtype_val⟩
    Subtype.val_injective (by rw [show range ((⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥edge,M)) : ↥edge → M) = edge from Subtype.range_coe]; exact block_oriented)

end SurfaceConcordance.GraphBuild
