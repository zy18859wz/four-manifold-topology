import SurfaceConcordance.EightJSJSlope

/-! Connectivity of the two closed cut regions, including the actual
surface complement of the enlarged annulus in the doubled tile. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance pathI : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))

def newArc := alongArc (-3/16) (3/8)
def outerArc := alongArc (-3/16) (3/8-1)
theorem newArc_eq (t : I) : newArc t = ang (offset t) := by
  rw [offset_eq]; rfl

theorem outer_iff (x : Cycle) : x ∈ range outerArc ↔
    ∀ r, x = ang (offset r) → r = 0 ∨ r = 1 := by
  constructor
  · rintro ⟨s,rfl⟩ r e
    rcases along_meet (-3/16) (3/8) (by norm_num) (by norm_num)
      ((newArc_eq r).trans e.symm) with h|h
    · exact .inl h.1
    · exact .inr h.1
  · intro h
    rcases along_cover (-3/16) (3/8) (by norm_num) (by norm_num) x with ⟨t,e⟩|e
    · exact ⟨t,(along_edge _ _ (h t (e.symm.trans (newArc_eq t)))).symm.trans e⟩
    · exact e

theorem outside_formula :
    outside = doubleTile.L '' trimmed (range outerArc) ∪ range doubleTile.R := by
  ext x
  constructor
  · intro h
    have hx : x ∈ range doubleTile.L ∪ range doubleTile.R := doubleTile.exhaust.symm ▸ mem_univ x
    rcases hx with ⟨p,rfl⟩|hx
    · refine .inl ⟨p,(outer_iff _).mpr ?_,rfl⟩
      intro r e
      have k : big (r,p.val.2) = doubleTile.L p :=
        congrArg doubleTile.L (Subtype.ext (Prod.ext e.symm rfl))
      exact (big_outside _).mp (k.symm ▸ h)
    · exact .inr hx
  · intro h
    change x ∉ interior (range big)
    rw [big_open]
    rintro ⟨⟨r,s⟩,no,e⟩
    rcases h with ⟨p,hp,rfl⟩|⟨p,rfl⟩
    · have eq := doubleTile.inj_left (show doubleTile.L (stripTile (large r,s)) = doubleTile.L p from e)
      exact no ((outer_iff _).mp hp r (congrArg (fun z : Tile => z.val.1) eq.symm))
    · obtain ⟨q,hq,_⟩ := (doubleTile.cross (stripTile (large r,s)) p).mp e
      exact offset_away r _ (rim_far q) (congrArg (fun z : Tile => z.val.1) hq)

theorem outside_connected : IsPathConnected outside := by
  rw [outside_formula]
  exact doubled_trimmed _ (isPathConnected_range outerArc.continuous)
    (fun x h => (outer_iff x).mpr fun r e => (offset_away r x h e).elim)

theorem piece_connected : IsPathConnected (range piece) := by
  letI : PathConnectedSpace ↥outside := isPathConnected_iff_pathConnectedSpace.mp outside_connected
  exact isPathConnected_range piece.continuous

theorem wedge_connected : IsPathConnected wedge :=
  (isPathConnected_range window.continuous).union (isPathConnected_range attach.R.continuous)
    ⟨_,⟨seamPoint pole,congrArg Subtype.val (port_seam pole)⟩,⟨sideAnn pole,rfl⟩⟩

theorem other_connected : IsPathConnected other := by
  have e : other = duplicate.L '' wedge ∪ duplicate.R '' wedge := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,p,h⟩ := copy_exhaust ⟨z,hz⟩
      cases i
      · exact .inl ⟨_,p.property,congrArg Subtype.val h⟩
      · exact .inr ⟨_,p.property,congrArg Subtype.val h⟩
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) <;> exact hx
  rw [e]
  let z := window (pole,0)
  have edgeZ : z ∈ edge := .inl ⟨(big pole,0),⟨mem_univ _,rfl⟩,rfl⟩
  have core : z ∈ wedge := .inl (mem_range_self _)
  exact (wedge_connected.image duplicate.L.continuous).union
    (wedge_connected.image duplicate.R.continuous)
    ⟨_,⟨_,core,duplicate.joined ⟨z,edgeZ⟩⟩,⟨_,core,rfl⟩⟩

end SurfaceConcordance.GraphBuild.Cut
