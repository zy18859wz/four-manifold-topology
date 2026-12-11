import SurfaceConcordance.BlockGraph
import SurfaceConcordance.GraphBuildNonsep

/-! Both individual cutting tori in the actual double are nonseparating. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def trimmed (U : Set Cycle) : Set Tile := {z | z.val.1 ∈ U}

theorem trimmed_connected (U : Set Cycle) (con : IsPathConnected U) (far : farArc ⊆ U) :
    IsPathConnected (trimmed U) := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  have sub : U ×ˢ innerArc ⊆ Subtype.val '' trimmed U := by
    intro z hz
    exact ⟨⟨z,.inr ⟨mem_univ _,hz.2⟩⟩,hz.1,rfl⟩
  have x₀ := far (show ang (1/4) ∈ farArc from ⟨1/4,by norm_num,rfl⟩)
  have y₀ : ang 0 ∈ innerArc := ⟨0,by norm_num,rfl⟩
  have conn := con.prod inner_connected
  refine ⟨(ang (1/4),ang 0),sub ⟨x₀,y₀⟩,?_⟩
  rintro _ ⟨⟨⟨x,y⟩,hxy⟩,hx,rfl⟩
  change x ∈ U at hx
  rcases hxy with h|h
  · have line : ({x} : Set Cycle) ×ˢ (univ : Set Cycle) ⊆ Subtype.val '' trimmed U := by
      rintro ⟨z,v⟩ ⟨(hz : z = x),_⟩
      subst z
      exact ⟨⟨(x,v),.inl ⟨h.1,mem_univ _⟩⟩,hx,rfl⟩
    exact ((conn.joinedIn _ ⟨x₀,y₀⟩ (x,ang 0) ⟨hx,y₀⟩).mono sub).trans
      ((((isPathConnected_singleton x).prod isPathConnected_univ).joinedIn (x,ang 0)
        ⟨rfl,mem_univ _⟩ (x,y) ⟨rfl,mem_univ _⟩).mono line)
  · exact (conn.joinedIn _ ⟨x₀,y₀⟩ (x,y) ⟨hx,h.2⟩).mono sub


theorem doubled_trimmed (U : Set Cycle) (con : IsPathConnected U) (far : farArc ⊆ U) :
    IsPathConnected (doubleTile.L '' trimmed U ∪ range doubleTile.R) := by
  have q : (ang (1/4),ang (1/4)) ∈ rimSet :=
    .inl ⟨by simp [points],⟨1/4,by norm_num,rfl⟩⟩
  let p : Rim := ⟨_,q⟩
  have hp : rimIn p ∈ trimmed U := far ⟨1/4,by norm_num,rfl⟩
  exact ((trimmed_connected U con far).image doubleTile.L.continuous).union
    (isPathConnected_range doubleTile.R.continuous)
    ⟨_,⟨_,hp,doubleTile.joined p⟩,⟨_,rfl⟩⟩

def offset (r : I) : ℝ := -1/4+1/2*(large r).val
theorem offset_eq (r : I) : offset r = -3/16 + 3/8*r.val := by
  simp only [offset,large]; ring

theorem offset_away (r : I) (x : Cycle) (h : x ∈ farArc) : x ≠ ang (offset r) := by
  obtain ⟨u,hu,rfl⟩ := h
  have b := r.property
  intro e
  obtain ⟨n,h⟩ := Klein.congruent (x:=u) (y:=offset r) e
  rw [offset_eq] at h
  rcases le_or_gt n 0 with l|l
  · have le : (n:ℝ) ≤ 0 := by exact_mod_cast l
    linarith [hu.1,b.2]
  · have ge : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [hu.2,b.1]

theorem rim_far (q : Rim) : q.val.1 ∈ farArc := by
  rcases q.property with p|p
  · exact (points_between p.1).2
  · exact p.1

def latitude (i : Bool) : C(Cycle,Surface) :=
  ⟨fun x => big (endpoint i,x),big.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem latitude_connected (i : Bool) : IsPathConnected (range (latitude i))ᶜ := by
  let a := offset (endpoint i)
  let U := ({ang a} : Set Cycle)ᶜ
  have far : farArc ⊆ U := fun x h => offset_away _ x h
  have con : IsPathConnected U := by
    let e := AddCircle.openPartialHomeomorphCoe (1:ℝ) a
    have h : IsPathConnected e.source :=
      (convex_Ioo a (a+1)).isPathConnected (nonempty_Ioo.mpr (by linarith))
    have eh := h.image' e.continuousOn
    rw [e.image_source_eq_target] at eh
    exact eh
  suffices (range (latitude i))ᶜ = doubleTile.L '' trimmed U ∪ range doubleTile.R by
    rw [this]; exact doubled_trimmed U con far
  ext z
  constructor
  · intro hz
    have h : z ∈ range doubleTile.L ∪ range doubleTile.R := doubleTile.exhaust.symm ▸ mem_univ z
    rcases h with ⟨b,rfl⟩|h
    · left
      refine ⟨b,?_,rfl⟩
      intro e
      have h : b.val.1 = ang a := e
      exact hz ⟨b.val.2,congrArg doubleTile.L (Subtype.ext (Prod.ext h.symm rfl))⟩
    · exact .inr h
  · rintro (⟨b,h,rfl⟩|⟨b,rfl⟩) ⟨u,e⟩
    · have hx : stripTile (large (endpoint i),u) = b := doubleTile.inj_left e
      exact h (congrArg (fun z : Tile => z.val.1) hx.symm)
    · obtain ⟨q,hq,_⟩ := (doubleTile.cross (stripTile (large (endpoint i),u)) b).mp e
      exact far (rim_far q) (congrArg (fun z : Tile => z.val.1) hq)

def column (i : Bool) : Set M := attach.L '' (range (latitude i) ×ˢ univ)

theorem seam_away (i : Bool) (z : Ann) : annular z ∉ range (latitude i) := by
  rintro ⟨x,h⟩
  exact (endpoint_edge i x) (h.symm ▸ small_inside z)

theorem column_compl (i : Bool) :
    (column i)ᶜ = attach.L '' ((range (latitude i))ᶜ ×ˢ univ) ∪ range attach.R := by
  ext z
  constructor
  · intro hz
    have h : z ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; exact mem_univ _
    rcases h with ⟨a,rfl⟩|h
    · exact .inl ⟨a,⟨fun q => hz ⟨a,⟨q,mem_univ _⟩,rfl⟩,mem_univ _⟩,rfl⟩
    · exact .inr h
  · rintro (⟨a,h,rfl⟩|⟨a,rfl⟩) ⟨q,hq,e⟩
    · exact h.1 ((attach.inj_left e) ▸ hq.1)
    · obtain ⟨x,rfl,_⟩ := (attach.cross q a).mp e
      exact seam_away i x hq.1

theorem column_connected (i : Bool) : IsPathConnected (column i)ᶜ := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  rw [column_compl]
  exact (((latitude_connected i).prod isPathConnected_univ).image attach.L.continuous).union
    (isPathConnected_range attach.R.continuous)
    ⟨_,⟨topAnn pole,⟨seam_away i pole,mem_univ _⟩,attach.joined pole⟩,⟨_,rfl⟩⟩


theorem cut_preimage (i : Bool) : range (cut i) = fold ⁻¹' column i := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,h⟩ := piece_fold (rimBase i a.1,a.2)
    exact ⟨(latitude i a.1,t),⟨mem_range_self _,mem_univ _⟩,h.symm⟩
  · rintro ⟨⟨s,t⟩,⟨⟨x,(hx : latitude i x = s)⟩,_⟩,e⟩
    subst s
    obtain ⟨u,h⟩ := fiber_full (intoR (rimBase i x)) z t e.symm
    exact ⟨(x,u),h⟩

theorem cut_nonseparating (i : Bool) : IsPathConnected (range (cut i))ᶜ := by
  have e : (range (cut i))ᶜ = duplicate.L '' (column i)ᶜ ∪ duplicate.R '' (column i)ᶜ := by
    rw [cut_preimage]
    ext z
    constructor
    · intro hz
      have h : z ∈ range duplicate.L ∪ range duplicate.R := by
        rw [duplicate.exhaust]; exact mem_univ _
      rcases h with ⟨p,rfl⟩|⟨p,rfl⟩
      · exact .inl ⟨p,hz,rfl⟩
      · exact .inr ⟨p,hz,rfl⟩
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) <;> exact hx
  rw [e]
  let z := attach.L (annular pole,0)
  have hz : z ∈ edge := .inl ⟨(annular pole,0),⟨mem_univ _,rfl⟩,rfl⟩
  have h : z ∈ (column i)ᶜ := by
    rw [column_compl]
    exact .inl ⟨(annular pole,0),⟨seam_away i pole,mem_univ _⟩,rfl⟩
  exact ((column_connected i).image duplicate.L.continuous).union
    ((column_connected i).image duplicate.R.continuous)
    ⟨_,⟨_,h,duplicate.joined ⟨z,hz⟩⟩,⟨_,h,rfl⟩⟩


end SurfaceConcordance.GraphBuild.Cut
