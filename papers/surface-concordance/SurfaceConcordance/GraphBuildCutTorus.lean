import SurfaceConcordance.GraphBuildTorus

/-! The complement of the parallel curve and its thickening. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def θ₀ := ang (second Concat.mid)
def openArc : Set Cycle := {θ₀}ᶜ

theorem openArc_connected : IsPathConnected openArc := by
  let a := second Concat.mid
  let e := AddCircle.openPartialHomeomorphCoe (1:ℝ) a
  have h : IsPathConnected e.source :=
    (convex_Ioo a (a+1)).isPathConnected (nonempty_Ioo.mpr (by linarith))
  have eh := h.image' e.continuousOn
  rw [e.image_source_eq_target] at eh
  exact eh

theorem far_mem (x : Cycle) (h : x ∈ farArc) : x ∈ openArc := by
  rintro (eq : x = θ₀)
  obtain ⟨y,hy,rfl⟩ := h
  have a : y ∈ Ico (0:ℝ) (0+1) := by constructor <;> linarith [hy.1,hy.2]
  have b := second_bounds Concat.mid
  have u : second Concat.mid ∈ Ico (0:ℝ) (0+1) := by constructor <;> linarith [b.1,b.2]
  have k := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) a u).mp eq
  linarith [hy.1,b.2]

def cutTile : Set Tile := {z | z.val.1 ∈ openArc}

theorem cutTile_connected : IsPathConnected cutTile := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  have sub : openArc ×ˢ innerArc ⊆ Subtype.val '' cutTile := by
    intro z hz
    exact ⟨⟨z,.inr ⟨mem_univ _,hz.2⟩⟩,hz.1,rfl⟩
  have x₀ := far_mem (ang (1/4)) ⟨1/4,by norm_num,rfl⟩
  have y₀ : ang 0 ∈ innerArc := ⟨0,by norm_num,rfl⟩
  have conn := openArc_connected.prod inner_connected
  refine ⟨(ang (1/4),ang 0),sub ⟨x₀,y₀⟩,?_⟩
  rintro _ ⟨⟨⟨x,y⟩,hxy⟩,hx,rfl⟩
  change x ∈ openArc at hx
  rcases hxy with h|h
  · have line : ({x} : Set Cycle) ×ˢ (univ : Set Cycle) ⊆ Subtype.val '' cutTile := by
      rintro ⟨z,v⟩ ⟨(hz : z = x),_⟩
      subst z
      exact ⟨⟨(x,v),.inl ⟨h.1,mem_univ _⟩⟩,hx,rfl⟩
    exact ((conn.joinedIn _ ⟨x₀,y₀⟩ (x,ang 0) ⟨hx,y₀⟩).mono sub).trans
      ((((isPathConnected_singleton x).prod isPathConnected_univ).joinedIn (x,ang 0)
        ⟨rfl,mem_univ _⟩ (x,y) ⟨rfl,mem_univ _⟩).mono line)
  · exact (conn.joinedIn _ ⟨x₀,y₀⟩ (x,y) ⟨hx,h.2⟩).mono sub

theorem cut_description : (range c₀)ᶜ = doubleTile.L '' cutTile ∪ range doubleTile.R := by
  ext z
  constructor
  · intro hz
    have h : z ∈ range doubleTile.L ∪ range doubleTile.R := doubleTile.exhaust.symm ▸ mem_univ z
    rcases h with ⟨a,rfl⟩|h
    · left
      refine ⟨a,?_,rfl⟩
      intro e
      have h : a.val.1 = θ₀ := e
      exact hz ⟨a.val.2,congrArg doubleTile.L (Subtype.ext (Prod.ext h.symm rfl))⟩
    · exact .inr h
  · rintro (⟨a,h,rfl⟩|⟨a,rfl⟩) ⟨u,e⟩
    · have hx : parallelTile (Concat.mid,u) = a := doubleTile.inj_left e
      exact h (congrArg (fun z : Tile => z.val.1) hx.symm)
    · obtain ⟨q,hq,_⟩ := (doubleTile.cross (parallelTile (Concat.mid,u)) a).mp e
      have qf : q.val.1 ∈ farArc := by
        rcases q.property with p|p
        · exact (points_between p.1).2
        · exact p.1
      exact far_mem _ qf (congrArg (fun z : Tile => z.val.1) hq)

theorem c_nonseparating : IsPathConnected (range c₀)ᶜ := by
  rw [cut_description]
  have q : (ang (1/4),ang (1/4)) ∈ rimSet :=
    .inl ⟨by simp [points],⟨1/4,by norm_num,rfl⟩⟩
  let p : Rim := ⟨_,q⟩
  have hp : rimIn p ∈ cutTile := far_mem (ang (1/4)) ⟨1/4,by norm_num,rfl⟩
  exact (cutTile_connected.image doubleTile.L.continuous).union
    (isPathConnected_range doubleTile.R.continuous)
    ⟨_,⟨_,hp,doubleTile.joined p⟩,⟨_,rfl⟩⟩

def cylinder : Set M := attach.L '' (range c₀ ×ˢ univ)

theorem seam_out (z : Klein.Ann) : annular z ∉ range c₀ := by
  rintro ⟨x,h⟩
  exact annular_away z ⟨(Concat.mid,x),h⟩

theorem cylinder_compl :
    cylinderᶜ = attach.L '' ((range c₀)ᶜ ×ˢ univ) ∪ range attach.R := by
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
      exact seam_out x hq.1

theorem cylinder_compl_connected : IsPathConnected cylinderᶜ := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  rw [cylinder_compl]
  exact ((c_nonseparating.prod isPathConnected_univ).image attach.L.continuous).union
    (isPathConnected_range attach.R.continuous)
    ⟨_,⟨topAnn pole,⟨seam_out pole,mem_univ _⟩,attach.joined pole⟩,⟨_,rfl⟩⟩

end SurfaceConcordance.GraphBuild.Cyclic
