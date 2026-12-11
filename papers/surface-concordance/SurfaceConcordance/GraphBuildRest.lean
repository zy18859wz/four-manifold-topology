import SurfaceConcordance.GraphBuildColumn

/-! Cutting the first torus tile along the second annulus leaves a path
connected surface. The two boundary copies of the cutting curve are retained. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 800000

def outerArc : Set Cycle := ang '' Icc (7/32:ℝ) (1+5/32)
def cut : Set Tile := {z | z.val.1 ∈ outerArc}
def rest : Set Surface := (doubleTile.L '' cut) ∪ range doubleTile.R

theorem outer_connected : IsPathConnected outerArc :=
  ((convex_Icc (7/32:ℝ) (1+5/32)).isPathConnected (nonempty_Icc.mpr (by norm_num))).image
    ang.continuous

theorem inner_connected : IsPathConnected innerArc :=
  ((convex_Icc (-1/4:ℝ) (1/4)).isPathConnected (nonempty_Icc.mpr (by norm_num))).image
    ang.continuous

theorem cut_connected : IsPathConnected cut := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  have sub : outerArc ×ˢ innerArc ⊆ Subtype.val '' cut := by
    intro z hz
    exact ⟨⟨z,.inr ⟨mem_univ _,hz.2⟩⟩,hz.1,rfl⟩
  have x₀ : ang (1/4) ∈ outerArc := ⟨1/4,by norm_num,rfl⟩
  have y₀ : ang 0 ∈ innerArc := ⟨0,by norm_num,rfl⟩
  have conn := outer_connected.prod inner_connected
  refine ⟨(ang (1/4),ang 0),sub ⟨x₀,y₀⟩,?_⟩
  rintro _ ⟨⟨⟨x,y⟩,hxy⟩,hx,rfl⟩
  change x ∈ outerArc at hx
  rcases hxy with h|h
  · have vertical : ({x} : Set Cycle) ×ˢ (univ : Set Cycle) ⊆ Subtype.val '' cut := by
      rintro ⟨z,v⟩ ⟨(hz : z = x),_⟩
      subst z
      exact ⟨⟨(x,v),.inl ⟨h.1,mem_univ _⟩⟩,hx,rfl⟩
    exact ((conn.joinedIn _ ⟨x₀,y₀⟩ (x,ang 0) ⟨hx,y₀⟩).mono sub).trans
      ((((isPathConnected_singleton x).prod isPathConnected_univ).joinedIn (x,ang 0)
        ⟨rfl,mem_univ _⟩ (x,y) ⟨rfl,mem_univ _⟩).mono vertical)
  · exact (conn.joinedIn _ ⟨x₀,y₀⟩ (x,y) ⟨hx,h.2⟩).mono sub

theorem rest_connected : IsPathConnected rest := by
  have q : (ang (1/4),ang (1/4)) ∈ rimSet :=
    .inl ⟨by simp [points],⟨1/4,by norm_num,rfl⟩⟩
  let p : Rim := ⟨_,q⟩
  have hp : rimIn p ∈ cut := ⟨1/4,by norm_num,rfl⟩
  exact (cut_connected.image doubleTile.L.continuous).union
    (isPathConnected_range doubleTile.R.continuous)
    ⟨_,⟨_,hp,doubleTile.joined p⟩,⟨_,rfl⟩⟩

theorem lower_rest (u : Cycle) : B (0,u) ∈ rest := by
  refine .inl ⟨parallelTile (0,u),?_,rfl⟩
  refine ⟨1+5/32,by norm_num,?_⟩
  change ((1+5/32:ℝ):Cycle) = ((5/32+(↑(0:I):ℝ)/16:ℝ):Cycle)
  rw [AddCircle.coe_add,show ((1:ℝ):Cycle) = 0 by simp]
  simp

theorem upper_rest (u : Cycle) : B (1,u) ∈ rest := by
  refine .inl ⟨parallelTile (1,u),?_,rfl⟩
  refine ⟨7/32,by norm_num,?_⟩
  change ((7/32:ℝ):Cycle) = ((5/32+(↑(1:I):ℝ)/16:ℝ):Cycle)
  norm_num

theorem annular_rest (z : Ann) : annular z ∈ rest := by
  refine .inl ⟨annularTile z,?_,rfl⟩
  refine ⟨1+offset z.1,by constructor <;> linarith [(offset_bounds z.1).1,(offset_bounds z.1).2],?_⟩
  change ((1+offset z.1:ℝ):Cycle) = ((offset z.1):Cycle)
  rw [AddCircle.coe_add,show ((1:ℝ):Cycle) = 0 by simp,zero_add]

end SurfaceConcordance.GraphBuild.Cyclic

