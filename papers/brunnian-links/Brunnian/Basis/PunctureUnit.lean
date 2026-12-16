module

public import Brunnian.Basis.DrilledSum

/-! # Removing a spherical summand with prescribed puncturing maps -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Brunnian.Basis
variable {X Y Z : Region}

theorem SumDiagram.eliminate_right (d : SumDiagram X Y Z) (p : SpherePuncture)
    (a : CollarExtension) (m : ManifoldDim 4 X) (n : ManifoldDim 4 Z)
    (h : Diffeomorphic Y (sphere 4))
    (insideRight : MapsTo d.right (Y \ d.rightBall '' int4 (disk 4)) (int4 Z)) :
    Diffeomorphic X Z := by
  obtain ⟨g,hg,k⟩ := p h d.second
  let b := d.right ∘ g
  have hb : IsEmb b (disk 4) (int4 Z) :=
    (d.inr.restrict Subset.rfl insideRight).comp hg.toIsEmb
  have eq (z : V) (hz : z ∈ sphere 3) : d.left (d.leftBall z) = b z := by
    rw [show b z = d.right (d.rightBall z) from congrArg d.right (k hz)]
    exact (d.overlap _ (ball_edge standard_shapes d.first hz) _
      (ball_edge standard_shapes d.second hz)).mpr ⟨z,hz,rfl,rfl⟩
  have e : d.left '' (X \ d.leftBall '' int4 (disk 4)) = Z \ b '' int4 (disk 4) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨d.inl.maps hx,?_⟩
      rintro ⟨z,hz,he⟩
      obtain ⟨w,hw,_,ew⟩ := (d.overlap _ hx _ (hg.maps (inside_subset hz))).mp he.symm
      have e' : w = z :=
        hg.inj (sphere_disk 3 hw) (inside_subset hz) ((k hw).trans ew)
      exact (standard_shapes.diskFace.ge hw).2 (e'.symm ▸ hz)
    · rintro x ⟨hx,off⟩
      rw [← d.cover] at hx
      rcases hx with y | ⟨y,hy,rfl⟩
      · exact y
      obtain ⟨z,hz,rfl⟩ := hg.onto hy
      have f : z ∈ sphere 3 := standard_shapes.diskFace.le
        ⟨hz,fun i => off ⟨z,i,rfl⟩⟩
      exact ⟨_,ball_edge standard_shapes d.first f,eq z f⟩
  have l := d.inl.on_image Subset.rfl e
  obtain ⟨u,du,_⟩ := fill a m n standard_shapes.diskMan standard_shapes.diskCpt
    d.first hb l (fun z hz => eq z (standard_shapes.diskFace.le hz))
  exact ⟨u,du⟩

end Brunnian
