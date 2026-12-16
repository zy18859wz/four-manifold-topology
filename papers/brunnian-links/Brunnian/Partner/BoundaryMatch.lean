module

public import Brunnian.Partner.BoundaryOpen
public import Brunnian.Partner.Insert
public import Brunnian.Branched.CollarLift

/-! # Collar straightening from relative uniqueness of boundary germs -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Filter Topology Branched Partner

theorem standard_collar_germ (b : BoundaryGerm) : CollarGermStraightening := by
  rintro X c K kx ⟨U,hu,hb,uk⟩ f hf e
  have near (x) (hx : x ∈ bd4 X.pts) : NearDiff f X.pts X.pts x :=
    near_of_face X.manifold X.manifold hu ⟨hx.1,hb hx⟩ uk kx hf
      (fun y hy => by rw [e hy.1]; exact hy.1)
  obtain ⟨d,hd,he⟩ := b X.manifold c e near
  obtain ⟨g,hg,lg,_⟩ := hd.inverse_exists
  choose W hw hxW fix using fun x : bd4 X.pts => open_near (he _ x.property)
  refine ⟨g,hg,⋃ x, W x,isOpen_iUnion hw,fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hxW _⟩,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp hy.2
  exact (congrArg g (fix x y ⟨kx hy.1,hx⟩)).symm.trans (lg (kx hy.1))

end Brunnian
