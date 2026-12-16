module

public import Brunnian.Units.Meridian
public import Brunnian.Geometry.SphereTopology

/-!
# The boundary map for an already cyclic exterior

The meridian normally generates by van Kampen. If the exterior
group is already infinite cyclic, this gives the full boundary
isomorphism with no appeal to Alexander duality.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Partner

variable {X : Four}

/-- This uses only the parametrized boundary of the tube. -/
theorem Tubed.model_face (K : Tubed X) :
    ∃ (D : Body 3) (i : Emb D K.ext), D.pts = bd4 K.ext.pts ∧ i.f = id := by
  obtain ⟨C,hC⟩ := model_seam
  have h : IsDiff K.tube C.pts (bd4 K.ext.pts) := by
    rw [hC]
    exact K.tube_face
  obtain ⟨D,hD⟩ := model_image h
  exact ⟨D,Emb.incl D K.ext (hD.le.trans edge_subset),hD,rfl⟩

/-- A cyclic exterior in S⁴ has the required boundary inclusion. Van Kampen
shows surjectivity after abelianizing. The given cyclic isomorphism detects
every element of the exterior group. -/
theorem Tubed.boundary_of_cyclic (v : ExcisionInputs)
    (K : Tubed X) (hx : X.pts = sphere 4) (u : K.ext.π ≃* Zed) :
    BoundaryIso K.ext := by
  obtain ⟨D,i,hD,hi⟩ := K.model_face
  have bd : Diffeomorphic D.pts seam := by rw [hD]; exact K.boundary_model
  obtain ⟨e⟩ := seam_group SphereTopology.sphere_two D bd
  let k := Emb.incl K.ext X K.exterior_subset
  have hk : MapsTo k.f K.ext.pts (int4 X.pts) := by
    rw [show int4 X.pts = X.pts from Body.int_eq_of_closed (standard_round_inputs.closed hx)]
    exact k.emb.maps
  obtain ⟨B,hB,_⟩ := v.cut k K.compact hk (hD ▸ D.isConnected)
  obtain ⟨_,_,_,_,p⟩ := v.vanKampen k K.compact hk hB i hD hi
  let _ : SimplyConnectedSpace X.pts := by rw [hx]; exact SphereTopology.sphere_four
  have sm : Subsingleton X.π :=
    inferInstanceAs (Subsingleton (FundamentalGroup X.pts X.base))
  have surj := p.abelianized_surjective sm
  have onto : Surjective i.π := by
    intro x
    obtain ⟨z,hz⟩ := surj (Group.Abelianization.of x)
    exact ⟨z, u.injective (congrArg (Group.Abelianization.lift u.toMonoidHom) hz)⟩
  have ne : u.toMonoidHom (u.symm zGen) ≠ 1 := by
    change u (u.symm zGen) ≠ 1
    rw [u.apply_symm_apply]
    exact zGen_ne
  exact ⟨D,i,hD,bd,hi,cyclic_injective_of_character e onto u.toMonoidHom ne,onto⟩

end Brunnian.KnotUnits
