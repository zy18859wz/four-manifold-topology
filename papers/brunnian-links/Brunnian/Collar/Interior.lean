module

public import Brunnian.Collar.Flow
public import Brunnian.Partner.Complement

/-! # A concrete homotopy equivalence with the intrinsic interior -/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function Partner

variable {X : Four}

theorem manifold (X : Four) : ManifoldDim 4 (int4 X.pts) := by
  obtain ⟨U,hu,e⟩ := relative_inside (X := X.pts) Subset.rfl X.manifold
  rw [show int4 X.pts = X.pts ∩ U from e]
  refine ⟨X.manifold.1,X.manifold.2.1,fun x hx => ?_⟩
  exact (X.manifold.2.2 _ hx.1).localize hu hx.2 (by rw [inter_assoc,inter_self])

theorem interior (d : SmoothCollar X) :
    ∃ (I : Four) (e : Emb I X) (r : Emb X I),
      I.pts = int4 X.pts ∧ e.f = id ∧ Bijective e.π ∧ Bijective r.π := by
  obtain ⟨p,_⟩ := Profile.exists_small zero_lt_one le_rfl
  let I : Four := { pts := int4 X.pts
                    base := ⟨_,d.core_in p X.base.property⟩
                    pc := d.path_connected
                    manifold := manifold X }
  let e := Emb.incl I X inside_subset
  let r := Emb.ofMap X I (d.embedding p)
  exact ⟨I,e,r,rfl,rfl,iso_of_equivalence e (d.equivalence p) (fun _ => rfl),
    iso_of_equivalence r (d.equivalence p).symm (fun _ => rfl)⟩

end Brunnian.SmoothCollar
