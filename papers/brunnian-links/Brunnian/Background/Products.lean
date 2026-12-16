module

public import Brunnian.Partner.Products
public import Brunnian.Partner.SphereUnit
public import Brunnian.Partner.Thin
public import Brunnian.Surgery.Fill
public import Brunnian.Surgery.Closed
public import Brunnian.Branched.Inputs
public import Brunnian.Cyclic.Submanifold

/-!
# Supplying the elementary models

The only topology used below beyond the chart calculations and the
groupoid of paths is the simple connectivity of the usual spheres, and
the smooth collar theorem for a possibly noncompact manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Packing SphericalCharts

theorem standard_ball_group {n : ℕ} (hn : 1 ≤ n) (ht : n ≤ 10) :
    ∃ A : Body n, A.pts = disk n ∧ Subsingleton A.π := by
  obtain ⟨A,hA⟩ := body_of_path (manifold_disk hn ht) (path_disk _)
  let _ : ContractibleSpace A.pts := by rw [hA]; exact disk_contractible n
  exact ⟨A,hA,inferInstanceAs (Subsingleton (FundamentalGroup A.pts A.base))⟩

theorem standard_cap_group (h₂ : SimplyConnectedSpace ↥(sphere 2)) :
    ∃ A : Four, A.pts = cap ∧ Subsingleton A.π := by
  obtain ⟨C,hC,hπ⟩ := standard_ball_group (n := 2) (by decide) (by decide)
  obtain ⟨A,hA⟩ := model_cap
  obtain ⟨p,_⟩ := projection (m := 2) (n := 3) (C := C) (D := A) (Y := sphere 2)
    (by decide) (fun _ h => (hC.le h).1) (fun _ h => h.1) (by rw [hC,hA,prod_cap]) h₂
  exact ⟨A,hA,⟨fun a b => p.injective (hπ.elim _ _)⟩⟩

theorem standard_caps (h₂ : SimplyConnectedSpace ↥(sphere 2)) : CapFacts :=
  ⟨standard_cap_group h₂,standard_shapes.capCpt,standard_shapes.capFace,
    Branched.seam_connected (standard_handle h₂)⟩

theorem standard_sources (h₂ : SimplyConnectedSpace ↥(sphere 2)) (P : ProductInputs) :
    Branched.Sources :=
  ⟨standard_handle h₂,P,standard_cap_group h₂,standard_ball_group (by decide) (by decide),
    standard_circle⟩

/-- Push a boundary collar inwards. Both maps are homotopy equivalences
and we need only the induced isomorphisms on fundamental groups. -/
def InteriorCollar : Prop :=
  ∀ (X : Four), ∃ (I : Four) (e : Emb I X) (r : Emb X I),
    I.pts = int4 X.pts ∧ e.f = id ∧ Bijective e.π ∧ Bijective r.π

theorem standard_products (h₂ : SimplyConnectedSpace ↥(sphere 2))
    (h₃ : SimplyConnectedSpace ↥(sphere 3)) (collar : InteriorCollar) : ProductInputs :=
  ⟨seam_group h₂,standard_open_handle,standard_product h₃,standard_sphere_unit,collar⟩

theorem standard_surgery (h₂ : SimplyConnectedSpace ↥(sphere 2)) (P : ExcisionInputs)
    (S : SurgeryExistence) : SurgeryInputs :=
  surgeryInputs (standard_caps h₂) P (standard_handle h₂) S

theorem standard_closed_surgery : ClosedSurgery := closedSurgery standard_shapes

theorem capExtension (a : Basis.CollarExtension) : CapExtension := by
  intro X Y v w f hv hw hf he
  have e : ∀ z ∈ bd4 cap, f (v z) = w z := fun z hz => he z (standard_shapes.capFace.le hz)
  obtain ⟨g,hg,eg,_⟩ := a X.manifold Y.manifold standard_shapes.capMan standard_shapes.capCpt
    hv hw hf e isCompact_empty (empty_subset _)
  exact ⟨g,hg,eg⟩

end Brunnian
