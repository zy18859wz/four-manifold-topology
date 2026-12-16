module

public import Brunnian.Links.Cores
public import Brunnian.Units.Collar
public import Brunnian.Units.CyclicBoundary
public import Brunnian.Essential.Main

/-!
# Companion and satellite data

The knot hypothesis is separate from the construction. The pattern tubes
are transported as parametrized tubes. We permit either orientation for
the identification in this more general construction. The conclusions
will hold in particular for every positive choice in the paper.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {M : Four} {ι : Type}

/-- Equation (1.1) for a specified companion in the standard sphere. -/
def Hypothesis11 (K : Tubed M) : Prop :=
  M.pts = sphere 4 ∧ Nonempty (K.ext.π ≃* Zed) ∧ ¬ Diffeomorphic (int4 K.ext.pts) cylinder

/-- Designated external existence statement. No such term is imported by
any of the conditional results. -/
def CompanionExists : Prop := ∃ (M : Four) (K : Tubed M), Hypothesis11 K

theorem Hypothesis11.boundary {K : Tubed M} (h : Hypothesis11 K)
    (cut : ExcisionInputs) : BoundaryIso K.ext :=
  K.boundary_of_cyclic cut h.1 h.2.1.some

theorem Hypothesis11.obstruction {K : Tubed M} (h : Hypothesis11 K)
    (P : EssentialInputs) : NoEssentialJ K.ext :=
  noEssential_of_nonstandard P K.compact (h.boundary P.lift.cut) h.2.2

structure Satellite (K : Tubed M) (w : FreeGroup ι) (U D : LinkData ι) where
  round : M.pts = sphere 4
  unlink : Spanned U.L (sphere 4)
  b : FreeGroup ι ≃* U.X.π
  basis : MeridianBasis U.X U.u b
  t : V → V
  tube : IsEmb t handle (int4 U.X.pts)
  axis : Represents U.X t (b w)
  f : V → V
  identify : IsDiff f (sphere 4 \ t '' int4 handle) (K.tube '' cap)
  coordinates : ∀ i, D.u i = f ∘ U.u i

namespace Satellite

variable {K : Tubed M} {w : FreeGroup ι} {U D : LinkData ι} (S : Satellite K w U D)

theorem solid : IsEmb S.t handle (sphere 4) :=
  Partner.emb_target (Partner.emb_region S.tube) U.exterior_sub

theorem pattern (face : bd4 cap = seam) (i : ι) :
    U.u i '' cap ⊆ sphere 4 \ S.t '' handle :=
  fun _ hx => ⟨(U.tubes.maps i).image_subset hx,
    fun ht => disjoint_left.mp (U.tube_outside face i) hx (S.tube.maps.image_subset ht)⟩

theorem pattern_sub (face : bd4 cap = seam) (i : ι) :
    U.u i '' cap ⊆ sphere 4 \ S.t '' int4 handle :=
  (S.pattern face i).trans (sdiff_subset_sdiff_right (image_mono inside_subset))

theorem component (i : ι) : S.f '' U.L i = D.L i := by
  rw [LinkData.L,LinkData.L,S.coordinates,image_comp]

theorem tube_image (i : ι) (A : Region) : S.f '' (U.u i '' A) = D.u i '' A := by
  rw [S.coordinates,image_comp]

include S in
theorem knot_region : K.tube '' cap ⊆ sphere 4 := K.emb.maps.image_subset.trans S.round.le

theorem to_sphere : IsEmb S.f (sphere 4 \ S.t '' int4 handle) (sphere 4) :=
  Partner.emb_target S.identify.toIsEmb S.knot_region

theorem outside_X (face : bd4 cap = seam) :
    IsDiff S.f (U.X.pts \ S.t '' int4 handle) ((K.tube '' cap) ∩ D.X.pts) := by
  have h : (⋃ i, U.u i '' int4 cap) ⊆ sphere 4 \ S.t '' int4 handle :=
    iUnion_subset fun i => (image_mono inside_subset).trans (S.pattern_sub face i)
  have he : S.f '' (⋃ i, U.u i '' int4 cap) = ⋃ i, D.u i '' int4 cap := by
    rw [image_iUnion]
    exact iUnion_congr fun i => S.tube_image i _
  rw [U.Xpts,D.Xpts,drill,drill,sdiff_right_comm,← inter_sdiff_assoc,
    inter_eq_self_of_subset_left S.knot_region]
  exact S.identify.sdiff h he

end Satellite
end Brunnian
