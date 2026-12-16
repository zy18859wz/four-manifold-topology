module

public import Brunnian.Geometry.Ambient
public import Brunnian.Units.Unknot

/-!
# Oriented connected sum of sphere pairs

Orient the core by S² in its product coordinates. The ambient orientation
is the product orientation, compared between two tubes in the same ambient
manifold by the motion of a full-dimensional disk. In the cutting charts
the first two coordinates are normal. The two choices of hemisphere have
opposite induced orientations in the last two coordinates, so gluing by
equal parameters reverses orientation on the summing disks and on the
boundary three-spheres, preserving the meridian direction.

The definitions use only actual charts, ambient isotopies, images of
punctured manifolds and their pointwise boundary identification.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Stereo

variable {X Y Z W : Four}

/-- Test compatibility of the orientations transported by the two
product coordinates. Both copies of the same full-dimensional disk
must be related by a parametrized ambient isotopy. -/
def SameSense (K L : Tubed X) : Prop :=
  ∃ (c : V → V) (H : Motion true X.pts ∅), IsEmb c (disk 4) cap ∧
    EqOn (H.last ∘ K.tube ∘ c) (L.tube ∘ c) (disk 4)

/-- In these coordinates the two-sphere meets the four-ball in the
coordinate disk and nowhere else. -/
def CutsDisk (K : Tubed X) (b : V → V) : Prop :=
  ∀ x ∈ disk 4, b x ∈ K.knot ↔ x 0 = 0 ∧ x 1 = 0

/-- The local coordinate at the center, in the specified normal coordinates.
Only the germ on the disk will be used. -/
def centerChart (s : ℝ) (K : Tubed X) : V → V := K.tube ∘ Round.ki ∘ ball s

/-- The radial scale in the first two coordinates of the stereographic
chart is positive for both signs. The second chart takes the opposite
orientation on the sphere disk. The allowed change is a smooth ambient
isotopy preserving the sphere throughout. -/
structure OrientedBall (s : ℝ) (K : Tubed X) (b : V → V) : Prop where
  cut : CutsDisk K b
  sense : ∃ (H : Motion true X.pts ∅) (U : Region), IsOpen U ∧ (0 : V) ∈ U ∧
    (∀ t ∈ Times, (fun x => (H.F (t,x)).2) '' K.knot = K.knot) ∧
    EqOn b (H.last ∘ centerChart s K) (U ∩ disk 4)

/-- A direct choice of the germ, before any motion. -/
structure FixedBall (s : ℝ) (K : Tubed X) (b : V → V) : Prop where
  cut : CutsDisk K b
  germ : ∃ U : Region, IsOpen U ∧ (0 : V) ∈ U ∧ EqOn b (centerChart s K) (U ∩ disk 4)

theorem FixedBall.oriented {s : ℝ} {K : Tubed X} {b : V → V} (h : FixedBall s K b) :
    OrientedBall s K b := by
  obtain ⟨U,ho,hu,he⟩ := h.germ
  exact ⟨h.cut,Motion.refl true X.pts ∅,U,ho,hu,fun _ _ => image_id _,he⟩

/-- The result of adjoining the two punctured spheres inside the sum. -/
def joined (K : Tubed X) (L : Tubed Y) (D : SumDiagram X.pts Y.pts Z.pts) : Region :=
  D.left '' (K.knot \ D.leftBall '' int4 (disk 4)) ∪
  D.right '' (L.knot \ D.rightBall '' int4 (disk 4))

theorem joined_subset (K : Tubed X) (L : Tubed Y) (D : SumDiagram X.pts Y.pts Z.pts) :
    joined K L D ⊆ Z.pts := union_subset
  ((image_mono (sdiff_subset_sdiff_left K.knot_subset)).trans D.inl.maps.image_subset)
  ((image_mono (sdiff_subset_sdiff_left L.knot_subset)).trans D.inr.maps.image_subset)

/-- The actual connected-sum diagram with compatible cutting charts. -/
structure OrientedSum (K : Tubed X) (L : Tubed Y) (D : SumDiagram X.pts Y.pts Z.pts) : Prop where
  first : OrientedBall 1 K D.leftBall
  second : OrientedBall (-1) L D.rightBall

/-- A smoothly embedded sphere, with a parametrization using the concrete
two-sphere in the last three coordinates. -/
def SmoothCore (J W : Region) : Prop := ∃ t, IsEmb t belt W ∧ t '' belt = J

theorem Tubed.smooth_core (K : Tubed X) : SmoothCore K.knot X.pts :=
  ⟨K.tube,K.emb.restrict belt_subset_cap (fun _ hx => K.emb.maps (belt_subset_cap hx)),rfl⟩

theorem Bounds.smooth_core {J U : Region} (h : Bounds J U) : SmoothCore J U := by
  obtain ⟨b,hb,he⟩ := h
  have sub : sphere 2 ⊆ disk 3 := fun _ hx => ⟨hx.1,le_of_eq hx.2⟩
  obtain ⟨_,hs,eq⟩ := Stereo.belt_bounds
  obtain ⟨a,ha,_⟩ := (hs.on_image sub eq).inverse_exists
  exact ⟨b ∘ a,hb.comp (Partner.emb_target ha.toIsEmb sub),by rw [image_comp,ha.image,he]⟩

/-- Classical well-definedness of smooth pair connected sum. We only
need the case of two standard ambient spheres and smooth outputs.
The requirement on the outputs excludes a corner along the glued circle.
See Livingston, *Connected sums of codimension two locally flat
submanifolds*, Appendix A (smooth version of Theorem 3.2). -/
def SumIndependence : Prop :=
  ∀ {S Z W : Four}, S.pts = sphere 4 → Z.Closed → W.Closed → ∀ K L : Tubed S,
    SameSense K L → ∀ (D : SumDiagram S.pts S.pts Z.pts) (E : SumDiagram S.pts S.pts W.pts),
    OrientedSum K L D → OrientedSum K L E → SmoothCore (joined K L D) Z.pts →
    SmoothCore (joined K L E) W.pts →
    ∃ f, IsDiff f Z.pts W.pts ∧ f '' joined K L D = joined K L E

/-- A knot and an oriented inverse in the same ambient four-sphere.
The joined sphere must bound a smoothly embedded three-ball in the
standard four-sphere. -/
def HasInverse (K : Tubed X) : Prop :=
  ∃ (L : Tubed X) (D : SumDiagram X.pts X.pts X.pts),
    SameSense K L ∧ OrientedSum K L D ∧ Bounds (joined K L D) X.pts

end Brunnian.KnotUnits
