import EmbeddedSurfaces.Paper.GeometricSurgery

/-! The retraction between the two actual complement groups agrees with the
identity identification on their common outside. Its kernel uses the image
of the actual inclusion of the local open piece. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open OAI.AlgebraicTopology.VanKampen RimIncidence Amalgam
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

private abbrev sliceGroup := Loops (SliceExterior k) (s.normalCircle 1)
variable (a : Group.Abelianization (sliceGroup s) ≃* Zc)
  (ha : a (Group.Abelianization.of (meridian s.normalCircle 1)) = .ofAdd 1)

/-- Induced by the diagram collapse on the actual complement fundamental groups. -/
def exteriorRetraction : Loops (OpenComplement (c.replaceMap k)) (s.star c).basepoint →* OldGroup c s :=
  (RimSurgery.collapse _ _ a ha).comp (geometricPushout c s).toMonoidHom

theorem retract_from_outside (x : (s.star c).CenterGroup) :
    exteriorRetraction c s a ha ((s.star c).fromU x) = outsideOldEquiv c s x := by
  unfold exteriorRetraction geometricPushout
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,TwoOpen.presentation_fromU,RimSurgery.collapse_old]

theorem retract_meridian : exteriorRetraction c s a ha (newMeridian c s) = oldMeridian c s := by
  unfold newMeridian
  rw [retract_from_outside,old_incidence,MulEquiv.apply_symm_apply]
  rfl

theorem retract_onto : Function.Surjective (exteriorRetraction c s a ha) := by
  intro x
  exact ⟨(s.star c).fromU ((outsideOldEquiv c s).symm x), (retract_from_outside c s a ha _).trans
    ((outsideOldEquiv c s).apply_symm_apply x)⟩

/-- The actual inside inclusion on a loop in the knotted slice, with the
external circle held fixed. -/
def fromKnot (x : sliceGroup s) := (s.star c).fromV () ((s.sideCoords c).symm (x,1))

theorem retract_from_knot (x : sliceGroup s) :
    exteriorRetraction c s a ha (fromKnot c s x) =
      (oldMeridian c s) ^ (a (Group.Abelianization.of x)).toAdd := by
  unfold exteriorRetraction geometricPushout fromKnot
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,TwoOpen.presentation_fromV,
    MulEquiv.apply_symm_apply,RimSurgery.collapse_knot]
  rfl

theorem retract_derived_knot (x : sliceGroup s) (hx : x ∈ commutator (sliceGroup s)) :
    exteriorRetraction c s a ha (fromKnot c s x) = 1 := by
  rw [retract_from_knot]
  have hz : Group.Abelianization.of x = 1 := Group.Abelianization.commutator_le_ker _ hx
  simp [hz]

private theorem transport_kernel {A B D V W : Type*} [Group A] [Group B] [Group D]
    [Group V] [Group W] (U : A ≃* B) (r : B →* D) (j : W →* B) (i : V →* A)
    (J : V ≃* W) (square : ∀ v, U (i v) = j (J v))
    (kernel : r.ker = Subgroup.normalClosure ((⁅j.range,j.range⁆ : Subgroup B) : Set B)) :
    (r.comp U.toMonoidHom).ker = Subgroup.normalClosure ((⁅i.range,i.range⁆ : Subgroup A) : Set A) := by
  have hr : (j.range.map U.symm.toMonoidHom) = i.range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      obtain ⟨z,rfl⟩ := J.surjective y
      exact ⟨z,(U.symm_apply_apply _).symm.trans (congrArg U.symm (square z))⟩
    · rintro ⟨z,rfl⟩
      exact ⟨U (i z), ⟨_, (square z).symm⟩, U.symm_apply_apply _⟩
  change r.ker.comap U.toMonoidHom = _
  rw [kernel, Subgroup.comap_equiv_eq_map_symm' U,
    Subgroup.map_normalClosure _ U.symm.toMonoidHom U.symm.surjective]
  change Subgroup.normalClosure ((Subgroup.map U.symm.toMonoidHom ⁅j.range,j.range⁆ : Subgroup A) : Set A) = _
  rw [Subgroup.map_commutator, hr]

theorem retract_kernel :
    (exteriorRetraction c s a ha).ker =
      Subgroup.normalClosure ((⁅((s.star c).fromV ()).range, ((s.star c).fromV ()).range⁆ : Subgroup _) : Set _) := by
  exact transport_kernel (geometricPushout c s) _ _ _ (s.sideCoords c)
    (TwoOpen.presentation_fromV _ _ _ _ _ _ _ _) (RimSurgery.ker_collapse_vertex _ _ a ha)

end EmbeddedSurfaces.Geometry.Rim.Cutoff
