import EmbeddedSurfaces.Geometry.SeedDiskWinding
import EmbeddedSurfaces.Geometry.SeedRimBlock
import EmbeddedSurfaces.Geometry.RimMeridian
import EmbeddedSurfaces.Paper.ExteriorRetraction

/-! The first meridian amalgamation at an actual disk rim collapses to the
knot group, with the signed generator followed around the geometric cutoff torus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.DiskMeridian
open DiskChart Rim RimIncidence OAI.AlgebraicTopology.VanKampen Amalgam
variable {g : ℕ} (i : Fin g) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  {k : LongArc} (s : Cutoff k)

private abbrev c := coordinates i p L o v
def curve := (Cutoff.oldTorus (c i p L o v) s).comp ((ContinuousMap.const Circle (1:Circle)).prodMk (ContinuousMap.id Circle))

theorem curve_eq : curve i p L o v s = (Complement.toRound g p L).comp (affine i s.d s.hd) := by
  apply ContinuousMap.ext; intro z
  apply Subtype.ext
  change block i p L (1,0,s.d • (z:ℂ)) = (Rim.puncture p L).symm ((affine i s.d s.hd z).val)
  rw [block_formula,affine_formula]; rfl

theorem curve_bijective : Bijective (onLoops (curve i p L o v s) 1) := by
  rw [curve_eq]
  let a := affine i s.d s.hd
  let b := Complement.toRound g p L
  change Bijective (onLoops (b.comp a) 1)
  have h : onLoops (b.comp a) 1 = (onLoops b (a 1)).comp (onLoops a 1) := MonoidHom.ext (onLoops_comp _ _ _)
  rw [h]
  have h₁ : Bijective (onLoops a 1) := (affineEquiv i s.d s.hd 1).bijective
  have h₂ : Bijective (onLoops b (a 1)) := by
    have eqn : (onLoops b (a 1) : Loops _ (a 1) → _) = Complement.inclusionEquiv g p L (a 1) :=
      funext fun x => (Complement.inclusion_apply g p L _ x).symm
    rw [eqn]; exact (Complement.inclusionEquiv g p L _).bijective
  exact h₂.comp h₁

/-- Circle winding +1 maps to the positively parametrized cutoff meridian in
the actual round complement. -/
def marked : Zc ≃* Cutoff.OldGroup (c i p L o v) s :=
  (winding (1:Circle)).symm.trans (MulEquiv.ofBijective _ (curve_bijective i p L o v s))

theorem positive : marked i p L o v s (.ofAdd 1) = Cutoff.oldMeridian (c i p L o v) s := by
  let t := Cutoff.turn
  have a : edge 1 1 (toLoop (.mk ((Path.refl 1).prod t))) = (.ofAdd 1,1) :=
    Prod.ext Cutoff.winding_turn (winding (1:Circle)).map_one
  change onLoops (curve i p L o v s) 1 ((winding (1:Circle)).symm (.ofAdd 1)) = _
  rw [← Cutoff.winding_turn,MulEquiv.symm_apply_apply]
  unfold Cutoff.oldMeridian Cutoff.oldEdge
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,← a,MulEquiv.symm_apply_apply]
  rfl

theorem first_eq : DiskReduction.first (Cutoff.oldEdge (c i p L o v) s) =
    (marked i p L o v s).toMonoidHom := by
  ext
  exact (positive i p L o v s).symm

private def erase {C A B : Type} [Group C] [Group A] [Group B] (l : C →* A) (j : C →* B)
    (e : C ≃* A) (h : l=e.toMonoidHom) : GroupPushout l j ≃* B := by
  let b := j.comp e.symm.toMonoidHom
  let f := lift l j b (MonoidHom.id B) (by ext x; change j (e.symm (l x)) = j x; rw [h]; simp)
  let g := right l j
  have gf : g.comp f = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty; intro t; cases t with
    | false =>
      ext x
      change g (f (left l j x)) = left l j x
      obtain ⟨a,rfl⟩ := e.surjective x
      change right l j (lift l j b _ _ (left l j (e a))) = _
      rw [lift_left]; change right l j (j (e.symm (e a))) = _
      rw [e.symm_apply_apply]
      exact (edge_identification l j a).symm.trans (congrArg (left l j) (DFunLike.congr_fun h a))
    | true =>
      ext x
      change g (f (right l j x)) = right l j x
      simp [g,f]
  exact { f with invFun := g,left_inv := DFunLike.congr_fun gf,right_inv := fun b => lift_right .. }

local instance : PathConnectedSpace ((c i p L o v).outside k s.radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior k) := k.complement_pathConnected

private theorem erase_right {C A B : Type} [Group C] [Group A] [Group B] (l : C →* A) (j : C →* B)
    (e : C ≃* A) (h : l=e.toMonoidHom) (b : B) : erase l j e h (right l j b) = b :=
  by simp [erase]

private theorem reduction_right {A B : Type} [Group A] [Group B] (l : Zc × Zc →* A) (m : B)
    (h : ∀ z, l (1,z)=1) (b : B) : DiskReduction.equivalence l m h (right _ _ (b,1)) =
    right (DiskReduction.first l) (zpowersHom B m) b := by
  change DiskReduction.toDisk l m h (right _ _ (b,1)) = _
  unfold DiskReduction.toDisk; rw [lift_right]; rfl

private def collapseDisk {A B : Type} [Group A] [Group B] (l : Zc × Zc →* A) (m : B)
    (e : Zc ≃* A) (he : DiskReduction.first l = e.toMonoidHom) (h : ∀ z,l (1,z)=1) :=
  (DiskReduction.equivalence l m h).trans (erase _ _ e he)

private theorem collapseDisk_right {A B : Type} [Group A] [Group B] (l : Zc × Zc →* A) (m : B)
    (e : Zc ≃* A) (he : DiskReduction.first l = e.toMonoidHom) (h : ∀ z,l (1,z)=1) (b : B) :
    collapseDisk l m e he h (right _ _ (b,1)) = b := by
  unfold collapseDisk
  rw [MulEquiv.trans_apply,reduction_right,erase_right]

private theorem slope_zero (z : Zc) : Cutoff.oldEdge (c i p L o v) s (1,z) = 1 := by
  rw [Cutoff.old_edge_powers]
  simp [c,old_slope]

/-- The complement group of the actual surface after one disk-rim replacement
is isomorphic to the group of its long knot. -/
def group {k : LongArc} (s : Cutoff k) :
    Loops (OpenComplement ((c i p L o v).replaceMap k)) (s.localPoint (c i p L o v)).val ≃*
      Loops (Cutoff.SliceExterior k) (s.normalCircle 1) :=
  (Cutoff.geometricPushout (c i p L o v) s).trans (collapseDisk _ _ (marked i p L o v s)
    (first_eq i p L o v s) (slope_zero i p L o v s))

/-- The isomorphism is inverse to the actual inclusion of the long-knot
group in the replaced complement. -/
theorem group_fromKnot (x : Loops (Cutoff.SliceExterior k) (s.normalCircle 1)) :
    group i p L o v s (Cutoff.fromKnot (c i p L o v) s x) = x := by
  let c₀ := c i p L o v
  have H : Cutoff.geometricPushout c₀ s (Cutoff.fromKnot c₀ s x) = right _ _ (x,1) := by
    unfold Cutoff.geometricPushout Cutoff.fromKnot
    rw [TwoOpen.presentation_fromV,MulEquiv.apply_symm_apply]
  let E := collapseDisk _ (meridian s.normalCircle 1) (marked i p L o v s) (first_eq i p L o v s)
    (slope_zero i p L o v s)
  exact (congrArg E H).trans (collapseDisk_right _ _ (marked i p L o v s) (first_eq i p L o v s) (slope_zero i p L o v s) _)

/-- The new geometric overlap meridian maps to one positive turn on the knot
normal circle, with equality at the declared basepoints. -/
theorem group_newMeridian :
    group i p L o v s (Cutoff.newMeridian (c i p L o v) s) = meridian s.normalCircle 1 := by
  let c₀ := c i p L o v
  let m := meridian s.normalCircle 1
  have H : Cutoff.geometricPushout c₀ s (Cutoff.newMeridian c₀ s) = right _ _ (m,1) := by
    unfold Cutoff.geometricPushout Cutoff.newMeridian
    rw [TwoOpen.presentation_fromU,Cutoff.old_incidence,MulEquiv.apply_symm_apply,edge_identification]
    change right (Cutoff.oldEdge c₀ s) _ ((RimSurgery.knotEdge m) (.ofAdd 1,1)) = _
    simp [RimSurgery.knotEdge]
  let E := collapseDisk _ (meridian s.normalCircle 1) (marked i p L o v s) (first_eq i p L o v s)
    (slope_zero i p L o v s)
  exact (congrArg E H).trans (collapseDisk_right _ _ (marked i p L o v s) (first_eq i p L o v s) (slope_zero i p L o v s) _)

end EmbeddedSurfaces.Geometry.Seed.DiskMeridian
