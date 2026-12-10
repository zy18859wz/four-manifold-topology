import EmbeddedSurfaces.Geometry.RimDiskFactor

/-! Change the basepoint of a geometric disk-surgery presentation along a
specified path in its common outside. Both vertex maps are tracked. -/
noncomputable section
open Set Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.RoofStep
open DisjointMeridian RimIncidence OAI.AlgebraicTopology.VanKampen Amalgam
open scoped OAI.AlgebraicTopology.VanKampen
variable {Y : Type*} [TopologicalSpace Y] {x y : Y}

/-- Travel along b to the loop and back along b in the based fundamental group. -/
def rebase (b : Path x y) : Loops Y y ≃* Loops Y x where
  toFun := atStart b
  invFun := atStart b.symm
  map_mul' a c := by apply toPathClass_injective; simp [atStart,Path.Homotopic.Quotient.trans_assoc]
  left_inv a := by apply toPathClass_injective; simp [atStart,Path.Homotopic.Quotient.trans_assoc]
  right_inv a := by apply toPathClass_injective; simp [atStart,Path.Homotopic.Quotient.trans_assoc]

theorem rebase_naturality {Y' : Type*} [TopologicalSpace Y'] (f : C(Y,Y')) (b : Path x y) (u : Loops Y y) :
    onLoops f x (rebase b u) = rebase (b.map f.continuous) (onLoops f y u) := atStart_map f b u

theorem rebase_mapBased {Y' : Type*} [TopologicalSpace Y'] {f : C(Y,Y')} {q : Y'}
    (b : Path q (f x)) (u : Loops Y x) : rebase b (onLoops f x u) = mapBasedLoops f (.mk b) u := rfl

theorem old_follow {z : Y} (a : Path x y) (b : Path y z) (k : Loops Y z) :
    rebase a (atStart b k) = atStart (a.trans b) k := by
  apply toPathClass_injective; simp [rebase,atStart,Path.Homotopic.Quotient.trans_assoc]

variable {A : ClosedOriented 4} {F : SurfaceIn A} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := Cutoff.outsideConnected c s
local instance : PathConnectedSpace (Cutoff.SliceExterior k) := k.complement_pathConnected
local notation "N" => into (c.outside k s.radius)
local notation "O₁" => Cutoff.outsideIntoOld c s
local notation "localPt" => (s.star c).center
local notation "φ" => zpowersHom _ (meridian s.normalCircle 1)
variable (h : Cutoff.oldSlope c s = 1)

/-- The actual inclusion of the knot slice, based through the common outside. -/
def rightLoop (u : c.outside k s.radius) (b : Path u localPt) :
    Loops (Cutoff.SliceExterior k) (s.normalCircle 1) →* Loops _ ((N) u) :=
  mapBasedLoops (x:=s.normalCircle 1) (Cutoff.includeSlice (k:=k) c) (.mk (b.map (N).continuous))

include h in
theorem step (u : c.outside k s.radius) (b : Path u localPt) {G : Type} [Group G]
    (η : Loops _ ((O₁) u) ≃* G) (m : Zc →* G)
    (mark : η (atStart (b.map (O₁).continuous) (Cutoff.oldMeridian c s)) = m (.ofAdd 1))
    :
    ∃ e : Loops _ ((N) u) ≃* GroupPushout m φ,
      (∀ y, e (onLoops (N) u y) = left m φ (η (onLoops (O₁) u y))) ∧
      ∀ y, e (rightLoop c s u b y) = right m φ y := by
  have lhs := Cutoff.diskGroup_outside c s h
  have rhs := Cutoff.diskGroup_right c s h
  let bo := b.map (O₁).continuous
  let bn := b.map (N).continuous
  let d := Cutoff.diskGroup c s h
  let a := DiskReduction.first (Cutoff.oldEdge c s)
  let et := (rebase bo).trans η
  have align (z : Zc) : et (a z) = m z := by
    have hz : a z = (Cutoff.oldMeridian c s)^z.toAdd := by
      change Cutoff.oldEdge c s (z,1) = _
      rw [Cutoff.old_edge_powers]; simp
    rw [hz,map_zpow,show et (Cutoff.oldMeridian c s) = m (.ofAdd 1) from mark]
    exact (MonoidHom.apply_mint _ m z).symm
  let w := diagramEquiv a φ m φ et (MulEquiv.refl _) (MulEquiv.refl _) align (fun _ => rfl)
  have wl (v) : w (left a φ v) = left m φ (et v) := by
    change congrMap a φ m φ et (MulEquiv.refl _) (MulEquiv.refl _) align (fun _ => rfl) (left a φ v) = _
    unfold congrMap; rw [lift_left]; rfl
  have wr (v) : w (right a φ v) = right m φ v := by
    change congrMap a φ m φ et (MulEquiv.refl _) (MulEquiv.refl _) align (fun _ => rfl) (right a φ v) = _
    unfold congrMap; rw [lift_right]; rfl
  let e := ((rebase bn).symm.trans d).trans w
  have cancel (z) : e (rebase bn z) = w (d z) := by simp [e]; rfl
  refine ⟨e,?_,?_⟩
  · intro z
    let a₀ := (rebase b).symm z
    have hz : rebase b a₀ = z := (rebase b).apply_symm_apply z
    rw [← hz, rebase_naturality, rebase_naturality]
    exact (cancel _).trans ((congrArg w (lhs a₀)).trans (wl _))
  · intro z
    unfold rightLoop
    rw [← rebase_mapBased]
    exact (cancel _).trans ((congrArg w (rhs z)).trans (wr _))

end EmbeddedSurfaces.Geometry.Rim.RoofStep

#print axioms EmbeddedSurfaces.Geometry.Rim.RoofStep.step
