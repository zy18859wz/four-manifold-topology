import MixedHistoryAlexander
import EmbeddedSurfaces.Geometry.RimTailMark

/-! The actual last chart meridian equals a common roof meridian after
transport along its geometric whisker. In particular every access gives
the same value for the geometric signed character. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option quotPrecheck false
open Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open DisjointMeridian RimIncidence OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

theorem overlap_circle : newMeridian c s =
    onLoops (includeSlice (k:=k) c) (s.normalCircle 1) (meridian s.normalCircle 1) := by
  let g := toLoop (.mk ((Path.refl (1:Circle)).prod turn))
  have e : edge 1 1 g = (.ofAdd 1,1) := Prod.ext winding_turn (winding (1:Circle)).map_one
  unfold newMeridian edgeCoords
  rw [← e,MulEquiv.symm_trans_apply,MulEquiv.symm_apply_apply,MulEquiv.symm_symm]
  rw [normalCircle_meridian]
  have H1 (a : (s.star c).CenterGroup) : (s.star c).fromU a = onLoops (into (c.outside k s.radius)) (s.star c).center a := based_refl _ _ _
  have H2 (a : (s.star c).OverlapGroup () ()) : (s.star c).left () () a = onLoops ((s.star c).leftInclusion () ()) (s.localPoint c) a := based_refl _ _ _
  rw [H1,H2]
  rfl

end EmbeddedSurfaces.Geometry.Rim.Cutoff

open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.DiskOverlapSign
open Rim RimIncidence Rim.Cutoff DiskHistory RoofStep DisjointMeridian
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin g → LongArc) (ss : ∀i, Cutoff (arcs i))
variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
local notation "U" => CommonRoof.common p L arcs ss
local notation "R₀" => CommonRoof.base p L arcs ss
local notation "P" => CommonRoof.intoStage p L arcs ss

/-- The transported roof loop at an arbitrary stage and the positive
overlap element, based at its own chart point, agree along one path. -/
def Represents (l : List (Fin g)) (hl : l.Nodup) (i : Fin g)
    (pair : (x : OpenComplement (stage p L arcs l)) × Loops _ x) : Prop :=
  ∃ a : Path (P l hl R₀) pair.1,
    rebase a pair.2 = onLoops (P l hl) R₀ (CommonRoof.mu p L arcs ss i)

private theorem stage_class (l : List (Fin g)) (hl : l.Nodup) (i : Fin g) (hi : i∉l)
    (n : (l++[i]).Nodup) :
    Represents p L arcs ss (l++[i]) n i ⟨_,DiskAssembly.newestMeridian p L arcs o v ss l hl i hi⟩ := by
  let c := next p L arcs o v l hl i hi
  let z := ss i
  let : PathConnectedSpace (c.outside (arcs i) z.radius) := outsideConnected c z
  let : PathConnectedSpace (SliceExterior (arcs i)) := (arcs i).complement_pathConnected
  let dest := DiskTransport.toNextMap p L arcs o v l hl i hi
  let f := P (l++[i]) n
  let m := CommonRoof.circle p L arcs ss i
  let a := (CommonRoof.whisker p L arcs ss i).map f.continuous
  have circle (w : Circle) : f (m w) = dest (includeSlice (k:=arcs i) c (z.normalCircle w)) := by
    apply Subtype.ext
    rfl
  have cm : f.comp m = dest.comp ((includeSlice (k:=arcs i) c).comp z.normalCircle) := ContinuousMap.ext circle
  have comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (d : C(Circle,X)) (j : C(X,Y)) :
      onLoops j (d 1) (meridian d 1) = meridian (j.comp d) 1 :=
    (onLoops_comp d j 1 ((winding 1).symm (.ofAdd 1))).symm
  refine ⟨a,?_⟩
  unfold CommonRoof.mu
  rw [atStart_map]
  apply congrArg (atStart a)
  change onLoops dest _ (newMeridian c z) = onLoops f _ (meridian m 1)
  rw [overlap_circle,comp z.normalCircle (includeSlice c),comp m f]
  exact comp ((includeSlice c).comp z.normalCircle) dest

theorem terminal (hg : 0<g) :
    ∃ i : Fin g, Represents p L arcs ss (List.finRange g) (List.nodup_finRange g) i
      (DiskAssembly.terminalMeridian p L arcs o v ss hg) := by
  let l := List.finRange g
  have ne : l ≠ [] := by intro e; have h := congrArg List.length e; simp [l] at h; omega
  let i := l.getLast ne
  have E : l.dropLast ++ [i] = l := List.dropLast_concat_getLast ne
  have n : (l.dropLast++[i]).Nodup := by rw [E]; exact List.nodup_finRange g
  have h := List.nodup_append_comm.mp n
  have hi := (List.nodup_cons.mp h).1
  refine ⟨i,?_⟩
  let pair : (x : OpenComplement (stage p L arcs (l.dropLast++[i]))) × Loops _ x :=
    ⟨_,DiskAssembly.newestMeridian p L arcs o v ss l.dropLast (List.nodup_append.mp n).1 i hi⟩
  have result := stage_class p L arcs ss o v l.dropLast (List.nodup_append.mp n).1 i hi n
  have transfer {l l' : List (Fin g)} (e : l=l') (n : l.Nodup) (n' : l'.Nodup) (x : (t : OpenComplement (stage p L arcs l)) × Loops _ t)
      (t : Represents p L arcs ss l n i x) : Represents p L arcs ss l' n' i (e ▸ x) := by subst l'; exact t
  exact transfer E n (List.nodup_finRange _) pair result

private theorem value_independent {X : Type*} [TopologicalSpace X] {x y : X}
    {B : Type*} [CommGroup B] (χ : Loops X x →* B) (a b : Path x y) (m : Loops X y) :
    χ (rebase a m) = χ (rebase b m) := by
  let g := toLoop ((Path.Homotopic.Quotient.mk b) ▷ (Path.Homotopic.Quotient.mk a).symm)
  have e : g * rebase a m * g⁻¹ = rebase b m := by
    apply toPathClass_injective
    simp [g,rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  simpa only [map_mul,map_inv,mul_inv_cancel_comm] using congrArg χ e

/-- Evaluation of the particular last disk overlap, with any access,
agrees with the evaluation of the corresponding common roof meridian. -/
theorem value (hg : 0<g) {x : OpenComplement (preliminary p L arcs)}
    {H : Type*} [CommGroup H] (χ : Loops _ x →* H)
    (roof : Path (DiskWhiskers.base p L arcs ss) x)
    (access : Path (DiskAssembly.terminalMeridian p L arcs o v ss hg).1 x) :
    ∃ i, χ ((rebase access).symm (DiskAssembly.terminalMeridian p L arcs o v ss hg).2) =
      χ ((rebase roof).symm (SurfaceFactor.signedMeridian p L arcs ss i)) := by
  obtain ⟨i,b,h⟩ := terminal p L arcs ss o v hg
  let pair := DiskAssembly.terminalMeridian p L arcs o v ss hg
  refine ⟨i,?_⟩
  change χ (rebase access.symm pair.2)=χ (rebase roof.symm _)
  change rebase b pair.2=SurfaceFactor.signedMeridian p L arcs ss i at h
  rw [←h]
  have merge : rebase roof.symm (rebase b pair.2) = rebase (roof.symm.trans b) pair.2 := by
    apply toPathClass_injective
    simp [rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  rw [merge]
  exact value_independent χ _ _ _

end EmbeddedSurfaces.Geometry.Seed.DiskOverlapSign
#print axioms EmbeddedSurfaces.Geometry.Rim.Cutoff.overlap_circle
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskOverlapSign.terminal
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskOverlapSign.value
