import EmbeddedSurfaces.Geometry.SeedHorizontal
import EmbeddedSurfaces.Geometry.SeedProjectedBasis

/-! Representatives for the named horizontal generators, with cut-disjoint
access paths and a single positive disk crossing on each page. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency true
namespace EmbeddedSurfaces.Geometry.Seed.Horizontal
open RimIncidence ProductMarking PageBoundary PageProjection
attribute [local irreducible] ProductMarking.actual
variable {g : ℕ}

private theorem cancel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (r : C(Y,X)) (retract : r.comp f = ContinuousMap.id X) {x : X} {q : Y}
    (a : Arrow q (f x)) (w : Loops X x) :
    mapBasedLoops r ((a.map r).symm.cast (DFunLike.congr_fun retract x).symm rfl) (mapBasedLoops f a w) = w := by
  rw [Based.compose]
  have aux (F : C(X,X)) (eqn : F=ContinuousMap.id X) (b : Arrow (r q) (F x)) :
      mapBasedLoops F (b.symm.cast (DFunLike.congr_fun eqn x).symm rfl ▷ b) w = w := by
    subst F
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl,Path.Homotopic.Quotient.symm_trans]
    rw [Based.based_refl]
    apply toPathClass_injective
    change (toPathClass w).map (ContinuousMap.id X) = toPathClass w
    generalize toPathClass w = v
    induction v using Path.Homotopic.Quotient.ind with | mk v => rfl
  exact aux _ retract (a.map r)

private theorem retract_upper :
    (project (g:=g)).comp (PageWords.slice (actual g) 1) = ContinuousMap.id (Page g) :=
  ContinuousMap.ext fun x => congrArg Prod.fst ((actual g).apply_symm_apply (x,(1:unitInterval)))

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → Rim.LongArc) (s : ∀ i, Rim.Cutoff (arcs i))
    (q : DiskAccess.outside p L (SectionTracks.widths arcs s))
local notation "α" => Path.Homotopic.Quotient.mk (approach p L arcs s q)
private def back : Path (south g) (sourceProjection q.val) :=
  ((approach p L arcs s q).map sourceProjection.continuous).symm.cast
    (DFunLike.congr_fun retract_upper (south g)).symm rfl

def horizontalLoop (i : Fin g) (z : Circle) : Path (south g) (south g) :=
  (back p L arcs s q).trans ((dualLoop p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q i z).trans
    (back p L arcs s q).symm)

theorem horizontalLoop_class (i : Fin g) (z : Circle) :
    toLoop (.mk (horizontalLoop p L arcs s q i z)) =
      (pageBasis p L arcs s q).symm (FreeGroup.of i) := by
  let f := PageWords.slice (actual g) 1
  let a := (α).map BoundaryDual.inclusion
  let S := PageWords.solidMap (actual g) (south g) (BoundaryDual.inclusion q.val) 1 a
  let d := DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q
  let y := (pageBasis p L arcs s q).symm (FreeGroup.of i)
  let l := toLoop (.mk (DiskItinerary.loop p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q i z))
  have h : S y = onLoops BoundaryDual.inclusion q.val l := by
    apply (DiskDual.freeBasis d).injective
    exact ((pageBasis p L arcs s q).apply_symm_apply (FreeGroup.of i)).trans
      (((congrArg (DiskDual.freeBasis d) (DiskItinerary.inclusion_loop p L _ _ q i z)).trans
        (DiskDual.freeBasis_dual d i)).symm)
  have k := cancel f project retract_upper a y
  have hw : mapBasedLoops f a y = onLoops BoundaryDual.inclusion q.val l :=
    (PageWords.solidMap_apply (actual g) (south g) (BoundaryDual.inclusion q.val) 1 a y).symm.trans h
  rw [hw] at k
  apply Eq.trans _ k
  apply congrArg toLoop
  simp only [horizontalLoop,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  rfl

private theorem enter {X : Type*} [TopologicalSpace X] {a b c : X}
    (u : Path a b) (v : Path b c) (A : X → Prop) (C : Prop) (k : ℝ) (hk : 0 < k)
    (hu : ∀ t, ¬ A (u t)) (hv : ∀ t : unitInterval, A (v t) ↔ C ∧ t.val = k)
    (t : unitInterval) : A ((u.trans v) t) ↔ C ∧ t.val=(k+1)/2 := by
  rw [Path.trans_apply]
  split_ifs with ht
  · exact ⟨fun h => (hu _ h).elim,fun h => by linarith only [h.2,hk,ht]⟩
  · rw [hv]
    exact and_congr_right fun _ => by change 2*t.val-1=k ↔ _; constructor <;> intro h <;> linarith only [h]

private theorem leave {X : Type*} [TopologicalSpace X] {a b c : X}
    (u : Path a b) (v : Path b c) (A : X → Prop) (C : Prop) (k : ℝ) (hk : k < 1)
    (hu : ∀ t : unitInterval, A (u t) ↔ C ∧ t.val=k) (hv : ∀ t, ¬ A (v t))
    (t : unitInterval) : A ((u.trans v) t) ↔ C ∧ t.val=k/2 := by
  rw [Path.trans_apply]
  split_ifs with ht
  · rw [hu]
    exact and_congr_right fun _ => by change 2*t.val=k ↔ _; constructor <;> intro h <;> linarith only [h]
  · exact ⟨fun h => (hv _ h).elim,fun h => by linarith only [h.2,hk,ht]⟩

/-- The named generator meets only its own arc and meets it exactly once.
The time 21/32 records the four ordinary concatenations in the representative. -/
theorem horizontalLoop_crosses (i j : Fin g) (z : Circle) (t : unitInterval) :
    horizontalLoop p L arcs s q i z t ∈ range (arc j) ↔ j=i ∧ t.val=21/32 := by
  let d := SectionTracks.widths arcs s
  let hd := fun i => (s i).hd
  let A := fun x : surface g => sourceProjection x ∈ range (arc j)
  have ho (x : DiskAccess.outside p L d) : ¬ A x.val := access_avoids p L d hd x j
  have H (u) : dualLoop p L d hd q i z u ∈ range (arc j) ↔ j=i ∧ u.val=(5:ℝ)/8 := by
    change A (DiskItinerary.loop p L d hd q i z u) ↔ _
    let ax := DiskItinerary.access p L d hd q (DiskItinerary.entry p L d i z)
    let bx := DiskItinerary.access p L d hd q (DiskItinerary.exitPoint p L d i z)
    let ret := (bx.map continuous_subtype_val).symm
    let v := DiskItinerary.track p L d i z
    change A (((ax.map continuous_subtype_val).trans (v.trans ret)) u) ↔ _
    convert enter (ax.map continuous_subtype_val) (v.trans ret) A (j=i) (1/2/2) (by norm_num)
      (fun v => ho (ax v)) (leave v ret A (j=i) (1/2) (by norm_num)
        (crossing p L d hd i j z) (fun t => ho (bx (unitInterval.symm t)))) u using 1; norm_num
  have hback (u) : back p L arcs s q u ∉ range (arc j) := by
    apply fun h => (cleanApproach p L arcs s q (unitInterval.symm u)).property j ((disk_iff _ j).mpr h)
  unfold horizontalLoop
  let b := back p L arcs s q
  let dloop := dualLoop p L d hd q i z
  convert enter b (dloop.trans b.symm) (fun x => x ∈ range (arc j)) (j=i) (5/8/2) (by norm_num) hback
    (leave dloop b.symm _ (j=i) (5/8) (by norm_num) H (fun v => hback (unitInterval.symm v))) t using 1; norm_num

/-- Physical rim intersection on both page copies, with the identical time and label. -/
theorem pages_cross (i j : Fin g) (z : Circle) (t : unitInterval) :
    let x := horizontalLoop p L arcs s q i z t
    ((upper g x).val ∈ range (VerticalDisk.diskMap j) ↔ j=i ∧ t.val=21/32) ∧
    ((lower g x).val ∈ range (VerticalDisk.diskMap j) ↔ j=i ∧ t.val=21/32) := by
  let x := horizontalLoop p L arcs s q i z t
  have part (u : unitInterval) :
      ((actual g).symm (x,u)).val ∈ range (VerticalDisk.diskMap j) ↔ j=i ∧ t.val=21/32 := by
    rw [disk_iff]
    change (actual g ((actual g).symm (x,u))).1 ∈ range (arc j) ↔ _
    rw [(actual g).apply_symm_apply]
    exact horizontalLoop_crosses p L arcs s q i j z t
  exact ⟨part 1,part 0⟩

end EmbeddedSurfaces.Geometry.Seed.Horizontal
