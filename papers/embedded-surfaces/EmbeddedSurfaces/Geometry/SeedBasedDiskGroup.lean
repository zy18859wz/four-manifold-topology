import EmbeddedSurfaces.Geometry.SeedKnotBasepoint
import EmbeddedSurfaces.Geometry.SeedCommonRoof
import EmbeddedSurfaces.Geometry.RimDiskRoofStep
import EmbeddedSurfaces.Geometry.RimDiskFactor

/-! The terminal disk group presentation with all the literal roof-based
knot inclusions. The same paths transport every original signed meridian;
no stage-dependent conjugations are needed. -/
noncomputable section
open Set Function Topology ContinuousMap Monoid
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup
open DiskHistory CommonRoof Rim Rim.DisjointMeridian RimIncidence OAI.AlgebraicTopology.VanKampen Amalgam
open scoped OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i))
  (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
local notation "R₀" => CommonRoof.base p L arcs s
local notation "P" => CommonRoof.intoStage p L arcs s
local notation "edgesM" => DiskAssembly.edgeMap arcs s
local notation "P₀" => P [] (List.nodup_nil)
local notation "pos" => Multiplicative.ofAdd (1 : ℤ)

private theorem pushBased {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
    (f : C(Y,Z)) (j : C(Z,W)) {x : Y} {b : Z} (a : Path b (f x)) (k : Loops Y x) :
    onLoops j b (mapBasedLoops f (.mk a) k) = mapBasedLoops (j.comp f) (.mk (a.map j.continuous)) k := by
  change onLoops j b (atStart a (onLoops f x k)) = atStart (a.map j.continuous) (onLoops (j.comp f) x k)
  rw [atStart_map,onLoops_comp]

variable (l : List (Fin g)) (hl : l.Nodup) (i : Fin g) (hi : i ∉ l)
local notation "C₀" => next p L arcs o v l hl i hi
local instance : PathConnectedSpace ((C₀).outside (arcs i) (s i).radius) := Cutoff.outsideConnected C₀ (s i)
local instance : PathConnectedSpace (Cutoff.SliceExterior (arcs i)) := (arcs i).complement_pathConnected
local notation "N" => into ((C₀).outside (arcs i) (s i).radius)
local notation "O₁" => Cutoff.outsideIntoOld C₀ (s i)
local notation "refMap" => CommonRoof.outside p L arcs s l hl o v i hi
local notation "U₀" => (refMap) R₀
local notation "wb" => CommonRoof.whisker p L arcs s i
private theorem meridian_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : C(Circle,X)) (f : C(X,Y)) : onLoops f (c 1) (meridian c 1) = meridian (f.comp c) 1 :=
  (onLoops_comp c f 1 ((winding 1).symm (.ofAdd 1))).symm

private theorem stage_mu :
    onLoops (P l hl) R₀ (CommonRoof.mu p L arcs s i) =
      atStart ((wb).map (P l hl).continuous) (Cutoff.oldMeridian C₀ (s i)) := by
  unfold CommonRoof.mu
  rw [atStart_map]
  apply congrArg
  exact (meridian_comp (CommonRoof.circle p L arcs s i) (P l hl)).trans (oldCircle_signed C₀ (s i))

variable (j₀ : Fin g)
private def zeroChart := next p L arcs o v [] (by simp) j₀ (by simp)
private def initial : Loops _ (P₀ R₀) ≃* Zc :=
  (RoofStep.rebase ((CommonRoof.whisker p L arcs s j₀).map (P₀).continuous)).symm.trans
    (DiskInitialMark.initial p L o v arcs j₀ (s j₀))
private def character : Loops _ R₀ →* Zc :=
  (initial p L arcs s o v j₀).toMonoidHom.comp (onLoops (P₀) R₀)

private theorem initial_rebased {Y : Type} [TopologicalSpace Y] {u x y : Y}
    (a : Path u x) (b : Path u y) (n : Loops Y y) (E : Loops Y x ≃* Zc)
    (h : E (atStart (a.symm.trans b) n) = pos) : ((RoofStep.rebase a).symm.trans E) (atStart b n) = pos :=
  (congrArg E (RoofStep.old_follow a.symm b n)).trans h

private theorem character_mu (i : Fin g) : character p L arcs s o v j₀ (CommonRoof.mu p L arcs s i) = pos := by
  let b₀ := (CommonRoof.whisker p L arcs s j₀).map (P₀).continuous
  let bi := (CommonRoof.whisker p L arcs s i).map (P₀).continuous
  let m := Cutoff.oldMeridian (zeroChart p L arcs o v i) (s i)
  let E := DiskInitialMark.initial p L o v arcs j₀ (s j₀)
  exact (congrArg (initial p L arcs s o v j₀) (stage_mu p L arcs s o v [] List.nodup_nil i (by simp))).trans
    (initial_rebased b₀ bi m E (DiskInitialMark.initial_all p L o v arcs j₀ i (s j₀) (s i) (b₀.symm.trans bi)))

private def Presents (e : Loops _ (P l hl R₀) ≃* DiskIndex.Ambient edgesM l) : Prop :=
  (∀ w, e (onLoops (P l hl) R₀ w) = DiskIndex.base edgesM l (character p L arcs s o v j₀ w)) ∧
  (∀ j (hj : j ∈ l) w, e (CommonRoof.factor p L arcs s l hl j hj w) = DiskIndex.vertex edgesM j hj w)

include hi in
private theorem advance (e : Loops _ (P l hl R₀) ≃* DiskIndex.Ambient edgesM l)
    (he : Presents p L arcs s o v l hl j₀ e) (hh : (l++[i]).Nodup) :
    ∃ e' : Loops _ (P (l++[i]) hh R₀) ≃* DiskIndex.Ambient edgesM (l++[i]),
      Presents p L arcs s o v (l++[i]) hh j₀ e' := by
  let m := DiskIndex.base edgesM l
  let b : Path U₀ ((s i).star C₀).center := (wb).map (refMap).continuous
  have M : e (atStart (b.map (O₁).continuous) (Cutoff.oldMeridian C₀ (s i))) = m pos :=
    ((congrArg e (stage_mu p L arcs s o v l hl i hi).symm).trans (he.1 _)).trans
      (congrArg m (character_mu p L arcs s o v j₀ i))
  have hs := slope p L arcs o v l hl i hi (s i)
  obtain ⟨V,Vleft,Vright⟩ := RoofStep.step C₀ (s i) hs U₀ b e m M
  let E := DiskTransport.toNextStage p L arcs o v l hl i hi
  let f := DiskTransport.toNextMap p L arcs o v l hl i hi
  let lift := loopEquiv E.toHomotopyEquiv ((N) U₀)
  let attach := DiskIndex.attach edgesM l i hi
  let J := (lift.symm.trans V).trans attach
  have cancel (z) : J (onLoops f ((N) U₀) z) = attach (V z) := by
    change attach (V (lift.symm (lift z))) = _
    rw [MulEquiv.symm_apply_apply]
  have old (z) : J (onLoops f ((N) U₀) (onLoops (N) U₀ z)) = attach (left m (edgesM i) (e (onLoops (O₁) U₀ z))) :=
    (cancel _).trans (congrArg attach (Vleft z))
  refine ⟨J,?_,?_⟩
  · intro x
    let z := onLoops (refMap) R₀ x
    have post : onLoops (P (l++[i]) hh) R₀ x = onLoops f ((N) U₀) (onLoops (N) U₀ z) := by
      change onLoops (f.comp ((N).comp (refMap))) R₀ x = _
      rw [onLoops_comp,onLoops_comp]; rfl
    have pre : onLoops (O₁) U₀ z = onLoops (P l hl) R₀ x := (onLoops_comp _ _ R₀ x).symm
    exact (congrArg J post).trans ((old z).trans
      ((congrArg (fun k => attach (left m (edgesM i) k)) ((congrArg e pre).trans (he.1 x))).trans
        (DiskIndex.attach_left_base edgesM l i hi _)))
  · intro j hj x
    by_cases same : j=i
    · subst j
      have post : CommonRoof.factor p L arcs s (l++[i]) hh i hj x =
          onLoops f ((N) U₀) (RoofStep.rightLoop C₀ (s i) U₀ b x) :=
        (pushBased (x:=(s i).normalCircle 1) (b:=(N) U₀) (Cutoff.includeSlice (k:=arcs i) C₀) f (b.map (N).continuous) x).symm
      exact (congrArg J post).trans ((cancel _).trans ((congrArg attach (Vright x)).trans
        (DiskIndex.attach_right edgesM l i hi x)))
    · have hjold : j ∈ l := by simpa [List.mem_append,same] using hj
      let localSlice := CommonRoof.previous p L arcs s l hl o v i hi j hjold
      let bj : Path U₀ (localSlice ((s j).normalCircle 1)) :=
        (CommonRoof.whisker p L arcs s j).map (refMap).continuous
      let z := mapBasedLoops (x:=(s j).normalCircle 1) localSlice (.mk bj) x
      have post : CommonRoof.factor p L arcs s (l++[i]) hh j hj x =
          onLoops f ((N) U₀) (onLoops (N) U₀ z) := by
        exact ((pushBased (x:=(s j).normalCircle 1) localSlice (f.comp (N)) bj x).symm).trans (onLoops_comp (N) f U₀ z)
      have pre : onLoops (O₁) U₀ z = CommonRoof.factor p L arcs s l hl j hjold x :=
        pushBased (x:=(s j).normalCircle 1) localSlice (O₁) bj x
      exact (congrArg J post).trans ((old z).trans
        ((congrArg (fun k => attach (left m (edgesM i) k)) ((congrArg e pre).trans (he.2 j hjold x))).trans
          (DiskIndex.attach_left_vertex edgesM l i hi hjold x)))

private theorem present :
    ∃ e : Loops _ (P l hl R₀) ≃* DiskIndex.Ambient edgesM l, Presents p L arcs s o v l hl j₀ e := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨(initial p L arcs s o v j₀).trans (DiskIndex.empty edgesM),
      (fun _ => rfl),fun j hj => False.elim (List.not_mem_nil hj)⟩
  | append_singleton l i ih =>
    have h₀ := (List.nodup_append.mp hl).1
    have hi : i ∉ l := fun hh => (List.nodup_append.mp hl).2.2 i hh i (by simp) rfl
    obtain ⟨e,he⟩ := ih h₀
    exact advance p L arcs s o v l h₀ i hi j₀ e he hl

include o v in
/-- One group isomorphism sends *each actual based meridian and knot
inclusion* to the indicated algebraic generators and vertex maps. -/
theorem simultaneous (hg : 0 < g) :
    ∃ e : Loops (DiskWhiskers.Exterior p L arcs) (DiskWhiskers.base p L arcs s) ≃* PushoutI edgesM,
      (∀ i, e (onLoops (P (List.finRange g) (List.nodup_finRange g)) R₀ (CommonRoof.mu p L arcs s i)) =
        PushoutI.base edgesM pos) ∧
      ∀ i x, e (DiskWhiskers.knotMap p L arcs s i 1 0 x) = PushoutI.of (φ:=edgesM) i x := by
  let j : Fin g := ⟨0,hg⟩
  obtain ⟨e,he⟩ := present p L arcs s o v (List.finRange g) (List.nodup_finRange g) j
  refine ⟨e.trans (DiskIndex.all edgesM),?_,?_⟩
  · intro i
    change DiskIndex.all edgesM (e _) = _
    rw [he.1,character_mu,DiskIndex.all_base]
  · intro i x
    have hd := he.2 i (List.mem_finRange i) x
    exact (congrArg (DiskIndex.all edgesM) hd).trans (DiskIndex.all_vertex edgesM i x)

include o v in
/-- The same presentation reads knot words where the local parallel exits
the disk annulus, with the positive axial connector inside the knot slice. -/
theorem simultaneous_exit (hg : 0 < g) :
    ∃ e : Loops (DiskWhiskers.Exterior p L arcs) (DiskWhiskers.base p L arcs s) ≃* PushoutI edgesM,
      (∀ i, e (onLoops (P (List.finRange g) (List.nodup_finRange g)) R₀ (CommonRoof.mu p L arcs s i)) =
        PushoutI.base edgesM pos) ∧
      ∀ i z x, e (DiskWhiskers.knotMap p L arcs s i z (s i).d x) = PushoutI.of (φ:=edgesM) i (toCenter (s i) x) := by
  obtain ⟨e,h,b⟩ := simultaneous p L arcs s o v hg
  refine ⟨e,h,fun i z x => ?_⟩
  rw [exit_to_center,DiskWhiskers.knotMap_angle p L arcs s i z 1]
  exact b i _

attribute [local irreducible] CommonRoof.common CommonRoof.base CommonRoof.intoStage DiskHistory.stage

include o v in
/-- Any relation among loops in the common outside that holds in the round
exterior still holds at every stage of the disjoint disk history. -/
theorem round_relation (j : Fin g) (w u : Loops _ R₀)
    (eqn : onLoops P₀ R₀ w = onLoops P₀ R₀ u) :
    onLoops (P l hl) R₀ w = onLoops (P l hl) R₀ u := by
  obtain ⟨e,he⟩ := present p L arcs s o v l hl j
  have ar : character p L arcs s o v j w = character p L arcs s o v j u :=
    congrArg (initial p L arcs s o v j) eqn
  exact e.injective ((he.1 w).trans ((congrArg (DiskIndex.base edgesM l) ar).trans (he.1 u).symm))

end EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup

#print axioms EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup.simultaneous

#print axioms EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup.simultaneous_exit

#print axioms EmbeddedSurfaces.Geometry.Seed.BasedDiskGroup.round_relation
