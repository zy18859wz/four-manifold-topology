import EmbeddedSurfaces.Geometry.RimOldFactor
import EmbeddedSurfaces.Geometry.SeedKnotBasepoint

/-! One common basing for the structural old vertex map and the longitude
at the positive exit of an arbitrary crossing of the actual surgery band. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open RimIncidence Cutoff FramedTube Amalgam RoofStep Seed.BasedDiskGroup
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected
local notation "outside" => c.outside k s.radius
local notation "newι" => into outside
local notation "oldι" => outsideIntoOld c s
local notation "edgeO" => oldEdge c s
local notation "edgeK" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "p₀" => (s.star c).center

/-- The old vertex map using any specified connecting path in the unchanged outside. -/
theorem based_old_vertex {q : outside} (a : Path q p₀) (w : Loops _ (oldι q)) :
    surgeryGroup c s ((rebase (a.map (newι).continuous)).symm (oldFactor c s q w)) =
      left edgeO edgeK ((rebase (a.map (oldι).continuous)).symm w) := by
  obtain ⟨v,rfl⟩ := (original c s q).surjective w
  obtain ⟨v,rfl⟩ := (rebase a).surjective v
  rw [original_apply,oldFactor_on,rebase_naturality,rebase_naturality,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  have e := TwoOpen.presentation_fromU (s.star c) edgeO edgeK (outsideOldEquiv c s) (s.sideCoords c)
    (s.edgeCoords c) (old_incidence c s) (s.new_incidence c) v
  exact (congrArg (surgeryGroup c s) (Based.based_refl _ _ v).symm).trans e

private theorem based_knot_vertex (x : Loops _ (s.normalCircle 1)) :
    surgeryGroup c s (onLoops (slice c 1) _ x) = right edgeO edgeK (x,1) := by
  change geometricPushout c s (onLoops (includeSlice c) (s.normalCircle 1) x) = _
  rw [includeSlice_eq c s x]
  unfold geometricPushout fromKnot
  rw [TwoOpen.presentation_fromV,MulEquiv.apply_symm_apply]

private def shellOutside : C(Circle × RimShell.Shell s.radius,outside) :=
  let f := c.overlapHomeomorph k s.radius s.large s.bounded
  ⟨fun x => ⟨(f x).val,(f x).property.1⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩

private def anglePath (θ : Circle) := PathConnectedSpace.somePath (1:Circle) θ

private def along (_θ : Circle) : Path (s.shellCore.toFun 1) (s.rimCircle s.d 1) :=
  (s.sweepShell 0 s.d).evalAt 1

private def toEnd (θ : Circle) : Path p₀ (shellOutside c s (θ,s.rimCircle s.d 1)) :=
  (((anglePath θ).prod (Path.refl (s.shellCore.toFun 1))).trans
    ((Path.refl θ).prod (along s θ))).map (shellOutside c s).continuous

private def rotate (θ : Circle) : (slice (k:=k) c 1).Homotopy (slice c θ) where
  toFun p := includeProduct c (anglePath θ p.1,p.2)
  continuous_toFun := (includeProduct c).continuous.comp ((((anglePath θ).continuous).comp continuous_fst).prodMk continuous_snd)
  map_zero_left _ := by simp [anglePath,slice]
  map_one_left _ := by simp [anglePath,slice]

private theorem rebase_homotopy {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y,Z)} (H : f.Homotopy g) (q : Y) (x : Loops Y q) :
    rebase (H.evalAt q) (onLoops g q x) = onLoops f q x := by
  let b : Arrow (f q) (g q) := .mk (H.evalAt q)
  have h : (toPathClass x).map f ▷ b = b ▷ (toPathClass x).map g :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass x)
  apply toPathClass_injective
  change b ▷ (toPathClass x).map g ▷ b.symm = (toPathClass x).map f
  rw [←Path.Homotopic.Quotient.trans_assoc,← h,Path.Homotopic.Quotient.trans_assoc]; simp

private theorem follow {Y : Type*} [TopologicalSpace Y] {x y z : Y} (a : Path x y) (b : Path y z) (w : Loops Y z) :
    rebase (a.trans b) w = rebase a (rebase b w) := (old_follow a b w).symm

private theorem end_transport (θ : Circle) (w : Loops _ (endCircle s 1)) :
    rebase ((toEnd c s θ).map (newι).continuous) (onLoops (slice c θ) _ w) =
      onLoops (slice c 1) (s.normalCircle 1) (toCenter s w) := by
  let b := (along s θ).map s.shellInclusion.continuous
  let e := (rotate (k:=k) c θ).evalAt (s.normalCircle 1)
  have he : (toEnd c s θ).map (newι).continuous = e.trans (b.map (slice c θ).continuous) := by
    unfold toEnd; rw [Path.map_trans,Path.map_trans]; rfl
  rw [he,follow]
  exact (congrArg (rebase e) (rebase_naturality (slice c θ) b w).symm).trans
    (rebase_homotopy (rotate (k:=k) c θ) (s.normalCircle 1) (rebase b w))

variable (D : ProductTube F.parametrization) (h : Aligned c s D)
local notation "C" => oldOutside c s D h
local notation "O" => oldInNew c s D h
variable {q : F.surface.carrier} (θ : Circle) (a : Path q (entry c s θ))

private theorem exit_outside : C (exitPoint c s θ) = shellOutside c s (θ,s.rimCircle s.d 1) := by
  apply Subtype.ext; apply Subtype.ext
  exact h θ s.d 1 (by rw [abs_of_pos s.hd]; linarith) (by simp)

private def reach : Path (C q) (shellOutside c s (θ,s.rimCircle s.d 1)) :=
  ((a.trans (crossing c s θ)).map (C).continuous).cast rfl (exit_outside c s D h θ).symm

/-- The old approach to the crossing exit, followed by the return along
the product shell to the van Kampen basepoint. -/
def referencePath : Path (C q) p₀ := (reach c s D h θ a).trans (toEnd c s θ).symm

private theorem cancel_return {Y : Type*} [TopologicalSpace Y] {x y z : Y}
    (a : Path x z) (b : Path y z) (w : Loops Y z) :
    (rebase (a.trans b.symm)).symm (rebase a w) = rebase b w := by
  apply (rebase (a.trans b.symm)).injective
  rw [MulEquiv.apply_symm_apply,follow]
  change rebase a w = rebase a ((rebase b).symm (rebase b w))
  rw [MulEquiv.symm_apply_apply]

private theorem based_exit (w : Loops _ (endCircle s 1)) :
    (rebase ((referencePath c s D h θ a).map (newι).continuous)).symm
      (mapBasedLoops (slice c θ) (.mk (exitWhisker c s D h θ a)) w) =
        onLoops (slice c 1) (s.normalCircle 1) (toCenter s w) := by
  let A := (reach c s D h θ a).map (newι).continuous
  let B := (toEnd c s θ).map (newι).continuous
  have ha : A = exitWhisker c s D h θ a := by ext; rfl
  have hb : (referencePath c s D h θ a).map (newι).continuous = A.trans B.symm := by
    unfold referencePath; rw [Path.map_trans]; rfl
  rw [hb,←ha]
  exact (cancel_return A B (onLoops (slice c θ) (endCircle s 1) w)).trans (end_transport c s θ w)

/-- A single change of basepoint exhibits the old exterior inclusion and
the entire included positive-exit knot group as the two structural maps of
the same rank-two pushout. In particular it gives the sign and exact old
vertex basing for the longitude that conjugates the second page. -/
theorem common_presentation :
    let b := referencePath c s D h θ a
    let e := (rebase (b.map (newι).continuous)).symm.trans (surgeryGroup c s)
    (∀ x, e (oldFactor c s (C q) x) = left edgeO edgeK ((rebase (b.map (oldι).continuous)).symm x)) ∧
    (∀ w, e (mapBasedLoops (slice c θ) (.mk (exitWhisker c s D h θ a)) w) = right edgeO edgeK (toCenter s w,1)) := by
  dsimp only
  refine ⟨based_old_vertex c s _,fun w => ?_⟩
  exact (congrArg (surgeryGroup c s) (based_exit c s D h θ a w)).trans (based_knot_vertex c s _)

/-- The annulus parametrization in the parameter surface of the embedding. -/
def annulusSource : C(Circle × ℝ,F.surface.carrier) :=
  ⟨c.annulus.symm,continuousOn_univ.mp (c.annulus_onto ▸ c.annulus.contMDiffOn_invFun.continuousOn)⟩

private def intervalPath (t : ℝ) : Path (0:ℝ) t where
  toFun u := (1-u.val)*0+u.val*t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private def slideSource (φ : Circle) : Path (annulusSource c (1,0)) (exitPoint c s φ) :=
  (((anglePath φ).prod (Path.refl (0:ℝ))).trans ((Path.refl φ).prod (intervalPath s.d))).map
    (annulusSource c).continuous

/-- Actual source path to the based rim circle. It crosses to the positive
end, returns axially to the core, and changes the surface angle within
the annulus by the reverse of the same angular connector as the shell. -/
def sourceReference : Path q (annulusSource c (1,0)) :=
  (a.trans (crossing c s θ)).trans (slideSource c s θ).symm

local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)

private theorem map_eval {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {x y : A} (p : Path x y) {f : A → B} (hf : Continuous f) (t : unitInterval) : p.map hf t = f (p t) := rfl

private theorem compare_trans {A B W : Type*} [TopologicalSpace A] [TopologicalSpace B] {x y z : A} {v w u : B}
    (f : A → W) (g : B → W) (a : Path x y) (b : Path y z) (c : Path v w) (d : Path w u)
    (left : ∀ t, f (a t) = g (c t)) (right : ∀ t, f (b t)=g (d t)) (t : unitInterval) :
    f ((a.trans b) t) = g ((c.trans d) t) := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · apply left
  · apply right

include h in
private theorem slide_comparison (t : unitInterval) :
    oldι (toEnd c s θ t) = oldS (slideSource c s θ t) := by
  let f := fun u : Circle × RimShell.Shell s.radius => (oldι (shellOutside c s u)).val
  let g := fun u : Circle × ℝ => ((oldS) (annulusSource c u)).val
  apply Subtype.ext
  apply compare_trans f g ((anglePath θ).prod (Path.refl (s.shellCore.toFun 1)))
    ((Path.refl θ).prod (along s θ)) ((anglePath θ).prod (Path.refl (0:ℝ)))
    ((Path.refl θ).prod (intervalPath s.d))
  · intro u
    exact (h (anglePath θ u) 0 1 (by simp; linarith [s.hd]) (by simp)).symm
  · intro u
    have bound : |(1-u.val)*0+u.val*s.d| ≤ s.d+1 := by
      rw [mul_zero,zero_add,abs_of_nonneg (mul_nonneg u.property.1 s.hd.le)]
      linarith [mul_le_of_le_one_left s.hd.le u.property.2]
    exact (h θ _ 1 bound (by simp)).symm


theorem reference_agrees (t : unitInterval) :
    ((referencePath c s D h θ a).map (oldι).continuous) t =
      ((sourceReference c s θ a).map (oldS).continuous) t := by
  exact compare_trans (oldι : outside → _) (oldS : F.surface.carrier → _)
    (reach c s D h θ a) (toEnd c s θ).symm (a.trans (crossing c s θ)) (slideSource c s θ).symm
    (fun _ => rfl) (fun u => slide_comparison c s D h θ _) t

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.based_old_vertex
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.common_presentation
