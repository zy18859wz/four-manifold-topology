import SurfaceConcordance.AmbientInterior
import SurfaceConcordance.ContinuousVanishing
import SurfaceConcordance.ContinuousLaws

/-! The original pointed spatial covering of W is retained even for a
continuous track in the interior. A restricted cover is used only to
control approximations, and can have disconnected total space. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff
variable {S X W E : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace E] {f g : C(S,X)}
    (i : C(X,W)) (hi : IsEmbedding i) (A : Track f g) (p : C(E,W)) (v : E)
    (hp : IsCoveringMap (p : E → W)) (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    (fi : Function.Injective f) (gi : Function.Injective g) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)

include hi fi gi sf sg in
/-- Restrict over the image, identify the base with X, then compare the
resulting lift to the original lift using uniqueness from the initial end. -/
theorem exists_generic_ambient_lift {P : C(S × I,E × I) → Prop}
    (close : ∀ᶠ L in 𝓝 (liftedMap (A.intoAmbient i) p hp F hf), P L) :
    ∃ B : Track f g, RelEnds A B ∧ Generic B ∧ P (liftedMap (B.intoAmbient i) p hp F hf) := by
  let D := (p : E → W) ⁻¹' range i
  let e := hi.toHomeomorph
  let r := (range i).restrictPreimage (p : E → W)
  let hc := (hp.restrictPreimage (range i)).homeomorph_comp e.symm
  let q : C(D,X) := ⟨e.symm ∘ r,hc.continuous⟩
  have hq : IsCoveringMap (q : D → X) := hc
  have pr (u : D) : p u.val = i (q u) :=
    (congrArg Subtype.val (e.apply_symm_apply (r u))).symm
  let G : C(S,D) := ⟨fun s => ⟨F s, f s, (congrFun hf s).symm⟩,F.continuous.subtype_mk _⟩
  have hg : (q : D → X) ∘ G = f :=
    funext fun s => hi.injective ((pr (G s)).symm.trans (congrFun hf s))
  let j : C(D × I,E × I) := ⟨fun z => (z.1.val,z.2),
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have eq (B : Track f g) : j.comp (liftedMap B q hq G hg) =
      liftedMap (B.intoAmbient i) p hp F hf := by
    let K : C(S × I,E) := ⟨fun z => (B.liftFrom q hq G hg z).val,
      continuous_subtype_val.comp (B.liftFrom q hq G hg).continuous⟩
    have ek : K = (B.intoAmbient i).liftFrom p hp F hf := by
      apply (B.intoAmbient i).liftFrom_unique p hp F hf
      · intro z
        exact (pr _).trans (congrArg i (B.liftFrom_projects q hq G hg z))
      · intro s
        exact congrArg Subtype.val (B.liftFrom_start q hq G hg s)
    exact ContinuousMap.ext fun z => Prod.ext (DFunLike.congr_fun ek z) rfl
  rw [← eq A] at close
  have ct : Continuous (fun L : C(S × I,D × I) => j.comp L) := ContinuousMap.continuous_postcomp _
  obtain ⟨B,hb,reg,ok⟩ := exists_generic_lift A q hq G hg fi gi sf sg
    (P := fun L => P (j.comp L)) (ct.continuousAt.eventually close)
  exact ⟨B,hb,reg,eq B ▸ ok⟩

variable [CompactSpace S] [T2Space W] [PathConnectedSpace E]

def continuousQLiftInAmbient : ObstructionVector (pointedSubgroup p v) :=
  let h := exists_generic A fi gi sf sg
  qLiftInAmbient i hi.injective h.choose p v hp F hf fi gi h.choose_spec.2

variable [LocallyPathConnectedSpace W]

theorem continuousQLiftInAmbient_eq (B : Track f g) (h : RelEnds A B) (gb : Generic B) :
    continuousQLiftInAmbient i hi A p v hp F hf fi gi sf sg =
    qLiftInAmbient i hi.injective B p v hp F hf fi gi gb := by
  let r := exists_generic A fi gi sf sg
  exact qLift_relEnds_inAmbient i hi.injective r.choose B p v hp F hf fi gi r.choose_spec.2 gb
    (r.choose_spec.1.symm.trans h)

theorem continuousQLiftInAmbient_relEnds (B : Track f g) (h : RelEnds A B) :
    continuousQLiftInAmbient i hi A p v hp F hf fi gi sf sg =
    continuousQLiftInAmbient i hi B p v hp F hf fi gi sf sg := by
  let r := exists_generic B fi gi sf sg
  exact continuousQLiftInAmbient_eq i hi A p v hp F hf fi gi sf sg r.choose
    (h.trans r.choose_spec.1) r.choose_spec.2

theorem continuousQLiftInAmbient_zero_real (u : C(S × I,ℝ))
    (inj : Function.Injective fun z => (A.map z,u z)) :
    continuousQLiftInAmbient i hi A p v hp F hf fi gi sf sg = 0 := by
  let T := A.intoAmbient i
  have inj' : Function.Injective fun z => (SpatialCount.spacetime p (liftedMap T p hp F hf) z,u z) := by
    rw [spacetime_liftedMap]
    intro z w e
    exact inj (Prod.ext ((intoAmbient_eq_iff i hi.injective A z w).mp (congrArg Prod.fst e))
      (congrArg (fun z : (W × I) × ℝ => z.2) e))
  let P (L : C(S × I,E × I)) := ∀ b : C(S × I,W × I), SpatialCount.spacetime p L = b →
    ∀ (q : ∀ z, p (SpatialCount.spaceLift L z) = (b z).1)
      (_lc : LocallyConnectedSpace (SpatialCount.Different b (SpatialCount.spaceLift L))),
        SpatialCount.qGeneric p v b (SpatialCount.spaceLift L) q hp = 0
  have close : ∀ᶠ L in 𝓝 (liftedMap T p hp F hf), P L := by
    filter_upwards [SpatialCount.eventually_qGeneric_zero_real p hp v _ u inj'] with L ht
    rintro b rfl q lc
    exact ht lc
  obtain ⟨B,h,reg,hb⟩ := exists_generic_ambient_lift i hi A p hp F hf fi gi sf sg close
  rw [continuousQLiftInAmbient_eq i hi A p v hp F hf fi gi sf sg B h reg]
  letI := covered_hausdorff hp
  exact hb (B.intoAmbient i).map (spacetime_liftedMap (B.intoAmbient i) p hp F hf)
    ((B.intoAmbient i).liftFrom_projects p hp F hf) (ambient_different_lc i hi.injective B _ fi gi reg)

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
  [ChartedSpace H W] [ConnectedSpace W] [ConnectedSpace S]
  (base : S) {x : W} (accessPath : Path x (i (f base)))

def continuousQInAmbient : ObstructionVector (surfaceImage (i.comp f) base accessPath) := by
  let C := (chart_subgroupCover J x (surfaceImage (i.comp f) base accessPath)).some
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact C.vectorEquiv (continuousQLiftInAmbient i hi A C.projection C.point C.covering
    (C.preferred (i.comp f) base accessPath) (C.preferred_spec (i.comp f) base accessPath).2.1 fi gi sf sg)

theorem continuousQInAmbient_eq (B : Track f g) (h : RelEnds A B) (gb : Generic B) :
    continuousQInAmbient i hi A fi gi sf sg J base accessPath =
    qInAmbient i hi.injective J B base accessPath fi gi gb := by
  let C := (chart_subgroupCover J x (surfaceImage (i.comp f) base accessPath)).some
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  letI := chart_locallyPathConnected (M:=W) J
  exact congrArg C.vectorEquiv (continuousQLiftInAmbient_eq i hi A C.projection C.point C.covering
    (C.preferred (i.comp f) base accessPath) (C.preferred_spec (i.comp f) base accessPath).2.1
    fi gi sf sg B h gb)

theorem continuousQInAmbient_relEnds (B : Track f g) (h : RelEnds A B) :
    continuousQInAmbient i hi A fi gi sf sg J base accessPath =
    continuousQInAmbient i hi B fi gi sf sg J base accessPath := by
  let r := exists_generic B fi gi sf sg
  letI := chart_locallyPathConnected (M:=W) J
  exact continuousQInAmbient_eq i hi A fi gi sf sg J base accessPath r.choose
    (h.trans r.choose_spec.1) r.choose_spec.2

theorem continuousQInAmbient_zero_real (u : C(S × I,ℝ))
    (inj : Function.Injective fun z => (A.map z,u z)) :
    continuousQInAmbient i hi A fi gi sf sg J base accessPath = 0 := by
  let C := (chart_subgroupCover J x (surfaceImage (i.comp f) base accessPath)).some
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  letI := chart_locallyPathConnected (M:=W) J
  exact (congrArg C.vectorEquiv (continuousQLiftInAmbient_zero_real i hi A C.projection C.point C.covering
    (C.preferred (i.comp f) base accessPath) (C.preferred_spec (i.comp f) base accessPath).2.1
    fi gi sf sg u inj)).trans C.vectorEquiv.map_zero

end SurfaceConcordance.Geometric

namespace SurfaceConcordance.Geometric
open SmoothInterior
open scoped Manifold ContDiff
variable {S W H : Type*} [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace W]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H W] [IsManifold J ∞ W]
    [ChartedSpace (Euc 2) S] {f g : C(S,space J W)}

def InteriorSmooth (f : C(S,space J W)) : Prop :=
  letI := euclidean J W
  ContMDiff (𝓡 2) (𝓡 4) ∞ f

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ConnectedSpace W] [T2Space W] [SecondCountableTopology W] [SecondCountableTopology S]
  (A : Track f g) (v : S) {x : space J W} (accessPath : Path x.val (f v).val)
  (fi : Function.Injective f) (gi : Function.Injective g)
  (sf : InteriorSmooth J f) (sg : InteriorSmooth J g)

def continuousQInterior :
    ObstructionVector (surfaceImage ((inclusion J W).comp f) v accessPath) := by
  letI := euclidean J W
  letI := manifold J W
  exact continuousQInAmbient (inclusion J W) (openEmbedding J W).isEmbedding A fi gi sf sg J v accessPath

theorem continuousQInterior_eq (B : Track f g) (h : RelEnds A B) (gb : InteriorGeneric J B) :
    continuousQInterior J A v accessPath fi gi sf sg = qInterior J B v accessPath fi gi gb := by
  letI := euclidean J W
  letI := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  exact continuousQInAmbient_eq (inclusion J W) (openEmbedding J W).isEmbedding A fi gi sf sg J
    v accessPath B h gb

theorem continuousQInterior_relEnds (B : Track f g) (h : RelEnds A B) :
    continuousQInterior J A v accessPath fi gi sf sg = continuousQInterior J B v accessPath fi gi sf sg := by
  letI := euclidean J W
  letI := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  exact continuousQInAmbient_relEnds (inclusion J W) (openEmbedding J W).isEmbedding A fi gi sf sg J
    v accessPath B h

theorem continuousQInterior_zero_real (u : C(S × I,ℝ))
    (inj : Function.Injective fun z => (A.map z,u z)) :
    continuousQInterior J A v accessPath fi gi sf sg = 0 := by
  letI := euclidean J W
  letI := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  exact continuousQInAmbient_zero_real (inclusion J W) (openEmbedding J W).isEmbedding A fi gi sf sg J
    v accessPath u inj

/-- Lemma 2.7 for a track valued in the spatial interior with the
obstruction in the image-subgroup coordinates of the full ambient. -/
theorem continuousQInterior_zero_embedded (inj : Function.Injective A.map) :
    continuousQInterior J A v accessPath fi gi sf sg = 0 :=
  continuousQInterior_zero_real J A v accessPath fi gi sf sg (.const _ 0)
    (fun _ _ h => inj (congrArg Prod.fst h))

/-- Any continuous height lifting to ℝ suffices. In particular there is
no smoothness, smallness, or normalization condition at the upper end. -/
theorem continuousQInterior_zero_circle (u : C(S × I,AddCircle (1:ℝ)))
    (bottom : ∀ x, u (x,0) = 0) (inj : Function.Injective fun z => (A.map z,u z)) :
    continuousQInterior J A v accessPath fi gi sf sg = 0 := by
  obtain ⟨h,proj,_,_⟩ := exists_real_height_rel (u.comp .prodSwap) ∅ bottom (by simp)
  apply continuousQInterior_zero_real J A v accessPath fi gi sf sg (h.comp .prodSwap)
  intro z w e
  exact inj (Prod.ext (congrArg (fun q : (space J W × I) × ℝ => q.1) e) ((proj (z.2,z.1)).symm.trans
    ((congrArg (fun r : ℝ => (r : AddCircle (1:ℝ))) (congrArg Prod.snd e)).trans (proj (w.2,w.1)))))

end SurfaceConcordance.Geometric
