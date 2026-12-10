import AmbientBallInsertion
import EmbeddedSurfaces.Topology.Puncture
import EmbeddedSurfaces.Geometry.RimCodimension
import EmbeddedSurfaces.Geometry.RimKnot

/-! Puncturing the sphere exterior at the chosen normal-section point
preserves the based fundamental group by the actual inclusion. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup
open AmbientBallInsertion RimIncidence
/-- At a point having a four-dimensional coordinate chart, every
neighborhood contains an open ball with path-connected puncture. -/
private theorem chart_trace {Y : Type} [TopologicalSpace Y] (p : Y)
    (c : OpenPartialHomeomorph Y Puncture.Four) (cp : p∈c.source)
    (U : Set Y) (hU : IsOpen U) (pU : p∈U) :
    ∃ V, IsOpen V ∧ p∈V ∧ V⊆U ∧ IsConnected (V∩{p}ᶜ) := by
  let W := c.target∩c.symm ⁻¹' U
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hU
  have center : c p∈W := ⟨c.map_source cp,by change c.symm (c p)∈U; rwa [c.left_inv cp]⟩
  obtain ⟨r,hr,small⟩ := Metric.isOpen_iff.mp hW (c p) center
  let b := OpenPartialHomeomorph.univBall (c p) r
  have bs (z : Puncture.Four) : z∈b.source := by simp [b]
  have intoW (z : Puncture.Four) : b z ∈ W :=
    small (by simpa only [b,OpenPartialHomeomorph.univBall_target _ hr] using b.map_source (bs z))
  let j := b.trans c.symm
  have js : j.source=univ := eq_univ_iff_forall.mpr (fun z=>⟨bs z,(intoW z).1⟩)
  have zero : j 0=p := by
    change c.symm (b 0)=p
    rw [show b 0=c p from OpenPartialHomeomorph.univBall_apply_zero _ _,c.left_inv cp]
  have image : j '' ({0}ᶜ : Set Puncture.Four)= range j ∩ {p}ᶜ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,rfl⟩,fun e=>hz ((j.isOpenEmbedding js).injective (e.trans zero.symm))⟩
    · rintro ⟨⟨z,rfl⟩,hn⟩
      exact ⟨z,fun h=>hn ((congrArg j h).trans zero),rfl⟩
  haveI := Puncture.affine
  refine ⟨range j,(j.isOpenEmbedding js).isOpen_range,⟨0,zero⟩,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (intoW z).2
  · rw [←image]
    exact (isConnected_iff_connectedSpace.mpr inferInstance).image _ (j.isOpenEmbedding js).continuous.continuousOn

/-- No global manifold structure on the complement is required: path
connectedness, local path connectedness, and one puncture chart suffice. -/
theorem punctured_connected {Y : Type} [TopologicalSpace Y] [T1Space Y] [ConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (p : Y) (c : OpenPartialHomeomorph Y Puncture.Four)
    (cp : p∈c.source) : PathConnectedSpace ({p}ᶜ : Set Y) := by
  haveI : LocallyPathConnectedSpace ({p}ᶜ : Set Y) := isOpen_compl_singleton.locallyPathConnectedSpace
  haveI : ConnectedSpace ({p}ᶜ : Set Y) := isConnected_iff_connectedSpace.mp
    (connected_of_connected_traces {p}ᶜ (by
      intro x U openU hx
      by_cases e : x=p
      · exact e ▸ chart_trace p c cp U openU (e ▸ hx)
      · obtain ⟨V,⟨hv,xv,path⟩,sub⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
          ((openU.inter isOpen_compl_singleton).mem_nhds (show x∈U∩{p}ᶜ from ⟨hx,e⟩))
        refine ⟨V,hv,xv,sub.trans inter_subset_left,?_⟩
        change V⊆U∩{p}ᶜ at sub
        rw [inter_eq_self_of_subset_left (sub.trans inter_subset_right)]
        exact path.isConnected))
  exact PathConnectedSpace.of_locallyPathConnectedSpace

variable {S : ClosedOriented 2} {o : Orientation 4 (StandardSphere 4)}
variable (B : Embedded S (Sphere o)) (q : S.carrier)

private def ambientModel : Euclid 4 ≃L[ℝ] Puncture.Four := ContinuousLinearEquiv.ofFinrankEq
  (by simp [Puncture.Four,Puncture.Three,Euclid,Module.finrank_prod])
private theorem openExterior : IsOpen (range B.map)ᶜ :=
  (B.smoothEmbedding.isEmbedding.continuous.isClosedEmbedding B.smoothEmbedding.isEmbedding.injective).isClosed_range.isOpen_compl

def atPole : OpenPartialHomeomorph (OpenComplement B.map) Puncture.Four :=
  let W : TopologicalSpace.Opens (StandardSphere 4) := ⟨_,openExterior B⟩
  (Rim.puncture (-(pole B q)) ambientModel).subtypeRestr (s:=W) ⟨B.section q⟩

theorem contains : B.section q ∈ (atPole B q).source := by
  unfold atPole
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  change pole B q ∈ (Rim.puncture (-(pole B q)) ambientModel).source
  rw [Rim.puncture_source]
  exact ne_neg_of_mem_unit_sphere ℝ _

theorem connected : PathConnectedSpace ({B.section q}ᶜ : Set (OpenComplement B.map)) := by
  letI : PathConnectedSpace (OpenComplement B.map) := surfaceComplement_pathConnected B.surfaceIn
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 4) (Sphere o).carrier
  letI : LocallyPathConnectedSpace (OpenComplement B.map) := (openExterior B).locallyPathConnectedSpace
  exact punctured_connected (B.section q) (atPole B q) (contains B q)

/-- The inclusion of the punctured sphere exterior into its full complement
induces an isomorphism at every basepoint, with its given basepoint map. -/
theorem inclusion (z : ({B.section q}ᶜ : Set (OpenComplement B.map))) :
    Bijective (onLoops (into ({B.section q}ᶜ : Set (OpenComplement B.map))) z) := by
  letI := connected B q
  exact Puncture.inclusion_chart _ (atPole B q) (contains B q) z

variable (X : ClosedOriented 4) (x : X.carrier)

def ballComparison : ({B.section q}ᶜ : Set (OpenComplement B.map)) ≃ₜ
    {y : OpenComplement (insert B q X x).parametrization // y.val∈ball X x} :=
  let e : ({B.section q}ᶜ : Set (OpenComplement B.map)) = {y | y.val≠pole B q} := by
    ext y
    change (y≠B.section q) ↔ (y.val≠(B.section q).val)
    exact not_congr Subtype.ext_iff
  (Homeomorph.setCongr e).trans (exterior B q X x)

/-- At every finite basepoint, the full original sphere-complement group
is identified with the group inside the insertion ball. -/
def ballGroup (z : ({B.section q}ᶜ : Set (OpenComplement B.map))) :
    Loops (OpenComplement B.map) z.val ≃*
      Loops _ (ballComparison B q X x z) :=
  (MulEquiv.ofBijective _ (inclusion B q z)).symm.trans
    (loopEquiv (ballComparison B q X x).toHomotopyEquiv z)

theorem ballGroup_on (z : ({B.section q}ᶜ : Set (OpenComplement B.map))) (g : Loops _ z) :
    ballGroup B q X x z (onLoops (into ({B.section q}ᶜ : Set (OpenComplement B.map))) z g) =
      onLoops (ballComparison B q X x).toHomotopyEquiv.toFun z g := by
  let e := MulEquiv.ofBijective _ (inclusion B q z)
  change loopEquiv _ z (e.symm (e g)) = _
  rw [e.symm_apply_apply]; rfl

end EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup.punctured_connected
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup.connected
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup.inclusion
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup.ballGroup
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallGroup.ballGroup_on
