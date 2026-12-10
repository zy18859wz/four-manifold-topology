import EmbeddedSurfaces.Surface.FillAnnularChain
import EmbeddedSurfaces.Surface.FillNonseparating
import EmbeddedSurfaces.Surface.FillEssential
import EmbeddedSurfaces.Geometry.SeedAnnulusCoreImmersion
import EmbeddedSurfaces.Geometry.SeedDiskSurgery

/-! Transport the geometric filling chain through a diffeomorphism, retaining
the first chosen chart, its signed parametrization and the plane complement. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace EmbeddedSurfaces.Geometry.Seed.FillTransport
open FillChain RimIncidence
structure Band (g : ℕ) where
  chart : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞
  onto : chart.target=univ
namespace Band
variable {g : ℕ} (M : Band g)
def core : C(Circle,surface g) := ⟨fun z => M.chart.symm (z,0), (continuousOn_univ.mp
  (M.onto ▸ M.chart.contMDiffOn_invFun.continuousOn)).comp (continuous_id.prodMk continuous_const)⟩

theorem smoothEmbedding : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (M.core) := by
  refine ⟨⟨ℝ,inferInstance,inferInstance,?_⟩,(M.chart.symm.toOpenPartialHomeomorph.isOpenEmbedding M.onto).isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))⟩
  intro z
  let a:=chartAt (Euclid 1) z
  let b:=a.prod (OpenPartialHomeomorph.refl ℝ)
  let J : (Euclid 1 × ℝ) ≃L[ℝ] Euclid 2 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  let B:=M.chart.toOpenPartialHomeomorph
  let t:=(B.trans b).trans J.toHomeomorph.toOpenPartialHomeomorph
  have tr (w : Circle) : B (M.core w)=(w,(0:ℝ)) := M.chart.right_inv (M.onto ▸ mem_univ _)
  have trm (w : Circle) : M.core w∈B.source := M.chart.map_target (M.onto ▸ mem_univ _)
  have ss (w : Circle) (hw : w∈a.source) : M.core w∈t.source := by
    refine ⟨⟨trm w,?_⟩,mem_univ _⟩; change B (M.core w)∈b.source; rw [tr]
    exact ⟨hw,mem_univ _⟩
  apply IsImmersionAtOfComplement.mk_of_charts J a t (mem_chart_source ..) (ss _ (mem_chart_source ..))
    (IsManifold.chart_mem_maximalAtlas _)
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have h : ContMDiffOn Rim.annulusModel 𝓘(ℝ,Euclid 1 × ℝ) ∞ b b.source := by
        exact ((contMDiffOn_chart (I:=𝓡 1) (x:=z)).comp contMDiffOn_fst (fun (x : Circle × ℝ) (hx : x∈b.source) => hx.1)).prodMk_space contMDiffOn_snd
      exact J.contDiff.contMDiff.comp_contMDiffOn ((h.comp
        (M.chart.contMDiffOn_toFun.mono inter_subset_left) inter_subset_right).mono inter_subset_left)
    · have h : ContMDiffOn 𝓘(ℝ,Euclid 1 × ℝ) Rim.annulusModel ∞ b.symm b.target := by
        exact ((contMDiffOn_chart_symm (I:=𝓡 1) (x:=z)).comp contDiff_fst.contMDiff.contMDiffOn (fun (x : Euclid 1 × ℝ) (hx : x∈b.target) => hx.1)).prodMk contDiff_snd.contMDiff.contMDiffOn
      exact ((M.chart.contMDiffOn_invFun.comp (h.mono inter_subset_left) inter_subset_right).comp
        J.symm.contDiff.contMDiff.contMDiffOn inter_subset_right)
  · exact fun w h => ss w h
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have h : u∈a.target := hu.1
    change J (b (B (M.core (a.symm u))))=J (u,0)
    rw [tr]
    exact congrArg J (Prod.ext (a.right_inv h) rfl)

end Band
abbrev Diff (g : ℕ) := Diffeomorph (𝓡 2) (𝓡 2) (surface g) (surface g) ∞

/-- The classical surface-transitivity input concerns arbitrary smooth
nonseparating circle images, with no filling graph, knot data or group marking. -/
def Transitive (g : ℕ) : Prop :=
  ∀ (f h : C(Circle,surface g)), IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f →
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ h → IsPathConnected (range f)ᶜ → IsPathConnected (range h)ᶜ →
    ∃ e : Diff g, e '' range f=range h

variable {g : ℕ}
def move (e : Diff g) (M : Band g) : Band g where
  chart := e.symm.toPartialDiffeomorph.trans M.chart
  onto := by
    change M.chart.target ∩ M.chart.symm ⁻¹' (univ : Set (surface g))=univ
    simp [M.onto]

theorem move_image (e : Diff g) (M : Band g) : range (move e M).core=e '' range M.core :=
  range_comp' e M.core

theorem connected (k : Fin (2*g)) : IsPathConnected (range (curve k))ᶜ := by
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 2) (surface g)
  exact ((FillChain.embedded k).isClosed_range.isOpen_compl.isConnected_iff_isPathConnected).mp (nonseparating k)

private theorem model_band (k : Fin (2*g)) : ∃ B : Band g, range B.core=range (curve k) := by
  obtain ⟨B,f,_,_,r⟩:=smooth_annulus k univ isOpen_univ (subset_univ _)
  exact ⟨⟨B,f⟩,r⟩

def first (hg : 0<g) : Fin (2*g) := ⟨0,by omega⟩

/-- Obtain the single required common diffeomorphism from transitivity. -/
theorem place (hg : 0<g) (tr : Transitive g) (head : Band g) (conn : IsPathConnected (range head.core)ᶜ) :
    ∃ e : Diff g, e '' range (curve (first hg))=range head.core := by
  obtain ⟨B,r⟩:=model_band (first hg)
  obtain ⟨e,he⟩:=tr B.core head.core B.smoothEmbedding head.smoothEmbedding (r ▸ connected _) conn
  exact ⟨e,r ▸ he⟩

theorem curve_injective (k : Fin (2*g)) (z : Circle) : Injective (onLoops (curve k) z) := by
  obtain ⟨f,h⟩ : ∃ f : C(surface g,Circle), (f.comp (curve k)).Homotopic (ContinuousMap.id Circle) := by
    unfold curve
    split
    · refine ⟨Cycles.horizontal (⟨k.val/2,by have:=k.isLt;omega⟩ : Fin g),?_⟩
      have he (i : Fin g) : (Cycles.horizontal i).comp (Cycles.holeCycle i)=ContinuousMap.id Circle :=
        ContinuousMap.ext (Cycles.horizontal_hole_self i)
      rw [he]
    · exact ⟨SeamTest.phase (⟨k.val/2,by have:=k.isLt;omega⟩ : Fin g),⟨SeamTest.gap_homotopy _⟩⟩
  let e : HomotopyEquiv Circle Circle := ⟨f.comp (curve k),ContinuousMap.id _,by simpa using h,by simpa using h⟩
  intro u v eqn
  apply (loopEquiv e z).injective
  change onLoops (f.comp (curve k)) z u=onLoops (f.comp (curve k)) z v
  rw [onLoops_comp,onLoops_comp,eqn]

private theorem reparam {X : Type} [TopologicalSpace X] {f h : C(Circle,X)}
    (fi : IsEmbedding f) (hi : IsEmbedding h) (same : range f=range h)
    (faith : ∀ z,Injective (onLoops h z)) (z : Circle) : Injective (onLoops f z) := by
  let e := (fi.toHomeomorph.trans (Homeomorph.setCongr same)).trans hi.toHomeomorph.symm
  have eqn : h.comp (e : C(Circle,Circle))=f := by
    ext v
    exact congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr same) (fi.toHomeomorph v)))
  rw [←eqn]
  intro x y he
  rw [onLoops_comp,onLoops_comp] at he
  exact (loopEquiv e.toHomotopyEquiv z).injective (faith (e z) he)

structure Family (hg : 0<g) (head : Band g) where
  band : Fin (2*g) → Band g
  first_chart : band (first hg)=head
  placement : Diff g
  images : ∀ k,range (band k).core=placement '' range (curve k)
  faithful : ∀ k,Injective (onLoops (band k).core 1)
  nonseparating : ∀ k,IsPathConnected (range (band k).core)ᶜ
  adjacent : ∀ k l : Fin (2*g),l.val=k.val+1 → ∃ p,range (band k).core ∩ range (band l).core={p}
  separated : ∀ k l : Fin (2*g),k.val+1<l.val → Disjoint (range (band k).core) (range (band l).core)
  face : ↥((⋃ k,range (band k).core)ᶜ : Set (surface g)) ≃ₜ Plane

/-- Move every chain chart, choosing the prescribed smooth parametrization
at its first position. The support, incidence and complementary face refer
to the images of these same smooth cores. -/
def moved (hg : 0<g) (head : Band g) (e : Diff g)
    (matchImage : e '' range (curve (first hg))=range head.core) : Family hg head := by
  choose B hB using fun k : Fin (2*g) => model_band k
  let A (k : Fin (2*g)) := if k=first hg then head else move e (B k)
  have sets (k : Fin (2*g)) : range (A k).core=e '' range (curve k) := by
    by_cases hk : k=first hg
    · subst k; simpa [A] using matchImage.symm
    · simp [A,hk,move_image,hB]
  let D := e.toHomeomorph
  have total : D '' complement g=(⋃ k,range (A k).core)ᶜ := by
    rw [complement,D.image_compl,image_iUnion]
    simp_rw [sets]
    rfl
  refine ⟨A,by simp [A],e,sets,?_,?_,?_,?_,
    ((Homeomorph.setCongr total).symm.trans (D.image (complement g)).symm).trans (complementPlane hg)⟩
  · intro k
    let v : C(Circle,surface g) := (D : C(_,_)).comp (curve k)
    apply reparam (h:=v) (A k).smoothEmbedding.isEmbedding (D.isEmbedding.comp (FillChain.embedded k).isEmbedding)
      ((sets k).trans (range_comp e (curve k)).symm)
    intro z x y eqn
    change onLoops v z x=onLoops v z y at eqn
    rw [show v=(D : C(_,_)).comp (curve k) from rfl,onLoops_comp,onLoops_comp] at eqn
    exact curve_injective k z ((loopEquiv D.toHomotopyEquiv _).injective eqn)
  · intro k; rw [sets]
    change IsPathConnected (D '' range (curve k))ᶜ
    rw [←D.image_compl]
    exact (connected k).image D.continuous
  · intro k l next
    obtain ⟨p,eqn⟩ := consecutive_intersection next
    refine ⟨e p,?_⟩
    rw [sets,sets,←image_inter (f:=(e : surface g → surface g)) e.injective,eqn,image_singleton]
  · intro k l gap
    rw [sets,sets,disjoint_iff_inter_eq_empty,←image_inter (f:=(e : surface g → surface g)) e.injective,
      disjoint_iff_inter_eq_empty.mp (FillChain.separated gap),image_empty]

theorem of_transitive (hg : 0<g) (tr : Transitive g) (head : Band g) (conn : IsPathConnected (range head.core)ᶜ) :
    Nonempty (Family hg head) := (place hg tr head conn).elim fun e h => ⟨moved hg head e h⟩

end EmbeddedSurfaces.Geometry.Seed.FillTransport
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.moved
#print axioms EmbeddedSurfaces.Geometry.Seed.FillTransport.of_transitive
