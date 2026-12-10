import EmbeddedSurfaces.Geometry.SeedSmoothLevelMarked
import EmbeddedSurfaces.Geometry.RimLocal

/-! Turn a simple smooth traversal of a component of the compact regular
curve into a full intrinsic annulus. Different components have disjoint
annuli. The height sign may be chosen independently of the circle traversal. -/
noncomputable section
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel
private abbrev RI := 𝓘(ℝ,ℝ)
private abbrev RM := RI.prod RI

theorem compression_strictMono {r : ℝ} (hr : 0<r) : StrictMono (OpenPartialHomeomorph.univBall (0:ℝ) r) := by
  let β := OpenPartialHomeomorph.univBall (0:ℝ) r
  have bs : β.source=univ := OpenPartialHomeomorph.univBall_source _ _
  have either := (OpenPartialHomeomorph.continuous_univBall (0:ℝ) r).strictMono_of_inj (β.isOpenEmbedding bs).injective
  refine either.resolve_right fun anti => ?_
  have neg := anti (show (0:ℝ)<1 by norm_num)
  rw [OpenPartialHomeomorph.univBall_apply_zero] at neg
  have pos : 0<β 1 := by
    change 0<OpenPartialHomeomorph.univBall (0:ℝ) r 1
    rw [OpenPartialHomeomorph.univBall,dite_eq_left hr]
    change 0<r*((Real.sqrt (1+‖(1:ℝ)‖^2))⁻¹*1)+0
    positivity
  exact (not_lt_of_ge pos.le) neg

private def axis (rev : Bool) : ℝ ≃ₘ⟮RI,RI⟯ ℝ := by
  cases rev
  · exact Diffeomorph.refl RI ℝ ∞
  · exact {
      toFun := fun t => -t
      invFun := fun t => -t
      left_inv := neg_neg
      right_inv := neg_neg
      contMDiff_toFun := contMDiff_id.neg
      contMDiff_invFun := contMDiff_id.neg }

variable {g : ℕ} {D : Data g} (c : Circle→D.Curve) (loc : IsLocalDiffeomorph (𝓡 1) RI ∞ c) (inj : Injective c)

include loc in
/-- The connected component is the actual compact open image of the circle. -/
theorem range_component (θ : Circle) : range c=connectedComponent (c θ) := by
  have opcl : IsClopen (range c) := ⟨(isCompact_range loc.contMDiff.continuous).isClosed,loc.isOpen_range⟩
  exact ((isConnected_range loc.contMDiff.continuous).subset_connectedComponent (mem_range_self _)).antisymm
    (opcl.connectedComponent_subset (mem_range_self _))

private def componentChart : PartialDiffeomorph (𝓡 1) RI Circle D.Curve ∞ := by
  let h := loc.isLocalHomeomorph.isOpenEmbedding_of_injective inj
  let e := h.toOpenPartialHomeomorph c
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := loc.contMDiff.contMDiffOn
    contMDiffOn_invFun := by
      intro y hy
      let x:=e.symm y
      have val : c x=y := e.right_inv hy
      have atx := loc x
      have near : e.symm =ᶠ[𝓝 y] atx.localInverse := by
        filter_upwards [e.open_target.mem_nhds hy,val ▸ atx.localInverse_open_source.mem_nhds atx.localInverse_mem_source] with z hz hz'
        exact inj ((e.right_inv hz).trans (atx.localInverse_right_inv hz').symm)
      have inv : ContMDiffAt RI (𝓡 1) ∞ atx.localInverse y := val ▸ atx.contMDiffAt_localInverse
      exact (inv.congr_of_eventuallyEq near).contMDiffWithinAt }

private def productTraversal (rev : Bool) : PartialDiffeomorph Rim.annulusModel RM Rim.Annulus (D.Curve × ℝ) ∞ := by
  let e := componentChart c loc inj
  let d := (axis rev).toHomeomorph.toOpenPartialHomeomorph
  let b := e.toOpenPartialHomeomorph.prod d
  have src : MapsTo Prod.fst b.source e.source := fun _ h => h.1
  have tgt : MapsTo Prod.fst b.target e.target := fun _ h => h.1
  exact {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := (e.contMDiffOn.comp contMDiff_fst.contMDiffOn src).prodMk
      ((axis rev).contMDiff.comp contMDiff_snd).contMDiffOn
    contMDiffOn_invFun := (e.symm.contMDiffOn.comp contMDiff_fst.contMDiffOn tgt).prodMk
      ((axis rev).symm.contMDiff.comp contMDiff_snd).contMDiffOn }

variable (A : PartialDiffeomorph RM (𝓡 2) (D.Curve × ℝ) (surface g) ∞)
/-- Smooth intrinsic annulus in the orientation used by the rim-surgery
coordinates. Setting rev to true makes the transverse height decrease. -/
def annulus_of_traversal (rev : Bool) : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞ :=
  ((productTraversal c loc inj rev).trans A).symm

theorem annulus_value (rev : Bool) (θ : Circle) (t : ℝ) :
    (annulus_of_traversal c loc inj A rev).symm (θ,t)=A (c θ,if rev then -t else t) := by cases rev <;> rfl

theorem annulus_onto (full : A.source=univ) (rev : Bool) : (annulus_of_traversal c loc inj A rev).target=univ := by
  apply eq_univ_of_forall
  intro q
  exact ⟨⟨mem_univ _,mem_univ _⟩,full ▸ mem_univ _⟩

theorem annulus_source (rev : Bool) (x : surface g) :
    x∈(annulus_of_traversal c loc inj A rev).source ↔ x∈A.target ∧ (A.symm x).1∈range c := by
  change (_ ∧ _ ∈ _ ×ˢ (univ : Set ℝ)) ↔ _
  have eqn : (componentChart c loc inj).target=range c := (loc.isLocalHomeomorph.isOpenEmbedding_of_injective inj).toOpenPartialHomeomorph_target c
  constructor
  · intro h
    exact ⟨h.1,eqn ▸ h.2.1⟩
  · rintro ⟨h,m⟩
    exact ⟨h,eqn.symm ▸ m,mem_univ _⟩

theorem annuli_disjoint (rev : Bool) (d : Circle→D.Curve) (ld : IsLocalDiffeomorph (𝓡 1) RI ∞ d)
    (di : Injective d) (rev' : Bool) (dif : Disjoint (range c) (range d)) :
    Disjoint (annulus_of_traversal c loc inj A rev).source (annulus_of_traversal d ld di A rev').source := by
  apply Set.disjoint_left.mpr
  intro x hc hd
  exact Set.disjoint_left.mp dif ((annulus_source c loc inj A rev x).mp hc).2
    ((annulus_source d ld di A rev' x).mp hd).2

theorem descends {r : ℝ} (hr : 0<r) (level : ∀p t, D.f (A (p,t)).val=OpenPartialHomeomorph.univBall (0:ℝ) r t)
    (θ : Circle) : StrictAnti (fun t => D.f ((annulus_of_traversal c loc inj A true).symm (θ,t)).val) := by
  intro u v huv
  simp only [annulus_value,ite_true,level]
  exact compression_strictMono hr (neg_lt_neg huv)

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.range_component
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.annulus_value
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.annulus_onto
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.annuli_disjoint
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.descends
