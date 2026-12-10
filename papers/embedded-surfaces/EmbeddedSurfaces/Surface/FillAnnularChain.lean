import EmbeddedSurfaces.Surface.FillAxes

/-! The actual filling chain consists of central circles of full smooth
annular charts, with independently prescribable open neighborhoods. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace Axes

/-- Dimension-one antipodal coincidence, by the intermediate value theorem. -/
theorem antipodal (f : C(Circle,ℝ)) : ∃ x, f x=f (-x) := by
  have h : Continuous (fun x : Circle => f (-x)) := f.continuous.comp continuous_neg
  rcases le_total (f 1) (f (-1)) with a|a
  · exact intermediate_value_univ₂ f.continuous h (a:=1) (b:= -1) a (by simpa using a)
  · exact intermediate_value_univ₂ f.continuous h (a:= -1) (b:=1) (by simpa using a) a

theorem onto_circle (f : C(Circle,Circle)) (inj : Injective f) : Surjective f := by
  intro p
  by_contra miss
  let r : C(Circle,Circle) := ⟨fun z => (f z/p)*(-1),(f.continuous.div_const p).mul continuous_const⟩
  have ht (z : Circle) : r z≠ -1 := by
    intro e
    have ee : f z/p=1 := mul_right_cancel (show f z/p*(-1)=1*(-1) by simpa [r] using e)
    exact miss ⟨z,div_eq_one.mp ee⟩
  have admissible (z : Circle) : (r z:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    by_contra! s
    apply ht z; apply Subtype.ext; apply Complex.ext
    · have sq:=Cycles.vector_sq (r z)
      change (r z:ℂ).re^2+(r z:ℂ).im^2=1 at sq
      rw [s.2] at sq
      change (r z:ℂ).re= -1
      nlinarith [sq_nonneg ((r z:ℂ).re+1)]
    · exact s.2
  let a : C(Circle,ℝ) := ⟨fun z => Complex.arg (r z:ℂ),continuous_iff_continuousAt.mpr fun z =>
    ((Complex.continuousAt_arg (admissible z)).comp continuousAt_subtype_val).comp r.continuous.continuousAt⟩
  obtain ⟨z,eqn⟩:=antipodal a
  have re : r z=r (-z) := by simpa [a] using congrArg Circle.exp eqn
  have e : (f z/p)*(-1)=(f (-z)/p)*(-1) := re
  have eqz := inj (div_left_inj.mp (mul_right_cancel e))
  exact Circle.neg_ne_self z eqz.symm

/-- An embedded circle contained in a joint regular level equals its entire
component. Smooth traversal of that component supplies the annular chart. -/
theorem annulus_of_image {g : ℕ} (D : SmoothLevel.Data g) (c : C(Circle,surface g))
    (inj : Injective c) (zero : ∀ z, D.f (c z).val=0) (U : Set (surface g))
    (openU : IsOpen U) (inside : range c⊆U) :
    ∃ B : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞,
      B.target=univ ∧ B.source⊆U ∧ B.symm (1,0)=c 1 ∧
      range (fun z : Circle => B.symm (z,0))=range c ∧ ∀ z : Circle, StrictAnti (fun t => D.f (B.symm (z,t)).val) := by
  let a : C(Circle,D.Curve) := ⟨fun z => ⟨(c z).val,Prod.ext (c z).property (zero z)⟩,
    (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  have small : range a⊆connectedComponent (a 1) := (isConnected_range a.continuous).subset_connectedComponent (mem_range_self _)
  obtain ⟨v,_,vi,vl,vr⟩:=SmoothLevel.Orbit.traversal D (a 1)
  let trace := (vl.contMDiff.continuous.isClosedEmbedding vi).isEmbedding.toHomeomorph
  let lift : C(Circle,range v) := ⟨fun z => ⟨a z,vr ▸ small (mem_range_self z)⟩,a.continuous.subtype_mk _⟩
  let m := (trace.symm:C(range v,Circle)).comp lift
  have mi : Injective m := by
    intro z w h
    have he : lift z=lift w := trace.symm.injective h
    exact inj (Subtype.ext (congrArg (fun k : range v => k.val.val) he))
  have all : range a=connectedComponent (a 1) := by
    apply small.antisymm
    rintro q h
    let vq : range v := ⟨q,vr ▸ h⟩
    obtain ⟨z,zh⟩:=onto_circle m mi (trace.symm vq)
    exact ⟨z,congrArg Subtype.val (trace.symm.injective zh)⟩
  have projection : SmoothLevel.toSurface D '' connectedComponent (a 1)=range c := by rw [←all,←range_comp]; rfl
  obtain ⟨B,t,s,b,r,d⟩:=SmoothLevel.component_annulus D (a 1) U openU (projection ▸ inside)
  exact ⟨B,t,s,b,r.trans projection,d⟩

end Axes

variable {g : ℕ}

/-- The chart core realizes the very same unoriented subset as the selected
chain curve. The surface chart is smooth in both directions. -/
theorem smooth_annulus (k : Fin (2*g)) (U : Set (surface g)) (openU : IsOpen U)
    (inside : range (curve k)⊆U) :
    ∃ B : PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞,
      B.target=univ ∧ B.source⊆U ∧ B.symm (1,0)=curve k 1 ∧
      range (fun z : Circle => B.symm (z,0))=range (curve k) := by
  let D:=if k.val%2=0 then Axes.zLevel g else Axes.yLevel g
  have zero (θ) : D.f (curve k θ).val=0 := by
    unfold D curve
    split <;> rfl
  obtain ⟨B,t,s,b,r,_⟩:=Axes.annulus_of_image D _ (embedded k).injective zero U openU inside
  exact ⟨B,t,s,b,r⟩

/-- A smooth annular representative for every entry of the ordered system,
simultaneously, inside its assigned neighborhood. -/
theorem smooth_annuli (g : ℕ) (U : Fin (2*g) → Set (surface g))
    (op : ∀ k, IsOpen (U k)) (inside : ∀ k, range (curve k)⊆U k) :
    ∃ B : Fin (2*g) → PartialDiffeomorph (𝓡 2) Rim.annulusModel (surface g) Rim.Annulus ∞,
      ∀ k, (B k).target=univ ∧ (B k).source⊆U k ∧ (B k).symm (1,0)=curve k 1 ∧
        range (fun z : Circle => (B k).symm (z,0))=range (curve k) := by
  choose B ht hs hb hr using fun k => smooth_annulus k (U k) (op k) (inside k)
  exact ⟨B,fun k => ⟨ht k,hs k,hb k,hr k⟩⟩
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Axes.annulus_of_image
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.smooth_annuli
