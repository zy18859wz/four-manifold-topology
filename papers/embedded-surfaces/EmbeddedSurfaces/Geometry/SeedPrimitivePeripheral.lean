import EmbeddedSurfaces.Geometry.SeedPagePeripheral
import EmbeddedSurfaces.Geometry.SeedOddBoundaryRetraction

/-! A circle retraction on a geometric page boundary gives a primitive
element in its based peripheral subgroup for arbitrary access paths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking BoundaryCircles RimIncidence
variable {g : ℕ} {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
variable (e : perimeter g ≃ₜ κ × Clock) (j : κ)
local notation "D" => circleRegions e
local notation "P" => cover D
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
def pageCharacter (χ : C(Page g,Clock)) : Loops (Page g) (south g) →* Multiplicative ℤ :=
  (((AddCircle.windingNumberIso _).op.trans MulOpposite.opMulEquiv.symm).toMonoidHom).comp (onLoops χ _)

private theorem ontoId (f : C(Clock,Clock)) (h : f=ContinuousMap.id _) {p b}
    (a : Arrow b (f p)) : Surjective (mapBasedLoops f a) := by
  subst f
  exact (Based.equivalence (Homeomorph.refl Clock) a).surjective

/-- If the page character retracts the indicated oriented circle, the
corresponding based peripheral subgroup contains a class of value +1. -/
theorem primitive_of_section (χ : C(Page g,Clock)) (σ : C(Clock,perimeter g))
    (component : ∀ z, (e (σ z)).1=j) (normalization : ∀ z, χ (σ z).val=z) :
    ∃ d ∈ (peripheral D j).range, pageCharacter χ d=.ofAdd 1 := by
  let proj : C(seam g ((D).patch j),Page g) := ⟨fun x => x.val.val.1,by fun_prop⟩
  let T : C(Clock,↥(perimeter g ∩ (D).patch j)) :=
    ⟨fun z => ⟨(σ z).val,(σ z).property,circle_patch e _ (component z)⟩,
      (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩
  let mid : Middle := ⟨1/2,by constructor <;> norm_num⟩
  let s : C(Clock,seam g ((D).patch j)) :=
    ((seamEquiv g ((D).patch j)).symm : C(_, _)).comp (T.prodMk (ContinuousMap.const Clock mid))
  let a : Arrow ((P).overlapBasepoint () j) (s 0) := .mk (PathConnectedSpace.somePath _ _)
  let b := (Path.Homotopic.Quotient.mk (rootPath D j)).map χ
  let t : Arrow (χ (south g)) (((χ.comp proj).comp s) 0) := b ▷ a.map (χ.comp proj)
  have eqn : (χ.comp proj).comp s=ContinuousMap.id Clock := ContinuousMap.ext normalization
  let W : Loops Clock (χ (south g)) ≃* Multiplicative ℤ :=
    (AddCircle.windingNumberIso _).op.trans MulOpposite.opMulEquiv.symm
  obtain ⟨w,hw⟩ := ontoId _ eqn t (W.symm (.ofAdd 1))
  let x := mapBasedLoops s a w
  refine ⟨peripheral D j x,⟨x,rfl⟩,?_⟩
  change W (onLoops χ _ (mapBasedLoops proj (.mk (rootPath D j)) (mapBasedLoops s a w)))=_
  rw [←Based.based_refl,Based.compose,Path.Homotopic.Quotient.refl_trans,Based.compose]
  exact (congrArg W hw).trans (W.apply_symm_apply _)

private theorem south_coordinate (g : ℕ) (hg : 0<g) :
    equivalence g hg (southPoint g)=(0,0) := by
  have h := VerticalAnnuli.first_fiber g hg 0
  let v := (equivalence g hg).symm (0,0)
  have et : (actual g).symm (v.val,0)=(actual g).symm (south g,0) := Subtype.ext h
  have he : v=southPoint g := Subtype.ext (congrArg Prod.fst ((actual g).symm.injective et))
  exact (equivalence g hg).apply_eq_iff_eq_symm_apply.mpr he.symm

/-- The second circle contributes a primitive integral class to the based
page group in every odd index. All geometry and rebasing are explicit. -/
theorem odd_primitive (r : ℕ) :
    ∃ d ∈ (peripheral (oddRegions r) true).range,
      pageCharacter (OddBoundaryRetraction.detect r) d=.ofAdd 1 := by
  let G := 2*r+1
  let E := equivalence G (by dsimp [G];omega)
  let j := VerticalAnnuli.second r
  let s : C(Clock,perimeter G) := (E.symm : C(_, _)).comp ((ContinuousMap.const _ j).prodMk (.id _))
  apply primitive_of_section (oddCoordinates r) true _ s
  · intro z
    have sou := south_coordinate G (by dsimp [G];omega)
    have S : E (s z)=(j,z) := E.apply_symm_apply _
    change E (southPoint G)=(0,0) at sou
    let q : CircuitIndex.Color G ≃ Bool := (finCongr (by dsimp [G]; omega)).trans finTwoEquiv
    change Equiv.swap (q (E (southPoint G)).1) false (q (E (s z)).1)=true
    rw [sou,S]
    have hz : q 0=false := rfl
    have ho : q j=true := rfl
    rw [hz,ho,Equiv.swap_self]; rfl
  · exact OddBoundaryRetraction.on_component r

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.primitive_of_section

#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_primitive
