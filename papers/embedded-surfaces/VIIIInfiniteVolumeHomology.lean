import VIIIHyperbolicInfiniteVolume

/-! An independent ordinary infinite-volume hyperbolic 3-manifold statement
about singular first homology. No ambient lattice or image subgroup appears
in this geometric input. -/
noncomputable section
open Function Set Topology MeasureTheory TauCeti.HurewiczOne
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

/-- Discrete free oriented isometric action on H³, with no finiteness
assumption on the covolume. -/
structure DiscreteAction (G : Type) [Group G] where
  rho : G →* (Upper ≃ₜ Upper)
  countable : Countable G
  torsionFree : IsMulTorsionFree G
  isometry : ∀ g p q, coshDistance (rho g p) (rho g q)=coshDistance p q
  oriented : ∀ g,IsPositive (rho g)
  preserves : ∀ g,MeasurePreserving (rho g) hyperbolicVolume hyperbolicVolume
  free : ∀ g p,rho g p=p → g=1
  proper : ∀ C : Set Upper,IsCompact C → Set.Finite {g : G | ∃p∈C,rho g p∈C}
  hasDomain : domain rho

/-- Finitely generated nonabelian complete orientable hyperbolic
three-manifold groups at infinite volume force first Betti number at
least two. Both fundamental group and H₁ here are those of the quotient. -/
def InfiniteVolumeHomology : Prop :=
  ∀ (G : Type) [Group G] (A : DiscreteAction G), coVolume A.rho=⊤ →
    ∀ p : Orbit A.rho, Group.FG (FundamentalGroup (Orbit A.rho) p) →
      (∃ x y : FundamentalGroup (Orbit A.rho) p, ¬Commute x y) →
      2 ≤ Module.finrank ℤ (Homology 1 (Orbit A.rho))

def Lattice.subaction {G : Type} [Group G] (A : Lattice G) (H : Subgroup G) : DiscreteAction H where
  rho:=A.rho.comp H.subtype
  countable:=by letI:=A.countable; infer_instance
  torsionFree:=by letI:=A.torsionFree; infer_instance
  isometry:=fun h=>A.isometry h.val
  oriented:=fun h=>A.oriented h.val
  preserves:=fun h=>A.preserves h.val
  free:=fun h p w=>Subtype.ext (A.free h.val p w)
  proper:=fun C hc=>(A.proper C hc).preimage (f:=Subtype.val) Subtype.val_injective.injOn
  hasDomain:=by
    letI:=action A.rho
    letI:=A.countable
    letI : MeasurableConstSMul G Upper := ⟨fun g=>(A.rho g).continuous.measurable⟩
    letI : SMulInvariantMeasure G Upper hyperbolicVolume :=
      ⟨fun g _ h=>(A.preserves g).measure_preimage h.nullMeasurableSet⟩
    letI : HasFundamentalDomain G Upper hyperbolicVolume := A.hasDomain
    exact (LatticeMeasure.coset_sum H hyperbolicVolume).1

theorem rank_of_infinite_volume (ordinary : InfiniteVolumeHomology) (G : Type) [Group G] (A : Lattice G) :
    HyperbolicIndex.InfiniteIndexBetti G := by
  intro H fg ns inf
  let L:=A.subaction H
  let p:=project L.rho ⟨fun _=>1,one_pos⟩
  let e:=A.subgroupGroup H p
  letI:=fg
  have fgπ:=Group.fg_of_surjective (f:=e.symm.toMonoidHom) e.symm.surjective
  have nonab : ∃ x y : FundamentalGroup (Orbit L.rho) p, ¬Commute x y := by
    by_contra! all
    apply ns
    exact Group.isSolvable_of_comm fun x y=>by simpa using ((all (e.symm x) (e.symm y)).map e).eq
  have bound:=ordinary H L (A.infinite_volume H inf) p fgπ nonab
  letI:=upper_contractible
  letI : PathConnectedSpace (Orbit L.rho) := inferInstanceAs (PathConnectedSpace (Quotient _))
  let hur:=hurewiczHomologyAddEquiv (X:=TopCat.of (Orbit L.rho)) p
  have eqn : HyperbolicIndex.firstBetti H = Module.finrank ℤ (Homology 1 (Orbit L.rho)) :=
    (e.symm.abelianizationCongr.toAdditive.trans hur).toIntLinearEquiv.finrank_eq
  exact eqn ▸ bound

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.subaction
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.rank_of_infinite_volume
