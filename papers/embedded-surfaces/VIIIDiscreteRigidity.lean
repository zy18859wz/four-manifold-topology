import VIIIInfiniteVolumeHomology

/-! The discrete faithful form of Mostow–Prasad rigidity (Oh, Theorem
5.1) only requires one lattice. Hence a lattice cannot be discretely and
faithfully represented with infinite covolume. -/
noncomputable section
open Function Set MeasureTheory OAI.AlgebraicTopology.VanKampen
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

/-- Any discrete faithful upper-half-space representation of a lattice is
conjugate to its original action, allowing orientation reversal. The
second representation has **no** finite-volume premise. -/
def DiscreteRigidity : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (A : Lattice G) (B : DiscreteAction H) (e : G ≃* H),
    ∃ u : Upper ≃ₜ Upper, (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧
      MeasurePreserving u hyperbolicVolume hyperbolicVolume ∧
      ∀ g p,u (A.rho g p)=B.rho (e g) (u p)

def Lattice.discrete {G : Type} [Group G] (A : Lattice G) : DiscreteAction G :=
  ⟨A.rho,A.countable,A.torsionFree,A.isometry,A.oriented,A.preserves,A.free,A.proper,A.hasDomain⟩

theorem DiscreteRigidity.mostow (h : DiscreteRigidity) : Mostow :=
  fun G H _ _ A B e=>h G H A B.discrete e

theorem DiscreteRigidity.covolume {G H : Type} [Group G] [Group H] (h : DiscreteRigidity)
    (A : Lattice G) (B : DiscreteAction H) (e : G≃*H) : coVolume A.rho=coVolume B.rho := by
  obtain ⟨u,_,hm,equivariance⟩:=h G H A B e
  letI:=action A.rho
  letI:=action B.rho
  letI:=A.countable
  letI:=B.countable
  letI : MeasurableConstSMul G Upper := ⟨fun g=>(A.rho g).continuous.measurable⟩
  letI : MeasurableConstSMul H Upper := ⟨fun g=>(B.rho g).continuous.measurable⟩
  letI : SMulInvariantMeasure G Upper hyperbolicVolume :=
    ⟨fun g _ h=>(A.preserves g).measure_preimage h.nullMeasurableSet⟩
  letI : SMulInvariantMeasure H Upper hyperbolicVolume :=
    ⟨fun g _ h=>(B.preserves g).measure_preimage h.nullMeasurableSet⟩
  obtain ⟨s,hs⟩:=B.hasDomain.ExistsIsFundamentalDomain
  have pulled : IsFundamentalDomain G (u ⁻¹' s) hyperbolicVolume := hs.preimage_of_equiv
    hm.quasiMeasurePreserving e.symm.bijective (fun g p=>by
      change u (A.rho (e.symm g) p)=B.rho g (u p)
      simpa using equivariance (e.symm g) p)
  exact (pulled.covolume_eq_volume _).trans ((hm.measure_preimage hs.nullMeasurableSet).trans (hs.covolume_eq_volume _).symm)

theorem DiscreteRigidity.image_index {G F : Type} [Group G] [Group F] (h : DiscreteRigidity)
    (A : Lattice G) (B : Lattice F) (f : G→*F) (inj : Injective f) : f.range.FiniteIndex := by
  by_contra inf
  have vol:=h.covolume A (B.subaction f.range) (MonoidHom.ofInjective inj)
  exact A.finite (vol.trans (B.infinite_volume f.range inf))

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
theorem DiscreteRigidity.knot_index (h : DiscreteRigidity) (A B : Covered o₁ o₃)
    (a : Hyperbolic A.knot) (b : Hyperbolic B.knot) (f : A.group→*B.group)
    (inj : Injective f) : f.range.FiniteIndex := by
  let u:=a.some.based A.base
  let v:=b.some.based B.base
  let φ:=v.toMonoidHom.comp (f.comp u.symm.toMonoidHom)
  have fin:=h.image_index a.some.lattice b.some.lattice φ (v.injective.comp (inj.comp u.symm.injective))
  have ran : φ.range=f.range.map v.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨u.symm y,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨u y,by simp [φ]⟩
  apply Subgroup.finiteIndex_iff.mpr
  have ne:=fin.index_ne_zero
  rw [ran] at ne
  exact (f.range.index_map_equiv v) ▸ ne

theorem DiscreteRigidity.excludes (h : DiscreteRigidity) (A B : Covered o₁ o₃)
    (a : Hyperbolic A.knot) (b : Hyperbolic B.knot) (larger : knotVolume A.knot<knotVolume B.knot) :
    ¬∃ f : A.group→*B.group,Injective f := by
  rintro ⟨f,inj⟩
  letI:=h.knot_index A B a b f inj
  have idx : (1:ℝ)≤f.range.index := by exact_mod_cast f.range.index_pos
  have bound:=le_mul_of_one_le_left (positive b).le idx
  exact larger.not_ge ((finite_cover h.mostow A B a b f inj inferInstance).symm ▸ bound)

theorem DiscreteRigidity.ordinary_volume (h : DiscreteRigidity) (A B : Covered o₁ o₃)
    (a : Hyperbolic A.knot) (b : Hyperbolic B.knot) (iso : Nonempty (A.group≃*B.group)) :
    knotVolume A.knot=knotVolume B.knot := by
  obtain ⟨e⟩:=iso
  let f:=e.toMonoidHom
  have fin:=h.knot_index A B a b f e.injective
  have index : f.range.index=1 := by rw [MonoidHom.range_eq_top.mpr e.surjective,Subgroup.index_top]
  simpa [index] using finite_cover h.mostow A B a b f e.injective fin

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.DiscreteRigidity.mostow
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.DiscreteRigidity.covolume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.DiscreteRigidity.image_index
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.DiscreteRigidity.knot_index
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.DiscreteRigidity.excludes
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.DiscreteRigidity.ordinary_volume
