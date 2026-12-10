import IXSilverSupply

/-! A hyperbolic structure for the Silver–Whitten witness can be given by
an ordinary lattice quotient, without identifying the abstract deck group
with any previously specified knot group. -/
noncomputable section
open Function Set MeasureTheory OAI.AlgebraicTopology.VanKampen
open scoped ENNReal
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
open Kleinian SeifertGeometry

variable {G H : Type} [Group G] [Group H]

private theorem reindex_measure (A : Kleinian.Lattice G) (e : H ≃* G) :
    domain (A.rho.comp e.toMonoidHom) ∧ coVolume (A.rho.comp e.toMonoidHom) = coVolume A.rho := by
  let r := A.rho.comp e.toMonoidHom
  letI := Kleinian.action A.rho
  letI := Kleinian.action r
  let := A.countable
  let : Countable H := e.injective.countable
  letI : MeasurableConstSMul G Upper := ⟨fun g => (A.rho g).continuous.measurable⟩
  letI : MeasurableConstSMul H Upper := ⟨fun h => (r h).continuous.measurable⟩
  letI : SMulInvariantMeasure G Upper hyperbolicVolume :=
    ⟨fun g _ s => (A.preserves g).measure_preimage s.nullMeasurableSet⟩
  letI : SMulInvariantMeasure H Upper hyperbolicVolume :=
    ⟨fun h _ s => (A.preserves (e h)).measure_preimage s.nullMeasurableSet⟩
  obtain ⟨s,hs⟩ := A.hasDomain.ExistsIsFundamentalDomain
  have tile : IsFundamentalDomain H s hyperbolicVolume :=
    hs.preimage_of_equiv (f:=id) (MeasurePreserving.id hyperbolicVolume).quasiMeasurePreserving
      e.symm.bijective (fun g p => by change A.rho (e (e.symm g)) p=A.rho g p; rw [e.apply_symm_apply])
  exact ⟨⟨s,tile⟩,(tile.covolume_eq_volume _).trans (hs.covolume_eq_volume _).symm⟩

/-- Relabel the very same action by a group isomorphism. -/
def relabel (A : Kleinian.Lattice G) (e : H ≃* G) : Kleinian.Lattice H where
  rho := A.rho.comp e.toMonoidHom
  countable := by let := A.countable; exact e.injective.countable
  torsionFree := by let := A.torsionFree; exact Function.Injective.isMulTorsionFree e.toMonoidHom e.injective
  isometry h := A.isometry (e h)
  oriented h := A.oriented (e h)
  preserves h := A.preserves (e h)
  free h p f := e.injective (by rw [map_one]; exact A.free _ p f)
  proper _ hc := (A.proper _ hc).preimage e.injective.injOn
  hasDomain := (reindex_measure A e).1
  positive := (reindex_measure A e).2.symm ▸ A.positive
  finite := (reindex_measure A e).2.symm ▸ A.finite

theorem relabel_volume (A : Kleinian.Lattice G) (e : H ≃* G) : coVolume (relabel A e).rho = coVolume A.rho :=
  (reindex_measure A e).2

private theorem orbit_eq (A : Kleinian.Lattice G) (e : H ≃* G) :
    orbitRelation (relabel A e).rho = orbitRelation A.rho := by
  apply Setoid.ext
  intro p q
  change (∃ h : H, A.rho (e h) q=p) ↔ ∃ g : G, A.rho g q=p
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨e h,hh⟩
  · rintro ⟨g,hg⟩
    exact ⟨e.symm g,by simpa using hg⟩

def relabelOrbit (A : Kleinian.Lattice G) (e : H ≃* G) : Orbit (relabel A e).rho ≃ₜ Orbit A.rho := by
  unfold Orbit
  rw [orbit_eq A e]
  exact Homeomorph.refl _

/-- The monodromy of a free properly discontinuous quotient of the
contractible upper half-space identifies its traversal-order group with
the actual acting group. -/
def quotientGroup (A : Kleinian.Lattice G) (p : Upper) : Loops (Orbit A.rho) (project A.rho p) ≃* G := by
  letI := upper_contractible
  letI := Kleinian.action A.rho
  let e := A.universal.fundamentalGroupEquiv (x:=project A.rho p) ⟨p,rfl⟩
  exact (MulEquiv.inv' _).symm.trans (e.trans (MulEquiv.inv' G).symm)

/-- Equip the actual fundamental group of the knot exterior with the deck
action, starting from a quotient homeomorphism alone. -/
def model {K : ClassicalKnot} (A : Kleinian.Lattice G) (E : Orbit A.rho ≃ₜ OpenComplement K.val)
    (p : Upper) : Model K :=
  let x := project A.rho p
  let e := (RimIncidence.loopEquiv E.toHomotopyEquiv x).symm.trans (quotientGroup A p)
  ⟨E x,relabel A e,(relabelOrbit A e).trans E⟩

theorem quotient_volume (mostow : Mostow) {K : ClassicalKnot} (A : Kleinian.Lattice G)
    (E : Orbit A.rho ≃ₜ OpenComplement K.val) (p : Upper) :
    knotVolume K = (coVolume A.rho).toReal :=
  (volume_model mostow (model A E p)).trans (congrArg ENNReal.toReal (relabel_volume _ _))

/-- Silver–Whitten's large-volume conclusion expressed on a lattice quotient
of the actual knot exterior. The deck group is any independently chosen
group; no comparison to the knot group, selected model, or knotVolume field
is supplied. -/
def QuotientRealization : Prop := ∀ (K : ClassicalKnot) (n : ℕ), ∃ (L : ClassicalKnot)
    (G : Type) (_ : Group G) (A : Kleinian.Lattice G),
    Nonempty (Orbit A.rho ≃ₜ OpenComplement L.val) ∧ (n:ℝ) < (coVolume A.rho).toReal ∧
      ∃ (u : Meridian L) (v : Meridian K),
        u.Primitive ∧ v.Primitive ∧ Nonempty (Invariant u ≃ₗ[LaurentPolynomial ℤ] Invariant v)

theorem realization_of_quotient (mostow : Mostow) (input : QuotientRealization) : Realization := by
  intro K n
  obtain ⟨L,G,inst,A,⟨E⟩,big,meridians⟩ := input K n
  let p : Upper := ⟨fun _ => 1,one_pos⟩
  exact ⟨L,⟨model A E p⟩,(quotient_volume mostow A E p).symm ▸ big,meridians⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.relabel
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.relabel_volume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.relabelOrbit
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.quotientGroup
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.model
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.quotient_volume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.QuotientRealization
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.realization_of_quotient
