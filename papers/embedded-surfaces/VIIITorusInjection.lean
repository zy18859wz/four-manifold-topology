import VIIIHyperbolicIndex

/-! A rank-two torus subgroup detected through another torus detects
injectivity of the outer map, with no assumption on its target group. -/
noncomputable section
open Function Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
open RimIncidence

private abbrev Lattice := Multiplicative (ℤ × ℤ)

private theorem full_lattice {G : Type*} [Group G] (i : Lattice →* Lattice)
    (f : Lattice →* G) (inj : Injective (f.comp i)) : Injective f := by
  let L : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := i.toAdditive.toIntLinearMap
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  by_contra nz
  let E : ((ℤ × ℤ) × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
    L.comp (LinearMap.fst ℤ _ _) +
      ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight z.toAdd).comp (LinearMap.snd ℤ _ _)
  have emb : Injective E := by
    intro p q eqn
    change L p.1 + p.2 • z.toAdd = L q.1 + q.2 • z.toAdd at eqn
    have mapped := congrArg (fun v : ℤ × ℤ => f (.ofAdd v)) eqn
    change f (i (.ofAdd p.1) * z^p.2) = f (i (.ofAdd q.1) * z^q.2) at mapped
    simp only [map_mul,map_zpow,hz,one_zpow,mul_one] at mapped
    have one : p.1=q.1 := congrArg Multiplicative.toAdd (inj mapped)
    rw [one] at eqn
    have zero : (p.2-q.2) • z.toAdd=0 := by
      rw [sub_smul,sub_eq_zero]; exact add_left_cancel eqn
    have two : p.2=q.2 := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nz)
    exact Prod.ext one two
  have bad := E.finrank_le_finrank_of_injective emb
  simp [Module.finrank_prod] at bad

/-- Two changes of integral coordinates reduce arbitrary group maps between
torus fundamental groups to the finite-index image of a lattice map. -/
theorem torus_factor {G : Type*} [Group G] (x y : Circle × Circle)
    (i : Loops (Circle × Circle) x →* Loops (Circle × Circle) y)
    (f : Loops (Circle × Circle) y →* G) (inj : Injective (f.comp i)) : Injective f := by
  let coord (p : Circle × Circle) := (edge p.1 p.2).trans (MulEquiv.prodMultiplicative (G:=ℤ) (H:=ℤ)).symm
  let u := (coord y).toMonoidHom.comp (i.comp (coord x).symm.toMonoidHom)
  let v := f.comp (coord y).symm.toMonoidHom
  have h : Injective (v.comp u) := by
    intro a b e
    apply (coord x).symm.injective
    apply inj
    simpa [u,v,MonoidHom.comp_apply] using e
  have all := full_lattice u v h
  intro a b e
  apply (coord y).injective
  exact all (by simpa [v] using e)

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.torus_factor
