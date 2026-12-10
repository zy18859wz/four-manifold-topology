import MarkedIntervalKernel

/-! Centralizers and conjugators of all nonmeridional slopes, with
their actual based elements and the complete, injectively marked lattice. -/
noncomputable section
namespace EmbeddedSurfaces.PowerTransport
open AxisRigidity Function
variable {G H : Type*} [Group G] [Group H]

def Clean (m w : G) : Prop :=
  ∃ c : Commute m w, Injective (lattice c) ∧
    ∀ i j : ℤ, j≠0 → ∀ y : G,
      (y⁻¹*(m^i*w^j)*y ∈ (lattice c).range ↔ y∈(lattice c).range) ∧
      (Commute y (m^i*w^j) ↔ y∈(lattice c).range)

theorem axis (T : TauCeti.GTree G) {m w : G} (hyp : T.IsHyperbolic w)
    (χ : G →* Multiplicative ℤ) (positive : χ m=.ofAdd 1)
    (ker : fixingSubgroup G (T.axis w)=Subgroup.zpowers m) (tf : IsMulTorsionFree G)
    (zero : χ w=1) (primitive : FreeBoundary.RootFree w) : Clean m w := by
  obtain ⟨c,inj,_,test⟩ := axis_criterion T hyp χ positive ker (TowerTorsion.no_involutions tf) (Or.inr ⟨zero,primitive⟩)
  refine ⟨c,inj,fun i j hj y => ?_⟩
  obtain ⟨tr,cent⟩:=test i j hj
  refine ⟨Set.ext_iff.mp tr y,?_⟩
  change Commute y (m^i*w^j) ↔ y∈(lattice c).range
  rw [←cent,Subgroup.mem_centralizer_singleton_iff]

theorem pull (e : G ≃* H) {m w : G} (b : Clean (e m) (e w)) : Clean m w := by
  obtain ⟨c,inj,all⟩ := b
  let d : Commute m w := (commute_map_iff e.injective).mp c
  have eval (z : Multiplicative ℤ × Multiplicative ℤ) : e (lattice d z)=lattice c z := by
    change e (m^z.1.toAdd*w^z.2.toAdd)=(e m)^z.1.toAdd*(e w)^z.2.toAdd
    rw [map_mul,map_zpow,map_zpow]
  have mem (x : G) : x∈(lattice d).range ↔ e x∈(lattice c).range := by
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z,(eval z).symm⟩
    · rintro ⟨z,hz⟩; exact ⟨z,e.injective ((eval z).trans hz)⟩
  refine ⟨d,fun x y h => inj ((eval x).symm.trans ((congrArg e h).trans (eval y))),?_⟩
  intro i j hj x
  obtain ⟨conj,cent⟩:=all i j hj (e x)
  constructor
  · rw [mem,mem,map_mul,map_mul,map_mul,map_inv,map_zpow,map_zpow]; exact conj
  · rw [←commute_map_iff e.injective,map_mul,map_zpow,map_zpow,mem]; exact cent

end EmbeddedSurfaces.PowerTransport
#print axioms EmbeddedSurfaces.PowerTransport.axis
#print axioms EmbeddedSurfaces.PowerTransport.pull
