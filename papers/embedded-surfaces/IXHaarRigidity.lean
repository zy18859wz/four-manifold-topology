import IXHyperClassification
import Mathlib.GroupTheory.FreeGroup.Center

/-! Finite geometric covolume is the definition of a Kleinian lattice in
Oh, section 2 of *Dynamics and Rigidity through the Lens of Circles*. This
reader of theorem 5.1 uses its stated torsion-free, nonelementary convention.
No Haar comparison theorem is necessary for this formulation. -/
noncomputable section
open Function Set Topology
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.GeometricLattice
private abbrev matrices := Mobius.standard
local notation "MatPSL" => PSL(2,ℂ)
private abbrev chart := Mobius.chart matrices

/-- No finite-index abelian subgroup, including subgroups that are not normal. -/
def Nonelementary (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G,H.index ≠ 0 → ¬ ∀ x y : H,x*y=y*x

private def test (b : Bool) : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun v=>Multiplicative.ofAdd (if v=b then 1 else 0)

theorem nonelementary_of_free {G : Type} [Group G] (f : FreeGroup Bool →* G) (inj : Injective f) :
    Nonelementary G := by
  intro H hi comm
  let a:=FreeGroup.of false
  let b:=FreeGroup.of true
  obtain ⟨j,hj,_,ja⟩:=H.exists_pow_mem_of_index_ne_zero hi (f a)
  obtain ⟨k,hk,_,kb⟩:=H.exists_pow_mem_of_index_ne_zero hi (f b)
  have e:=congrArg Subtype.val (comm ⟨_,ja⟩ ⟨_,kb⟩)
  change f a ^ j * f b ^ k = f b ^ k * f a ^ j at e
  have ab : Commute (a^j) (b^k) := inj (by simpa only [map_mul,map_pow] using e)
  obtain ⟨v,r,s,er,es⟩:=IsFreeGroup.commute_iff_exists_zpow.mp ab
  have first := congrArg (fun v=>(test false v).toAdd) er
  have cross := congrArg (fun v=>(test false v).toAdd) es
  have last := congrArg (fun v=>(test true v).toAdd) es
  simp [test,a,b,map_pow,map_zpow] at first cross last
  have nz : s ≠ 0 := by rintro rfl; simp_all
  rcases cross with zero|zero
  · exact nz zero
  · rw [zero] at first; simp_all

/-- A torsion-free discrete matrix subgroup of finite hyperbolic covolume
contains two elements generating a free subgroup. -/
def Free : Prop := ∀ Γ : Subgroup MatPSL, DiscreteTopology Γ → IsMulTorsionFree Γ → chart.finiteDomain Γ →
  ∃ f : FreeGroup Bool →* Γ, Injective f

/-- Mostow--Prasad in the discrete-faithful representation form. Geometric
covolume is measured in H³. No covolume assumption is made on the image. -/
def Rigidity : Prop := ∀ Γ : Subgroup MatPSL, DiscreteTopology Γ → IsMulTorsionFree Γ →
  Nonelementary Γ → chart.finiteDomain Γ → ∀ ρ : Γ →* MatPSL, Injective ρ → DiscreteTopology ρ.range →
  ∃ k : MatPSL, (∀ g : Γ,ρ g=k*g.val*k⁻¹) ∨ (∀ g : Γ,ρ g=k*Mobius.bar g.val*k⁻¹)

theorem freeSubgroup (free : Free) : FreeSubgroup := by
  intro G _ A
  let γ:=chart.holonomy A.discrete
  let c:=MonoidHom.ofInjective (chart.holonomy_injective A.discrete)
  let :=A.torsionFree
  have tf := c.symm.injective.isMulTorsionFree c.symm.toMonoidHom
  obtain ⟨f,inj⟩:=free γ.range (chart.discrete_range A.discrete) tf (chart.finite_range A)
  exact ⟨c.symm.toMonoidHom.comp f,c.symm.injective.comp inj⟩

private theorem realization {Γ : Subgroup MatPSL} (ρ : Γ →* MatPSL) (k : MatPSL)
    (alg : (∀ g : Γ,ρ g=k*g.val*k⁻¹) ∨ (∀ g : Γ,ρ g=k*Mobius.bar g.val*k⁻¹)) :
    ∃ u : Upper≃ₜUpper,(∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧
      ∀ g : Γ,∀ p,u (matrices.act g.val p)=matrices.act (ρ g) (u p) := by
  have km : ∀ p q,coshDistance (matrices.act k p) (matrices.act k q)=coshDistance p q :=
    (show matrices.act k∈{u | (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧ IsPositive u} from
      matrices.onto ▸ mem_range_self k).1
  have cancel (a : MatPSL) (p : Upper) : matrices.act (k*a*k⁻¹) (matrices.act k p) = matrices.act k (matrices.act a p) := by
    change (matrices.act (k*a*k⁻¹) * matrices.act k) p = (matrices.act k * matrices.act a) p
    rw [←map_mul,inv_mul_cancel_right,map_mul]
  rcases alg with h|h
  · exact ⟨matrices.act k,km,fun g p=>by rw [h,cancel]⟩
  · refine ⟨Mobius.reflection.trans (matrices.act k),fun p q=>(km _ _).trans (Mobius.reflection_distance _ _),fun g p=>?_⟩
    change matrices.act k (Mobius.reflection (matrices.act g.val p))=matrices.act (ρ g) (matrices.act k (Mobius.reflection p))
    rw [h,cancel,Mobius.conjugate_action]

theorem discrete (rigid : Rigidity) (free : Free) : DiscreteRigidity := by
  apply IsometricRigidity.discrete
  intro G H _ _ A B e
  let φ:=chart.holonomy A.discrete
  let ψ:=chart.holonomy B
  let a:=MonoidHom.ofInjective (chart.holonomy_injective A.discrete)
  let ρ : φ.range →* MatPSL := ψ.comp (a.symm.trans e).toMonoidHom
  have d : DiscreteTopology φ.range := chart.discrete_range A.discrete
  let := A.torsionFree
  have tf := a.symm.injective.isMulTorsionFree a.symm.toMonoidHom
  have cv:=chart.finite_range A
  obtain ⟨f,inj⟩:=free φ.range d tf cv
  have same : ρ.range=ψ.range := by
    ext y; constructor
    · rintro ⟨v,rfl⟩; exact ⟨(a.symm.trans e) v,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨v,rfl⟩:=(a.symm.trans e).surjective w
      exact ⟨v,rfl⟩
  have di : DiscreteTopology ρ.range := same ▸ chart.discrete_range B
  obtain ⟨k,hk⟩:=rigid φ.range d tf (nonelementary_of_free f inj) cv ρ
    ((chart.holonomy_injective B).comp (a.symm.trans e).injective) di
  obtain ⟨u,metric,action⟩:=realization ρ k hk
  refine ⟨u,metric,fun g p=>?_⟩
  have term:=action (a g) p
  have compat : ρ (a g)=ψ (e g) := by
    change ψ (e (a.symm (a g)))=ψ (e g)
    rw [a.symm_apply_apply]
  rw [compat] at term
  change u (chart.act (chart.holonomy A.discrete g) p)=chart.act (chart.holonomy B (e g)) (u p) at term
  simpa only [ProjectiveChart.realize,Lattice.discrete] using term

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.GeometricLattice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.GeometricLattice.nonelementary_of_free
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.GeometricLattice.freeSubgroup
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.GeometricLattice.discrete
