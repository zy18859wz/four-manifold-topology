import PhysicalRimAxis
import EmbeddedSurfaces.Algebra.TorusCoordinates

/-! Kernel of the physical four-edge interval in a marked amalgam, using the
two actual incident edges at the old vertex. -/
noncomputable section
namespace EmbeddedSurfaces.PhysicalRimAxis
open Function Amalgam TauCeti MulAction TorusCoordinates
universe u
local notation "Z" => Multiplicative ℤ
variable {A B : Type u} [Group A] [Group B] {U : Type*} [Group U]
    (m : Z×Z →* A) (j : Z×Z →* B) (hm : Injective m) (hj : Injective j)
    (f : U →* A) (hf : Injective f) (w x : U)
local notation "T" => Segment.tree m j hm hj
local notation "e" => Segment.baseDart m j hm hj
local notation "μ" => meridian m
local notation "L" => left m j
local notation "X" => L (f x)

include hf in
private theorem bound (χ : A →* Z) (positive : χ μ=.ofAdd 1) (null : ∀ z, χ (f z)=1)
    (hw : slope m=f w) (central : Commute (f x) μ)
    (mal : Subgroup.zpowers w ⊓ (Subgroup.zpowers w).map (MulAut.conj x).toMonoidHom=⊥) :
    stabilizer (GroupPushout m j) e ⊓ stabilizer (GroupPushout m j) (X • e) ≤ Subgroup.zpowers (L μ) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj,Segment.baseDart_stabilizer]
  rintro _ ⟨⟨⟨a,b⟩,rfl⟩,_,⟨⟨p,q⟩,rfl⟩,eqn⟩
  change (MulAut.conj X) (L (m (p,q)))=L (m (a,b)) at eqn
  have sides (t : Bool) : Injective (edge m j t) := by cases t <;> assumption
  have lk : Injective L := Monoid.PushoutI.of_injective (φ:=edge m j) sides false
  have old : (MulAut.conj (f x)) (m (p,q))=m (a,b) := lk (by simpa only [MulAut.conj_apply,map_mul,map_inv] using eqn)
  have det := detect m χ positive (hw ▸ null w)
  have same := congrArg χ old
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,null,one_mul,inv_one,mul_one,det,det] at same
  change p=a at same
  subst p
  have comm : MulAut.conj (f x) μ=μ := by rw [MulAut.conj_apply,central.eq,mul_inv_cancel_right]
  rw [coordinates m (a,q),coordinates m (a,b),map_mul,map_zpow,comm] at old
  have residual := mul_left_cancel old
  rw [hw] at residual
  have source : (MulAut.conj x) (w^q.toAdd)=w^b.toAdd := hf (by
    simpa only [MulAut.conj_apply,map_mul,map_inv,map_zpow] using residual)
  have turn : w^b.toAdd ∈ Subgroup.zpowers w ⊓ (Subgroup.zpowers w).map (MulAut.conj x).toMonoidHom :=
    ⟨⟨b.toAdd,rfl⟩,w^q.toAdd,⟨q.toAdd,rfl⟩,source⟩
  rw [mal] at turn
  have zero : w^b.toAdd=1 := turn
  refine ⟨a.toAdd,?_⟩
  change (L μ)^a.toAdd=L (m (a,b))
  rw [coordinates,hw,←map_zpow f,zero,map_one,mul_one,map_zpow]

include hf in
theorem four_kernel (y : U) (t : B) (hx : f x ∉ m.range) (hy : f y ∉ m.range) (ht : t∉j.range)
    (χ : A →* Z) (positive : χ μ=.ofAdd 1) (null : ∀ z, χ (f z)=1)
    (hw : slope m=f w) (central : ∀ z, Commute (f z) μ)
    (leaf : Commute (right m j t) (L μ))
    (mal : Subgroup.zpowers w ⊓ (Subgroup.zpowers w).map (MulAut.conj x).toMonoidHom=⊥) :
    let H := X * right m j t * L (f y) * (right m j t)⁻¹
    fixingSubgroup (GroupPushout m j) ((T).axis H)=Subgroup.zpowers (L μ) := by
  let H := X * right m j t * L (f y) * (right m j t)⁻¹
  have h := four m j hm hj t (f x) (f y) ht hx hy
  have ends := interval m j hm hj t (f x) (f y) ht hx hy
  apply AxisRigidity.kernel_of_two_darts T h.2 (((((central x).map L).symm.mul_right leaf.symm).mul_right ((central y).map L).symm).mul_right leaf.symm.inv_right)
    _ e (X • e) _ (bound m j hm hj f hf w x χ positive null hw (central x) mal)
  · refine ⟨(T).src e,mem_stabilizer_iff.mp ?_⟩
    rw [Segment.source_stabilizer]
    exact ⟨_,rfl⟩
  · intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl|rfl
    · exact ends.1
    · exact ends.2

end EmbeddedSurfaces.PhysicalRimAxis
#print axioms EmbeddedSurfaces.PhysicalRimAxis.four_kernel

namespace EmbeddedSurfaces.PhysicalRimAxis
open TauCeti MulAction
/-- An oriented meridian known up to conjugacy is determined on the actual
axis if it commutes with the translated word and the signed kernel is cyclic. -/
theorem signed_generator {G : Type*} [Group G] (T : GTree G) {h m m' : G}
    (hyp : T.IsHyperbolic h) (ker : fixingSubgroup G (T.axis h)=Subgroup.zpowers m)
    (conjugate : IsConj m m') (comm : Commute m' h)
    (fixed : ∃ v : T.V, m • v=v) (χ : G →* Multiplicative ℤ) (positive : χ m=.ofAdd 1) : m'=m := by
  obtain ⟨v,hv⟩ := fixed
  obtain ⟨g,eqn⟩ := isConj_iff.mp conjugate
  have fm : m' • (g • v)=g • v := by rw [←eqn,mul_smul,inv_smul_smul,mul_smul,hv]
  have sub : m'∈fixingSubgroup G (T.axis h) := by
    apply (mem_fixingSubgroup_iff G).mpr
    apply hyp.axis_subset (T.isConvex_fixedBy m') _ ⟨_,fm⟩
    intro a
    change m' • h • a = h • a ↔ m' • a=a
    rw [←mul_smul,comm.eq,mul_smul]
    exact (MulAction.injective h).eq_iff
  rw [ker] at sub
  obtain ⟨j,hj⟩ := sub
  have val : χ m'=χ m := by rw [←eqn,map_mul,map_mul,map_inv]; simp [mul_assoc,mul_comm]
  have pos := (congrArg χ hj).trans val
  rw [map_zpow,positive] at pos
  have unit : j=1 := by simpa using congrArg Multiplicative.toAdd pos
  change m^j=m' at hj
  rwa [unit,zpow_one,eq_comm] at hj
end EmbeddedSurfaces.PhysicalRimAxis
#print axioms EmbeddedSurfaces.PhysicalRimAxis.signed_generator
