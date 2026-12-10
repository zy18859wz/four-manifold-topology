import RimLongitudeLength
import DiskDetector
import EmbeddedSurfaces.Geometry.SeedSeamLongitudes

/-! Two distinct preferred longitudes in the common roof complement give an
ambient root-free word, detected in the two-factor common-meridian amalgam. -/
noncomputable section
open Function
namespace EmbeddedSurfaces.DiskPairRoot
open Alexander SeedDiskCentralizer DiskDetector Amalgam FreeBoundary
universe u
variable {I : Type} {K : I → Type u} [∀ i, Group (K i)] (a : ∀ i, Marking (K i))
    {i j : I} (different : i≠j) (x : K i) (y : K j)

include different in
theorem detected (zero : (a i).character x=1) (infinite : orderOf x=0)
    (zero' : (a j).character y=1) (infinite' : orderOf y=0) :
    RootFree (Monoid.PushoutI.of (φ:=edge a) i x * (Monoid.PushoutI.of (φ:=edge a) j y)⁻¹) := by
  have out {B : Type u} [Group B] (b : Marking B) (z : B) (hz : b.character z=1) (iz : orderOf z=0) :
      z∉(powers b).range := by
    rintro ⟨t,ht⟩
    exact PhysicalRimAxis.longitude_out b z hz iz ⟨(t,1),Prod.ext ht rfl⟩
  let e := detect a j i different.symm
  have word : e (Monoid.PushoutI.of (φ:=edge a) i x * (Monoid.PushoutI.of (φ:=edge a) j y)⁻¹)=
      yr a j i x * xl a j i y⁻¹ := by
    rw [map_mul,map_inv,detect_next,detect_here,map_inv]
  have primitive := (PhysicalRimAxis.alternating (powers (a j)) (powers (a i))
    (Function.LeftInverse.injective (character_powers (a j))) (Function.LeftInverse.injective (character_powers (a i)))
    x y⁻¹ (out _ _ zero infinite) (out _ _ (by rw [map_inv,zero',inv_one]) (orderOf_inv y ▸ infinite'))).2.2
  intro z n eqn
  exact primitive (e z) n (((map_zpow e z n).symm.trans (congrArg e eqn)).trans word)

end EmbeddedSurfaces.DiskPairRoot

open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.GeometricDiskPairRoot
open LongitudeSubgroups BasedDiskGroup Rim RimIncidence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base
variable {g : ℕ} (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i)) (T : ∀ i, FramedTube (s i))
    (χ : ∀ i, Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
    (positive : ∀ i, χ i (meridian (FramedTube.endCircle (s i)) 1)=.ofAdd 1)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
    {i j : Fin g} (different : i≠j)
include o v positive different in
theorem roof (inf : orderOf (localLongitude arcs s T χ i)=0) (inf' : orderOf (localLongitude arcs s T χ j)=0) :
    FreeBoundary.RootFree (longitude p A arcs s T χ i*(longitude p A arcs s T χ j)⁻¹) := by
  let marks (k : Fin g) : Alexander.Marking (DiskAssembly.knotGroup arcs s k) :=
    ⟨(χ k).comp (toCenter (s k)).symm.toMonoidHom,meridian (s k).normalCircle 1,by
     change χ k ((toCenter (s k)).symm _)=_
     rw [←toCenter_meridian (s k),MulEquiv.symm_apply_apply,positive]⟩
  let leaf (k : Fin g) := toCenter (s k) (localLongitude arcs s T χ k)
  have zero k : (marks k).character (leaf k)=1 := by
    change χ k ((toCenter (s k)).symm (toCenter (s k) _))=1
    rw [MulEquiv.symm_apply_apply]
    exact (T k).normalized_longitude (χ k) (positive k)
  have primitive := DiskPairRoot.detected marks different (leaf i) (leaf j) (zero i)
    (((toCenter (s i)).orderOf_eq _).trans inf) (zero j) (((toCenter (s j)).orderOf_eq _).trans inf')
  obtain ⟨e,_,hv⟩ := simultaneous_exit p A arcs s o v (Nat.zero_lt_of_lt i.isLt)
  intro x n eqn
  apply primitive (e x) n
  refine ((map_zpow e x n).symm.trans (congrArg e eqn)).trans ?_
  rw [map_mul,map_inv]
  exact congrArg₂ (·*·) (hv i 1 _) (congrArg Inv.inv (hv j 1 _))
end EmbeddedSurfaces.Geometry.Seed.GeometricDiskPairRoot
#print axioms EmbeddedSurfaces.DiskPairRoot.detected
#print axioms EmbeddedSurfaces.Geometry.Seed.GeometricDiskPairRoot.roof
