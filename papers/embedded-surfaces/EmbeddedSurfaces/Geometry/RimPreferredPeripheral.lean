import EmbeddedSurfaces.Geometry.RimOrientedCapClassical
import EmbeddedSurfaces.Geometry.RimDiskRoofStep

/-! Recognition of the preferred peripheral class on the actual torus.
A positive longitudinal degree and zero linking evaluation determine a
unique based torus element. Peripheral injectivity implies infinite order
in the concrete long-arc group, for the same normalization and basing. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
open RimIncidence Cutoff FramedTube DisjointMeridian RoofStep
local notation "P" => Loops (Circle × Circle) ((1:Circle),(1:Circle))

def parallelClass : P := toLoop (.mk (turn.prod (Path.refl 1)))
def normalClass : P := toLoop (.mk ((Path.refl 1).prod turn))

theorem parallel_coord : edge 1 1 parallelClass=(1,.ofAdd 1) :=
  Prod.ext ((winding (1:Circle)).map_one) winding_turn
theorem normal_coord : edge 1 1 normalClass=(.ofAdd 1,1) :=
  Prod.ext winding_turn ((winding (1:Circle)).map_one)

theorem primitive_unique (χ : P →* Zc) (pos : χ normalClass=.ofAdd 1) (zero : χ parallelClass=1)
    (u : P) (degree : (edge 1 1 u).2=.ofAdd 1) (unlinked : χ u=1) : u=parallelClass := by
  let b := (edge 1 1 u).1.toAdd
  have dec : u=normalClass^b * parallelClass := by
    apply (edge 1 1).injective
    rw [map_mul,map_zpow,parallel_coord,normal_coord]
    apply Prod.ext
    · change (edge 1 1 u).1=(.ofAdd (1:ℤ) : Zc)^b * 1
      apply Multiplicative.toAdd.injective
      simp [b]
    · simpa using degree
  have v := congrArg χ dec
  rw [unlinked,map_mul,map_zpow,pos,zero,mul_one] at v
  have hb : b=0 := by simpa using (congrArg Multiplicative.toAdd v).symm
  simpa [hb] using dec

theorem parallel_infinite : orderOf parallelClass=0 := by
  let χ := (MonoidHom.snd Zc Zc).comp (edge 1 1).toMonoidHom
  have eqn : χ parallelClass=.ofAdd 1 := congrArg Prod.snd parallel_coord
  have z := congrArg χ (pow_orderOf_eq_one parallelClass)
  rw [map_pow,map_one,eqn] at z
  have eqint := congrArg Multiplicative.toAdd z
  simpa using eqint

theorem torus_generators {Y : Type} [TopologicalSpace Y] (t : C(Circle × Circle,Y)) :
    onLoops t (1,1) parallelClass = meridian (t.comp ((ContinuousMap.id Circle).prodMk (.const _ (1:Circle)))) 1 ∧
    onLoops t (1,1) normalClass = meridian (t.comp ((ContinuousMap.const Circle (1:Circle)).prodMk (.id _))) 1 := by
  have e : (winding 1).symm (.ofAdd 1)=toLoop (.mk turn) := (winding 1).symm_apply_eq.mpr winding_turn.symm
  constructor <;> unfold meridian <;> rw [e] <;> rfl

variable {k : LongArc} {s : Cutoff k} {T : FramedTube s} (b : Box T)
variable (K : ClassicalKnot) (p : StandardSphere 1) (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
variable (presented : range k.arc=range (puncturedKnot K p L J))
local notation "E" => (presentedComplement k K p L J presented : C(OpenComplement k.arc,OpenComplement K.val))

/-- Ordinary incompressibility of this peripheral torus in the closed knot
complement implies infinite order of the based longitude in the long-arc
exterior, for any supplied tube. -/
theorem infinite_of_incompressible
    (incomp : Injective (onLoops (torus b K p L J presented) ((1:Circle),(1:Circle)))) :
    orderOf (T.framedLongitude 1)=0 := by
  let t := torus b K p L J presented
  let h := (track T ⟨b.R,b.large.le⟩ 1).map (E).continuous
  have markedLon : rebase h (onLoops t (1,1) parallelClass)=onLoops E _ (T.framedLongitude 1) :=
    (congrArg (rebase h) (torus_generators t).1).trans (marked b K p L J presented).1
  have z : orderOf (onLoops E _ (T.framedLongitude 1))=0 := by
    exact (congrArg orderOf markedLon.symm).trans (((rebase h).orderOf_eq _).trans
      ((orderOf_injective (onLoops t (1,1)) incomp parallelClass).trans parallel_infinite))
  have div := orderOf_map_dvd (onLoops E _) (T.framedLongitude 1)
  rwa [z,zero_dvd_iff] at div

/-- Conventional peripheral incompressibility for a knot, expressed on
embedded solid-torus neighborhoods with this core. No longitude, meridian,
or nontriviality of a designated peripheral element is presupposed. -/
def IncompressiblePeriphery (J : ClassicalKnot) : Prop :=
  ∀ e : C(Circle × Disk,StandardSphere 3), IsEmbedding e →
    range (fun z : Circle => e (z,origin))=range J.val →
    ∀ t : C(Circle × Circle,OpenComplement J.val),
      (∀ z w, (t (z,w)).val=e (z,fiberDisk w)) → Injective (onLoops t ((1:Circle),(1:Circle)))

include b p L J presented in
theorem order_of_periphery (inc : IncompressiblePeriphery K) :
    orderOf (T.framedLongitude 1)=0 := by
  apply infinite_of_incompressible b K p L J presented
  apply inc (solid b K p J) (solid_embedding b K p J) _ _ (torus_on_solid b K p L J presented)
  ext y
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨_,core_parameter b K p L J presented z⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := (parameter b K p L J presented).surjective z
    exact ⟨w,(core_parameter b K p L J presented w).symm⟩

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.primitive_unique
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.infinite_of_incompressible

#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.order_of_periphery
