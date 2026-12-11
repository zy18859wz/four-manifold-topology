import SurfaceConcordance.RotationTrack
import SurfaceConcordance.ProductSubgroup
import SurfaceConcordance.BandSixLabels

/-! The based splitting uses the actual projections. Identify the factor
rotations and the based horizontal subgroup under this same isomorphism. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation
open Band Set Topology Geometric Manifold CategoryTheory
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Rotate
variable {S N Q : Type*} [TopologicalSpace S] [TopologicalSpace N] [TopologicalSpace Q]

def projectBoth (w : N × Q) : FundamentalGroup (N × Q) w →*
    FundamentalGroup N w.1 × FundamentalGroup Q w.2 :=
  (FundamentalGroup.map ContinuousMap.fst w).prod (FundamentalGroup.map ContinuousMap.snd w)

theorem projectBoth_bij (w : N × Q) : Function.Bijective (projectBoth w) := by
  rcases w with ⟨x,y⟩
  constructor
  · intro a b eq
    apply End.ext
    have l : Path.Homotopic.projLeft a.toPath = Path.Homotopic.projLeft b.toPath :=
      congrArg (fun z => z.1.toPath) eq
    have r : Path.Homotopic.projRight a.toPath = Path.Homotopic.projRight b.toPath :=
      congrArg (fun z => z.2.toPath) eq
    exact (Path.Homotopic.prod_projLeft_projRight a.toPath).symm.trans
      ((congrArg₂ Path.Homotopic.prod l r).trans (Path.Homotopic.prod_projLeft_projRight b.toPath))
  · rintro ⟨a,b⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.prod a.toPath b.toPath),?_⟩
    exact Prod.ext (End.ext (Path.Homotopic.projLeft_prod _ _))
      (End.ext (Path.Homotopic.projRight_prod _ _))

def assemble (w : N × Q) : FundamentalGroup N w.1 × FundamentalGroup Q w.2 ≃*
    FundamentalGroup (N × Q) w :=
  (MulEquiv.ofBijective (projectBoth w) (projectBoth_bij w)).symm

theorem assemble_loop (w : N × Q) (a : FundamentalGroup N w.1) (b : FundamentalGroup Q w.2) :
    assemble w (a,b) = FundamentalGroup.fromPath (Path.Homotopic.prod a.toPath b.toPath) := by
  apply (assemble w).symm.injective
  rw [MulEquiv.symm_apply_apply]
  exact Prod.ext (End.ext (Path.Homotopic.projLeft_prod _ _).symm)
    (End.ext (Path.Homotopic.projRight_prod _ _).symm)

theorem orbit_assemble (w : N × Ang) (b : FundamentalGroup Ang w.2) :
    FundamentalGroup.map (orbitInProduct w) w.2 b = assemble w (1,b) := by
  rw [assemble_loop]
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  have he : FundamentalGroup.fromPath ⟦γ⟧ = b := End.ext h
  subst b
  rfl

theorem horizontal (f : C(S,N)) (v : S) (a : FundamentalGroup S v) :
    FundamentalGroup.map (zero f) v a = assemble (zero f v) (FundamentalGroup.map f v a,1) := by
  rw [assemble_loop]
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦γ⟧ = a := End.ext h
  subst a
  rfl

theorem horizontal_range (f : C(S,N)) (v : S) :
    baseGroup (zero f) v =
      ((baseGroup f v).prod (⊥ : Subgroup (FundamentalGroup Ang 0))).map
        (assemble (zero f v)).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(surfaceHom f v (Path.refl (f v)) a,1),⟨⟨a,rfl⟩,Subgroup.one_mem _⟩,by
      rw [bare,bare,horizontal]; rfl⟩
  · rintro ⟨⟨p,q⟩,hm,rfl⟩
    obtain ⟨a,rfl⟩ := show p ∈ baseGroup f v from hm.1
    obtain rfl : q = 1 := hm.2
    exact ⟨a,by rw [bare,bare,horizontal]; rfl⟩

theorem horizontal_inj {f : C(S,N)} {v : S} (pi : Function.Injective (FundamentalGroup.map f v)) :
    Function.Injective (surfaceHom (zero f) v (Path.refl (zero f v))) := by
  intro a b h
  rw [bare,bare,horizontal,horizontal] at h
  exact pi (congrArg Prod.fst ((assemble (zero f v)).injective h))

theorem rotate_trace (g : C(S,N × Ang)) (gi : Function.Injective g) (v : S)
    (a : FundamentalGroup Ang (g v).2) :
    ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient (ContinuousMap.id _)) = assemble (g v) (1,a) := by
  obtain ⟨B,emb,eq⟩ := product_rotations (ContinuousMap.id _) g gi v a
  refine ⟨B,emb,eq.trans ?_⟩
  rw [← orbit_assemble]
  generalize FundamentalGroup.map (orbitInProduct (g v)) (g v).2 a = b
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  have he : FundamentalGroup.fromPath ⟦γ⟧ = b := End.ext h
  subst b
  rfl

end Rotate
end SurfaceConcordance.GraphBuild.Separation
