import SurfaceConcordance.BandSixBasing
import SurfaceConcordance.GraphSixReserve

/-! The actual embedded surfaces and extended bands of the fixed double
in the parametrization, basing and labelling used for the smooth moves.
This stage uses no assertion of smoothness of the piecewise pasted maps. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Topology Set CategoryTheory Separation
open Klein (Ann Mobius rim reflect)
open scoped Classical ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}

variable {s : S} (H : oldCircle.Homotopy (f.comp c)) (η : Path s (c 0))

theorem carry_mem {g : FundamentalGroup N (f s)} :
    carry H η g ∈ surfaceImage f (c 0) (accessPath H) ↔ g ∈ baseGroup f s := by
  refine ⟨?_,carry_sub H η _⟩
  rintro ⟨z,eq⟩
  refine ⟨.of (arr η ≫ z.asHom ≫ inv (arr η)),?_⟩
  rw [bare]
  let a := arr (accessPath H)
  let j := arr (η.map f.continuous)
  have e := congrArg (fun t => t.asHom) eq
  change a ≫ (FundamentalGroup.map f (c 0) z).asHom ≫ inv a =
    (a ≫ inv j) ≫ g.asHom ≫ inv (a ≫ inv j) at e
  have h := congrArg (fun l => j ≫ inv a ≫ l ≫ a ≫ inv j) e
  simp only [IsIso.inv_comp,IsIso.inv_inv,Category.assoc,IsIso.inv_hom_id_assoc,
    IsIso.hom_inv_id_assoc,IsIso.inv_hom_id,IsIso.hom_inv_id,Category.comp_id] at h
  apply End.ext
  change (FundamentalGroupoid.map f).map (arr η ≫ z.asHom ≫ inv (arr η)) = g.asHom
  rw [Functor.map_comp,Functor.map_comp,Functor.map_inv]
  exact h

theorem spatial_square (n : ℤ) : spatialCore H η n ^ 2 ∈ baseGroup f s := by
  rw [← carry_mem H η,map_pow,carry_core,coreN_squared]
  exact old_mem H

def serial (n : ℕ) := (n:ℤ)+1

theorem serial_inj : Function.Injective serial := by
  intro m n e
  unfold serial at e
  exact_mod_cast add_right_cancel e

theorem strip_surfaces (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ ClosedOriented 2 S ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsClosedEmbedding f ∧ HasBicollar f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (s : S) (Z : Set N) (c : C(Cycle,S)) (b : ℕ → Cylinder → N)
          (t : ℕ → FundamentalGroup N (f s)) (χ : FundamentalGroup N (f s) →* DihedralGroup 0),
          IsClosed Z ∧ f s ∈ interior Z ∧ IsClosedEmbedding c ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∀ n, Disjoint (b n '' strip) Z) ∧
          (∀ n, ContinuousOn (b n) strip) ∧
          (∀ n, ∀ x ∈ strip, ∀ y ∈ strip, b n x = b n y ↔ y = x ∨ y = twist x) ∧
          (∀ n, ∀ x ∈ strip, b n x ∈ range f ↔ x.2 = -1 ∨ x.2 = 1) ∧
          (∀ n, b n '' strip ∩ range f = range (f.comp c)) ∧
          (∀ n, Separation.basedCore (b n) f s (t n)) ∧
          baseGroup f s ≤ χ.ker ∧
          (∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
          (∀ n, t n ^ 2 ∈ baseGroup f s) ∧
          (∀ n, t n ∉ baseGroup f s) ∧
          Function.Injective (fun n => label (baseGroup f s) (t n)) := by
  obtain ⟨S,top,haus,comp,pc,ori,gen,f,ef,coll,conn,inj,lift,c,a,H,ec,_,hH,ess,
    ⟨s,Z,hz,base,res⟩,all,ker,_,_⟩ := reserved_surfaces g hg
  letI := top
  letI := pc
  let η := PathConnectedSpace.somePath s (c 0)
  choose b eb old added rimEq cut using all
  have strip_eq (n) := strip_data _ (eb n) (rimEq n) (cut n)
  obtain ⟨outside,distinct⟩ := spatial_labels H η ker
  refine ⟨S,top,haus,comp,pc,ori,gen,f,ef,coll,conn,inj,lift,s,Z,c,
    fun n => parametrization (b (serial n)),fun n => spatialCore H η (serial n),spatialDetector H η,
    hz,base,ec,ess,?_,fun n => (strip_eq _).1,fun n => (strip_eq _).2.1,
    fun n => (strip_eq _).2.2.1,fun n => (strip_eq _).2.2.2,
    fun n => actual_basedCore H η _ _ (old _) (fun z => (added _ z).trans (hH z).symm),
    spatial_kernel H η ker,fun n => spatial_reflection H η _,fun n => spatial_square H η _,
    fun n => outside _,distinct.comp serial_inj⟩
  intro n
  apply res.mono_left
  rintro _ ⟨x,hx,rfl⟩
  exact band_in_envelope (old (serial n)) (added _) (mem_range_self _)

end SurfaceConcordance.GraphBuild.Cyclic
