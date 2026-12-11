import SurfaceConcordance.CellTop
import SurfaceConcordance.PrescribedClass

/-! A loop with trivial trace is in the relative class of a modification
of the constant cylinder in one interior ball, under the H¹ hypothesis. -/
noncomputable section
namespace SurfaceConcordance.Cell
open Topology Set Geometric
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {v : S} {g : ℕ} {f : C(S,X)} {γ : Path f f}

def nullSquare (H : (trace γ v).Homotopy (Path.refl (f v))) :
    Fill (trace γ v) where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

theorem collars_of_support (e : C(Sphere.Box,S × I))
    (inside : ∀ z, (e z).2 ≠ 0 ∧ (e z).2 ≠ 1)
    (t : I) (ht : t = 0 ∨ t = 1) :
    ∀ᶠ s in 𝓝 t, ∀ z : S, (z,s) ∉ e '' (Cube.boundary (Fin 3))ᶜ := by
  let A := Set.range fun z => (e z).2
  have cl : IsClosed A := (isCompact_range e.continuous.snd).isClosed
  have miss : t ∉ A := by
    rintro ⟨z,rfl⟩
    exact ht.elim (inside z).1 (inside z).2
  filter_upwards [cl.isOpen_compl.mem_nhds miss] with s hs z
  rintro ⟨y,-,h⟩
  exact hs ⟨y,congrArg Prod.snd h⟩

theorem local_track [T2Space S] [LocallyCompactSpace S] (P : Polygon v g)
    (nul : (trace γ v).Homotopic (Path.refl (f v))) (coh : H1Vanishing (coeff f v)) :
    ∃ B : Track f f, Sphere.Supported B ∧ RelEnds (prescribedTrack (loopHomotopy γ)) B := by
  obtain ⟨H⟩ := nul
  obtain ⟨a,good⟩ := clear_primary (nullSquare H) coh
  obtain ⟨T,hT⟩ := P.fill_edges a good
  obtain ⟨K,h,h0,he,hs⟩ := P.supported_homotopy γ T hT
  let B : Track f f :=
    { map := ⟨fun z => (h (z,1),z.2),by fun_prop⟩
      bottom := by
        filter_upwards [collars_of_support _ (P.smallBall_interior K) 0 (.inl rfl)] with t ht z
        exact Prod.ext (hs _ (ht z)) rfl
      top := by
        filter_upwards [collars_of_support _ (P.smallBall_interior K) 1 (.inr rfl)] with t ht z
        exact Prod.ext (hs _ (ht z)) rfl
      interior := fun _ _ u w => ⟨u,w⟩ }
  refine ⟨B,⟨_,P.smallBall_embedding K,P.smallBall_interior K,hs⟩,?_⟩
  let G : f.Homotopy f :=
    { toFun := fun z => h ((z.2,z.1),1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => (he z 1).1
      map_one_left := fun z => (he z 1).2 }
  have rel : ContinuousMap.HomotopicRel (loopHomotopy γ).toContinuousMap
      G.toContinuousMap (prescribedEnds S) := by
    refine ⟨⟨⟨⟨fun z => h ((z.2.2,z.2.1),z.1),by fun_prop⟩,
      fun z => h0 _ _,fun _ => rfl⟩,?_⟩⟩
    rintro r ⟨t,z⟩ ht
    change h ((z,t),r) = γ t z
    rcases (show t = 0 ∨ t = 1 from ht) with rfl|rfl
    · rw [γ.source]; exact (he z r).1
    · rw [γ.target]; exact (he z r).2
  exact (prescribedTrack_relEnds _ _ rel).trans (relEnds_recollar B (prescribedTrack G)
    (fun _ => rfl)).symm

variable [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [ConnectedSpace S]

theorem local_track_of_genus (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (nul : (trace γ v).Homotopic (Path.refl (f v))) (coh : H1Vanishing (coeff f v)) :
    ∃ B : Track f f, Sphere.Supported B ∧ RelEnds (prescribedTrack (loopHomotopy γ)) B :=
  local_track (External.surface_polygon v g hg genus).some nul coh

end SurfaceConcordance.Cell
