module

public import Brunnian.Euclidean.CapCoordinates
public import Brunnian.Euclidean.Normal
public import Brunnian.AppendixTube.Basic
public import Brunnian.Units.Coordinates
public import Brunnian.Background.Links

/-!
# From marked closed caps to smooth product tubes

Extend a change of coordinates on the sphere over the cap, keeping the
normal factor fixed. Compressing the complex line then gives the required
smooth open charts and retains the original parametrizations of the link.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Set Function Topology Appendix StandardSphere KnotUnits
open scoped ContDiff Manifold

theorem match_core {e : S 2 → S 4} (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    {u : V → V} (hu : IsEmb u cap (sphere 4)) (h : u '' belt = point '' range e) :
    ∃ a, IsEmb a cap (sphere 4) ∧ a '' cap = u '' cap ∧
      ∀ x : S 2, a (Stereo.span (point x)) = point (e x) := by
  obtain ⟨b,hb,_,hr⟩ := (hu.on_image belt_subset_cap h).inverse_exists
  have ds := Stereo.span_emb.on_image (sphere_disk_subset 2) Stereo.span_image
  obtain ⟨c,hc,hl,_⟩ := ds.inverse_exists
  let f := StandardSphere.express e
  have k := StandardSphere.express_apply (by decide : 2 < 10) e
  have a : IsDiff f (sphere 2) (point '' range e) :=
    (realize_emb (by decide) (by decide) k he).on_image Subset.rfl
      (StandardSphere.range_eq (by decide) k)
  have d := ProductLift.diffeo (hb.comp (a.comp hc))
  refine ⟨_,hu.comp d.toIsEmb,by rw [image_comp,d.image],fun x => ?_⟩
  have hx := point_mem (by decide : 2 < 10) x
  change u (ProductLift.lift _ _) = _
  rw [ProductLift.lift_on _ (ds.maps hx)]
  change u (b (f (c (Stereo.span (point x))))) = _
  rw [hl hx,hr (a.maps hx)]
  exact k x

theorem open_tube {e : S 2 → S 4} (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
    {u : V → V} (hu : IsEmb u cap (sphere 4)) (h : u '' belt = point '' range e) :
    ∃ a : S 2 × ℂ → S 4, IsOpenEmbedding a ∧
      Manifold.IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ a ∧
      (∀ x, a (x,0) = e x) ∧ point '' range a ⊆ u '' cap := by
  obtain ⟨v,hv,eq,hc⟩ := match_core he hu h
  let p := CapCoordinates.realization
  let q := round (by decide : 4 < 10)
  have hv' : IsEmb v (int4 cap) (sphere 4) :=
    hv.restrict inside_subset (hv.maps.mono_left inside_subset)
  obtain ⟨a,ha⟩ := p.recover q hv'.maps
  have m4 : ManifoldDim 4 (sphere 4) := by
    obtain ⟨B,b,_⟩ := sphere_body (n := 4) (by decide) (by decide)
    rw [← b]; exact B.manifold
  have o : IsOpenEmbedding hv'.map := inside_open_map hv m4
  have j : a = q.homeo.symm ∘ hv'.map ∘ p.homeo := by
    funext x
    exact (q.homeo.symm_apply_eq.mpr (Subtype.ext (ha x))).symm
  refine ⟨a,j ▸ q.homeo.symm.isOpenEmbedding.comp (o.comp p.homeo.isOpenEmbedding),
    tube_embedding p v a ha hv',fun x => ?_,?_⟩
  · apply point_inj (by decide : 4 < 10)
    exact (ha (x,0)).symm.trans ((congrArg v (CapCoordinates.core x)).trans (hc x))
  · rw [← eq]
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,inside_subset (p.mem x),ha x⟩

theorem product_tubes {m : ℕ} {L : Link 2 m} {u : Fin m → V → V}
    (hu : Tubes cap (sphere 4) u) (he : ∀ i, u i '' belt = L.coordinates i) :
    ∃ T : AppendixTube.Tubes L, T.Smooth ∧ ∀ i, point '' range (T.map i) ⊆ u i '' cap := by
  choose a ho hs hc him using fun i => open_tube (L.embedded i)
    ((hu.emb i).restrict Subset.rfl (hu.maps i)) (he i)
  refine ⟨⟨a,ho,hc,?_⟩,hs,him⟩
  intro i j hij
  exact (disjoint_image_iff (point_inj (by decide : 4 < 10))).mp
    ((hu.disjoint hij).mono (him i) (him j))

theorem normal_two (n : NormalSpheres) {m : ℕ} (L : Link 2 m) :
    ∃ T : AppendixTube.Tubes L, T.Smooth := by
  obtain ⟨u,k,e⟩ := n L.system
  obtain ⟨T,ht,_⟩ := product_tubes k e
  exact ⟨T,ht⟩

end Brunnian.Euclidean
