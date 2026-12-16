module

public import Brunnian.AtlasSpectrum.Surgery

/-!
# Simultaneous framed surgeries

The same ambient coordinates are used for every attaching map.
Comparison of the complement diffeomorphism requires agreement only
on the drilled subset. The two directions retain every seam equation.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {ι : Type}

namespace Atlas

structure Tubes (A : Atlas 4 E) (R : Region) (u : ι → V → E) : Prop where
  emb : ∀ i, A.Tube R (u i)
  disjoint : Pairwise (fun i j => Disjoint (u i '' R) (u j '' R))

def drilled (R : Region) (u : ι → V → E) : Set E := (⋃ i, u i '' int4 R)ᶜ

structure CircleSurgery (A : Atlas 4 E) (B : Atlas 4 F) (u : ι → V → E)
    (v : ι → V → F) (r : E → F) : Prop where
  old : A.Tubes handle u
  new : B.Tubes cap v
  outside : A.Diffeomorphism B r (drilled handle u) (drilled cap v)
  seamEq : ∀ i z, z ∈ seam → r (u i z) = v i z

end Atlas

namespace Realization
variable (P : Realization A) (Q : Realization B)
    {R : Region} {u : ι → V → E} {v : ι → V → F} {r : E → F}
    {a b : ι → V → V} {g : V → V}

theorem tubes_iff (hR : ∃ M : Four, M.pts = R) (h : ∀ i, EqOn (a i) (P.point ∘ u i) R) :
    A.Tubes R u ↔ Tubes R P.body.pts a := by
  have im (i : ι) : a i '' R = P.point '' (u i '' R) :=
    (image_congr (h i)).trans (image_comp P.point (u i) R)
  constructor
  · intro k
    refine ⟨fun i => (P.tube_iff hR (h i)).mp (k.emb i),fun i j e => ?_⟩
    change Disjoint (a i '' R) (a j '' R)
    rw [im,im,disjoint_image_iff P.inj]
    exact k.disjoint e
  · intro k
    refine ⟨fun i => (P.tube_iff hR (h i)).mpr (k.emb i),fun i j e => ?_⟩
    have hd : Disjoint (a i '' R) (a j '' R) := k.disjoint e
    rwa [im,im,disjoint_image_iff P.inj] at hd

theorem omitted_image (h : ∀ i, EqOn (a i) (P.point ∘ u i) R) :
    P.point '' (⋃ i, u i '' R)ᶜ = P.body.pts \ ⋃ i, a i '' R := by
  have he : P.point '' (⋃ i, u i '' R) = ⋃ i, a i '' R := by
    rw [image_iUnion]
    apply iUnion_congr
    intro i
    rw [← image_comp]
    exact image_congr (h i).symm
  rw [← he,← P.full,← (P.inj.injOn (s := univ)).image_sdiff_subset (subset_univ _)]
  congr 1
  ext x
  exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩

theorem drilled_image (h : ∀ i, EqOn (a i) (P.point ∘ u i) R) :
    P.point '' Atlas.drilled R u = drill R P.body.pts a :=
  P.omitted_image (fun i => (h i).mono inside_subset)

theorem family_express (s : A.CircleSurgery B u v r) :
    CircleSurgery P.body.pts Q.body.pts (fun i => P.point ∘ u i)
      (fun i => Q.point ∘ v i) (P.express Q r) := by
  have hu (i : ι) : EqOn (P.point ∘ u i) (P.point ∘ u i) handle := fun _ _ => rfl
  have hv (i : ι) : EqOn (Q.point ∘ v i) (Q.point ∘ v i) cap := fun _ _ => rfl
  refine ⟨(P.tubes_iff model_handle hu).mp s.old,(Q.tubes_iff model_cap hv).mp s.new,?_,?_⟩
  · have hd := (P.diff_iff Q (fun x _ => P.express_apply Q r x)).mp s.outside
    rwa [P.drilled_image hu,Q.drilled_image hv] at hd
  · intro i z hz
    rw [comp_apply,P.express_apply,s.seamEq i z hz]
    rfl

theorem family_recover (s : CircleSurgery P.body.pts Q.body.pts a b g) :
    A.CircleSurgery B (fun i => P.decode ∘ a i) (fun i => Q.decode ∘ b i)
      (Q.decode ∘ g ∘ P.point) := by
  have ha (i : ι) : EqOn (a i) (P.point ∘ (P.decode ∘ a i)) handle :=
    fun _ hz => (P.point_decode (s.old.maps i hz)).symm
  have hb (i : ι) : EqOn (b i) (Q.point ∘ (Q.decode ∘ b i)) cap :=
    fun _ hz => (Q.point_decode (s.new.maps i hz)).symm
  refine ⟨(P.tubes_iff model_handle ha).mpr s.old,(Q.tubes_iff model_cap hb).mpr s.new,?_,?_⟩
  · have hd := s.outside
    rw [← P.drilled_image ha,← Q.drilled_image hb] at hd
    apply (P.diff_iff Q (a := g) ?_).mpr hd
    intro x hx
    have hy := hd.maps (mem_image_of_mem _ hx)
    rw [Q.drilled_image hb] at hy
    exact (Q.point_decode hy.1).symm
  · intro i z hz
    rw [comp_apply,comp_apply,comp_apply,
      P.point_decode (s.old.maps i (KnotUnits.seam_subset_handle hz)),s.seamEq i z hz]
    rfl

end Realization
end Brunnian.Classifying
