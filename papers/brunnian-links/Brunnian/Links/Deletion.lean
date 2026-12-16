module

public import Brunnian.Links.Words
public import Brunnian.Links.Recognition

/-!
# Deletion in the link exterior

We drill the handles of the retained components out of the ordinary
surgery and reverse the operations on the other components. The group
effect is then the same general van Kampen calculation as for framed
circle surgery. This avoids a separate assumption on link groups.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

variable {ι : Type} {H X : Region} {u : ι → V → V}

theorem drill_partition (A : Set ι) :
    drill H (drill H X (fun i : A => u i.val)) (fun i : {j // j ∉ A} => u i.val) =
      drill H X u := by
  ext x
  simp only [mem_drill]
  constructor
  · rintro ⟨⟨h,ha⟩,hb⟩
    refine ⟨h,fun i => ?_⟩
    by_cases hi : i ∈ A
    · exact ha ⟨i,hi⟩
    · exact hb ⟨i,hi⟩
  exact fun h => ⟨⟨h.1,fun i => h.2 i.val⟩,fun i => h.2 i.val⟩

theorem Tubes.remaining [Finite ι] (h : Tubes H X u) (cut : Basis.CutInterior)
    (mx : ManifoldDim 4 X) (mh : ManifoldDim 4 H) (hc : IsCompact H) (A : Set ι) :
    Tubes H (drill H X (fun i : A => u i.val)) (fun i : {j // j ∉ A} => u i.val) := by
  refine ⟨fun i => (h.emb i.val).restrict Subset.rfl ?_,fun _ _ hn =>
    h.disjoint (Subtype.val_injective.ne hn)⟩
  intro z hz
  exact (cut mx mh hc (h.subfamily A)).2 _ ((h.emb i.val).maps hz) (fun j hj =>
    disjoint_left.mp (h.disjoint (show i.val ≠ j.val from
      fun he => i.property (he.symm ▸ j.property))) ⟨z,hz,rfl⟩ hj)

namespace LinkData

variable [Finite ι] (D : LinkData ι) {A : Set ι} {C : LinkData A}

/-- The geometric diagram for deleting an arbitrary set of components.
The family indexed by A is the one that survives. -/
theorem deletion_diagram (P : BasisInputs) (std : HandleFacts)
    (e : ∀ j : A, C.u j = D.u j.val) :
    ∃ (M : Four) (a : Emb D.X M),
      CircleSurgery M.pts C.X.pts (fun i : {j // j ∉ A} => D.v i.val)
        (fun i => D.u i.val) D.p ∧
      Bijective a.π ∧ (∀ i, EqOn (a.f ∘ D.u i) (D.v i) seam) ∧
      LeftInvOn D.p a.f D.X.pts ∧
      MapsTo a.f D.X.pts (drill handle M.pts (fun i : {j // j ∉ A} => D.v i.val)) := by
  obtain ⟨M,k,hM,hk,bk⟩ := P.surgery.drillIso D.Y (D.surgery.old.subfamily A)
  obtain ⟨j,bj,ej,hj,hl⟩ := D.in_surgery P.surgery std
  have hm : MapsTo j.f D.X.pts M.pts := by
    rw [hM]
    exact fun _ hx => mem_drill.mpr
      ⟨drill_subset (hj.maps hx),fun i => (mem_drill.mp (hj.maps hx)).2 i.val⟩
  obtain ⟨a,he,ba⟩ := j.factor_bijective bj k hk bk hm
  have hC : C.X.pts = drill cap (sphere 4) (fun i : A => D.u i.val) := by
    rw [C.Xpts,funext e]
  have hS : ManifoldDim 4 (sphere 4) := by
    obtain ⟨R⟩ := P.gluing.round
    rw [← R.pts]
    exact R.S.manifold
  refine ⟨M,a,⟨?_,?_,?_,fun i => D.surgery.seamEq i.val⟩,ba,he.symm ▸ ej,he.symm ▸ hl,?_⟩
  · rw [hM]
    exact D.surgery.old.remaining P.gluing.cut D.Y.manifold P.gluing.shapes.handleMan std.compact A
  · rw [hC]
    exact D.tubes.remaining P.gluing.cut hS P.gluing.shapes.capMan P.gluing.shapes.capCpt A
  · rw [hM,hC,drill_partition,drill_partition]
    exact D.surgery.outside
  · rw [he,hM,drill_partition]
    exact hj.maps

theorem deletion_basis (P : BasisInputs) (std : HandleFacts) (s : LinkShapes)
    (b : FreeGroup ι ≃* D.X.π) (hb : MeridianBasis D.X D.u b)
    (e : ∀ j : A, C.u j = D.u j.val) :
    ∃ (i : Emb D.X C.X) (c : FreeGroup A ≃* C.X.π), i.f = id ∧
      MeridianBasis C.X C.u c ∧ ∀ w, i.π (b w) = c (retain A w) := by
  obtain ⟨M,a,op,ba,ea,hl,ha⟩ := D.deletion_diagram P std e
  let B := b.trans (a.equiv ba)
  let x := fun j : {i // i ∉ A} => B (FreeGroup.of j.val)
  have hx (j : {i // i ∉ A}) : Represents M (D.v j.val) (x j) :=
    ((((hb j.val).map a).congr (ea j.val)).tubeWord std
      (Partner.emb_region (op.old.emb j))).represents s.circle
  obtain ⟨q,j,hs,hk,hf,hπ⟩ := surgery_away P.surgery op x hx a ha
  obtain ⟨c,hc⟩ := kept_basis A B q hs hk
  have h : EqOn j.f id D.X.pts := by rw [hf]; exact fun _ hz => hl hz
  let i : Emb D.X C.X := ⟨id,j.π,j.emb.congr h.symm,j.induced.congr h⟩
  have hi (w : FreeGroup ι) : i.π (b w) = c (retain A w) := by
    change j.π (b w) = _
    rw [hπ]
    exact hc w
  refine ⟨i,c,rfl,fun l => ?_,hi⟩
  have he := hi (FreeGroup.of l.val)
  rw [retain_mem l.property] at he
  rw [← he,e]
  exact (hb l.val).map i

theorem deletion_axis (P : BasisInputs) (std : HandleFacts) (s : LinkShapes)
    (b : FreeGroup ι ≃* D.X.π) (hb : MeridianBasis D.X D.u b)
    (e : ∀ j : A, C.u j = D.u j.val)
    {w : FreeGroup ι} {t : V → V} (hw : Represents D.X t (b w)) :
    ∃ c : FreeGroup A ≃* C.X.π, MeridianBasis C.X C.u c ∧
      Represents C.X t (c (retain A w)) := by
  obtain ⟨i,c,hi,bc,h⟩ := D.deletion_basis P std s b hb e
  have q := hw.map i
  rw [hi,id_comp,h] at q
  exact ⟨c,bc,q⟩

theorem deletion_null (P : RecognitionInputs) (b : FreeGroup ι ≃* D.X.π)
    (hb : MeridianBasis D.X D.u b) (e : ∀ j : A, C.u j = D.u j.val)
    {w : FreeGroup ι} {t : V → V} (hw : Represents D.X t (b w)) (hn : retain A w = 1) :
    Represents C.O t 1 := by
  obtain ⟨c,_,hc⟩ := D.deletion_axis P.basis P.std P.shapes b hb e hw
  obtain ⟨i,hi,_⟩ := C.in_open P.link P.shapes.capFace
  have h := hc.map i
  rwa [hi,id_comp,hn,map_one,map_one] at h

end LinkData
end Brunnian
