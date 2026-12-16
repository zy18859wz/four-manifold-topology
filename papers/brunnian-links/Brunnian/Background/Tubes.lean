module

public import Brunnian.Background.Isotopy
public import Brunnian.Links.Comparison
public import Brunnian.Partner.Circles

/-!
# Matching tubular neighborhoods along an ambient isotopy

First move the parametrized cores. Apply tubular uniqueness to the resulting
two systems on the very same submanifold. The second motion fixes each
point of that submanifold. This requires no homotopy of the normal framings.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

def Motion.relax {s : Bool} {X A B : Region} (H : Motion s X B) (h : A ⊆ B) :
    Motion s X A where
  F := H.F
  G := H.G
  forward := H.forward
  backward := H.backward
  left := H.left
  right := H.right
  start := H.start
  fixed := fun t ht x hx => H.fixed t ht x (h hx)

theorem Motion.last_fixed {s : Bool} {X A : Region} (H : Motion s X A) :
    EqOn H.last id A := fun x hx =>
  congrArg Prod.snd (H.fixed 1 (right_mem_Icc.mpr zero_le_one) x hx)

/-- Compactly supported uniqueness of tubular images relative to a common
zero section, for the model with total space U and zero section Z. -/
def TubularUniqueness (U Z : Region) : Prop :=
  ∀ {X : Four} {ι : Type} [Finite ι] {u v : ι → V → V},
    Tubes U X.pts u → Tubes U X.pts v → (∀ i, u i '' Z = v i '' Z) →
    ∃ C : Region, IsCompact C ∧ C ⊆ int4 X.pts ∧
      ∃ H : Motion true X.pts (X.pts \ C),
        (∀ i, ∀ t ∈ Times, ∀ x ∈ u i '' Z, H.F (t,x) = (t,x)) ∧
        ∀ i, H.last '' (u i '' U) = v i '' U

theorem TubularUniqueness.spheres (h : TubularUniqueness cap belt) : TubeUniqueness := by
  intro M ι _ u v hu hv e
  obtain ⟨_,_,_,H,hz,m⟩ := h hu hv e
  exact ⟨H.last,H.diff sdiff_subset,fun i x hx =>
    congrArg Prod.snd (hz i 1 (right_mem_Icc.mpr zero_le_one) x hx),m⟩

variable {U Z C : Region} {X : Four} {ι : Type} {u v : ι → V → V}

theorem Tubes.restrict (h : Tubes U X.pts u) (s : Z ⊆ U) :
    Curve.System Z (int4 X.pts) u :=
  ⟨fun i => (h.emb i).restrict s (fun _ hx => (h.emb i).maps (s hx)),
    fun _ _ ne => (h.disjoint ne).mono (image_mono s) (image_mono s)⟩

theorem TubularUniqueness.match_tubes [Finite ι] (p : TubularUniqueness U Z)
    (sz : Z ⊆ U) (hu : Tubes U X.pts u) (hv : Tubes U X.pts v)
    (hc : IsCompact C) (cs : C ⊆ int4 X.pts)
    (H : Motion true X.pts (X.pts \ C)) {r : ι → V → V}
    (eq : ∀ i, EqOn (H.last ∘ u i) (r i) Z)
    (e : ∀ i, r i '' Z = v i '' Z) :
    ∃ B : Region, IsCompact B ∧ B ⊆ int4 X.pts ∧ ∃ T : Motion true X.pts (X.pts \ B),
      ∀ i, EqOn (T.last ∘ u i) (r i) Z ∧ T.last '' (u i '' U) = v i '' U := by
  obtain ⟨D,hd,ds,K,hk,ek⟩ := p (hu.post (H.diff sdiff_subset)) hv
    (fun i => (image_congr (eq i)).trans (e i))
  let h := H.relax (A := X.pts \ (C ∪ D))
    (fun _ hz => ⟨hz.1,fun hc' => hz.2 (Or.inl hc')⟩)
  let k := K.relax (A := X.pts \ (C ∪ D))
    (fun _ hz => ⟨hz.1,fun hd' => hz.2 (Or.inr hd')⟩)
  refine ⟨C ∪ D,hc.union hd,union_subset cs ds,k.comp h,fun i => ⟨?_,?_⟩⟩
  · intro x hx
    have fix := hk i 1 (right_mem_Icc.mpr zero_le_one) _ ⟨x,hx,rfl⟩
    exact (k.comp_last h (hu.maps i (sz hx))).trans
      ((congrArg Prod.snd fix).trans (eq i hx))
  · rw [image_congr ((k.comp_last h).mono (hu.maps i).image_subset),image_comp]
    have a := ek i
    rw [image_comp] at a
    exact a

/-- Matching both tubular images and prescribed parametrized cores. -/
theorem circle_tube_isotopy [Finite ι] (P : Curve.RelativeTransversality)
    (E : Curve.IsotopyExtension) (T : TubularUniqueness handle (sphere 1))
    (hu : Tubes handle X.pts u) (hv : Tubes handle X.pts v)
    (h : ∀ i, FreelyHomotopic (sphere 1) X.pts (u i) (v i)) :
    ∃ B : Region, IsCompact B ∧ B ⊆ int4 X.pts ∧ ∃ H : Motion true X.pts (X.pts \ B),
      ∀ i, EqOn (H.last ∘ u i) (v i) (sphere 1) ∧ H.last '' (u i '' handle) = v i '' handle := by
  obtain ⟨_,hc,cs,H,e⟩ := circle_isotopy P E
    (hu.restrict Basis.core_subset) (hv.restrict Basis.core_subset) h
  exact T.match_tubes Basis.core_subset hu hv hc cs H e (fun _ => rfl)

end Brunnian
