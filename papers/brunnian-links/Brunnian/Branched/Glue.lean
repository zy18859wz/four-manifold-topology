module

public import Brunnian.Branched.Counting
public import Brunnian.Basis.ProductBall

/-!
# Smooth extension along the product boundary

The only analytic input is relative collar matching for local
diffeomorphisms. It does not assert a covering degree or a lifting
property. We check saturation of both the branch locus and the exterior
and then obtain the covering and its degree from compactness.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Set Function

variable {ι κ : Type} {H K M : Region} {u : ι → V → V} {v : κ → V → V}
    {f q : V → V} {d : ℕ} {X Y : Four}

def locus (u : ι → V → V) (K : Region) : Region := ⋃ i, u i '' K

theorem off_locus (hk : K ⊆ int4 H) : drill H M u ⊆ M \ locus u K :=
  sdiff_subset_sdiff_right (iUnion_mono fun _ => image_mono hk)

theorem in_locus (t : Tubes H M u) (hk : K ⊆ H)
    (i : ι) {x : V} (hx : x ∈ H) : u i x ∈ locus u K ↔ x ∈ K := by
  refine ⟨fun h => ?_,fun h => mem_iUnion.mpr ⟨i,x,h,rfl⟩⟩
  obtain ⟨j,z,hz,e⟩ := mem_iUnion.mp h
  by_cases hij : i = j
  · subst j
    exact (t.emb i).inj (hk hz) hx e ▸ hz
  · exact (disjoint_left.mp (t.disjoint hij) ⟨x,hx,rfl⟩ ⟨z,hk hz,e⟩).elim

theorem compact_locus [Finite ι] (t : Tubes H M u) (hk : K ⊆ H)
    (hc : IsCompact K) : IsCompact (locus u K) :=
  isCompact_iUnion fun i => hc.image_of_continuousOn
    ((t.emb i).smooth.continuousOn.mono hk)

theorem rechart (t : Tubes H M u) {e : ι → V → V} (he : ∀ i, IsDiff (e i) H H) :
    Tubes H M (fun i => u i ∘ e i) ∧
    drill H M (fun i => u i ∘ e i) = drill H M u := by
  refine ⟨⟨fun i => (t.emb i).comp (he i).toIsEmb,?_⟩,?_⟩
  · intro i j h
    simp only [image_comp,(he i).image,(he j).image]
    exact t.disjoint h
  · unfold drill
    simp only [image_comp,show ∀ i, e i '' int4 H = int4 H from fun i => (he i).image_inside 4]

/-- A smooth attaching map in piece coordinates, locally a diffeomorphism
outside the compact locus K. -/
structure PieceMap (H K : Region) (g : V → V) : Prop where
  smooth : SmoothOn g H
  maps : MapsTo g H H
  inside : ∀ z ∈ H, g z ∈ int4 H ↔ z ∈ int4 H
  over : ∀ z ∈ H, g z ∈ K ↔ z ∈ K
  localDiff : LocalDiffOn g (H \ K) (H \ K)

theorem identity (H : Region) : PieceMap H ∅ id :=
  ⟨.id _,mapsTo_id _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,LocalDiffOn.of_diff (.id _)⟩

/-- Smooth collar theorem in local coordinates. Given local
diffeomorphisms on two sides of a hypersurface agreeing on the face,
one may adjust the inward collars on the newly attached pieces. On
the old exterior the local map is unchanged. On each new piece it is
changed only by a self-diffeomorphism fixing the face pointwise. -/
def MatchCollars : Prop :=
  ∀ {X Y : Four}, X.Closed → Y.Closed →
  ∀ {H K : Region}, ManifoldDim 4 H → IsCompact H → IsCompact K → K ⊆ int4 H →
  ∀ {ι κ : Type} [Finite ι] [Finite κ] {u : ι → V → V} {v : κ → V → V},
  Tubes H X.pts u → Tubes H Y.pts v →
  ∀ {f : V → V}, LocalDiffOn f (drill H X.pts u) (drill H Y.pts v) →
  ∀ (a : ι → κ) (g : ι → V → V), (∀ i, PieceMap H K (g i)) →
  (∀ i z, z ∈ bd4 H → f (u i z) = v (a i) (g i z)) →
  ∃ (q : V → V) (e : ι → V → V), (∀ i, IsDiff (e i) H H ∧ EqOn (e i) id (bd4 H)) ∧
    EqOn q f (drill H X.pts u) ∧ (∀ i z, z ∈ H → q (u i (e i z)) = v (a i) (g i z)) ∧
    SmoothOn q X.pts ∧
    LocalDiffOn q (X.pts \ locus (fun i => u i ∘ e i) K) (Y.pts \ locus v K)

/-- Both the exceptional sets and the compact exteriors are saturated.
These checks are needed even at the common seam. -/
theorem saturation (t : Tubes H X.pts u) (r : Tubes H Y.pts v)
    (hk : K ⊆ int4 H) (h : MapsTo q (drill H X.pts u) (drill H Y.pts v))
    (a : ι → κ) (g : ι → V → V) (hg : ∀ i, PieceMap H K (g i))
    (hp : ∀ i z, z ∈ H → q (u i z) = v (a i) (g i z)) :
    MapsTo q X.pts Y.pts ∧
    (∀ x ∈ X.pts, q x ∈ locus v K ↔ x ∈ locus u K) ∧
    (∀ x ∈ X.pts, q x ∈ drill H Y.pts v ↔ x ∈ drill H X.pts u) := by
  have all (x : V) (hx : x ∈ X.pts) :
      q x ∈ Y.pts ∧ (q x ∈ locus v K ↔ x ∈ locus u K) ∧
      (q x ∈ drill H Y.pts v ↔ x ∈ drill H X.pts u) := by
    by_cases ho : x ∈ drill H X.pts u
    · exact ⟨drill_subset (h ho),iff_of_false (off_locus hk (h ho)).2
        (off_locus hk ho).2,iff_of_true (h ho) ho⟩
    have hi : x ∈ ⋃ i, u i '' int4 H := by
      by_contra hn
      exact ho ⟨hx,hn⟩
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hi
    rw [hp i z (inside_subset hz)]
    have hi' := ((hg i).inside _ (inside_subset hz)).mpr hz
    refine ⟨r.maps _ (inside_subset hi'),?_,iff_of_false ?_ ho⟩
    · rw [in_locus r (hk.trans inside_subset) _ (inside_subset hi'),
        in_locus t (hk.trans inside_subset) _ (inside_subset hz)]
      exact (hg i).over z (inside_subset hz)
    · exact fun h' => (mem_drill.mp h').2 (a i) ⟨_,hi',rfl⟩
  exact ⟨fun x hx => (all x hx).1,fun x hx => (all x hx).2.1,fun x hx => (all x hx).2.2⟩

/-- Extend a covering using local coordinates on the attached pieces.
The covering property and degree are consequences, even when there are
different numbers of source and target pieces. -/
theorem join [Finite ι] [Finite κ] (J : MatchCollars) (hx : X.Closed) (hy : Y.Closed)
    (hH : ManifoldDim 4 H) (hc : IsCompact H) (hK : IsCompact K) (hk : K ⊆ int4 H)
    (t : Tubes H X.pts u) (r : Tubes H Y.pts v)
    (hf : SmoothCoverOn d f (drill H X.pts u) (drill H Y.pts v))
    (a : ι → κ) (g : ι → V → V) (hg : ∀ i, PieceMap H K (g i))
    (hp : ∀ i z, z ∈ bd4 H → f (u i z) = v (a i) (g i z))
    (ho : (drill H Y.pts v).Nonempty) (hconn : IsPreconnected (Y.pts \ locus v K)) :
    ∃ (q : V → V) (e : ι → V → V), (∀ i, IsDiff (e i) H H ∧ EqOn (e i) id (bd4 H)) ∧
      EqOn q f (drill H X.pts u) ∧ (∀ i z, z ∈ H → q (u i (e i z)) = v (a i) (g i z)) ∧
      SmoothOn q X.pts ∧ MapsTo q X.pts Y.pts ∧
      SmoothCoverOn d q (X.pts \ locus (fun i => u i ∘ e i) K) (Y.pts \ locus v K) ∧
      SmoothCoverOn d q (drill H X.pts u) (drill H Y.pts v) := by
  obtain ⟨q,e,he,heq,hg',hs,hl⟩ := J hx hy hH hc hK hk t r hf.localDiff a g hg hp
  obtain ⟨t',ht⟩ := rechart t (e := e) (fun i => (he i).1)
  have hq : MapsTo q (drill H X.pts u) (drill H Y.pts v) :=
    fun _ h => (heq h).symm ▸ hf.maps h
  obtain ⟨hm,hA,hB⟩ := saturation t' r hk (ht.symm ▸ hq) a g hg hg'
  rw [ht] at hB
  have hext := hf.extend (ht ▸ off_locus (M := X.pts) (u := fun i => u i ∘ e i) hk)
    (off_locus hk) ho hx.1 hconn hm hs
    (compact_locus t' (hk.trans inside_subset) hK).isClosed
    (compact_locus r (hk.trans inside_subset) hK).isClosed
    hA hl heq (fun x h => (hB x h).mp)
  exact ⟨q,e,he,heq,hg',hs,hm,hext,
    hext.pullback (by rw [← ht]; exact off_locus hk) (off_locus hk)
      (fun x h => hB x h.1)⟩

end Brunnian.Branched
