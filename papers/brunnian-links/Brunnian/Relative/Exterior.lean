module

public import Brunnian.Relative.Group

/-!
# Compact disk exteriors and their interiors

Removing a product tube over a neat disk produces a manifold with
corners. Its smoothing and the radial collar comparison are separate
from all statements concerning the satellite. In particular, none of
the background results specifies a map to the spherical complement.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits ContinuousMap

/-- Smooth tubular neighborhoods of disjoint neat disks, chosen away
from a closed set. The normal bundles are trivial over the disks.
Hirsch, Differential Topology, chapter 4 §6. -/
def DiskNeighborhoods : Prop :=
  ∀ {ι : Type} [Finite ι] {L : ι → Region}, PositiveDisks L →
    ∀ C : Region, IsClosed C → Disjoint C (⋃ i, L i) →
      ∃ u, DiskTubes L u ∧ Disjoint C (⋃ i, u i '' block)

/-- Radial collar comparison for a system of product neighborhoods.
The compact complement includes by a homotopy equivalence. On interiors
the comparison is by a smooth change of radial coordinate. -/
def DiskCollars : Prop :=
  ∀ {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V}, DiskTubes L u →
    Diffeomorphic (int4 (raw u)) (int4 plus \ ⋃ i, L i) ∧
      ∃ e : ↥(raw u) ≃ₕ ↥(plus \ ⋃ i, L i), ∀ x, (e x).val = x.val

/-- Inward rounding of a compact right-angled corner, supported away
from a prescribed compact subset of the interior. The small rounding
retains the homotopy type by inclusion. -/
def CornerRounding : Prop :=
  ∀ {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V}, DiskTubes L u →
    ∀ C : Region, IsCompact C → C ⊆ int4 (raw u) →
    ∃ Z : Four, Rounding (raw u) (corners u) Z ∧ C ⊆ int4 Z.pts ∧
      ∃ e : Z.pts ≃ₕ ↥(raw u), ∀ x, (e x).val = x.val

structure ExteriorInputs : Prop where
  collars : DiskCollars
  rounding : CornerRounding

variable {ι : Type} [Finite ι] {L Δ : ι → Region} {C : Region}

/-- A general tubular neighborhood theorem yields the componentwise
property used here, by applying it to each singleton. -/
theorem DiskNeighborhoods.local_tubes (P : DiskNeighborhoods) (h : PositiveDisks L) :
    LocalTubes L := by
  intro i W hw sub
  let A : Set ι := {i}
  have d : Disjoint Wᶜ (⋃ j : A, L j) := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    have e : (j : ι) = i := j.property
    rw [e] at hj
    exact hx (sub hj)
  obtain ⟨u,b,a⟩ := P (h.subfamily A) _ hw.isClosed_compl d
  let j : A := ⟨i,rfl⟩
  refine ⟨u j,b.emb j,b.center j,b.proper j,?_⟩
  intro z hz
  by_contra hn
  exact disjoint_left.mp a hn (mem_iUnion.mpr ⟨j,mem_image_of_mem _ hz⟩)

theorem interior_free {u : ι → V → V} (h : DiskTubes L u)
    (hs : C ⊆ int4 plus) (hd : Disjoint C (⋃ i, u i '' block)) : C ⊆ int4 (raw u) := by
  have hc := isCompact_iUnion fun i => compact_block.image_of_continuousOn
    (h.emb i).smooth.continuousOn
  intro x hx
  apply Partner.inside_of_agree (hs hx) hc.isClosed.isOpen_compl (disjoint_left.mp hd hx)
  ext z
  have he : (⋃ i, u i '' normalOpen) ⊆ ⋃ i, u i '' block :=
    iUnion_mono (fun _ => image_mono (show normalOpen ⊆ block from fun _ hx => hx.1))
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun p => h.2 (he p)⟩,h.2⟩⟩

/-- Choose and round the exterior while retaining a prescribed compact
set. The map to the full disk complement is the literal inclusion. -/
theorem rounded_exterior_of_tubes (P : ExteriorInputs) (hc : IsCompact C)
    (hs : C ⊆ int4 plus \ ⋃ i, L i) (h : PositiveDisks L) (q : LocalTubes L)
    {B : Four} (hB : B.pts = plus \ ⋃ i, L i) :
    ∃ (Z : Four) (u : ι → V → V) (i : Emb Z B), DiskTubes L u ∧
      Rounding (raw u) (corners u) Z ∧ C ⊆ int4 Z.pts ∧ i.f = id ∧ Bijective i.π ∧
      Diffeomorphic (int4 Z.pts) (int4 plus \ ⋃ i, L i) := by
  have hd : Disjoint C (⋃ i, L i) := disjoint_left.mpr fun _ hx => (hs hx).2
  obtain ⟨u,hu,free⟩ := q.neighborhoods h C hc.isClosed hd
  obtain ⟨Z,hz,hin,a,ha⟩ := P.rounding hu C hc
    (interior_free hu (hs.trans sdiff_subset) free)
  obtain ⟨hi,hb'⟩ := P.collars hu
  rw [← hB] at hb'
  obtain ⟨b,hb⟩ := hb'
  have sub : Z.pts ⊆ B.pts := by
    intro x hx
    have eq : (b (a ⟨x,hx⟩)).val = x := (hb _).trans (ha _)
    exact eq ▸ (b (a ⟨x,hx⟩)).property
  let i := Emb.incl Z B sub
  obtain ⟨f,_,hf,_⟩ := hz.round
  exact ⟨Z,u,i,hu,hz,hin,rfl,
    Partner.iso_of_equivalence i (a.trans b) (fun x => (hb _).trans (ha x)),
    Diffeomorphic.trans (Diffeomorphic.symm ⟨f,hf⟩) hi⟩

/-- Arbitrary positive systems under the general neighborhood theorem. -/
theorem rounded_exterior (P : ExteriorInputs) (N : DiskNeighborhoods) (hc : IsCompact C)
    (hs : C ⊆ int4 plus \ ⋃ i, L i) (h : PositiveDisks L)
    {B : Four} (hB : B.pts = plus \ ⋃ i, L i) :
    ∃ (Z : Four) (u : ι → V → V) (i : Emb Z B), DiskTubes L u ∧
      Rounding (raw u) (corners u) Z ∧ C ⊆ int4 Z.pts ∧ i.f = id ∧ Bijective i.π ∧
      Diffeomorphic (int4 Z.pts) (int4 plus \ ⋃ i, L i) :=
  rounded_exterior_of_tubes P hc hs h (N.local_tubes h) hB

variable {M : Four} {K : Tubed M} {w : FreeGroup ι} {U D : LinkData ι}
    {c : StandardChart Δ} {S : Satellite K w U D} {g : V → V}

/-- The compact disk exterior embeds in the spherical open complement
by a π₁-isomorphism and contains the entire compact companion exterior. -/
theorem InFront.exterior (h : InFront c S) (P : AxisChoice) (E : ExteriorInputs)
    (m : S.Matches g) :
    ∃ (Z : Four) (j : Emb Z D.O), DiskExterior (c.cut D) Z ∧ Z.Compact ∧
      Diffeomorphic (int4 Z.pts) (openDisks (c.cut D)) ∧
      j.f = id ∧ Bijective j.π ∧ K.ext.pts ⊆ int4 Z.pts := by
  obtain ⟨B,i,hB,_,hi,bi,_⟩ := h.positive_group P m
  obtain ⟨Z,u,k,hu,hz,hc,hk,bk,e⟩ := rounded_exterior_of_tubes E K.compact (h.companion_inside P m)
    (h.positive P.recognition.shapes.capFace) (h.local_tubes P) hB
  have he : displayed c.chart (c.cut D) = upper D := funext (c.cut_image D)
  refine ⟨Z,i.comp k,⟨c.cut_sub D,c.chart,u,c.diff,by rw [he]; exact hu,hz⟩,hz.compact,
    e.trans (Diffeomorphic.symm ⟨_,c.cut_complement D⟩),?_,Partner.iso_comp i k bi bk,hc⟩
  change i.f ∘ k.f = _
  rw [hi,hk,id_comp]

end Brunnian.Relative

