module

public import Brunnian.Links.Models

/-!
# Normal coordinates, cutting and filling

Background results are stated on arbitrary families of disjoint tubes.
The unlink and satellite calculations use the resulting concrete diagrams.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function ContinuousMap

/-- Standard normal bundle and collar theorems. Trivial normal bundle in
the second field uses vanishing self-intersection in the four-sphere.
The cut and fill fields concern general closed connected four-manifolds. -/
structure LinkInputs : Prop where
  round : ∃ S : Four, S.pts = sphere 4 ∧ S.Closed ∧ Subsingleton S.π
  tubular : ∀ {ι : Type} [Finite ι] {L : ι → Region}, SphereSystem L (sphere 4) →
    ∃ u, Tubes cap (sphere 4) u ∧ ∀ i, u i '' belt = L i
  cut : ∀ {ι : Type} [Finite ι] {M : Four}, M.Closed →
    ∀ {u : ι → V → V}, Tubes cap M.pts u →
      ∃ X O : Four, X.pts = drill cap M.pts u ∧ O.pts = M.pts \ ⋃ i, u i '' belt ∧
        X.Compact ∧ bd4 X.pts = ⋃ i, u i '' seam
  fill : ∀ {ι : Type} [Finite ι] {M : Four}, M.Closed →
    ∀ {u : ι → V → V}, Tubes cap M.pts u →
      ∃ (Y : Four) (v : ι → V → V) (p : V → V), Y.Closed ∧ CircleSurgery Y.pts M.pts v u p
  collar : ∀ {ι : Type} [Finite ι] {M : Four}, M.Closed →
    ∀ {u : ι → V → V}, Tubes cap M.pts u →
      Diffeomorphic (int4 (drill cap M.pts u)) (M.pts \ ⋃ i, u i '' belt) ∧
      ∃ e : ↥(drill cap M.pts u) ≃ₕ ↥(M.pts \ ⋃ i, u i '' belt), ∀ x, (e x).val = x.val

/-- The boundary faces of the standard products, disk isotopy, and existence
of a smooth circle model. -/
structure LinkShapes : Prop where
  capFace : bd4 cap = seam
  capCompact : IsCompact cap
  diskFace : edge 3 (disk 3) = sphere 2
  circle : ∃ C : Body 1, C.pts = sphere 1
  move : DiskIsotopy

variable {ι : Type} [Finite ι] {Y : Four} {u v : ι → V → V} {p : V → V}

theorem link_of_surgery (P : LinkInputs) (hc : Y.Closed)
    (h : CircleSurgery Y.pts (sphere 4) v u p) :
    ∃ D : LinkData ι, D.Y = Y ∧ D.u = u ∧ D.v = v ∧ D.p = p := by
  obtain ⟨S,hS,c,_⟩ := P.round
  obtain ⟨X,O,hX,hO,hcX,hb⟩ := P.cut c (u := u) (by rw [hS]; exact h.new)
  rw [hS] at hX hO
  exact ⟨⟨u,X,O,Y,v,p,hX,hO,h,hcX,hc,hb⟩,rfl,rfl,rfl,rfl⟩

theorem link_of_tubes (P : LinkInputs) (hu : Tubes cap (sphere 4) u) :
    ∃ D : LinkData ι, D.u = u := by
  obtain ⟨S,hS,c,_⟩ := P.round
  obtain ⟨M,w,r,hM,h⟩ := P.fill c (u := u) (by rw [hS]; exact hu)
  rw [hS] at h
  obtain ⟨D,_,he,_⟩ := link_of_surgery P hM h
  exact ⟨D,he⟩

theorem link_of_system (P : LinkInputs) {L : ι → Region} (h : SphereSystem L (sphere 4)) :
    ∃ D : LinkData ι, D.L = L := by
  obtain ⟨u,hu,he⟩ := P.tubular h
  obtain ⟨D,rfl⟩ := link_of_tubes P hu
  exact ⟨D,funext he⟩

theorem LinkInputs.sphere_interior (P : LinkInputs) : int4 (sphere 4) = sphere 4 := by
  obtain ⟨S,hS,c,_⟩ := P.round
  rw [← hS]
  exact Body.int_eq_of_closed c

namespace LinkData

variable (D : LinkData ι)

theorem collar (P : LinkInputs) :
    Diffeomorphic (int4 D.X.pts) D.O.pts ∧
      ∃ e : D.X.pts ≃ₕ D.O.pts, ∀ x, (e x).val = x.val := by
  obtain ⟨S,hS,c,_⟩ := P.round
  have h := P.collar c (u := D.u) (by rw [hS]; exact D.tubes)
  rw [hS,← D.Xpts,← D.Opts] at h
  exact h

theorem in_open (P : LinkInputs) (face : bd4 cap = seam) :
    ∃ i : Emb D.X D.O, i.f = id ∧ Bijective i.π := by
  obtain ⟨e,he⟩ := (D.collar P).2
  let i := Emb.incl D.X D.O (D.exterior_open face)
  exact ⟨i,rfl,Partner.iso_of_equivalence i e he⟩

theorem open_basis (P : LinkInputs) (face : bd4 cap = seam) (hb : D.HasBasis) :
    ∃ b : FreeGroup ι ≃* D.O.π, MeridianBasis D.O D.u b := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨i,hi,hπ⟩ := D.in_open P face
  refine ⟨b.trans (i.equiv hπ),fun j => ?_⟩
  exact ((hb j).map i).congr (by rw [hi,id_comp]; exact fun _ _ => rfl)

omit [Finite ι] in
theorem oriented (P : LinkInputs) (dim : DimensionInputs) : Orientable D.X.pts := by
  obtain ⟨S,hS,c,_⟩ := P.round
  have h : IsJ 0 S := ⟨c,by rw [WithHandles,hS]⟩
  exact dim.orient (Emb.incl D.X S (D.exterior_sub.trans hS.ge)) (dim.jOriented h)

theorem sublink (P : LinkInputs) (A : Set ι) :
    ∃ C : LinkData A, C.u = fun i : A => D.u i.val := link_of_tubes P (D.tubes.subfamily A)

end LinkData
end Brunnian
