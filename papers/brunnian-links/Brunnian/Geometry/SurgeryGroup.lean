module

public import Brunnian.Geometry.Surgery
public import Brunnian.Geometry.Restriction
public import Brunnian.Geometry.Excision
public import Brunnian.Geometry.Cover
public import Brunnian.CoverGroups.QuotientBasis

/-!
# The fundamental group of a framed surgery

The standard geometric inputs are stated for arbitrary compact families of
tubes in connected smooth four-manifolds. No input refers to an essential
embedding, a satellite, an axis word, or the cyclic surgery invariant.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Function Set Subgroup

/-- Collar compression, the elementary products, and invariance of the class
of embedded manifolds under diffeomorphism. -/
structure ProductInputs : Prop where
  seamGroup : ∀ (D : Body 3), Diffeomorphic D.pts seam → Nonempty (Zed ≃* D.π)
  openHandle : Diffeomorphic (int4 handle) cylinder
  product : ∃ (C J : Four) (j : Emb C J), C.pts = cylinder ∧ J.pts = product13 ∧
    J.Closed ∧ Bijective j.π
  sphereUnit : ∀ (X : Four), X.Closed →
    ∃ S : Four, S.pts = sphere 4 ∧ S.Closed ∧ IsSum X.pts S.pts X.pts
  collar : ∀ (X : Four), ∃ (I : Four) (e : Emb I X) (r : Emb X I),
    I.pts = int4 X.pts ∧ e.f = id ∧ Bijective e.π ∧ Bijective r.π

theorem BoundaryIso.cyclic {X : Four} (h : BoundaryIso X) (P : ProductInputs) :
    Nonempty (Zed ≃* X.π) := by
  obtain ⟨D,i,_,hD,_,hi⟩ := h
  obtain ⟨e⟩ := P.seamGroup D hD
  exact ⟨e.trans (i.equiv hi)⟩

/-- Separable facts about classical connected smooth covering spaces.
The lift of an embedding is an embedding, by local smoothness of lifts and
the inverse on the original image. Whiskers may be lifted as well. -/
structure CoverInputs : Prop where
  classify : ∀ (Y : Four) (G : Subgroup Y.π), G.FiniteIndex →
    ∃ (X : Four) (p : Cover X Y), p.FinitelySheeted ∧ p.π.range = G
  injective : ∀ {X Y : Four} (p : Cover X Y), Injective p.π
  lift : ∀ {X Y A : Four} (p : Cover X Y) (i : Emb A Y), i.π.range ≤ p.π.range →
    ∃ j : Emb A X, EqOn (p.f ∘ j.f) i.f A.pts ∧ p.π.comp j.π = i.π

/-- General position for one-dimensional submanifolds in dimension four,
with a choice of product normal coordinates in an orientable ambient space. -/
def RealizeCircles : Prop :=
  ∀ (X : Four), Orientable X.pts → ∀ {ι : Type} [Finite ι] (x : ι → X.π),
    ∃ u : ι → V → V, Tubes handle X.pts u ∧ ∀ i, Represents X (u i) (x i)

/-- An embedding between four-manifolds takes interior to interior, and
orientability pulls back to an embedded codimension-zero submanifold. -/
structure DimensionInputs : Prop where
  interior : ∀ {X Y : Four} (i : Emb X Y), MapsTo i.f (int4 X.pts) (int4 Y.pts)
  orient : ∀ {X Y : Four} (_i : Emb X Y), Orientable Y.pts → Orientable X.pts
  orientCover : ∀ {X Y : Four} (_p : Cover X Y), Orientable Y.pts → Orientable X.pts
  jOriented : ∀ {s : ℕ} {X : Four}, IsJ s X → Orientable X.pts

/-- If the exterior of a family of circles is included in the original
manifold and in the surgery result, the first map is an isomorphism on
fundamental groups and the second kills precisely the attaching circles.
The first clause is general position in codimension three, the second is
Seifert–van Kampen for the attachments of the simply connected caps. -/
structure SurgeryInputs : Prop where
  construct : ∀ {ι : Type} [Finite ι] (X : Four) {u : ι → V → V},
    Tubes handle X.pts u → ∃ Y : Four, ∃ v p, CircleSurgery X.pts Y.pts u v p
  drillIso : ∀ {ι : Type} [Finite ι] (X : Four) {u : ι → V → V},
    Tubes handle X.pts u → ∃ (D : Four) (i : Emb D X),
      D.pts = drill handle X.pts u ∧ i.f = id ∧ Bijective i.π
  vanKampen : ∀ {ι : Type} [Finite ι] {X Y : Four} {u v : ι → V → V} {p : V → V},
    CircleSurgery X.pts Y.pts u v p →
    ∀ {D : Four} (i : Emb D X), D.pts = drill handle X.pts u → i.f = id →
    ∀ (j : Emb D Y), j.f = p →
    ∀ x : ι → D.π, (∀ t, Represents X (u t) (i.π (x t))) →
    Surjective j.π ∧ j.π.ker = normalClosure (range x)

open CategoryTheory in
theorem Induces.conj {a b : ℕ} {X : Body a} {Y : Body b} {f : V → V} {φ : X.π →* Y.π}
    (h : Induces X Y f φ) (w : Y.π) :
    Induces X Y f ((MulAut.conj w).toMonoidHom.comp φ) := by
  obtain ⟨F, hf, e, he⟩ := h
  let u : Y.obj ≅ Y.obj := (Groupoid.isoEquivHom _ _).symm w.asHom
  refine ⟨F, hf, e ≪≫ u, fun x => ?_⟩
  rw [Iso.trans_conj, he]
  change u.conj (φ x) = w * φ x * w⁻¹
  apply End.ext
  simp only [Iso.conj_apply_asHom, End.mul_asHom]
  rfl

section Surgery
variable {X Y : Four} {ι : Type} [Finite ι] {u v : ι → V → V} {p : V → V}

/-- The actual map on groups obtained by crossing the common exterior. -/
theorem surgery_quotient (P : SurgeryInputs) (h : CircleSurgery X.pts Y.pts u v p)
    (x : ι → X.π) (hx : ∀ t, Represents X (u t) (x t)) :
    ∃ (D : Four) (i : Emb D X) (j : Emb D Y) (q : X.π →* Y.π),
      D.pts = drill handle X.pts u ∧ i.f = id ∧ j.f = p ∧ Bijective i.π ∧
      Surjective q ∧ q.ker = normalClosure (range x) ∧ ∀ z, j.π z = q (i.π z) := by
  obtain ⟨D, i, hd, hi, hπ⟩ := P.drillIso X h.old
  let j : Emb D Y := Emb.ofMap D Y (f := p) (by
    rw [hd]
    exact h.outside.toIsEmb.restrict Subset.rfl
      (fun _ hz => drill_subset (h.outside.maps hz)))
  let e := i.equiv hπ
  obtain ⟨hs, hk⟩ := P.vanKampen h i hd hi j rfl (fun t => e.symm (x t)) (by
    intro t
    change Represents X (u t) (e (e.symm (x t)))
    rw [e.apply_symm_apply]
    exact hx t)
  refine ⟨D, i, j, j.π.comp e.symm.toMonoidHom, hd, hi, rfl, hπ,
    hs.comp e.symm.surjective, ?_, fun z => ?_⟩
  · rw [← MonoidHom.comap_ker, hk]
    have he : e.symm ⁻¹' range (fun t => e.symm (x t)) = range x := by
      ext z
      simp only [mem_preimage, mem_range, e.symm.injective.eq_iff]
    exact (Subgroup.comap_normalClosure _ e.symm).symm.trans (congrArg normalClosure he)
  · change j.π z = j.π (e.symm (e z))
    rw [e.symm_apply_apply]

/-- Map a disjoint submanifold through surgery and keep track of its entire
based fundamental group. -/
theorem surgery_away (P : SurgeryInputs) (h : CircleSurgery X.pts Y.pts u v p)
    (x : ι → X.π) (hx : ∀ t, Represents X (u t) (x t))
    {A : Four} (a : Emb A X) (ha : MapsTo a.f A.pts (drill handle X.pts u)) :
    ∃ (q : X.π →* Y.π) (b : Emb A Y), Surjective q ∧ q.ker = normalClosure (range x) ∧
      b.f = p ∘ a.f ∧ b.π = q.comp a.π := by
  obtain ⟨D, i, j, q, hd, hi, hj, hπ, hs, hk, hq⟩ := surgery_quotient P h x hx
  let c : Emb A D := Emb.ofMap A D (f := a.f)
    (a.emb.restrict Subset.rfl (hd.symm ▸ ha))
  have he : Induces A X a.f (i.π.comp c.π) := by
    have := (i.comp c).induced
    change Induces A X (i.f ∘ a.f) (i.π.comp c.π) at this
    rwa [hi] at this
  obtain ⟨w, hw⟩ := he.conjugate a.induced
  have hc : Induces A Y (p ∘ a.f) (j.π.comp c.π) := by
    have := (j.comp c).induced
    change Induces A Y (j.f ∘ a.f) (j.π.comp c.π) at this
    rwa [hj] at this
  have heq : q.comp a.π = (MulAut.conj (q w)).toMonoidHom.comp (j.π.comp c.π) := by
    apply MonoidHom.ext
    intro z
    change q (a.π z) = q w * j.π (c.π z) * (q w)⁻¹
    rw [hw, map_mul, map_mul, map_inv, hq]
    rfl
  have hb : IsEmb (p ∘ a.f) A.pts Y.pts := by
    rw [← hj]
    exact (j.comp c).emb
  refine ⟨q, ⟨_, q.comp a.π, hb, ?_⟩, hs, hk, rfl, rfl⟩
  rw [heq]
  exact hc.conj (q w)

end Surgery
end Brunnian
