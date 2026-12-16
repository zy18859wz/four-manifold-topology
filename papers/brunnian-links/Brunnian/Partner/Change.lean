module

public import Brunnian.Partner.Layout

/-!
# Replacing a compact piece

A single standard gluing operation is used. No assertion about fundamental
groups is part of that operation. We compare both outside inclusions and the
two copies of the separating boundary to calculate the induced maps.
-/

@[expose] public section
noncomputable section

namespace Brunnian
open Set Function

/-- A smooth cut-and-paste square. The outside map identifies the two
complements of the open pieces and has the prescribed value on the seam. -/
structure Replacement {A X T Y : Four} (a : Emb A X) (b : Emb T Y)
    (μ r : V → V) : Prop where
  marking : IsDiff μ (bd4 A.pts) (bd4 T.pts)
  interior : MapsTo b.f T.pts (int4 Y.pts)
  outside : IsDiff r (X.pts \ a.f '' int4 A.pts) (Y.pts \ b.f '' int4 T.pts)
  onSeam : ∀ x ∈ bd4 A.pts, r (a.f x) = b.f (μ x)
  outer : r '' bd4 X.pts = bd4 Y.pts

/-- Existence of a smooth gluing along entire boundary components.
Charts are taken in a Euclidean embedding of the resulting manifold.
The outside map is allowed to change the realization in Euclidean space. -/
def FillingTheorem : Prop :=
  ∀ {A X T : Four} (a : Emb A X), A.Compact → X.Compact → T.Compact →
    MapsTo a.f A.pts (int4 X.pts) → ∀ μ, IsDiff μ (bd4 A.pts) (bd4 T.pts) →
    ∃ (Y : Four) (b : Emb T Y) (r : V → V), Y.Compact ∧ Replacement a b μ r

namespace Partner

theorem boundary_of_param {D : Body 3} {Y : Four} (d : Emb D Y)
    (hd : IsDiff d.f D.pts (bd4 Y.pts)) (hD : Diffeomorphic D.pts seam)
    (bd : Bijective d.π) : BoundaryIso Y := by
  obtain ⟨E, hE⟩ := model_image hd
  have h' : IsDiff d.f D.pts E.pts := by rw [hE]; exact hd
  let e := Emb.ofMap D E h'.toIsEmb
  let j := Emb.incl E Y (hE.le.trans edge_subset)
  refine ⟨E, j, hE, Diffeomorphic.trans (Diffeomorphic.symm ⟨_, h'⟩) hD, rfl, ?_⟩
  exact iso_after j e (e.bijective h') (same_iso d (j.comp e) (fun _ _ => rfl) bd)

theorem boundary_marking {A : Four} (h : BoundaryIso A) : ∃ μ, Marking A μ := by
  obtain ⟨D, _, he, hD, _, _⟩ := h
  rw [he] at hD
  exact hD

variable {A X T Y : Four} {a : Emb A X} {b : Emb T Y} {μ r : V → V}

/-- Both boundary and core isomorphisms survive the operation in Lemma 2.3.
The proof only uses that both inserted and removed pieces have boundary
inclusions inducing isomorphisms, and that the old piece carries π₁. -/
theorem replacement_iso (exc : ExcisionInputs) (h : Replacement a b μ r)
    (ca : A.Compact) (ct : T.Compact) (ba : BoundaryIso A)
    (bt : BoundaryIso T) (bx : BoundaryIso X)
    (hin : MapsTo a.f A.pts (int4 X.pts)) (bi : Bijective a.π) :
    BoundaryIso Y ∧ Bijective b.π := by
  obtain ⟨W, i, hw, hi, pi, _⟩ := exterior_iso exc a ca ba hin
  obtain ⟨Z, j, hz, hj, pj, _⟩ := exterior_iso exc b ct bt h.interior
  have hr : IsDiff r W.pts Z.pts := by rw [hw, hz]; exact h.outside
  let t := Emb.ofMap W Z hr.toIsEmb
  let q := j.comp t
  have pq : Bijective q.π := iso_comp j t pj (t.bijective hr)
  have hq : q.f = r := by change j.f ∘ r = r; rw [hj, id_comp]
  constructor
  · obtain ⟨D, d, hD, hd, de, pd⟩ := bx
    have sub : D.pts ⊆ W.pts := by rw [hD, hw]; exact outside_bd_subset a hin
    let l := Emb.incl D W sub
    have pl : Bijective l.π := by
      apply iso_before i l pi
      exact same_iso d (i.comp l) (by rw [de]; exact fun x _ => (congrFun hi x).symm) pd
    apply boundary_of_param (q.comp l) _ hd (iso_comp q l pq pl)
    change IsDiff (q.f ∘ id) D.pts (bd4 Y.pts)
    rw [hq, comp_id]
    exact hr.toIsEmb.on_image sub (by rw [hD]; exact h.outer)
  · obtain ⟨D, d, hD, _, de, pd⟩ := ba
    have hsub : D.pts ⊆ A.pts := hD.le.trans edge_subset
    have ls : IsEmb a.f D.pts W.pts := by
      apply a.emb.restrict hsub
      rw [hD, hw]
      exact mapsTo_iff_image_subset.mpr (image_bd_subset a)
    let l := Emb.ofMap D W ls
    have pl : Bijective l.π := by
      apply iso_before i l pi
      apply same_iso (a.comp d) _ _ (iso_comp a d bi pd)
      intro x _
      change a.f (d.f x) = i.f (a.f x)
      rw [de, hi, id_eq, id_eq]
    have hd : IsDiff μ D.pts (bd4 T.pts) := by rw [hD]; exact h.marking
    let u := Emb.ofMap D T (emb_target hd.toIsEmb edge_subset)
    apply iso_after b u (iso_through_boundary bt u hd)
    apply same_iso (q.comp l) _ _ (iso_comp q l pq pl)
    intro x hx
    change q.f (a.f x) = b.f (μ x)
    rw [hq]
    exact h.onSeam x (hD.le hx)

end Partner
end Brunnian

