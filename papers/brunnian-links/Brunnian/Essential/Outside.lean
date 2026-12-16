module

public import Brunnian.Essential.Hall
public import Brunnian.Partner.Basic

/-! # Surgery supported outside a specified submanifold -/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Subgroup

/-- Surgery in the interior preserves closedness, by compact gluing along
all newly created boundary faces. -/
def ClosedSurgery : Prop :=
  ∀ {ι : Type} [Finite ι] {X Y : Four} {u v : ι → V → V} {p : V → V},
    CircleSurgery X.pts Y.pts u v p → X.Closed → Y.Closed

/-- Transport a specified list of group elements to the *outside*, then
realize them by disjoint framed circles there. -/
theorem realize_outside (cut : ExcisionInputs) (dim : DimensionInputs)
    (realize : RealizeCircles) {A X : Four} (a : Emb A X) (hc : A.Compact)
    (bd : BoundaryIso A) (hi : MapsTo a.f A.pts (int4 X.pts)) (ho : Orientable X.pts)
    {ι : Type} [Finite ι] (x : ι → X.π) :
    ∃ u : ι → V → V, Tubes handle X.pts u ∧ (∀ t, Represents X (u t) (x t)) ∧
      ∀ t, Disjoint (u t '' handle) (a.f '' A.pts) := by
  obtain ⟨D, i, _, he, hb, hint⟩ := exterior_iso cut a hc bd hi
  let e := i.equiv hb
  obtain ⟨u, hu, hrep⟩ := realize D (dim.orient i ho) (fun t => e.symm (x t))
  refine ⟨u, ⟨fun t => (hu.emb t).restrict Subset.rfl
    (fun _ hz => (hint ((hu.emb t).maps hz)).1), hu.disjoint⟩, ?_, ?_⟩
  · intro t
    have h := (hrep t).map i
    change Represents X (i.f ∘ u t) (e (e.symm (x t))) at h
    rwa [he, id_comp, e.apply_symm_apply] at h
  · intro t
    exact disjoint_left.mpr fun _ hz => (hint ((hu.emb t).maps.image_subset hz)).2

/-- If the circle representing the image of the generator is left untouched,
the quotient group is carried isomorphically by the original cyclic group. -/
theorem keep_one_generator {G H K : Type} [Group G] [Group H] [Group K] {ι : Type}
    (e : Zed ≃* G) (a : G →* H) (b : FreeGroup ι ≃* H) (i : ι)
    (ha : a (e zGen) = b (FreeGroup.of i)) (q : H →* K) (hs : Surjective q)
    (hk : q.ker = normalClosure (range fun j : {j // j ≠ i} => b (FreeGroup.of j.val))) :
    Bijective (q.comp a) := by
  have hker : q.ker = CoverGroups.killedBasis b {k | k ≠ i} := by
    rw [hk, CoverGroups.killedBasis]
    apply congrArg normalClosure
    ext z
    exact ⟨fun ⟨j,h⟩ => ⟨j.val,j.property,h⟩, fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩
  obtain ⟨c, hc⟩ := CoverGroups.quotient_keep_one b i
  let t := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hs)
  let r := e.symm.trans (c.trans t)
  have h : q.comp a = r.toMonoidHom := by
    apply cyclic_ext e
    change q (a (e zGen)) = t (c (e.symm (e zGen)))
    rw [ha, e.symm_apply_apply]
    change q _ = t (c (Multiplicative.ofAdd 1))
    rw [hc]
    rfl
  rw [h]
  exact r.bijective

theorem Emb.factor_bijective {A X D : Four} (a : Emb A X) (ha : Bijective a.π)
    (j : Emb D X) (hj : j.f = _root_.id) (hb : Bijective j.π) (hd : MapsTo a.f A.pts D.pts) :
    ∃ b : Emb A D, b.f = a.f ∧ Bijective b.π := by
  let b := Emb.ofMap A D (a.emb.restrict Subset.rfl hd)
  refine ⟨b,rfl,Partner.iso_before j b hb ?_⟩
  exact Partner.same_iso a (j.comp b) (fun x _ => (congrFun hj (a.f x)).symm) ha

/-- The copy of A survives a partial surgery and avoids the full remaining tube. -/
theorem survive_partial (P : SurgeryInputs) {A X Y : Four} (a : Emb A X)
    (e : Zed ≃* A.π) {ι : Type} [Fintype ι] (b : FreeGroup ι ≃* X.π) (i : ι)
    (ha : a.π (e zGen) = b (FreeGroup.of i))
    {u : ι → V → V} (hu : Tubes handle X.pts u)
    (hx : ∀ j, Represents X (u j) (b (FreeGroup.of j)))
    (hd : ∀ j, Disjoint (u j '' handle) (a.f '' A.pts))
    {v : {j // j ≠ i} → V → V} {p : V → V}
    (h : CircleSurgery X.pts Y.pts (fun j : {j // j ≠ i} => u j.val) v p) :
    ∃ k : Emb A Y, Bijective k.π ∧
      MapsTo k.f A.pts (Y.pts \ p '' (u i '' int4 handle)) := by
  let U := fun j : {j // j ≠ i} => u j.val
  have h₀ : MapsTo a.f A.pts (drill handle X.pts U) := by
    intro z hz
    refine mem_drill.mpr ⟨a.emb.maps hz, fun j hmem => ?_⟩
    exact disjoint_left.mp (hd j.val) ((image_mono inside_subset) hmem) ⟨z,hz,rfl⟩
  obtain ⟨q,k,hs,hk,hf,hπ⟩ := surgery_away P h
    (fun j : {j // j ≠ i} => b (FreeGroup.of j.val)) (fun j => hx j.val) a h₀
  refine ⟨k, hπ.symm ▸ keep_one_generator e a.π b i ha q hs hk, ?_⟩
  intro z hz
  refine ⟨k.emb.maps hz, ?_⟩
  rintro ⟨y,hy,hpy⟩
  rw [hf] at hpy
  have hi : u i '' handle ⊆ drill handle X.pts U :=
    hu.omitted (S := {j | j ≠ i}) (by simp)
  have he : y = a.f z := h.outside.inj (hi (image_mono inside_subset hy)) (h₀ hz) hpy
  exact disjoint_left.mp (hd i) (image_mono inside_subset hy) ⟨z,hz,he.symm⟩

/-- Drill the one remaining framed circle. The collar compression goes
from a compact copy of H to its own interior. -/
theorem drill_last (P : SurgeryInputs) (std : ProductInputs) (cl : ClosedSurgery)
    {A X Y : Four} (hc : X.Closed) {ι : Type} [Fintype ι] {u : ι → V → V}
    (hu : Tubes handle X.pts u) (i : ι)
    {v : {j // j ≠ i} → V → V} {p : V → V}
    (h : CircleSurgery X.pts Y.pts (fun j : {j // j ≠ i} => u j.val) v p)
    (k : Emb A Y) (hk : Bijective k.π)
    (ha : MapsTo k.f A.pts (Y.pts \ p '' (u i '' int4 handle)))
    (hm : Diffeomorphic (Y.pts \ p '' (u i '' int4 handle)) handle) :
    IntoHandle A := by
  have hi : u i '' handle ⊆ drill handle X.pts (fun j : {j // j ≠ i} => u j.val) :=
    hu.omitted (S := {j | j ≠ i}) (by simp)
  have hY := cl h hc
  have hnew : Tubes handle Y.pts (fun _ : Unit => p ∘ u i) := by
    refine ⟨fun _ => ?_, fun j l hne => (hne (Subsingleton.elim j l)).elim⟩
    rw [show int4 Y.pts = Y.pts from Body.int_eq_of_closed hY]
    exact (h.outside.toIsEmb.restrict Subset.rfl (fun _ hz => drill_subset (h.outside.maps hz))).comp
      ((hu.emb i).restrict Subset.rfl (image_subset_iff.mp hi))
  obtain ⟨D,j,hD,hj,hπ⟩ := P.drillIso Y hnew
  rw [drill_single] at hD
  have hs : (p ∘ u i) '' int4 handle = p '' (u i '' int4 handle) :=
    (image_image p (u i) (int4 handle)).symm
  rw [hs] at hD
  obtain ⟨r, _, hr⟩ := k.factor_bijective hk j hj hπ (hD.symm ▸ ha)
  obtain ⟨I,_,s,hI,_,_,hs⟩ := std.collar D
  refine ⟨I,s.comp r,?_,hs.comp hr⟩
  rw [hI,hD]
  exact hm.inside 4

end Brunnian
