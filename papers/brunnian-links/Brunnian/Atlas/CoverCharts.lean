module

public import Brunnian.Atlas.CoverTransfer

/-!
# Chart restrictions, interior and boundary for local diffeomorphisms

Charts are smooth in both directions. Passing to the two centered
charts reduces interior preservation to the relative-open lemma
for the models. This works before embedding a covering space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function

variable {n m k : ℕ} {E F G : Type}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {A : Atlas n E} {B : Atlas m F} {D : Atlas k G}

namespace Atlas

theorem Diffeomorphism.restrict {p : E → F} {s u : Set E} {t v : Set F}
    (h : A.Diffeomorphism B p s t) (hs : u ⊆ s) (hv : p '' u = v) :
    A.Diffeomorphism B p u v := by
  obtain ⟨g,hg,sg⟩ := h.inverse
  exact ⟨⟨image_subset_iff.mp hv.le,h.smooth.mono hs,g,fun _ hx => hg (hs hx),
    sg.mono (image_mono hs)⟩,hv.ge⟩

theorem Diffeomorphism.trans_charts {e : OpenPartialHomeomorph E F}
    {r : OpenPartialHomeomorph F G} (he : A.Diffeomorphism B e e.source e.target)
    (hr : B.Diffeomorphism D r r.source r.target) :
    A.Diffeomorphism D (e.trans r) (e.trans r).source (e.trans r).target := by
  have hl := he.restrict (show (e.trans r).source ⊆ e.source from inter_subset_left)
    (e.image_trans_source r)
  have ht : r '' (e.target ∩ r.source) = (e.trans r).target := by
    rw [e.trans_target'',inter_comm]
  exact (hr.restrict inter_subset_right ht).comp hl

theorem chart_pair (A : Atlas n E) (i : E) :
    A.Diffeomorphism (native (A.model i)) (A.chart i)
      (A.chart i).source (A.chart i).target ∧
    (native (A.model i)).Diffeomorphism A (A.chart i).symm
      (A.chart i).target (A.chart i).source := by
  let e := A.chart i
  let M := native (A.model i)
  have hs : A.Smooth M e e.source := by
    refine ⟨e.continuousOn,fun j _ => ?_⟩
    obtain ⟨u,hu,eu⟩ := A.transition j i
    exact ⟨u,hu.mono (image_mono (fun _ hx => ⟨hx.1.2,hx.1.1⟩)),
      fun x hx => eu x ⟨hx.1.2,hx.1.1⟩⟩
  have ht : M.Smooth A e.symm e.target := by
    refine ⟨e.continuousOn_symm,fun l j => ?_⟩
    obtain ⟨u,hu,eu⟩ := A.transition i j
    have hm : MapsTo e.symm (M.overlap A e.symm e.target l j)
        (e.source ∩ (A.chart j).source) :=
      fun _ hx => ⟨e.map_target hx.1.1,hx.2⟩
    have eq (x) (hx : x ∈ e.target) : A.coord i (e.symm x) = M.coord l x :=
      congrArg Subtype.val (e.right_inv hx)
    refine ⟨u,hu.mono ?_,fun x hx => ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,hm hx,eq x hx.1.1⟩
    · rw [← eq x hx.1.1]
      exact eu _ (hm hx)
  exact ⟨⟨⟨e.mapsTo,hs,e.symm,fun _ hx => e.left_inv hx,ht.mono e.mapsTo.image_subset⟩,
      e.image_source_eq_target.ge⟩,
    ⟨⟨e.symm.mapsTo,ht,e,fun _ hx => e.right_inv hx,hs.mono e.symm.mapsTo.image_subset⟩,
      e.symm.image_source_eq_target.ge⟩⟩

theorem native_inside_iff {X Y : Body n} {f : OpenPartialHomeomorph X.pts Y.pts}
    (h : (native X).Diffeomorphism (native Y) f f.source f.target)
    {x : X.pts} (hx : x ∈ f.source) :
    x.val ∈ inside n X.pts ↔ (f x).val ∈ inside n Y.pts := by
  let P := Realization.native X
  let Q := Realization.native Y
  let a := P.express Q f
  have hd : IsDiff a (Subtype.val '' f.source) (Subtype.val '' f.target) :=
    (P.diff_iff Q (fun z _ => P.express_apply Q f z)).mp h
  obtain ⟨U,hU,eU⟩ := relative_open f.open_source
  obtain ⟨W,hW,eW⟩ := relative_open f.open_target
  rw [eU,eW] at hd
  have h₁ : x.val ∈ X.pts ∩ U := eU.le (mem_image_of_mem _ hx)
  have h₂ : a x.val = (f x).val := P.express_apply Q f x
  have key : x.val ∈ inside n (X.pts ∩ U) ↔ a x.val ∈ inside n (Y.pts ∩ W) :=
    and_congr (iff_of_true h₁ (hd.maps h₁)) (hd.modeledAt_iff h₁)
  rw [Partner.inside_inter_open _ _ hU,Partner.inside_inter_open _ _ hW] at key
  rw [← h₂]
  exact ⟨fun hx => (key.mp ⟨hx,h₁.2⟩).1,fun hy => (key.mpr ⟨hy,(hd.maps h₁).2⟩).1⟩

variable {B : Atlas n F} {p : E → F}

theorem LocalDiff.interior_iff (h : A.LocalDiff B p) (x : E) :
    x ∈ A.interior ↔ p x ∈ B.interior := by
  obtain ⟨U,W,hU,hW,hx,hd⟩ := h x
  let e := hd.partialHomeo hU hW
  have he : A.Diffeomorphism B e e.source e.target := hd
  let t := ((A.chart x).symm.trans e).trans (B.chart (p x))
  have ht := ((A.chart_pair x).2.trans_charts he).trans_charts (B.chart_pair (p x)).1
  have eq : e ((A.chart x).symm (A.chart x x)) = p x := congrArg p
    ((A.chart x).left_inv (A.center x))
  have hs : A.chart x x ∈ t.source := by
    refine ⟨⟨(A.chart x).map_source (A.center x),?_⟩,?_⟩
    · change (A.chart x).symm (A.chart x x) ∈ U
      rwa [(A.chart x).left_inv (A.center x)]
    · change e ((A.chart x).symm (A.chart x x)) ∈ (B.chart (p x)).source
      rw [eq]
      exact B.center _
  have k := native_inside_iff ht hs
  change (A.chart x x).val ∈ inside n (A.model x).pts ↔
    (B.chart (p x) (e ((A.chart x).symm (A.chart x x)))).val ∈ inside n (B.model (p x)).pts at k
  rw [eq] at k
  exact k

theorem LocalDiff.boundary_iff (h : A.LocalDiff B p) (x : E) :
    x ∈ A.boundary ↔ p x ∈ B.boundary := (h.interior_iff x).not

end Atlas

/-- A parametrization by a model yields an actual realization in that
model, with its given basepoint. -/
def Realization.parametrized (M : Body n) {f : M.pts → E}
    (h : (Atlas.native M).Diffeomorphism A f univ univ) : Realization A where
  body := M
  identify := h.homeo
  compat i := by
    let P := Realization.native M
    let Q := Realization.native (A.model i)
    let g := A.chart i ∘ f
    have hd := h.restrict_image (f ⁻¹' (A.chart i).source)
    rw [image_preimage_eq_inter_range,(surjOn_univ.mp h.onto).range_eq,inter_univ] at hd
    exact ⟨P.express Q g,(P.diff_iff Q (fun x _ => P.express_apply Q g x)).mp
      ((A.chart_pair i).1.comp hd),fun x _ => P.express_apply Q g x⟩

end Brunnian.Classifying
