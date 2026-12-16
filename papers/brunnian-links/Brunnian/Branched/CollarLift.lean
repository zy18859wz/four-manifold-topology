module

public import Brunnian.Branched.GermPasting

/-!
# Matching two maps at one face

The relative collar theorem is applied only to a boundary-fixing
self-diffeomorphism germ. Local inverses and compact germ pasting first
produce that germ from two maps which may each have many sheets.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

/-- Relative collar uniqueness, in its boundary-fixing germ form.
A local change of coordinates fixing the boundary of a compact smooth
manifold can be continued over its interior. -/
def BoundaryGerm : Prop :=
  ∀ {H : Region}, ManifoldDim 4 H → IsCompact H →
  ∀ {r : V → V}, EqOn r id (bd4 H) → (∀ x ∈ bd4 H, NearDiff r H H x) →
  ∃ e, IsDiff e H H ∧ ∀ x ∈ bd4 H, e =ᶠ[𝓝[H] x] r

variable {H : Region} {k g : V → V}

theorem collar_lift (h : BoundaryGerm) (hm : ManifoldDim 4 H) (hc : IsCompact H)
    (hk : ∀ x ∈ bd4 H, NearDiff k H H x) (hg : ∀ x ∈ bd4 H, NearDiff g H H x)
    (he : EqOn k g (bd4 H)) :
    ∃ e, IsDiff e H H ∧ EqOn e id (bd4 H) ∧ ∀ x ∈ bd4 H, k ∘ e =ᶠ[𝓝[H] x] g := by
  choose U W hU hW hxU hu using fun i : bd4 H => hk i i.property
  choose a ha hl hr using fun i => (hu i).inverse_exists
  let r (i : bd4 H) := a i ∘ g
  have h₁ (i : bd4 H) (x : V) (hx : x ∈ bd4 H) (hxi : x ∈ U i) :
      r i x = x ∧ NearDiff (r i) H H x ∧ k ∘ r i =ᶠ[𝓝[H] x] g := by
    have h' : g x ∈ H ∩ W i := he hx ▸ (hu i).maps ⟨hx.1,hxi⟩
    have hd : NearDiff (a i) H H (g x) := ⟨_,_,hW i,hU i,h',ha i⟩
    refine ⟨(congrArg (a i) (he hx).symm).trans (hl i ⟨hx.1,hxi⟩),hd.comp (hg x hx),?_⟩
    refine (hg x hx).tendsto.eventually (p := fun z => k (a i z) = z) ?_
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hW i).mem_nhds h'.2)] with z hz hzW
    exact hr i ⟨hz,hzW⟩
  have h₂ (i j : bd4 H) (x : V) (hx : x ∈ bd4 H) (hxi : x ∈ U i) (hxj : x ∈ U j) :
      r i =ᶠ[𝓝[H] x] r j := by
    have h' (l : bd4 H) (hxl : x ∈ U l) : ∀ᶠ y in 𝓝[H] x, r l y ∈ H ∩ U i := by
      obtain ⟨eq,hl',_⟩ := h₁ l x hx hxl
      have ht := hl'.tendsto
      rw [eq] at ht
      exact ht (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hU i).mem_nhds hxi)))
    filter_upwards [h' i hxi,h' j hxj,(h₁ i x hx hxi).2.2,(h₁ j x hx hxj).2.2]
      with y hiy hjy hey hey'
    exact (hu i).inj hiy hjy (hey.trans hey'.symm)
  obtain ⟨l,hl'⟩ := paste_germs (closed_face hm hc) U r hU (fun i => (hxU i).2) h₂
  have h₃ (x : V) (hx : x ∈ bd4 H) : l x = x ∧ NearDiff l H H x ∧ k ∘ l =ᶠ[𝓝[H] x] g := by
    let i : bd4 H := ⟨x,hx⟩
    obtain ⟨eq,hn,he'⟩ := h₁ i x hx (hxU i).2
    exact ⟨(show l x = r i x from mem_of_mem_nhdsWithin hx.1 (hl' i)).trans eq,
      hn.congr (hl' i),((hl' i).fun_comp k).trans he'⟩
  obtain ⟨e,hd,h₄⟩ := h hm hc (r := l) (fun x hx => (h₃ x hx).1)
    (fun x hx => (h₃ x hx).2.1)
  refine ⟨e,hd,fun x hx => ?_,fun x hx => ((h₄ x hx).fun_comp k).trans (h₃ x hx).2.2⟩
  exact (show e x = l x from mem_of_mem_nhdsWithin hx.1 (h₄ x hx)).trans (h₃ x hx).1

end Brunnian.Branched
