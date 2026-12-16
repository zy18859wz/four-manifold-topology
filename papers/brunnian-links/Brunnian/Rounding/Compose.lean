module

public import Brunnian.Rounding.Wedge

/-! # Combining two supported straightenings -/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function Filter Topology

variable {N A E K L U C D : Region} {x : V}

def weaken (H : Motion false N (N \ K)) (a : K ⊆ U) : Motion false N (N \ U) where
  F := H.F
  G := H.G
  forward := H.forward
  backward := H.backward
  left := H.left
  right := H.right
  start := H.start
  fixed t ht z hz := H.fixed t ht z ⟨hz.1,fun p => hz.2 (a p)⟩

theorem preserves (H : Motion false N (N \ K)) (hx : x ∈ N) (h : x ∈ K) :
    H.last x ∈ K := by
  by_contra n
  have e := (H.top sdiff_subset).inj (H.maps hx) hx (fixed_off H (H.maps hx) n)
  exact n (e.symm ▸ h)

theorem commutes (H : Motion false N (N \ K)) (G : Motion false N (N \ L))
    (a : Disjoint K L) : EqOn (G.last ∘ H.last) (H.last ∘ G.last) N := by
  intro x hx
  rw [comp_apply,comp_apply]
  by_cases k : x ∈ K
  · rw [fixed_off G hx (disjoint_left.mp a k),
      fixed_off G (H.maps hx) (disjoint_left.mp a (preserves H hx k))]
  by_cases l : x ∈ L
  · rw [fixed_off H hx k,fixed_off H (G.maps hx) (disjoint_left.mp a.symm (preserves G hx l))]
  rw [fixed_off G hx l,fixed_off H hx k,fixed_off G hx l]

theorem post (H : Motion false N (N \ K)) (ck : IsClosed K) (sa : A ⊆ N) (se : E ⊆ N)
    (hx : x ∈ H.last '' A) (n : x ∉ K) (r : x ∈ A → Regular A E x) :
    Regular (H.last '' A) (H.last '' E) x := by
  have a := (unchanged H sa n).mp hx
  refine (r a).local a ?_ (unchanged H se n)
  filter_upwards [ck.isOpen_compl.mem_nhds n] with y hy using unchanged H sa hy

theorem combine (sa : A ⊆ N) (se : E ⊆ N)
    (ck : IsClosed K) (cl : IsClosed L) (a : Disjoint K L)
    (ku : K ⊆ U) (lu : L ⊆ U)
    (H : Motion false N (N \ K)) (G : Motion false N (N \ L))
    (h : ∀ x ∈ H.last '' A ∩ K, Regular (H.last '' A) (H.last '' E) x)
    (g : ∀ x ∈ G.last '' A ∩ L, Regular (G.last '' A) (G.last '' E) x)
    (r : ∀ x ∈ A, x ∉ K ∪ L → Regular A E x) :
    ∃ J : Motion false N (N \ U), ∀ x ∈ J.last '' A, Regular (J.last '' A) (J.last '' E) x := by
  let J := (weaken G lu).comp (weaken H ku)
  have e : EqOn J.last (G.last ∘ H.last) N := (weaken G lu).comp_last (weaken H ku)
  refine ⟨J,fun x => ?_⟩
  by_cases l : x ∈ L
  · have q := e.trans (commutes H G a)
    rw [image_congr (q.mono sa),image_congr (q.mono se),image_comp,image_comp]
    exact fun hx => post H ck ((image_mono sa).trans G.maps.image_subset)
      ((image_mono se).trans G.maps.image_subset) hx (disjoint_left.mp a.symm l)
      (fun p => g x ⟨p,l⟩)
  rw [image_congr (e.mono sa),image_congr (e.mono se),image_comp,image_comp]
  intro hx
  refine post G cl ((image_mono sa).trans H.maps.image_subset)
    ((image_mono se).trans H.maps.image_subset) hx l (fun p => ?_)
  by_cases k : x ∈ K
  · exact h x ⟨p,k⟩
  exact post H ck sa se p k (fun z => r x z (not_or.mpr ⟨k,l⟩))

theorem combine_on (sa : A ⊆ N) (se : E ⊆ N)
    (cd : Disjoint C D) (cc : IsClosed C) (dc : IsClosed D)
    (hu : IsOpen U) (m : C ∪ D ⊆ U)
    (h : ∀ V : Region, IsOpen V → C ⊆ V → RoundsOn N A E C V)
    (g : ∀ V : Region, IsOpen V → D ⊆ V → RoundsOn N A E D V)
    (r : ∀ x ∈ A, x ∉ C ∪ D → Regular A E x) :
    ∃ J : Motion false N (N \ U), ∀ x ∈ J.last '' A, Regular (J.last '' A) (J.last '' E) x := by
  obtain ⟨P,Q,hp,hq,cp,dq,dis⟩ := normal_separation cc dc cd
  obtain ⟨K,ck,sk,ku,H,b⟩ := h _ (hp.inter hu) (subset_inter cp (subset_union_left.trans m))
  obtain ⟨L,cl,sl,lu,G,c⟩ := g _ (hq.inter hu) (subset_inter dq (subset_union_right.trans m))
  exact combine sa se ck cl (dis.mono (ku.trans inter_subset_left) (lu.trans inter_subset_left))
    (ku.trans inter_subset_right) (lu.trans inter_subset_right) H G b c
    (fun _ hx q => r _ hx (fun a => q (union_subset_union sk sl a)))

end Brunnian.Bing.Bend
