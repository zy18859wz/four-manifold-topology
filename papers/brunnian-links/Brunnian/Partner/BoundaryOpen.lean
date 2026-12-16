module

public import Brunnian.Partner.HalfNeighborhood
public import Brunnian.Branched.Germs

/-!
# Local invertibility of a boundary-preserving embedding

A sufficiently small chart in the target has connected interior. Near a
boundary-preserving embedding its intersection with the image of a compact
source neighborhood is both closed and open there. Density then recovers
the entire target chart.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology Branched

variable {n : ℕ} {X Y U P A K O : Region} {x : V} {f : V → V}

theorem fill_chart (my : ManifoldDim n Y) (ho : IsOpen O)
    (hp : IsPreconnected (inside n Y ∩ O))
    (ca : IsClosed A) (ay : A ⊆ Y)
    (ne : (inside n A ∩ O).Nonempty) (loc : (inside n Y ∩ O) ∩ A ⊆ inside n A) :
    Y ∩ O ⊆ A := by
  obtain ⟨Z,hz,e⟩ := relative_inside ay my
  obtain ⟨x,hx,hxO⟩ := ne
  have na : ((inside n Y ∩ O) ∩ A).Nonempty :=
    ⟨x,⟨subset_inside ay my hx,hxO⟩,hx.1⟩
  have h : inside n Y ∩ O ⊆ A := by
    intro y hy
    by_contra a
    have c : inside n Y ∩ O ⊆ A ∪ Zᶜ := fun z hz =>
      or_iff_not_imp_right.mpr fun g => (e.ge ⟨hz.1.1,not_not.mp g⟩).1
    have b : ((inside n Y ∩ O) ∩ Zᶜ).Nonempty :=
      ⟨y,hy,fun g => a (e.ge ⟨hy.1.1,g⟩).1⟩
    obtain ⟨z,hz,za,zn⟩ := isPreconnected_closed_iff.mp hp _ _ ca hz.isClosed_compl c na b
    exact zn (e.le (loc ⟨hz,za⟩)).2
  intro y hy
  by_contra a
  obtain ⟨z,hz,hzO,hza⟩ := interior_near my (ho.inter ca.isOpen_compl)
    (show y ∈ Y ∩ (O ∩ Aᶜ) from ⟨hy.1,hy.2,a⟩)
  exact hza (h ⟨hz,hzO⟩)

theorem compact_open_near (mx : ManifoldDim n X) (my : ManifoldDim n Y)
    (hp : IsOpen P) (hx : x ∈ X ∩ P) (pc : X ∩ P ⊆ A) (ax : A ⊆ X)
    (ca : IsCompact A) (h : IsEmb f A Y) (face : MapsTo f (edge n X ∩ P) (edge n Y)) :
    ∃ O : Region, IsOpen O ∧ f x ∈ O ∧ Y ∩ O ⊆ f '' A := by
  obtain ⟨g,hg,lg,_⟩ := h.onto_image.inverse_exists
  have fx := mem_image_of_mem f (pc hx)
  obtain ⟨W,hw,hxW,gm⟩ := preimage_open_at hg.smooth.continuousOn fx hp
    (by rw [lg (pc hx)]; exact hx.2)
  obtain ⟨O,ho,hxO,ow,conn⟩ := connected_near my hw ⟨h.maps (pc hx),hxW⟩
  have inA {z} (hz : z ∈ inside n X ∩ P) : z ∈ inside n A :=
    inside_of_agree hz.1 hp hz.2
      (Subset.antisymm (inter_subset_inter ax Subset.rfl) (fun _ a => ⟨pc a,a.2⟩))
  refine ⟨O,ho,hxO,fill_chart my ho conn
    (ca.image_of_continuousOn h.smooth.continuousOn).isClosed h.maps.image_subset ?_ ?_⟩
  · obtain ⟨R,hr,hxR,r⟩ := preimage_open_at h.smooth.continuousOn (pc hx) ho hxO
    obtain ⟨z,hz,hzP,hzR⟩ := interior_near mx (hp.inter hr) ⟨hx.1,hx.2,hxR⟩
    exact ⟨f z,(h.onto_image.image_inside n).le (mem_image_of_mem f (inA ⟨hz,hzP⟩)),
      r ⟨pc ⟨hz.1,hzP⟩,hzR⟩⟩
  · rintro _ ⟨⟨hi,ho'⟩,y,hy,rfl⟩
    have yp := gm ⟨mem_image_of_mem f hy,ow ho'⟩
    rw [lg hy] at yp
    have yi : y ∈ inside n X := by
      by_contra hn
      exact (face ⟨⟨ax hy,hn⟩,yp⟩).2 hi
    exact (h.onto_image.image_inside n).le (mem_image_of_mem f (inA ⟨yi,yp⟩))

theorem near_of_face (mx : ManifoldDim n X) (my : ManifoldDim n Y)
    (hu : IsOpen U) (hx : x ∈ X ∩ U) (uk : X ∩ U ⊆ K) (kx : K ⊆ X)
    (h : IsEmb f K Y) (face : MapsTo f (edge n X ∩ U) (edge n Y)) :
    NearDiff f X Y x := by
  obtain ⟨C,P,cc,hp,hxP,pc,cu⟩ := compact_near mx hu hx
  have ck := cu.trans uk
  have face' : MapsTo f (edge n X ∩ P) (edge n Y) := fun _ hz =>
    face ⟨hz.1,(cu (pc ⟨hz.1.1,hz.2⟩)).2⟩
  obtain ⟨O,ho,hxO,sub⟩ := compact_open_near mx my hp ⟨hx.1,hxP⟩ pc
    (cu.trans inter_subset_left) cc (h.restrict ck (fun _ hy => h.maps (ck hy))) face'
  refine (NearDiff.of_diff h.onto_image (uk hx)).change ?_ ?_
  · filter_upwards [hu.mem_nhds hx.2] with y hy
    exact ⟨fun g => uk ⟨g,hy⟩,fun g => kx g⟩
  · filter_upwards [ho.mem_nhds hxO] with y hy
    exact ⟨fun g => image_mono ck (sub ⟨g,hy⟩),fun g => h.maps.image_subset g⟩

end Brunnian.Partner
