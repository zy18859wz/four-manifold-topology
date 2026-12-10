import IXSurfacePageRegion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Extract the inward half of an unlabelled bicollar of a frontier component
of a closed regular region. Only connectedness of the two cylinder sides,
the frontier, and closure of the interior are used to detect its sign. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EmbeddedSurfaces.Geometry.SurfaceBanks.RegionCollar
open Rim.History.ArcMarked (CutSurface.Ray)
abbrev Ray := Rim.History.ArcMarked.CutSurface.Ray
private abbrev A := Circle×ℝ
variable {X : Type} [TopologicalSpace X] (j : C(A,X))

theorem narrow (emb : IsOpenEmbedding j) {U : Set X} (op : IsOpen U)
    (axis : ∀z,j (z,0)∈U) :
    ∃ k : C(A,X),IsOpenEmbedding k ∧ (∀z,k (z,0)=j (z,0)) ∧ ∀p,k p∈U := by
  have sub : (univ : Set Circle) ×ˢ ({0}:Set ℝ) ⊆ j ⁻¹' U:=by
    rintro ⟨z,t⟩ ⟨_,ht⟩; obtain rfl : t=0:=ht; exact axis z
  obtain ⟨N,V,_,oV,all,zero,fits⟩ := generalized_tube_lemma (isCompact_univ (X:=Circle)) (isCompact_singleton (x:=(0:ℝ))) (op.preimage j.continuous) sub
  obtain ⟨r,h,ball⟩:=Metric.isOpen_iff.mp oV 0 (zero (mem_singleton _))
  let e:=OpenPartialHomeomorph.univBall (0:ℝ) r
  have ee : IsOpenEmbedding e:=e.isOpenEmbedding (by simp [e])
  have ke := emb.comp ((IsOpenEmbedding.id (X:=Circle)).prodMap ee)
  refine ⟨⟨fun p=>j (p.1,e p.2),ke.continuous⟩,ke,?_,?_⟩
  · intro z; change j (z,e 0)=_; rw [show e 0=0 by simp [e]]
  · intro p
    have hit := e.map_source (show p.2∈e.source by simp [e])
    rw [OpenPartialHomeomorph.univBall_target _ h] at hit
    exact fits ⟨all (mem_univ _),ball hit⟩

private def half (positive : Bool) : Set A:=univ ×ˢ (if positive then Ioi 0 else Iio 0)
private theorem half_pre (b : Bool) : IsPreconnected (half b) := by
  cases b
  · exact isPreconnected_univ.prod isPreconnected_Iio
  · exact isPreconnected_univ.prod isPreconnected_Ioi
private theorem half_ne (b : Bool) {p : A} (h : p∈half b) : p.2≠0:=by
  cases b
  · exact ne_of_lt h.2
  · exact ne_of_gt h.2

variable {B : Set X} (cl : IsClosed B) (bounds : ∀ z t,j (z,t)∈frontier B ↔ t=0)

include cl bounds in
private theorem choose_side (emb : IsOpenEmbedding j) (inside : j (1,0) ∈ closure (interior B)) :
    ∃ a : Bool, j '' half a ⊆ interior B ∧ j '' half (!a) ⊆ Bᶜ := by
  have side (b : Bool) : j '' half b ⊆ interior B ∨ j '' half b ⊆ Bᶜ := by
    apply IsPreconnected.subset_or_subset isOpen_interior cl.isOpen_compl
      (Set.disjoint_left.mpr (fun _ h hn=>hn (interior_subset h))) _ ((half_pre b).image j j.continuous.continuousOn)
    rintro _ ⟨⟨z,t⟩,hb,rfl⟩
    by_cases h : j (z,t) ∈ B
    · exact Or.inl ((mem_interior_iff_notMem_frontier h).mpr (fun p=>half_ne b hb ((bounds z t).mp p)))
    · exact Or.inr h
  have mid (z : Circle) : j (z,0)∈frontier B:=(bounds z 0).mpr rfl
  have parts (z : Circle) (t : ℝ) : t=0 ∨ j (z,t)∈j '' half false ∨ j (z,t)∈j '' half true:=by
    rcases lt_trichotomy t 0 with h|h|h
    · exact Or.inr (Or.inl ⟨(z,t),⟨mem_univ _,h⟩,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨(z,t),⟨mem_univ _,h⟩,rfl⟩)
  rcases side false with l|l <;> rcases side true with u|u
  · exfalso
    have inc : range j ⊆ B := by
      rintro _ ⟨⟨z,t⟩,rfl⟩
      rcases parts z t with rfl|h|h
      · exact cl.frontier_subset (mid z)
      · exact interior_subset (l h)
      · exact interior_subset (u h)
    exact ((mem_interior_iff_notMem_frontier (cl.frontier_subset (mid 1))).mp
      (mem_interior.mpr ⟨range j,inc,emb.isOpen_range,mem_range_self (1,0)⟩)) (mid 1)
  · exact ⟨false,l,u⟩
  · exact ⟨true,u,l⟩
  · exfalso
    obtain ⟨_,⟨⟨z,t⟩,rfl⟩,h⟩:=mem_closure_iff.mp inside _ emb.isOpen_range (mem_range_self (1,0))
    rcases parts z t with rfl|q|q
    · exact ((mem_interior_iff_notMem_frontier (cl.frontier_subset (mid z))).mp h) (mid z)
    · exact l q (interior_subset h)
    · exact u q (interior_subset h)

private def signed (b : Bool) : ℝ ≃ₜ ℝ:=if b then .refl _ else Homeomorph.neg _
private theorem sign_self (b : Bool) (x : ℝ) : signed b (signed b x)=x:=by cases b <;> simp [signed]

include cl bounds in
/-- An actual inward half-cylinder with relatively open image. Its
coordinate at zero agrees with the original, fully parametrized circle. -/
theorem half_collar (emb : IsOpenEmbedding j) (inside : j (1,0)∈closure (interior B)) :
    ∃ c : C(Circle×Ray,B),IsOpenEmbedding c ∧ ∀z,(c (z,⟨0,show (0:ℝ)≤0 by norm_num⟩)).val=j (z,0) := by
  obtain ⟨b,hIn,hOut⟩:=choose_side j cl bounds emb inside
  have sel (z : Circle) (u : ℝ) : j (z,signed b u) ∈ B ↔ 0≤u := by
    rcases lt_trichotomy u 0 with h|rfl|h
    · have small : j (z,signed b u)∈j '' half (!b) := by
        refine ⟨_,⟨mem_univ _,?_⟩,rfl⟩; cases b <;> simpa [half,signed] using h
      exact iff_of_false (hOut small) (not_le.mpr h)
    · have eqn : signed b 0=0:=by cases b <;> simp [signed]
      rw [eqn]; exact iff_of_true (cl.frontier_subset ((bounds z 0).mpr rfl)) le_rfl
    · have small : j (z,signed b u)∈j '' half b := by
        refine ⟨_,⟨mem_univ _,?_⟩,rfl⟩; cases b <;> simpa [half,signed] using h
      exact iff_of_true (interior_subset (hIn small)) h.le
  let f (p : Circle×Ray):=j (p.1,signed b p.2.val)
  have fe : IsEmbedding f := emb.isEmbedding.comp ((IsEmbedding.id (X:=Circle)).prodMap
    ((signed b).isEmbedding.comp IsEmbedding.subtypeVal))
  let c : C(Circle×Ray,B):=⟨fun p=>⟨f p,(sel ..).mpr p.2.property⟩,fe.continuous.subtype_mk _⟩
  have rangeC : range c=Subtype.val ⁻¹' range j := by
    ext x; constructor
    · rintro ⟨p,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨⟨z,t⟩,eqn⟩
      have ht : 0≤signed b t := (sel z _).mp (by rw [sign_self,eqn]; exact x.property)
      refine ⟨(z,⟨signed b t,ht⟩),Subtype.ext ?_⟩
      change j (z,signed b (signed b t))=x.val; rw [sign_self,eqn]
  refine ⟨c,⟨IsEmbedding.subtypeVal.of_comp_iff.mp fe,rangeC ▸ emb.isOpen_range.preimage continuous_subtype_val⟩,?_⟩
  intro z; change j (z,signed b 0)=_; cases b <;> simp [signed]

end EmbeddedSurfaces.Geometry.SurfaceBanks.RegionCollar
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.RegionCollar.narrow
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.RegionCollar.half_collar
