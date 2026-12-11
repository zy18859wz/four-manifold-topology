import SurfaceConcordance.EightJSJHalf

/-! The disk orbit space of V and its parametrized boundary. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem three_connected : IsConnected threeEdges := by
  let b : I → I × I := fun x => (1,x)
  let l : I → I × I := fun x => (x,0)
  let r : I → I × I := fun x => (x,1)
  have e : threeEdges = (range b ∪ range l) ∪ range r := by
    ext ⟨x,y⟩
    constructor
    · change x = 1 ∨ y = 0 ∨ y = 1 → _
      rintro (rfl|rfl|rfl)
      · exact .inl (.inl ⟨y,rfl⟩)
      · exact .inl (.inr ⟨x,rfl⟩)
      · exact .inr ⟨x,rfl⟩
    · rintro ((⟨t,e⟩|⟨t,e⟩)|⟨t,e⟩)
      · exact .inl (congrArg Prod.fst e).symm
      · exact .inr (.inl (congrArg Prod.snd e).symm)
      · exact .inr (.inr (congrArg Prod.snd e).symm)
  rw [e]
  have hb := isConnected_range (show Continuous b from continuous_const.prodMk continuous_id)
  have hl := isConnected_range (show Continuous l from continuous_id.prodMk continuous_const)
  have hr := isConnected_range (show Continuous r from continuous_id.prodMk continuous_const)
  have k : (range b ∩ range l).Nonempty := ⟨(1,0),⟨0,rfl⟩,⟨1,rfl⟩⟩
  have n : ((range b ∪ range l) ∩ range r).Nonempty := ⟨(1,1),.inl ⟨1,rfl⟩,⟨1,rfl⟩⟩
  exact (hb.union k hl).union n hr

theorem wing_overlap (i : Bool) :
    range (wing i) ∩ range (wing (!i)) = wing i '' threeEdges := by
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,⟨w,e⟩⟩
    exact ⟨z,((wing_cross i z w).mp e.symm).2,rfl⟩
  · rintro ⟨z,h,rfl⟩
    exact ⟨mem_range_self _,⟨z,((wing_cross i z z).mpr ⟨rfl,h⟩).symm⟩⟩

theorem edge_omitted (i : Bool) (t : I) (h : t ∉ ({0,1} : Set I)) :
    wing i (0,t) ∉ range (wing (!i)) := by
  rintro ⟨w,e⟩
  rcases ((wing_cross i _ w).mp e.symm).2 with a|a
  · exact zero_ne_one a
  · exact h a

theorem overlap_in_boundary (i : Bool) :
    range (wing i) ∩ range (wing (!i)) ⊂ wing i '' fourSides := by
  refine ⟨?_,?_⟩
  · rw [wing_overlap]
    exact image_mono (fun x h => .inr h)
  · intro e
    have h : Concat.mid ∉ ({0,1} : Set I) := by
      change ¬ (Concat.mid = 0 ∨ Concat.mid = 1)
      rw [Subtype.ext_iff,Subtype.ext_iff]
      change ¬ ((1:ℝ)/2 = 0 ∨ (1:ℝ)/2 = 1)
      norm_num
    exact edge_omitted i Concat.mid h (e ⟨(0,Concat.mid),.inl rfl,rfl⟩).2

theorem v_disk : ∃ B : Set vSpin.Base, DiskPair vSpin.Base B ∧ ∀ x, vBase (0,x) ∈ B := by
  have eq : range (wing false) ∩ range (wing true) = wing false '' threeEdges := wing_overlap false
  have con : IsConnected (range (wing false) ∩ range (wing true)) := by
    rw [eq]
    exact three_connected.image _ (wing false).continuous.continuousOn
  have size : (range (wing false) ∩ range (wing true)).Nontrivial := by
    rw [eq]
    have h : threeEdges.Nontrivial :=
      ⟨(1,0),.inl rfl,(1,1),.inl rfl,fun e => zero_ne_one (congrArg Prod.snd e)⟩
    exact h.image (wing_closed false).injective
  obtain ⟨D,hd,cl,dl,dr⟩ := External.join_disks_on_arc square_pair square_pair
    (wing false) (wing true) (wing_closed _) (wing_closed _) wing_cover con size
    (overlap_in_boundary false) (by rw [inter_comm]; exact overlap_in_boundary true)
  have edge (i : Bool) (t : I) : wing i (0,t) ∈ D := by
    let p : C(I,vSpin.Base) := (wing i).comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
    refine extend_arc cl p {0,1} (by simp) ?_ (mem_range_self t)
    intro u hu
    cases i
    · exact dl ⟨⟨(0,u),.inl rfl,rfl⟩,edge_omitted false u hu⟩
    · exact dr ⟨⟨(0,u),.inl rfl,rfl⟩,edge_omitted true u hu⟩
  refine ⟨D,hd,fun x => ?_⟩
  obtain ⟨i,t,rfl⟩ := semicircle_cover x
  have eq0 : radius 0 = 0 := Subtype.ext (by norm_num [radius])
  change vBase (0,semicircle i t) ∈ D
  rw [← eq0]
  exact edge i t

end SurfaceConcordance.GraphBuild.Cut
