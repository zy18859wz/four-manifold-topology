import SurfaceConcordance.GraphSixWindow
import SurfaceConcordance.GraphSixCollar
import SurfaceConcordance.GraphSixSurfaces

/-! Two-sided open collars in the actual quotient N, including both
closed seams and every crossing from the first half to the second. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem inclusion_bicollar {d : ℕ} (hd : 0 < d) : HasBicollar (inclusion d) := by
  obtain ⟨V,ov,k,hk,h⟩ := transfer_open (IsEmbedding.subtypeVal (p:=fun z => z ∈ window))
    coords_emb (in_window hd) (fun z => by rw [Subtype.range_val]; exact window_open_near hd z.property) (coords_open_near hd)
  refine bicollar_of_graph (inclusion d) (site d) (site_covering hd).isLocalHomeomorph
    (vertical.comp (inclusion d)) ov k hk (fun z => ?_) (inclusion_closed d).injective
  have hh := h z
  rw [coords_sheet] at hh
  exact hh

theorem column_open_near {a : Ann} (ha : a.1 ∈ Ioo (0:I) 1) (u : Cycle) :
    column (a,u) ∈ interior (range column) := by
  let bad := range attach.R ∪ attach.L '' (rest ×ˢ (univ : Set I))
  have cl : IsClosed bad := (isCompact_range attach.R.continuous).isClosed.union
    ((rest_compact.prod isCompact_univ).image attach.L.continuous).isClosed
  have sub : fold ⁻¹' badᶜ ⊆ range column := by
    intro z h
    have hm : fold z ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; trivial
    rcases hm with ⟨⟨s,t⟩,hs⟩|k
    · rcases cover_base s with h'|⟨b,rfl⟩
      · exact (h (.inr ⟨(s,t),⟨h',mem_univ _⟩,hs⟩)).elim
      · exact over_B hs.symm
    · exact (h (.inl k)).elim
  apply interior_maximal sub (cl.isOpen_compl.preimage fold.continuous)
  obtain ⟨t,ht⟩ := column_fold a u
  rw [mem_preimage,ht]
  rintro (⟨v,e⟩|⟨⟨s,r⟩,hr,e⟩)
  · obtain ⟨b,hb,_⟩ := (attach.cross _ _).mp e.symm
    exact away a ⟨b,congrArg (fun q : Q => q.1) hb⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (attach.inj_left e)
    exact ((overlap a).mp hr.1).elim (fun e => ha.1.ne e.symm) (fun e => ha.2.ne e)

def torusTime := Ioo (-1/2:ℝ) (1/2)
def param : C(Tor × ↥torusTime,Ann × Cycle) :=
  ⟨fun z => ((clip (z.2.val+1/2),z.1.1),z.1.2),
    (Continuous.prodMk (clip_cont.comp (by fun_prop)) (by fun_prop)).prodMk (by fun_prop)⟩

theorem param_time (z : Tor × ↥torusTime) :
    ((param z).1.1:ℝ) = z.2.val + 1/2 :=
  clip_eq (by constructor <;> linarith [z.2.property.1,z.2.property.2])

theorem param_open : IsOpenEmbedding param := by
  let a : Ann × Cycle → Tor × ℝ := fun z => ((z.1.2,z.2),(z.1.1:ℝ)-1/2)
  have e : a ∘ param = Prod.map id (Subtype.val : ↥torusTime → ℝ) := by
    funext z
    refine Prod.ext rfl ?_
    change ((param z).1.1:ℝ)-1/2 = z.2.val
    rw [param_time]
    ring
  have hi : IsEmbedding param := IsEmbedding.of_comp param.continuous
    (show Continuous a by unfold a; fun_prop)
    (by rw [e]; exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  refine ⟨hi,?_⟩
  have eq : range param = (fun z : Ann × Cycle => z.1.1) ⁻¹' Ioo (0:I) 1 := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change 0 < ((param x).1.1:ℝ) ∧ ((param x).1.1:ℝ) < 1
      rw [param_time]
      constructor <;> linarith [x.2.property.1,x.2.property.2]
    · intro h
      change 0 < (z.1.1:ℝ) ∧ (z.1.1:ℝ) < 1 at h
      let x : Tor × ↥torusTime :=
        ((z.1.2,z.2),⟨(z.1.1:ℝ)-1/2,by constructor <;> linarith [h.1,h.2]⟩)
      refine ⟨x,Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
      rw [param_time]
      change (z.1.1:ℝ)-1/2+1/2 = _
      ring
  rw [eq]
  exact isOpen_Ioo.preimage (by fun_prop)

theorem torus_bicollar : HasBicollar torusMap := by
  refine ⟨torusTime,isOpen_Ioo,by constructor <;> norm_num,column.comp param,?_,?_⟩
  · refine ⟨column_closed.isEmbedding.comp param_open.isEmbedding,?_⟩
    change IsOpen (range (column ∘ param))
    rw [range_comp]
    apply image_open_in_interior column_closed.isEmbedding param_open.isOpen_range
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    apply column_open_near
    change 0 < ((param x).1.1:ℝ) ∧ ((param x).1.1:ℝ) < 1
    rw [param_time]
    constructor <;> linarith [x.2.property.1,x.2.property.2]
  · intro z
    change column ((clip (0+1/2),z.1),z.2) = column ((Concat.mid,z.1),z.2)
    have e : clip (0+1/2) = Concat.mid := by
      apply Subtype.ext
      rw [clip_eq (by constructor <;> norm_num)]
      change (0:ℝ)+1/2 = (1:ℝ)/2
      ring
    rw [e]

/-- One fixed three-manifold and one fixed projection for all genera.
The embeddings and bicollars here are topological, with smooth oriented
structures constructed on the domains. -/
theorem bicollared_surfaces (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ ClosedOriented 2 S ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsClosedEmbedding f ∧ HasBicollar f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        ∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l)) := by
  obtain _|d := g
  · omega
  by_cases hd : d = 0
  · subst d
    exact ⟨Tor,inferInstance,inferInstance,inferInstance,inferInstance,
      External.torus_surface.1,External.torus_surface.2,
      torusMap,torus_closed,torus_bicollar,torus_nonseparating,torus_pi_injective,
      torusLift,torus_lift_closed,torus_projection,torus_split⟩
  have pos : 0 < d := Nat.pos_of_ne_zero hd
  refine ⟨↥(sheets d),inferInstance,inferInstance,inferInstance,
    isPathConnected_iff_pathConnectedSpace.mp (sheets_connected pos),sheets_oriented pos,
    sheets_genus pos,inclusion d,inclusion_closed d,inclusion_bicollar pos,?_,
    inclusion_pi_injective pos,liftSheets d,sheets_lift_closed d,sheets_projection d,?_⟩
  · rw [inclusion_range]
    exact sheets_nonseparating pos
  · rw [inclusion_range]
    exact sheets_split d
end SurfaceConcordance.GraphBuild.Cyclic

