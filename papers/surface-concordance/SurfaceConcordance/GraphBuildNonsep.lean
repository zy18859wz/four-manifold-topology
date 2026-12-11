import SurfaceConcordance.GraphBuildCutTorus

/-! Doubling the cut thickening computes the actual torus complement.
The folding section specifies one lift over the whole torus. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem periodic (x : Cycle) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    torusMap (x,ang r) = climb (Concat.mid,x) r := by
  rw [torus_eq]
  have h : rep (ang r) = r := by
    unfold rep
    exact AddCircle.equivIco_coe_of_mem (by rw [zero_add]; exact hr)
  rw [h]

theorem torus_left (x : Cycle) (t : I) :
    torusMap (x,ang ((t:ℝ)/2)) = left (c₀ x) t := by
  have h : (t:ℝ)/2 ≤ 1/2 := by linarith [t.property.2]
  rw [periodic x (by constructor <;> linarith [t.property.1]),climb,ite_eq_left h]
  have e : clip (2*((t:ℝ)/2)) = t := by
    rw [show 2*((t:ℝ)/2) = t by ring]
    exact Subtype.ext (clip_eq t.property)
  rw [e]
  rfl

theorem torus_right (x : Cycle) (t : I) :
    right (c₀ x) t ∈ range torusMap := by
  rcases t.property.1.eq_or_lt with ht|ht
  · have h : t = 0 := Subtype.ext ht.symm
    rw [h,← agree_low]
    exact ⟨_,torus_left x 0⟩
  rcases t.property.2.eq_or_lt with kt|kt
  · have h : t = 1 := Subtype.ext kt
    rw [h]
    exact ⟨_,(torus_left x 1).trans (agree_high (Concat.mid,x))⟩
  refine ⟨(x,ang (1-(t:ℝ)/2)),?_⟩
  rw [periodic x (by constructor <;> linarith),climb,
    ite_eq_right (by linarith : ¬1-(t:ℝ)/2 ≤ 1/2),ite_eq_left (by linarith : 1-(t:ℝ)/2 ≤ 1)]
  have e : clip (2-2*(1-(t:ℝ)/2)) = t := by
    rw [show 2-2*(1-(t:ℝ)/2) = t by ring]
    exact Subtype.ext (clip_eq t.property)
  rw [e]
  rfl

theorem torus_preimage : range torusMap = fold ⁻¹' cylinder := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,h⟩ := torus_fold a
    exact ⟨(c₀ a.1,t),⟨mem_range_self _,mem_univ _⟩,h.symm⟩
  · have h : z ∈ range duplicate.L ∪ range duplicate.R := by
      rw [duplicate.exhaust]; exact mem_univ _
    rcases h with ⟨p,rfl⟩|⟨p,rfl⟩
    · change p ∈ cylinder → duplicate.L p ∈ _
      rintro ⟨⟨s,t⟩,⟨⟨x,(hx : c₀ x = s)⟩,_⟩,rfl⟩
      subst s
      exact ⟨_,torus_left x t⟩
    · change p ∈ cylinder → duplicate.R p ∈ _
      rintro ⟨⟨s,t⟩,⟨⟨x,(hx : c₀ x = s)⟩,_⟩,rfl⟩
      subst s
      exact torus_right x t

theorem torus_nonseparating : IsPathConnected (range torusMap)ᶜ := by
  have e : (range torusMap)ᶜ = duplicate.L '' cylinderᶜ ∪ duplicate.R '' cylinderᶜ := by
    rw [torus_preimage]
    ext z
    constructor
    · intro hz
      have h : z ∈ range duplicate.L ∪ range duplicate.R := by
        rw [duplicate.exhaust]; exact mem_univ _
      rcases h with ⟨p,rfl⟩|⟨p,rfl⟩
      · exact .inl ⟨p,hz,rfl⟩
      · exact .inr ⟨p,hz,rfl⟩
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) <;> exact hx
  rw [e]
  let z := attach.L (annular pole,0)
  have hz : z ∈ edge := .inl ⟨(annular pole,0),⟨mem_univ _,rfl⟩,rfl⟩
  have h : z ∈ cylinderᶜ := by
    rw [cylinder_compl]
    exact .inl ⟨(annular pole,0),⟨seam_out pole,mem_univ _⟩,rfl⟩
  exact (cylinder_compl_connected.image duplicate.L.continuous).union
    (cylinder_compl_connected.image duplicate.R.continuous)
    ⟨_,⟨_,h,duplicate.joined ⟨z,hz⟩⟩,⟨_,h,rfl⟩⟩

def torusLift : C(Tor,LiftN) := by
  refine ⟨fun z => ⟨(torusMap z,(sectionQ (c₀ z.1,0)).1.2),by
    obtain ⟨t,h⟩ := torus_fold z
    change toV (fold (torusMap z)) = _
    rw [h]
    rfl⟩,?_⟩
  apply Continuous.subtype_mk
  exact (torusMap.continuous.prodMk (continuous_subtype_val.comp (sectionQ.continuous.comp
      ((c₀.continuous.comp continuous_fst).prodMk continuous_const))).snd)

theorem torus_projection (z : Tor) : projection (torusLift z) = torusMap z := rfl

theorem torus_lift_closed : IsClosedEmbedding torusLift :=
  torusLift.continuous.isClosedEmbedding fun _ _ h => torus_closed.injective (congrArg projection h)

theorem lift_on_left (x : Cycle) (t : I) :
    torusLift (x,ang ((t:ℝ)/2)) = sectionQ (c₀ x,t) :=
  Subtype.ext (Prod.ext (torus_left x t) rfl)

theorem torus_split :
    projection ⁻¹' range torusMap = range torusLift ∪ range (invol.comp torusLift) ∧
    Disjoint (range torusLift) (range (invol.comp torusLift)) := by
  constructor
  · ext z
    constructor
    · rintro ⟨x,h⟩
      rcases (fibers (torusLift x) z).mp h with e|e
      · exact .inl ⟨x,e.symm⟩
      · exact .inr ⟨x,e.symm⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact ⟨x,rfl⟩
  · rw [disjoint_left]
    rintro z ⟨x,rfl⟩ ⟨y,h⟩
    have e : y = x := torus_closed.injective (congrArg projection h)
    subst y
    exact invol_free _ h

end SurfaceConcordance.GraphBuild.Cyclic

