import SurfaceConcordance.BlockArcs

/-! Identify the two actual square-punctured tori and compute the genus
of the surface on which the block is built. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev wide := alongArc (1/4) (1/2)
abbrev smallArc := alongArc (1/4) (1/2-1)

theorem wide_range : range wide = farArc := by
  rw [wide,along_range _ _ (by norm_num)]
  norm_num [farArc]

theorem small_range : range smallArc = innerArc := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨1/4+(1/2-1)*t.val,?_,rfl⟩
    constructor <;> linarith [t.property.1,t.property.2]
  · rintro ⟨r,⟨l,h⟩,rfl⟩
    refine ⟨⟨1/2-2*r,by constructor <;> linarith⟩,?_⟩
    change ang (1/4+(1/2-1)*(1/2-2*r)) = ang r
    exact congrArg ang (by ring)

theorem ends_wide (t : I) : wide t ∈ points ↔ t = 0 ∨ t = 1 := by
  have h₀ : wide 0 = ang (1/4) := by simp [wide,alongArc]
  have h₁ : wide 1 = ang (3/4) := by norm_num [wide,alongArc]
  have h : Function.Injective wide := along_inj _ _ (by norm_num) (by norm_num) (by norm_num)
  simp only [points,mem_insert_iff,mem_singleton_iff,← h₀,← h₁,h.eq_iff]

theorem wide_inner (t : I) : wide t ∈ innerArc ↔ t = 0 ∨ t = 1 := by
  constructor
  · rw [← small_range]
    rintro ⟨s,h⟩
    exact (along_meet _ _ (by norm_num) (by norm_num) h.symm).imp And.left And.left
  · exact fun ht => (points_between ((ends_wide t).mpr ht)).1

def squareDisk : C(I × I,Cycle × Cycle) :=
  (wide.comp .fst).prodMk (wide.comp .snd)
def tileMap : C(Tile,Cycle × Cycle) := ⟨_,continuous_subtype_val⟩
theorem square_embedding : IsEmbedding squareDisk := by
  have hi : Function.Injective wide := along_inj _ _ (by norm_num) (by norm_num) (by norm_num)
  exact (squareDisk.continuous.isClosedEmbedding
    (fun _ _ e => Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e)))).isEmbedding

theorem square_complement : range tileMap = (squareDisk '' fourSidesᶜ)ᶜ := by
  have e : range tileMap = puncture := Subtype.range_coe
  rw [e]
  ext z
  constructor
  · rintro hz ⟨⟨t,s⟩,h,rfl⟩
    apply h
    rcases hz with l|r
    · exact (wide_inner t).mp l.1 |>.elim Or.inl (fun a => .inr (.inl a))
    · exact .inr (.inr ((wide_inner s).mp r.2))
  · intro hz
    have cover (q : Cycle) : q ∈ range wide ∨ q ∈ innerArc := by
      rw [← small_range]
      exact along_cover _ _ (by norm_num) (by norm_num) q
    rcases z with ⟨x,y⟩
    rcases cover x with ⟨t,rfl⟩|l
    · rcases cover y with ⟨s,rfl⟩|r
      · have h : (t,s) ∈ fourSides := by
          by_contra hn
          exact hz ⟨(t,s),hn,rfl⟩
        rcases h with h|h|h
        · exact .inl ⟨(wide_inner _).mpr (.inl h),trivial⟩
        · exact .inl ⟨(wide_inner _).mpr (.inr h),trivial⟩
        · exact .inr ⟨trivial,(wide_inner _).mpr h⟩
      · exact .inr ⟨trivial,r⟩
    · exact .inl ⟨l,trivial⟩

theorem square_rim : range (tileMap.comp rimIn) = squareDisk '' fourSides := by
  have e : range (tileMap.comp rimIn) = rimSet := Subtype.range_coe
  rw [e]
  ext z
  constructor
  · intro h
    have hx : z.1 ∈ range wide := by
      rw [wide_range]
      exact h.elim (fun l => (points_between l.1).2) (fun r => r.1)
    have hy : z.2 ∈ range wide := by
      rw [wide_range]
      exact h.elim (fun l => l.2) (fun r => (points_between r.2).2)
    rcases z with ⟨x,y⟩
    obtain ⟨t,rfl⟩ := (show x ∈ range wide from hx)
    obtain ⟨s,rfl⟩ := (show y ∈ range wide from hy)
    refine ⟨(t,s),?_,rfl⟩
    rcases h with l|r
    · exact ((ends_wide t).mp l.1).elim Or.inl (fun ht => .inr (.inl ht))
    · exact .inr (.inr ((ends_wide s).mp r.2))
  · rintro ⟨⟨t,s⟩,h,rfl⟩
    have mem (q) : wide q ∈ farArc := wide_range ▸ mem_range_self q
    rcases h with h|h|h
    · exact .inl ⟨(ends_wide t).mpr (.inl h),mem s⟩
    · exact .inl ⟨(ends_wide t).mpr (.inr h),mem s⟩
    · exact .inr ⟨mem t,(ends_wide s).mpr h⟩

theorem surface_model : ClosedOriented 2 Surface ∧ ∀ z : Surface, HasSurfaceGenus z 2 :=
  External.surface_disk_double External.torus_surface.1 1 External.torus_surface.2
    squareDisk square_embedding tileMap IsEmbedding.subtypeVal rimIn doubleTile.injL
    square_complement square_rim

theorem surface_closed : ClosedOriented 2 Surface := surface_model.1
theorem surface_genus (s : Surface) : HasSurfaceGenus s 2 := surface_model.2 s

theorem surface_asph : HasContractibleCover Surface := by
  obtain ⟨sc,ch,_⟩ := surface_closed
  letI := ch
  exact surface_aspherical (annular pole) 2 (by decide) (surface_genus _)
end SurfaceConcordance.GraphBuild
